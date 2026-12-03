module

public import GS.Euler

@[expose] public section

open Filter Topology Real
namespace GS

/-- `h(d) t^{v_p(d)}`. -/
noncomputable def ht (p : ℕ) (t : ℝ) (d : ℕ) : ℝ := hfun d * t ^ (d.factorization p)

lemma ht_mul (p : ℕ) (t : ℝ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    ht p t (m * n) = ht p t m * ht p t n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [ht]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ht]
  unfold ht
  rw [hfun_mul hmn, Nat.factorization_mul_of_coprime hmn, Finsupp.add_apply, pow_add]; ring

lemma abs_ht_le (p : ℕ) {t : ℝ} (ht2 : |t| ≤ 2) (d : ℕ) : |ht p t d| ≤ 4 * |hfun d| := by
  unfold ht
  by_cases hd : hfun d = 0
  · simp [hd]
  have hv := factorization_le_two_of_hfun_ne (p := p) hd
  rw [abs_mul, abs_pow, mul_comm 4]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |t| ^ (d.factorization p) ≤ 2 ^ (d.factorization p) := pow_le_pow_left₀ (abs_nonneg _) ht2 _
    _ ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hv
    _ = 4 := by norm_num

lemma summable_ht (p : ℕ) {t : ℝ} (ht2 : |t| ≤ 2) : Summable (fun d => ‖ht p t d‖) :=
  (summable_abs_hfun.mul_left 4).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun d => by rw [Real.norm_eq_abs]; exact abs_ht_le p ht2 d)

/-- Local factor of `h` at `p`, with a marked variable `t`. -/
noncomputable def ell (p : ℕ) (t : ℝ) : ℝ := 1 + hloc p 1 * t + hloc p 2 * t ^ 2

lemma ht_hasProd (p : Nat.Primes) {t : ℝ} (ht2 : |t| ≤ 2) :
    HasProd (Function.update (fun q : Nat.Primes => ∑' e : ℕ, hfun ((q:ℕ) ^ e)) p (ell p t))
      (∑' d, ht p t d) := by
  have hE := EulerProduct.eulerProduct_hasProd (f := ht p t) (by simp [ht])
    (fun hmn => ht_mul p t hmn) (summable_ht p ht2) (by simp [ht])
  convert hE using 1
  funext q
  by_cases hq : q = p
  · subst hq
    rw [Function.update_self, tsum_local (fun k hk => by
      rw [ht, hfun_prime_pow q.2, hloc_eq_zero hk, zero_mul])]
    simp [ht, ell, hfun_prime_pow q.2, Nat.Prime.factorization_self q.2, hloc]
    rw [show hfun (q:ℕ) = hloc q 1 by rw [← hfun_prime_pow q.2, pow_one]]
    simp only [hloc]
    split_ifs <;> simp_all
  · rw [Function.update_of_ne hq]
    refine tsum_congr (fun e => ?_)
    have : ((q:ℕ) ^ e).factorization p = 0 := by
      rw [Nat.Prime.factorization_pow q.2, Finsupp.single_apply, if_neg]
      exact fun h => hq (Subtype.ext h)
    rw [ht, this, pow_zero, mul_one]

lemma local_eq_ell (p : Nat.Primes) : ∑' e : ℕ, hfun ((p:ℕ) ^ e) = ell p 1 := by
  rw [tsum_local (fun k hk => by rw [hfun_prime_pow p.2, hloc_eq_zero hk])]
  simp only [hfun_prime_pow p.2, ell]
  simp [hloc]

lemma ell_two (t : ℝ) : ell 2 t = 1 - t / 2 := by simp [ell, hloc]; ring

lemma ell_odd {p : ℕ} (hp : p ≠ 2) (t : ℝ) :
    ell p t = 1 + (2 * t - t ^ 2) / ((p:ℝ) * (p - 2)) := by
  simp [ell, hloc, hp]; ring

lemma ell_one_pos (p : Nat.Primes) : 0 < ell p 1 := by
  by_cases hp : (p:ℕ) = 2
  · rw [hp, ell_two]; norm_num
  · rw [ell_odd hp]
    have : 2 < (p:ℕ) := lt_of_le_of_ne p.2.two_le (Ne.symm hp)
    have : (3:ℝ) ≤ (p:ℕ) := by exact_mod_cast this
    have : 0 < (2 * 1 - 1 ^ 2) / (((p:ℕ):ℝ) * ((p:ℕ) - 2)) := by
      apply div_pos (by norm_num); nlinarith
    linarith

lemma tsum_ht (p : Nat.Primes) {t : ℝ} (ht2 : |t| ≤ 2) :
    (∑' d, ht p t d) * ell p 1 = (∑' d, hfun d) * ell p t := by
  have := hfun_hasProd.update' p (ell p t) (ht_hasProd p ht2)
  rw [local_eq_ell] at this
  exact this.symm

/-- `∑_d h(d) v_p(d)`: zero at odd primes, `-∑ h` at `2`. -/
lemma tsum_hfun_mul_fact (p : Nat.Primes) :
    ∑' d, hfun d * (d.factorization p : ℝ) = if (p:ℕ) = 2 then -∑' d, hfun d else 0 := by
  have hpt : ∀ d, hfun d * (d.factorization p : ℝ) = (ht p 2 d - ht p 0 d) / 2 := by
    intro d
    unfold ht
    by_cases hd : hfun d = 0
    · simp [hd]
    have hv := factorization_le_two_of_hfun_ne (p := p) hd
    interval_cases h : d.factorization p <;> simp <;> ring
  have h2 : |(2:ℝ)| ≤ 2 := by norm_num
  have h0 : |(0:ℝ)| ≤ 2 := by norm_num
  rw [tsum_congr hpt, tsum_div_const,
    (summable_ht p h2).of_norm.tsum_sub (summable_ht p h0).of_norm]
  have e2 := tsum_ht p h2
  have e0 := tsum_ht p h0
  have hl := (ell_one_pos p).ne'
  have key : (∑' d, ht p 2 d - ∑' d, ht p 0 d) / 2
      = (∑' d, hfun d) * (ell p 2 - ell p 0) / (2 * ell p 1) := by
    field_simp
    linear_combination e2 - e0
  rw [key]
  by_cases hp : (p:ℕ) = 2
  · rw [if_pos hp, hp, ell_two, ell_two, ell_two]; ring
  · rw [if_neg hp, ell_odd hp, ell_odd hp]; ring

lemma tsum_fact_log (c : ℝ) (d : ℕ) :
    ∑' q : ℕ, c * (d.factorization q : ℝ) * Real.log q = c * Real.log d := by
  rw [tsum_eq_sum (s := d.factorization.support) (fun q hq => by
    rw [Finsupp.notMem_support_iff.1 hq]; simp), Real.log_nat_eq_sum_factorization, Finsupp.sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- **A2.** `∑ h(d) log d = -(log 2) ∑ h(d)`. -/
theorem tsum_hfun_log : ∑' d, hfun d * Real.log d = -Real.log 2 * ∑' d, hfun d := by
  set G : ℕ → ℕ → ℝ := fun d q => hfun d * (d.factorization q : ℝ) * Real.log q with hG
  have hrow : ∀ d, ∑' q, G d q = hfun d * Real.log d := fun d => tsum_fact_log _ d
  have hlogq : ∀ q : ℕ, 0 ≤ Real.log q := fun q => Real.log_natCast_nonneg q
  have habs : ∀ d q, |G d q| = |hfun d| * (d.factorization q : ℝ) * Real.log q := by
    intro d q; simp only [hG, abs_mul, Nat.abs_cast, abs_of_nonneg (hlogq q)]
  have hsum : Summable (Function.uncurry G) := by
    refine Summable.of_norm ?_
    have h0 : 0 ≤ fun x : ℕ × ℕ => ‖Function.uncurry G x‖ := fun _ => norm_nonneg _
    refine (summable_prod_of_nonneg h0).2 ⟨fun d => ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := d.factorization.support) (fun q hq => ?_)
      simp [hG, Finsupp.notMem_support_iff.1 hq]
    · have : ∀ d, ∑' q, ‖Function.uncurry G (d, q)‖ = |hfun d| * Real.log d := by
        intro d
        simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, habs]
        exact tsum_fact_log _ d
      simp only [this]
      refine summable_abs_hfun_log.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
      · exact mul_nonneg (abs_nonneg _) (hlogq d)
      · nlinarith [abs_nonneg (hfun d)]
  have hcol : ∀ q, ∑' d, G d q = if q = 2 then -Real.log 2 * ∑' d, hfun d else 0 := by
    intro q
    have : ∀ d, G d q = Real.log q * (hfun d * (d.factorization q : ℝ)) := fun d => by
      simp only [hG]; ring
    rw [tsum_congr this, tsum_mul_left]
    by_cases hq : q.Prime
    · have := tsum_hfun_mul_fact ⟨q, hq⟩
      simp only at this
      rw [this]
      split_ifs with h2 <;> simp [h2]
    · have h2 : q ≠ 2 := fun h => hq (h ▸ Nat.prime_two)
      rw [if_neg h2]
      simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  calc ∑' d, hfun d * Real.log d = ∑' d, ∑' q, G d q := (tsum_congr hrow).symm
    _ = ∑' q, ∑' d, G d q := hsum.tsum_comm.symm
    _ = -Real.log 2 * ∑' d, hfun d := by rw [tsum_congr hcol, tsum_ite_eq]

end GS
