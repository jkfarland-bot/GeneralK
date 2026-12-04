module

public import GS.H

@[expose] public section

open Filter Topology Real
namespace GS

/-- Summability of a nonnegative multiplicative function supported on cube-free numbers,
from a uniform bound on `∑_{p < N} (f p + f p²)`. -/
lemma summable_of_mult {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsupp : ∀ p k : ℕ, p.Prime → 3 ≤ k → f (p ^ k) = 0) (B : ℝ)
    (hB : ∀ N : ℕ, ∑ p ∈ Finset.range N with p.Prime, (f p + f (p ^ 2)) ≤ B) : Summable f := by
  have hloc : ∀ p : ℕ, p.Prime → ∑' e : ℕ, f (p ^ e) = 1 + f p + f (p ^ 2) := by
    intro p hp
    rw [tsum_eq_sum (s := Finset.range 3) (fun e he => hsupp p e hp (by simpa using he))]
    simp [Finset.sum_range_succ, hf1]
  refine summable_of_sum_range_le h0 (c := Real.exp B) (fun N => ?_)
  have hE := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hf1 hmul
    (fun {p} hp => by
      refine summable_of_ne_finset_zero (s := Finset.range 3) (fun e he => ?_)
      rw [hsupp p e hp (by simpa using he), norm_zero]) (Finset.range N)).2
  have hE' := (hasSum_subtype_iff_indicator (f := f)).1 hE
  have h1 : ∑ d ∈ Finset.range N, f d
      = ∑ d ∈ Finset.range N, Set.indicator (Nat.factoredNumbers (Finset.range N)) f d := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    rcases eq_or_ne d 0 with rfl | hd0
    · unfold Set.indicator; split_ifs <;> simp [hf0]
    rw [Set.indicator_of_mem]
    rw [Nat.mem_factoredNumbers]
    refine ⟨hd0, fun p hp => ?_⟩
    have := Nat.le_of_mem_primeFactorsList hp
    exact Finset.mem_range.2 (lt_of_le_of_lt this (Finset.mem_range.1 hd))
  rw [h1]
  refine (sum_le_hasSum _ (fun d _ => Set.indicator_nonneg (fun d _ => h0 d) d) hE').trans ?_
  rw [Finset.prod_congr rfl (fun p hp => hloc p (Finset.mem_filter.1 hp).2)]
  calc ∏ p ∈ Finset.range N with p.Prime, (1 + f p + f (p ^ 2))
      ≤ ∏ p ∈ Finset.range N with p.Prime, Real.exp (f p + f (p ^ 2)) := by
        refine Finset.prod_le_prod₀ (fun p _ => by linarith [h0 p, h0 (p ^ 2)]) (fun p _ => ?_)
        linarith [Real.add_one_le_exp (f p + f (p ^ 2))]
    _ = Real.exp (∑ p ∈ Finset.range N with p.Prime, (f p + f (p ^ 2))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp B := Real.exp_le_exp.2 (hB N)

lemma rpow_quarter_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : (x ^ (1/4 : ℝ)) ^ n = x ^ ((n : ℝ) / 4) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf

/-- The weighted majorant `|h(d)| d^{1/4}`. -/
noncomputable def Fw (d : ℕ) : ℝ := |hfun d| * (d : ℝ) ^ (1/4 : ℝ)

lemma Fw_prime_bound {p : ℕ} (hp : p.Prime) : Fw p + Fw (p ^ 2) ≤ 9 * ((p : ℝ) ^ (3/2 : ℝ))⁻¹ := by
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  set r := (p : ℝ) ^ (1/4 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hr4 : r ^ 4 = p := by rw [rpow_quarter_pow _ hp0]; norm_num
  have hr2 : ((p ^ 2 : ℕ) : ℝ) ^ (1/4 : ℝ) = r ^ 2 := by
    rw [rpow_quarter_pow _ hp0]; push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]; norm_num
  have hr6 : (p : ℝ) ^ (3/2 : ℝ) = r ^ 6 := by rw [rpow_quarter_pow _ hp0]; norm_num
  have hr1 : 1 ≤ r := Real.one_le_rpow (by linarith) (by norm_num)
  have hr3 : r ^ 3 ≤ r ^ 4 := pow_le_pow_right₀ hr1 (by norm_num)
  unfold Fw
  rw [hr2, hr6, hfun_prime_pow hp, ← pow_one p, hfun_prime_pow hp, pow_one]
  rw [show (p:ℕ) = p ^ 1 from (pow_one p).symm] at hr
  simp only [pow_one] at hr
  rw [← hr]
  unfold hloc
  by_cases h2 : p = 2
  · subst h2
    norm_num at hr4 ⊢
    rw [le_mul_inv_iff₀ (pow_pos hr0 6)]
    have : r ^ 7 = r ^ 4 * r ^ 3 := by ring
    nlinarith [pow_pos hr0 3]
  · have hp3 : (3:ℝ) ≤ p := by
      have : 3 ≤ p := by
        rcases hp.eq_two_or_odd' with h | h
        · exact absurd h h2
        · have := hp.two_le; obtain ⟨k, hk⟩ := h; omega
      exact_mod_cast this
    simp only [h2, ite_false, one_ne_zero, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, ite_true]
    have hq : (0:ℝ) < p * (p - 2) := by nlinarith
    rw [abs_of_pos (by positivity : (0:ℝ) < 2 / (p * (p - 2))),
      abs_of_neg (by rw [neg_div]; exact neg_neg_of_pos (by positivity) : -1 / ((p:ℝ) * (p - 2)) < 0)]
    rw [← hr4]
    rw [← hr4] at hq hp3
    have e : 2 / (r ^ 4 * (r ^ 4 - 2)) * r + -(-1 / (r ^ 4 * (r ^ 4 - 2))) * r ^ 2
        = (2 * r + r ^ 2) / (r ^ 4 * (r ^ 4 - 2)) := by field_simp
    rw [e, div_le_iff₀ hq, mul_comm 9, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hr0 6)]
    nlinarith [pow_pos hr0 2, pow_pos hr0 3, mul_le_mul_of_nonneg_left hr3 (by positivity : (0:ℝ) ≤ r ^ 3)]

lemma summable_Fw : Summable Fw := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ (3/2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.2 (by norm_num)
  refine summable_of_mult (f := Fw) (B := 9 * ∑' n : ℕ, ((n : ℝ) ^ (3/2 : ℝ))⁻¹)
    (fun n => mul_nonneg (abs_nonneg (hfun n)) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (by simp [Fw]) (by simp [Fw])
    (fun {m n} hmn => by
      unfold Fw; rw [hfun_mul hmn, abs_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring)
    (fun p k hp hk => by unfold Fw; rw [hfun_prime_pow hp, hloc_eq_zero hk]; simp) (fun N => ?_)
  calc ∑ p ∈ Finset.range N with p.Prime, (Fw p + Fw (p ^ 2))
      ≤ ∑ p ∈ Finset.range N with p.Prime, 9 * ((p : ℝ) ^ (3/2 : ℝ))⁻¹ :=
        Finset.sum_le_sum (fun p hp => Fw_prime_bound (Finset.mem_filter.1 hp).2)
    _ ≤ ∑ p ∈ Finset.range N, 9 * ((p : ℝ) ^ (3/2 : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun n _ _ => by positivity)
    _ = 9 * ∑ p ∈ Finset.range N, ((p : ℝ) ^ (3/2 : ℝ))⁻¹ := by rw [Finset.mul_sum]
    _ ≤ 9 * ∑' n : ℕ, ((n : ℝ) ^ (3/2 : ℝ))⁻¹ := by
        gcongr; exact hs.sum_le_tsum _ (fun n _ => by positivity)

/-- `∑ |h(d)| (1 + log d) < ∞`. -/
lemma summable_abs_hfun_log : Summable (fun d : ℕ => |hfun d| * (1 + Real.log d)) := by
  refine (summable_Fw.mul_left 5).of_nonneg_of_le (fun d => ?_) (fun d => ?_)
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have : (1:ℝ) ≤ d := by exact_mod_cast hd
      exact mul_nonneg (abs_nonneg _) (by linarith [Real.log_nonneg this])
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [Fw]
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hq : (1:ℝ) ≤ (d:ℝ) ^ (1/4 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    have hl : Real.log d ≤ (d:ℝ) ^ (1/4 : ℝ) / (1/4) := Real.log_le_rpow_div (by linarith) (by norm_num)
    unfold Fw
    have : 1 + Real.log d ≤ 5 * (d:ℝ) ^ (1/4 : ℝ) := by linarith
    calc |hfun d| * (1 + Real.log d) ≤ |hfun d| * (5 * (d:ℝ) ^ (1/4 : ℝ)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = 5 * (|hfun d| * (d:ℝ) ^ (1/4 : ℝ)) := by ring

lemma summable_abs_hfun : Summable (fun d : ℕ => |hfun d|) :=
  summable_abs_hfun_log.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    have := Real.log_nonneg this
    nlinarith [abs_nonneg (hfun d)])

lemma summable_hfun : Summable hfun := summable_abs_hfun.of_abs

end GS
