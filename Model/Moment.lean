module

public import Model.OuterQ

@[expose] public section

/-!
# Divisor-sum moments (input to Merdy, Prop. 5.1, large `q`), general `k`

The large moduli `q > Q₀` are majorised by `q/Q₀`; then each lattice point `h` carries the divisor sums
`F_u(h) = Σ_{a ∣ h} u(a) a` and `F_v(h ± k) = Σ_{b ∣ h ± k} v(b) b`. We prove
* `Σ_{n ≤ Y} τ_j(n) ≤ Y (1 + log Y)^j` for `τ_j = ζ^j`;
* `F(n)³ ≤ τ_{1331}(n)` for these divisor sums (local factor `1 + φ(p) p ≤ 11`);
* the triple moment `Σ_{0<|h|<H, h ≠ ± k} F_u(|h|) F_v(|h-k|) F_v(|h+k|) ≤ 2(H+|k|)(1+log(H+|k|))^{1331}`
  (AM–GM in place of Merdy's Hölder step).
Hence the observed part of the moduli `q > Q₀` is `O_k(H (log H)^{1331} / Q₀)`: Merdy's argument with
a larger, still fixed, power of `log H`.
-/

open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace MS

/-! ## Powers of `ζ` -/

/-- `τ_j = ζ^j` over `ℝ`. -/
noncomputable def tauj (j : ℕ) : ArithmeticFunction ℝ := (ζ : ArithmeticFunction ℝ) ^ j

lemma tauj_mult (j : ℕ) : (tauj j).IsMultiplicative := isMultiplicative_zeta.natCast.pow

lemma tauj_nonneg (j n : ℕ) : 0 ≤ tauj j n := by
  induction j generalizing n with
  | zero => rw [tauj, pow_zero, ArithmeticFunction.one_apply]; split_ifs <;> norm_num
  | succ j ih =>
    rw [tauj, pow_succ, coe_mul_zeta_apply]
    exact sum_nonneg fun d _ => ih d

lemma tauj_ge {n : ℕ} (hn : 1 < n) (j : ℕ) : (j : ℝ) ≤ tauj j n := by
  induction j with
  | zero => simpa using tauj_nonneg 0 n
  | succ j ih =>
    rw [tauj, pow_succ, coe_mul_zeta_apply]
    have h1 : (tauj j) 1 = 1 := (tauj_mult j).map_one
    have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Nat.one_mem_divisors.2 (by omega)
      · exact Nat.mem_divisors_self _ (by omega)
    have := sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => tauj_nonneg j d)
    rw [sum_pair (by omega)] at this
    push_cast
    change (j : ℝ) + 1 ≤ ∑ d ∈ n.divisors, (tauj j) d
    linarith

lemma scale_pow (f : ArithmeticFunction ℝ) (j : ℕ) : scale (f ^ j) = scale f ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, scale_one]
  | succ j ih => rw [pow_succ, pow_succ, scale_mul, ih]

/-- **Divisor moment.** `Σ_{n ≤ Y} τ_j(n) ≤ Y (1 + log Y)^j`. -/
theorem tauj_moment (j Y : ℕ) : ∑ n ∈ Ioc 0 Y, tauj j n ≤ Y * (1 + Real.log Y) ^ j := by
  have h : ∀ n ∈ Ioc 0 Y, tauj j n = n * (sζ ^ j) n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
    rw [sζ, ← scale_pow, scale_apply, tauj]; field_simp
  rw [sum_congr rfl h]
  calc _ ≤ ∑ n ∈ Ioc 0 Y, (Y : ℝ) * (sζ ^ j) n := sum_le_sum fun n hn => by
        gcongr
        · exact sζpow_nonneg j n
        · exact_mod_cast (mem_Ioc.1 hn).2
    _ = Y * ∑ n ∈ Ioc 0 Y, (sζ ^ j) n := (mul_sum _ _ _).symm
    _ ≤ _ := by gcongr; exact sζpow_partial j Y

/-! ## Pointwise comparison of multiplicative functions -/

lemma mult_le_of_prime_pow (f g : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative) (hf0 : ∀ n, 0 ≤ f n)
    (hle : ∀ p k : ℕ, p.Prime → 1 ≤ k → f (p ^ k) ≤ g (p ^ k)) {n : ℕ} (hn : n ≠ 0) :
    f n ≤ g n := by
  rw [hf.multiplicative_factorization f hn, hg.multiplicative_factorization g hn, Finsupp.prod,
    Finsupp.prod]
  refine prod_le_prod₀ (fun p _ => hf0 _) fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  exact hle p _ hpp (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp))

/-! ## The divisor sums `F(n) = Σ_{a ∣ n} W(a) a` -/

/-- `F(n) = Σ_{a ∣ n} W_φ(a) a` with `W_φ = gfun φ M`. -/
noncomputable def Fdiv (φ : ℕ → ℝ) (M : ℕ) : ArithmeticFunction ℝ :=
  (Wg φ M).pmul (ArithmeticFunction.id : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)

lemma Fdiv_mult (φ : ℕ → ℝ) (M : ℕ) : (Fdiv φ M).IsMultiplicative :=
  ((W_mult φ M).pmul isMultiplicative_id.natCast).mul isMultiplicative_zeta.natCast

lemma Fdiv_apply (φ : ℕ → ℝ) (M n : ℕ) : Fdiv φ M n = ∑ a ∈ n.divisors, gfun φ M a * a := by
  rw [Fdiv, coe_mul_zeta_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [pmul_apply, natCoe_apply, id_apply, W_apply]

lemma Fdiv_prime_pow (φ : ℕ → ℝ) (M : ℕ) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    Fdiv φ M (p ^ k) = 1 + Wg φ M p * p := by
  rw [Fdiv, coe_mul_zeta_apply, Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk, pmul_apply, natCoe_apply, id_apply]
  have hsub : range 2 ⊆ range (k + 1) := range_subset_range.2 (by omega)
  rw [← sum_subset hsub fun i hi hi2 => by
    rw [W_prime_pow φ M hp (by simp at hi2; omega), zero_mul]]
  simp [sum_range_succ, W_one]

/-- If `0 ≤ φ(p)` and `1 + φ(p) p ≤ 11` at the primes `p ∤ M`, then `F(n)³ ≤ τ_{1331}(n)`. -/
theorem Fdiv_cube_le (φ : ℕ → ℝ) (M : ℕ)
    (hφ : ∀ p : ℕ, p.Prime → ¬ p ∣ M → 0 ≤ φ p ∧ 1 + φ p * p ≤ 11) {n : ℕ} (hn : n ≠ 0) :
    Fdiv φ M n ^ 3 ≤ tauj 1331 n := by
  have hW0 : ∀ p : ℕ, p.Prime → 0 ≤ Wg φ M p := fun p hp => by
    rw [W_prime φ M hp]; split_ifs with h
    · exact le_rfl
    · exact (hφ p hp h).1
  have hF0 : ∀ m, 0 ≤ Fdiv φ M m := fun m => by
    rw [Fdiv_apply]
    refine sum_nonneg fun a _ => mul_nonneg ?_ (Nat.cast_nonneg _)
    unfold gfun; split_ifs
    · refine prod_nonneg fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have := hW0 p hpp
      rwa [W_prime φ M hpp, if_neg] at this
      rename_i h
      exact fun hpM => (Nat.Prime.coprime_iff_not_dvd hpp).1
        (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) h.2) hpM
    · exact le_rfl
  have h := mult_le_of_prime_pow ((Fdiv φ M).ppow 3) (tauj 1331) ((Fdiv_mult φ M).ppow)
    (tauj_mult 1331) (fun m => by rw [ppow_apply (by norm_num)]; exact pow_nonneg (hF0 m) 3)
    (fun p k hp hk => by
      rw [ppow_apply (by norm_num), Fdiv_prime_pow φ M hp hk]
      have hge := tauj_ge (Nat.one_lt_pow (show k ≠ 0 by omega) hp.one_lt) 1331
      have h11 : 1 + Wg φ M p * p ≤ 11 := by
        rw [W_prime φ M hp]; split_ifs with h
        · norm_num
        · exact (hφ p hp h).2
      have h1 : 0 ≤ 1 + Wg φ M p * p := by
        have := hW0 p hp; positivity
      calc (1 + Wg φ M p * p) ^ 3 ≤ 11 ^ 3 := pow_le_pow_left₀ h1 h11 3
        _ = ((1331 : ℕ) : ℝ) := by norm_num
        _ ≤ _ := hge) hn
  rwa [ppow_apply (by norm_num)] at h

/-! ## Counting `|h + s|` over a symmetric range -/

lemma sum_natAbs_shift (G : ℕ → ℝ) (hG : ∀ n, 0 ≤ G n) (H : ℕ) (s : ℤ) :
    ∑ h ∈ (Ioo (-(H : ℤ)) H).filter (fun h => h + s ≠ 0), G (h + s).natAbs
      ≤ 2 * ∑ n ∈ Ioc 0 (H + s.natAbs), G n := by
  set T := (Ioo (-(H : ℤ)) H).filter (fun h => h + s ≠ 0)
  rw [sum_comp]
  have himg : T.image (fun h => (h + s).natAbs) ⊆ Ioc 0 (H + s.natAbs) := by
    intro n hn
    simp only [T, mem_image, mem_filter, mem_Ioo] at hn
    obtain ⟨h, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hn
    simp only [mem_Ioc]
    constructor
    · exact Int.natAbs_pos.2 h3
    · omega
  rw [mul_sum]
  refine (sum_le_sum fun n _ => ?_).trans (sum_le_sum_of_subset_of_nonneg himg fun n _ _ => by
    have := hG n; positivity)
  rw [nsmul_eq_mul]
  gcongr
  · exact hG n
  · have : (T.filter fun h => (h + s).natAbs = n) ⊆ {(n : ℤ) - s, -(n : ℤ) - s} := by
      intro h hh
      simp only [mem_filter] at hh
      simp only [mem_insert, mem_singleton]
      omega
    exact_mod_cast (card_le_card this).trans (card_le_two)

/-- **Triple divisor moment** (AM–GM in place of Hölder). -/
theorem triple_moment (φ₁ φ₂ φ₃ : ℕ → ℝ) (M : ℕ)
    (h₁ : ∀ p : ℕ, p.Prime → ¬ p ∣ M → 0 ≤ φ₁ p ∧ 1 + φ₁ p * p ≤ 11)
    (h₂ : ∀ p : ℕ, p.Prime → ¬ p ∣ M → 0 ≤ φ₂ p ∧ 1 + φ₂ p * p ≤ 11)
    (h₃ : ∀ p : ℕ, p.Prime → ¬ p ∣ M → 0 ≤ φ₃ p ∧ 1 + φ₃ p * p ≤ 11)
    (H : ℕ) (k : ℤ) :
    ∑ h ∈ (Ioo (-(H : ℤ)) H).filter (fun h => h ≠ 0 ∧ h - k ≠ 0 ∧ h + k ≠ 0),
        Fdiv φ₁ M h.natAbs * Fdiv φ₂ M (h - k).natAbs * Fdiv φ₃ M (h + k).natAbs
      ≤ 2 * (H + k.natAbs) * (1 + Real.log (H + k.natAbs : ℕ)) ^ 1331 := by
  set Y := H + k.natAbs
  set S := (Ioo (-(H : ℤ)) H).filter (fun h => h ≠ 0 ∧ h - k ≠ 0 ∧ h + k ≠ 0)
  have hF0 : ∀ φ : ℕ → ℝ, (∀ p : ℕ, p.Prime → ¬ p ∣ M → 0 ≤ φ p ∧ 1 + φ p * p ≤ 11) →
      ∀ m, 0 ≤ Fdiv φ M m := fun φ hφ m => by
    rw [Fdiv_apply]
    refine sum_nonneg fun a _ => mul_nonneg ?_ (Nat.cast_nonneg _)
    unfold gfun; split_ifs with h
    · refine prod_nonneg fun p hp => (hφ p (Nat.prime_of_mem_primeFactors hp) fun hpM =>
        (Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp)).1
          (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) h.2) hpM).1
    · exact le_rfl
  -- one shifted cube moment
  have hone : ∀ φ : ℕ → ℝ, (∀ p : ℕ, p.Prime → ¬ p ∣ M → 0 ≤ φ p ∧ 1 + φ p * p ≤ 11) →
      ∀ s : ℤ, s.natAbs ≤ k.natAbs → (∀ h ∈ S, h + s ≠ 0) →
      ∑ h ∈ S, Fdiv φ M (h + s).natAbs ^ 3 ≤ 2 * (Y * (1 + Real.log Y) ^ 1331) := by
    intro φ hφ s hs hS0
    have hsub : S ⊆ (Ioo (-(H : ℤ)) H).filter (fun h => h + s ≠ 0) := by
      intro h hh
      exact mem_filter.2 ⟨(mem_filter.1 hh).1, hS0 h hh⟩
    have hG : ∀ n, 0 ≤ Fdiv φ M n ^ 3 := fun n => pow_nonneg (hF0 φ hφ n) 3
    calc _ ≤ ∑ h ∈ (Ioo (-(H : ℤ)) H).filter (fun h => h + s ≠ 0), Fdiv φ M (h + s).natAbs ^ 3 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hG _
      _ ≤ 2 * ∑ n ∈ Ioc 0 (H + s.natAbs), Fdiv φ M n ^ 3 :=
          sum_natAbs_shift (fun n => Fdiv φ M n ^ 3) hG H s
      _ ≤ 2 * ∑ n ∈ Ioc 0 Y, tauj 1331 n := by
          gcongr
          calc _ ≤ ∑ n ∈ Ioc 0 (H + s.natAbs), tauj 1331 n :=
                sum_le_sum fun n hn => Fdiv_cube_le φ M hφ (by have := (mem_Ioc.1 hn).1; omega)
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (by omega))
                fun n _ _ => tauj_nonneg _ n
      _ ≤ _ := by gcongr; exact tauj_moment 1331 Y
  have amgm : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 :=
    fun x y z hx hy hz => by
      nlinarith [mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
        (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x)))]
  have e1 := hone φ₁ h₁ 0 (by simp) (fun h hh => by simpa using (mem_filter.1 hh).2.1)
  have e2 := hone φ₂ h₂ (-k) (by simp) (fun h hh => by
    rw [← sub_eq_add_neg]; exact (mem_filter.1 hh).2.2.1)
  have e3 := hone φ₃ h₃ k le_rfl (fun h hh => (mem_filter.1 hh).2.2.2)
  simp only [add_zero, ← sub_eq_add_neg] at e1 e2
  set L := (1 + Real.log (Y : ℕ)) ^ 1331 with hL
  clear_value L
  calc _ ≤ ∑ h ∈ S, (Fdiv φ₁ M h.natAbs ^ 3 + Fdiv φ₂ M (h - k).natAbs ^ 3
          + Fdiv φ₃ M (h + k).natAbs ^ 3) / 3 :=
        sum_le_sum fun h _ => amgm _ _ _ (hF0 φ₁ h₁ _) (hF0 φ₂ h₂ _) (hF0 φ₃ h₃ _)
    _ = ((∑ h ∈ S, Fdiv φ₁ M h.natAbs ^ 3) + (∑ h ∈ S, Fdiv φ₂ M (h - k).natAbs ^ 3)
          + ∑ h ∈ S, Fdiv φ₃ M (h + k).natAbs ^ 3) / 3 := by
        rw [← sum_div, sum_add_distrib, sum_add_distrib]
    _ ≤ (2 * (Y * L) + 2 * (Y * L) + 2 * (Y * L)) / 3 := by gcongr
    _ = 2 * ((Y : ℝ) * L) := by ring
    _ = _ := by simp only [Y]; push_cast; ring

/-- **Mean part of the large moduli.** If `g ≥ 0` has dyadic masses `≤ K (1 + log B)^j`, then
`Σ_{Q < q ≤ X} g(q)/q ≤ 2 K (1 + log X)^j / Q`. -/
theorem weighted_tail (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) {K : ℝ} (hK : 0 ≤ K) (j : ℕ)
    (hd : ∀ A B : ℕ, B ≤ 2 * A + 1 → ∑ n ∈ Ioc A B, g n ≤ K * (1 + Real.log B) ^ j) (X : ℕ) :
    ∀ Q : ℕ, 1 ≤ Q → ∑ q ∈ Ioc Q X, g q / q ≤ 2 * K * (1 + Real.log X) ^ j / Q := by
  have hmono : ∀ B : ℕ, B ≤ X → (1 + Real.log B) ^ j ≤ (1 + Real.log X) ^ j := fun B hB => by
    refine pow_le_pow_left₀ (one_add_log_nonneg _) ?_ j
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith [Real.log_natCast_nonneg X]
    · have := Real.log_le_log (by exact_mod_cast h0) (show (B : ℝ) ≤ X by exact_mod_cast hB)
      linarith
  have hLX : 0 ≤ (1 + Real.log X) ^ j := pow_nonneg (one_add_log_nonneg X) j
  -- one block
  have hblock : ∀ Q B : ℕ, 1 ≤ Q → B ≤ 2 * Q + 1 → B ≤ X →
      ∑ q ∈ Ioc Q B, g q / q ≤ K * (1 + Real.log X) ^ j / Q := by
    intro Q B hQ hB hBX
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    calc _ ≤ ∑ q ∈ Ioc Q B, g q / Q := sum_le_sum fun q hq => by
            have := (mem_Ioc.1 hq).1
            exact div_le_div_of_nonneg_left (hg q) hQr (by exact_mod_cast this.le)
      _ = (∑ q ∈ Ioc Q B, g q) / Q := (sum_div _ _ _).symm
      _ ≤ K * (1 + Real.log B) ^ j / Q := by gcongr; exact hd Q B hB
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmono B hBX) hK) hQr.le
  suffices H : ∀ n Q, 1 ≤ Q → X - Q ≤ n → ∑ q ∈ Ioc Q X, g q / q ≤ 2 * K * (1 + Real.log X) ^ j / Q from
    fun Q hQ => H _ Q hQ le_rfl
  intro n
  induction n with
  | zero =>
    intro Q hQ hXQ
    rw [Ioc_eq_empty (by omega), sum_empty]; positivity
  | succ n ih =>
    intro Q hQ hXQ
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    rcases le_or_gt X (2 * Q + 1) with hX | hX
    · refine (hblock Q X hQ hX le_rfl).trans ?_
      rw [div_le_div_iff_of_pos_right hQr]; nlinarith
    · rw [← sum_Ioc_consecutive _ (show Q ≤ 2 * Q + 1 by omega) hX.le]
      have h1 := hblock Q (2 * Q + 1) hQ le_rfl hX.le
      have h2 := ih (2 * Q + 1) (by omega) (by omega)
      have h3 : 2 * K * (1 + Real.log X) ^ j / ((2 * Q + 1 : ℕ) : ℝ) ≤ K * (1 + Real.log X) ^ j / Q := by
        rw [div_le_div_iff₀ (by positivity) hQr]; push_cast; nlinarith [mul_nonneg hK hLX]
      calc _ ≤ K * (1 + Real.log X) ^ j / Q + K * (1 + Real.log X) ^ j / Q :=
            add_le_add h1 (h2.trans h3)
        _ = _ := by ring

end MS
