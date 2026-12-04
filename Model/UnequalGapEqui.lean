module

public import Model.Equi

@[expose] public section

/-!
# Uniform progression bounds for the one-pole weight

The one-pole convolution uses the harmonic weight directly. Abel summation bounds its class
discrepancy, and a weighted absolute moment of the convolution factor gives the power saving.
The bound is uniform in the progression modulus and holds on every interval of positive integers.
-/

open Finset ArithmeticFunction Real

namespace MS

private lemma one_pole_inner_class_bound {m c A d : ℕ} (hm : 0 < m) (hc : c.Coprime m)
    (hd : 0 < d) (B : ℕ) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    |∑ n ∈ Ioc (A / d) B, wcls m c (d * n) * sζ n| ≤ 4 * ((d : ℝ) / (A + 1)) ^ δ := by
  by_cases hcop : d.Coprime m
  · obtain ⟨b, hb⟩ := wcls_mul_coprime (c := c) hm hcop
    have heq : (∑ n ∈ Ioc (A / d) B, wcls m c (d * n) * sζ n) =
        ∑ n ∈ Ioc (A / d) B, wcls m b n * (n : ℝ)⁻¹ := by
      refine sum_congr rfl fun n hn => ?_
      rw [hb, sζ_apply ((Nat.zero_le _).trans_lt (mem_Ioc.1 hn).1)]
    rw [heq]
    have h := class_harm_bound hm b (A / d) B
    have hquot_nat : A + 1 ≤ (A / d + 1) * d := by
      apply Nat.succ_le_of_lt
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add (a := A) hd
    have hquot : (A : ℝ) + 1 ≤ ((A / d : ℕ) + 1) * d := by exact_mod_cast hquot_nat
    let y : ℝ := (((A / d : ℕ) : ℝ) + 1)⁻¹
    have hy : 0 < y := by dsimp [y]; positivity
    have hy₁ : y ≤ 1 := by
      dsimp only [y]
      rw [inv_le_one₀ (by positivity)]
      linarith [(Nat.cast_nonneg (A / d) : (0 : ℝ) ≤ (A / d : ℕ))]
    have hyr : y ≤ (d : ℝ) / (A + 1) := by
      dsimp only [y]
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      simpa only [one_mul, mul_comm] using hquot
    calc _ ≤ 4 * y := by simpa only [y, div_eq_mul_inv] using h
      _ ≤ 4 * y ^ δ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        calc y = y ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hy hy₁ hδ₁
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hyr hδ₀) (by norm_num)
  · rw [sum_eq_zero (fun n _ => by rw [wcls_mul_not_coprime hc hcop, zero_mul]), abs_zero]
    positivity

/-- A one-pole convolution has uniform reduced-class discrepancy at most
`4 (A+1)^{-δ} ∑' d, |e(d)| d^δ`, without a dyadic restriction on the right endpoint. -/
theorem one_pole_class_conv_bound (e : ArithmeticFunction ℝ) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (he : Summable fun d : ℕ => |e d| * (d : ℝ) ^ δ)
    {m c : ℕ} (hm : 0 < m) (hc : c.Coprime m) (A B : ℕ) :
    |∑ n ∈ Ioc A B, wcls m c n * (sζ * e) n|
      ≤ 4 * ((A : ℝ) + 1) ^ (-δ) * ∑' d, |e d| * (d : ℝ) ^ δ := by
  have hA : (0 : ℝ) ≤ (A : ℝ) + 1 := by positivity
  rw [mul_comm sζ e, sum_Ioc_mul_region]
  have hfull : (Rg A B).filter (fun x => x.1 ≤ B ∧ x.2 ≤ B) = Rg A B :=
    filter_true_of_mem fun x hx => by
      simp only [Rg, mem_filter, mem_product, mem_Ioc] at hx
      exact ⟨hx.1.1.2, hx.1.2.2⟩
  rw [← hfull, sum_Rg_iter (fun x => wcls m c (x.1 * x.2) * (e x.1 * sζ x.2)) le_rfl]
  have hterm (d : ℕ) (hd : d ∈ Ioc 0 B) :
      |∑ n ∈ Ioc (A / d) (min (B / d) B), wcls m c (d * n) * (e d * sζ n)|
        ≤ 4 * ((A : ℝ) + 1) ^ (-δ) * (|e d| * (d : ℝ) ^ δ) := by
    rw [min_eq_left (Nat.div_le_self B d)]
    have hfactor : (∑ n ∈ Ioc (A / d) (B / d), wcls m c (d * n) * (e d * sζ n)) =
        e d * ∑ n ∈ Ioc (A / d) (B / d), wcls m c (d * n) * sζ n := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hfactor, abs_mul]
    have h := one_pole_inner_class_bound (A := A) hm hc (mem_Ioc.1 hd).1 (B / d) hδ₀ hδ₁
    rw [Real.div_rpow (by positivity) hA, div_eq_mul_inv, ← Real.rpow_neg hA] at h
    calc _ ≤ |e d| * (4 * ((d : ℝ) ^ δ * ((A : ℝ) + 1) ^ (-δ))) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by ring
  calc _ ≤ ∑ d ∈ Ioc 0 B, |∑ n ∈ Ioc (A / d) (min (B / d) B),
        wcls m c (d * n) * (e d * sζ n)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Ioc 0 B, 4 * ((A : ℝ) + 1) ^ (-δ) * (|e d| * (d : ℝ) ^ δ) :=
      sum_le_sum hterm
    _ = 4 * ((A : ℝ) + 1) ^ (-δ) * ∑ d ∈ Ioc 0 B, |e d| * (d : ℝ) ^ δ := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (he.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)

/-- The absolute moment for the generic prime-pair weight applies with any positive excluded
modulus containing the primes `2` and `3`. -/
theorem summable_e1_v_of_six_dvd {L : ℕ} (hL : 0 < L) (h6 : 6 ∣ L)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < 1 / 2) :
    Summable fun d : ℕ => |e1 (fun p => HypT.v p) L d| * (d : ℝ) ^ δ := by
  obtain ⟨k, rfl⟩ := h6
  have hk : (k : ℤ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simpa using summable_e1_v hk hδ₀ hδ

/-- The one-pole `v`-weight used in the unequal-gap progression estimate. The bound applies
to every progression modulus and reduced residue, with a separate fixed excluded modulus `L`. -/
theorem prop41_v {L : ℕ} (hL : 0 < L) (h6 : 6 ∣ L) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : δ < 1 / 2) {m c : ℕ} (hm : 0 < m) (hc : c.Coprime m)
    (A B : ℕ) :
    |∑ n ∈ Ioc A B, wcls m c n * Wg (fun p => HypT.v p) L n|
      ≤ 4 * ((A : ℝ) + 1) ^ (-δ) * ∑' d, |e1 (fun p => HypT.v p) L d| * (d : ℝ) ^ δ := by
  rw [← W_eq_one_pole (fun p => HypT.v p) L]
  exact one_pole_class_conv_bound _ hδ₀ (by linarith) (summable_e1_v_of_six_dvd hL h6 hδ₀ hδ)
    hm hc A B

end MS
