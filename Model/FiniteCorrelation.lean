module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Indicator
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Convolution and correlation for finitely supported weights

Negating the exponent gives an algebra automorphism on the additive monoid
algebra of the integers. Correlation is convolution with one weight reflected.
This identifies the two finite sums in the shifted Goldbach identity.
-/

namespace MS

/-- Negation on the integer exponent group. -/
def negateCorrelationExponent : ℤ ≃+ ℤ where
  toFun n := -n
  invFun n := -n
  left_inv n := neg_neg n
  right_inv n := neg_neg n
  map_add' m n := by simp [add_comm]

/-- Reflection of a finitely supported weight, as an algebra equivalence. -/
noncomputable def correlationReflection :
    AddMonoidAlgebra ℝ ℤ ≃ₐ[ℝ] AddMonoidAlgebra ℝ ℤ :=
  AddMonoidAlgebra.domCongr ℝ ℝ negateCorrelationExponent

@[simp] theorem correlationReflection_coeff (f : AddMonoidAlgebra ℝ ℤ) (n : ℤ) :
    (correlationReflection f).coeff n = f.coeff (-n) :=
  AddMonoidAlgebra.coeff_domCongr (R := ℝ) negateCorrelationExponent f n

@[simp] theorem correlationReflection_involutive (f : AddMonoidAlgebra ℝ ℤ) :
    correlationReflection (correlationReflection f) = f := by
  ext n
  simp

/-- Discrete convolution as a finitely supported weight. -/
noncomputable def finiteConvolution (f g : ℤ →₀ ℝ) : ℤ →₀ ℝ :=
  ((AddMonoidAlgebra.ofCoeff f : AddMonoidAlgebra ℝ ℤ) * AddMonoidAlgebra.ofCoeff g).coeff

/-- Discrete correlation with the convention `∑ a, f(a)g(a+h)`. -/
noncomputable def finiteCorrelation (f g : ℤ →₀ ℝ) : ℤ →₀ ℝ :=
  (correlationReflection (AddMonoidAlgebra.ofCoeff f *
    correlationReflection (AddMonoidAlgebra.ofCoeff g))).coeff

theorem finiteConvolution_apply (f g : ℤ →₀ ℝ) (n : ℤ) :
    finiteConvolution f g n = ∑ a ∈ f.support, f a * g (n - a) := by
  unfold finiteConvolution
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  simp [Finsupp.sum, sub_eq_add_neg, add_comm]

theorem finiteCorrelation_apply (f g : ℤ →₀ ℝ) (h : ℤ) :
    finiteCorrelation f g h = ∑ a ∈ f.support, f a * g (a + h) := by
  unfold finiteCorrelation
  rw [correlationReflection_coeff, AddMonoidAlgebra.coeff_mul_apply_left]
  simp [Finsupp.sum, add_comm]

private theorem ofCoeff_coeff (f : AddMonoidAlgebra ℝ ℤ) : AddMonoidAlgebra.ofCoeff f.coeff = f := by
  cases f
  rfl

/-- Correlation of two convolutions is convolution of the two pairwise correlations. -/
theorem finiteCorrelation_convolution (f g u v : ℤ →₀ ℝ) :
    finiteCorrelation (finiteConvolution f g) (finiteConvolution u v) =
      finiteConvolution (finiteCorrelation f u) (finiteCorrelation g v) := by
  simp only [finiteCorrelation, finiteConvolution, ofCoeff_coeff, map_mul]
  congr 1
  ac_rfl

/-- Equation (6) of the Goldbach correlation note, with both sums taken over
the relevant finite supports. -/
theorem finite_goldbach_autocorrelation (f : ℤ →₀ ℝ) (d : ℤ) :
    (∑ N ∈ (finiteConvolution f f).support, finiteConvolution f f N * finiteConvolution f f (N + d)) =
      ∑ h ∈ (finiteCorrelation f f).support, finiteCorrelation f f h * finiteCorrelation f f (d - h) := by
  rw [← finiteCorrelation_apply, ← finiteConvolution_apply, finiteCorrelation_convolution]

/-- Cauchy–Schwarz bounds the error from replacing both factors in a shifted autocorrelation. -/
theorem finiteAutocorrelation_error_le (s : Finset ℤ) (P M : ℤ → ℝ) (d : ℤ) :
    |(∑ n ∈ s, P n * P (n + d)) - (∑ n ∈ s, M n * M (n + d))| ≤
      Real.sqrt (∑ n ∈ s, (P n - M n) ^ 2) * Real.sqrt (∑ n ∈ s, P (n + d) ^ 2) +
        Real.sqrt (∑ n ∈ s, M n ^ 2) *
          Real.sqrt (∑ n ∈ s, (P (n + d) - M (n + d)) ^ 2) := by
  have hCS (f g : ℤ → ℝ) : |∑ n ∈ s, f n * g n| ≤
      Real.sqrt (∑ n ∈ s, f n ^ 2) * Real.sqrt (∑ n ∈ s, g n ^ 2) := by
    calc
      _ ≤ ∑ n ∈ s, |f n| * |g n| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun n => f n * g n) s
      _ ≤ _ := by
        simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt s (fun n => |f n|) (fun n => |g n|)
  have hsplit : (∑ n ∈ s, P n * P (n + d)) - (∑ n ∈ s, M n * M (n + d)) =
      (∑ n ∈ s, (P n - M n) * P (n + d)) +
        (∑ n ∈ s, M n * (P (n + d) - M (n + d))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by rw [sub_mul, mul_sub, sub_add_sub_cancel]
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add (hCS (fun n => P n - M n) (fun n => P (n + d)))
    (hCS M (fun n => P (n + d) - M (n + d))))

/-- The indicator of the integer interval `[0,H)`. -/
noncomputable def discreteWindow (H : ℕ) : ℤ →₀ ℝ :=
  Finsupp.indicator (Finset.Ico (0 : ℤ) (H : ℤ)) (fun _ _ => 1)

@[simp] theorem discreteWindow_apply (H : ℕ) (n : ℤ) :
    discreteWindow H n = if n ∈ Finset.Ico (0 : ℤ) (H : ℤ) then 1 else 0 := by
  simp only [discreteWindow, Finsupp.indicator_apply]
  split <;> rfl

@[simp] theorem discreteWindow_support (H : ℕ) :
    (discreteWindow H).support = Finset.Ico (0 : ℤ) (H : ℤ) := by
  ext n
  rw [Finsupp.mem_support_iff, discreteWindow_apply]
  split <;> simp_all

/-- The finite weight of local window sums, indexed by the left endpoint. -/
noncomputable def finiteWindowSum (H : ℕ) (f : ℤ →₀ ℝ) : ℤ →₀ ℝ :=
  finiteCorrelation (discreteWindow H) f

theorem finiteWindowSum_apply (H : ℕ) (f : ℤ →₀ ℝ) (x : ℤ) :
    finiteWindowSum H f x = ∑ n ∈ Finset.Ico x (x + (H : ℤ)), f n := by
  rw [finiteWindowSum, finiteCorrelation_apply, discreteWindow_support]
  calc
    _ = ∑ a ∈ Finset.Ico (0 : ℤ) (H : ℤ), f (a + x) := by
      exact Finset.sum_congr rfl fun a ha => by simp [ha]
    _ = _ := by
      refine Finset.sum_nbij' (fun a => a + x) (fun n => n - x) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        simp only [Finset.mem_Ico] at ha ⊢
        omega
      · intro n hn
        simp only [Finset.mem_Ico] at hn ⊢
        omega
      · intro a _
        omega
      · intro n _
        omega

/-- Two windows separated by `h` share exactly `(H - |h|)₊` integer positions. -/
theorem discreteWindow_correlation (H : ℕ) (h : ℤ) :
    finiteCorrelation (discreteWindow H) (discreteWindow H) h = max 0 ((H : ℝ) - |(h : ℝ)|) := by
  rw [finiteCorrelation_apply, discreteWindow_support]
  have hsum : (∑ a ∈ Finset.Ico (0 : ℤ) (H : ℤ), discreteWindow H a * discreteWindow H (a + h)) =
      ∑ a ∈ Finset.Ico (0 : ℤ) (H : ℤ), if a + h ∈ Finset.Ico (0 : ℤ) (H : ℤ) then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun a ha => by simp [ha]
  have hset : ((Finset.Ico (0 : ℤ) (H : ℤ)).filter fun a => a + h ∈ Finset.Ico (0 : ℤ) (H : ℤ)) =
      Finset.Ico (max 0 (-h)) (min (H : ℤ) ((H : ℤ) - h)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff, lt_min_iff]
    omega
  have hlen : min (H : ℤ) ((H : ℤ) - h) - max 0 (-h) = (H : ℤ) - |h| := by
    rcases le_total 0 h with h₀ | h₀
    · rw [abs_of_nonneg h₀, max_eq_left (by omega), min_eq_right (by omega), sub_zero]
    · rw [abs_of_nonpos h₀, max_eq_right (by omega), min_eq_left (by omega)]
  rw [hsum, Finset.sum_boole, hset, Int.card_Ico, hlen]
  by_cases hlen₀ : 0 ≤ (H : ℤ) - |h|
  · have hlenR : 0 ≤ (H : ℝ) - |(h : ℝ)| := by exact_mod_cast hlen₀
    rw [max_eq_right hlenR]
    exact_mod_cast Int.natCast_toNat_eq_self.mpr hlen₀
  · have hlen_le : (H : ℤ) - |h| ≤ 0 := (lt_of_not_ge hlen₀).le
    have hlenR : (H : ℝ) - |(h : ℝ)| ≤ 0 := by exact_mod_cast hlen_le
    rw [Int.toNat_of_nonpos hlen_le, Nat.cast_zero, max_eq_left hlenR]

private theorem finiteWindowSum_correlation (H : ℕ) (f g : ℤ →₀ ℝ) :
    finiteCorrelation (finiteWindowSum H f) (finiteWindowSum H g) =
      finiteConvolution (finiteCorrelation f g) (finiteCorrelation (discreteWindow H) (discreteWindow H)) := by
  simp only [finiteWindowSum, finiteCorrelation, finiteConvolution, ofCoeff_coeff, map_mul,
    correlationReflection_involutive]
  congr 1
  ac_rfl

private theorem tent_normalization {H : ℝ} (hH : 0 < H) (u : ℝ) :
    max 0 (1 - u / H) = max 0 (H - u) / H := by
  rcases le_total u H with hu | hu
  · rw [max_eq_right (sub_nonneg.mpr ((div_le_one hH).mpr hu)), max_eq_right (sub_nonneg.mpr hu)]
    field_simp [hH.ne']
  · have hu' : 1 ≤ u / H := (le_div_iff₀ hH).mpr (by simpa using hu)
    rw [max_eq_left (sub_nonpos.mpr hu'), max_eq_left (sub_nonpos.mpr hu), zero_div]

/-- Equation (2) of the Goldbach correlation note. A tent-weighted correlation
equals the normalized sum of products of the two local window sums. -/
theorem finiteCorrelation_tent_window {H : ℕ} (hH : 0 < H) (f g : ℤ →₀ ℝ) :
    (∑ h ∈ (finiteCorrelation f g).support,
      max 0 (1 - |(h : ℝ)| / (H : ℝ)) * finiteCorrelation f g h) =
      (∑ x ∈ (finiteWindowSum H f).support, finiteWindowSum H f x * finiteWindowSum H g x) / (H : ℝ) := by
  have hc : (∑ x ∈ (finiteWindowSum H f).support, finiteWindowSum H f x * finiteWindowSum H g x) =
      ∑ h ∈ (finiteCorrelation f g).support, finiteCorrelation f g h * max 0 ((H : ℝ) - |(h : ℝ)|) := by
    have he := congrArg (fun p : ℤ →₀ ℝ => p 0) (finiteWindowSum_correlation H f g)
    change finiteCorrelation (finiteWindowSum H f) (finiteWindowSum H g) 0 = _ at he
    rw [finiteCorrelation_apply, finiteConvolution_apply] at he
    simpa only [add_zero, zero_sub, discreteWindow_correlation, Int.cast_neg, abs_neg] using he
  rw [hc, Finset.sum_div]
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [tent_normalization hHR, mul_div_assoc, mul_comm]

end MS
