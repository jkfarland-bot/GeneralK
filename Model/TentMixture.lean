module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring.Basic
import Model.TentWidth

@[expose] public section

/-!
# A representation of smooth even weights by tents

For a weight whose value and first derivative vanish at the right endpoint,
integration by parts expresses the weight as an integral of its second
derivative against tents. Only integrability of the weighted second derivative
is needed in the exact identity.
-/

open MeasureTheory Set
open scoped Interval

namespace MS

/-- Integration by parts with the linear factor `t - a`, including the boundary terms. -/
theorem integral_linear_mul_secondDeriv {a R : ℝ} {W U V : ℝ → ℝ} (haR : a ≤ R)
    (hW : ContinuousOn W (Icc a R)) (hU : ContinuousOn U (Icc a R))
    (hWU : ∀ t ∈ Ioo a R, HasDerivAt W (U t) t) (hUV : ∀ t ∈ Ioo a R, HasDerivAt U (V t) t)
    (hI : IntervalIntegrable (fun t => (t - a) * V t) volume a R) :
    (∫ t in a..R, (t - a) * V t) = W a - W R + (R - a) * U R := by
  have hF : ContinuousOn (fun t => (t - a) * U t - W t) (Icc a R) :=
    ((continuous_id.sub continuous_const).continuousOn.mul hU).sub hW
  have hF' (t : ℝ) (ht : t ∈ Ioo a R) :
      HasDerivAt (fun y => (y - a) * U y - W y) ((t - a) * V t) t := by
    have hlin : HasDerivAt (fun y : ℝ => y - a) 1 t := (hasDerivAt_id t).sub_const a
    simpa using ((hlin.fun_mul (hUV t ht)).fun_sub (hWU t ht))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le haR hF hF' hI]
  ring1

/-- The normalized tent integrand integrates to the linear cutoff integral. -/
theorem integral_tentMixture_eq_linear {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) (V : ℝ → ℝ)
    (hI : IntervalIntegrable (fun t => (t - a) * V t) volume a R) :
    (∫ t in (0 : ℝ)..R, t * V t * max 0 (1 - a / t)) = ∫ t in a..R, (t - a) * V t := by
  let f : ℝ → ℝ := fun t => t * V t * max 0 (1 - a / t)
  let g : ℝ → ℝ := fun t => (t - a) * V t
  have hleft : EqOn f (fun _ => 0) (uIoo 0 a) := by
    rw [uIoo_of_le ha]
    intro t ht
    dsimp [f]
    rw [mul_right_comm, mul_tent_cutoff ht.1, max_eq_left (sub_nonpos.mpr ht.2.le), zero_mul]
  have hright : EqOn f g (uIoo a R) := by
    rw [uIoo_of_le haR]
    intro t ht
    dsimp [f, g]
    rw [mul_right_comm, mul_tent_cutoff (ha.trans_lt ht.1), max_eq_right (sub_nonneg.mpr ht.1.le)]
  have hintLeft : IntervalIntegrable f volume 0 a :=
    (intervalIntegrable_congr_uIoo hleft).mpr intervalIntegrable_const
  have hintRight : IntervalIntegrable f volume a R :=
    (intervalIntegrable_congr_uIoo hright).mpr hI
  change (∫ t in (0 : ℝ)..R, f t) = ∫ t in a..R, g t
  rw [← intervalIntegral.integral_add_adjacent_intervals hintLeft hintRight,
    intervalIntegral.integral_congr_uIoo hleft, intervalIntegral.integral_congr_uIoo hright,
    intervalIntegral.integral_zero, zero_add]

/-- An even weight with zero terminal value and slope is the linear cutoff of its second derivative. -/
theorem even_tentMixture_eq_linear {R x : ℝ} {W U V : ℝ → ℝ} (hx : |x| ≤ R)
    (heven : Function.Even W) (hW : ContinuousOn W (Icc 0 R)) (hU : ContinuousOn U (Icc 0 R))
    (hWU : ∀ t ∈ Ioo 0 R, HasDerivAt W (U t) t) (hUV : ∀ t ∈ Ioo 0 R, HasDerivAt U (V t) t)
    (hWR : W R = 0) (hUR : U R = 0)
    (hI : IntervalIntegrable (fun t => (t - |x|) * V t) volume |x| R) :
    W x = ∫ t in |x|..R, (t - |x|) * V t := by
  have hclosed : Icc |x| R ⊆ Icc 0 R := fun _ ht => ⟨(abs_nonneg x).trans ht.1, ht.2⟩
  have hopen : Ioo |x| R ⊆ Ioo 0 R := fun _ ht => ⟨(abs_nonneg x).trans_lt ht.1, ht.2⟩
  have habs : W |x| = W x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, heven x]
  rw [integral_linear_mul_secondDeriv hx (hW.mono hclosed) (hU.mono hclosed)
    (fun t ht => hWU t (hopen ht)) (fun t ht => hUV t (hopen ht)) hI,
    hWR, hUR, sub_zero, mul_zero, add_zero, habs]

/-- An even weight is a mixture of normalized tents with coefficient `t * V t`. -/
theorem even_tentMixture_eq_integral {R x : ℝ} {W U V : ℝ → ℝ} (hx : |x| ≤ R)
    (heven : Function.Even W) (hW : ContinuousOn W (Icc 0 R)) (hU : ContinuousOn U (Icc 0 R))
    (hWU : ∀ t ∈ Ioo 0 R, HasDerivAt W (U t) t) (hUV : ∀ t ∈ Ioo 0 R, HasDerivAt U (V t) t)
    (hWR : W R = 0) (hUR : U R = 0)
    (hI : IntervalIntegrable (fun t => (t - |x|) * V t) volume |x| R) :
    W x = ∫ t in (0 : ℝ)..R, t * V t * max 0 (1 - |x| / t) := by
  rw [integral_tentMixture_eq_linear (abs_nonneg x) hx V hI]
  exact even_tentMixture_eq_linear hx heven hW hU hWU hUV hWR hUR hI

/-- The tent mixture applies in particular when the second derivative is continuous. -/
theorem even_tentMixture_eq_integral_of_continuousOn {R x : ℝ} {W U V : ℝ → ℝ} (hx : |x| ≤ R)
    (heven : Function.Even W) (hW : ContinuousOn W (Icc 0 R)) (hU : ContinuousOn U (Icc 0 R))
    (hWU : ∀ t ∈ Ioo 0 R, HasDerivAt W (U t) t) (hUV : ∀ t ∈ Ioo 0 R, HasDerivAt U (V t) t)
    (hV : ContinuousOn V (Icc 0 R)) (hWR : W R = 0) (hUR : U R = 0) :
    W x = ∫ t in (0 : ℝ)..R, t * V t * max 0 (1 - |x| / t) := by
  apply even_tentMixture_eq_integral hx heven hW hU hWU hUV hWR hUR
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hx]
  exact (continuous_id.sub continuous_const).continuousOn.mul
    (hV.mono fun _ ht => ⟨(abs_nonneg x).trans ht.1, ht.2⟩)

end MS
