module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# Continuous widths for finite rectangular and tent sums

Each shift enters the rectangular sum once the width exceeds its absolute
value. Its integrated contribution is the length of the resulting interval
times its weight.
-/

open MeasureTheory Set
open scoped Interval

namespace MS

variable {ι : Type*}

/-- The weighted sum over shifts strictly inside the window at width `X`. -/
noncomputable def rectangularWidthSum (s : Finset ι) (shift weight : ι → ℝ) (X : ℝ) : ℝ :=
  ∑ i ∈ s, if |shift i| < X then weight i else 0

/-- The same weights with the tent cutoff at continuous width `X`. -/
noncomputable def tentWidthSum (s : Finset ι) (shift weight : ι → ℝ) (X : ℝ) : ℝ :=
  ∑ i ∈ s, max 0 (1 - |shift i| / X) * weight i

private theorem stepAbove_eq_indicator (a w : ℝ) :
    (fun t : ℝ => if a < t then w else 0) = (Ioi a).indicator (fun _ => w) := by
  funext t
  by_cases ht : a < t <;> simp [Set.indicator, ht]

private theorem intervalIntegrable_stepAbove (a w X Y : ℝ) :
    IntervalIntegrable (fun t : ℝ => if a < t then w else 0) volume X Y := by
  have hc : Integrable (fun _ : ℝ => w) (volume.restrict (uIoc X Y)) :=
    (intervalIntegrable_const (c := w) (μ := volume) (a := X) (b := Y)).def'
  rw [stepAbove_eq_indicator, intervalIntegrable_iff]
  exact hc.indicator measurableSet_Ioi

private theorem integral_stepAbove {a X : ℝ} (ha : 0 ≤ a) (hX : 0 ≤ X) (w : ℝ) :
    (∫ t in (0 : ℝ)..X, if a < t then w else 0) = max 0 (X - a) * w := by
  have hset : Ioi a ∩ Ioc 0 X = Ioc a X := by
    ext t
    exact ⟨fun ht => ⟨ht.1, ht.2.2⟩, fun ht => ⟨ht.1, ha.trans_lt ht.1, ht.2⟩⟩
  have hmeasure : (volume.restrict (Ioc 0 X)).real (Ioi a) = volume.real (Ioc a X) := by
    unfold Measure.real
    rw [Measure.restrict_apply measurableSet_Ioi, hset]
  rw [stepAbove_eq_indicator, intervalIntegral.integral_of_le hX,
    integral_indicator_const _ measurableSet_Ioi, hmeasure, Real.volume_real_Ioc, smul_eq_mul, max_comm]

/-- A finite rectangular width sum is interval integrable on every bounded interval. -/
theorem rectangularWidthSum_intervalIntegrable (s : Finset ι) (shift weight : ι → ℝ) (X Y : ℝ) :
    IntervalIntegrable (rectangularWidthSum s shift weight) volume X Y := by
  convert (IntervalIntegrable.sum s (fun i _ => intervalIntegrable_stepAbove (|shift i|) (weight i) X Y)) using 1
  ext t
  simp only [rectangularWidthSum, Finset.sum_apply]

/-- Integrating the rectangular sum gives the weighted lengths beyond each shift. -/
theorem integral_rectangularWidthSum (s : Finset ι) (shift weight : ι → ℝ) {X : ℝ} (hX : 0 ≤ X) :
    (∫ t in (0 : ℝ)..X, rectangularWidthSum s shift weight t) = ∑ i ∈ s, max 0 (X - |shift i|) * weight i := by
  unfold rectangularWidthSum
  rw [intervalIntegral.integral_finsetSum (fun i _ => intervalIntegrable_stepAbove (|shift i|) (weight i) 0 X)]
  exact Finset.sum_congr rfl fun i _ => integral_stepAbove (abs_nonneg _) hX (weight i)

/-- Scaling the normalized tent gives the positive part of the width minus the cutoff. -/
theorem mul_tent_cutoff {X : ℝ} (hX : 0 < X) (a : ℝ) :
    X * max 0 (1 - a / X) = max 0 (X - a) := by
  by_cases ha : a ≤ X
  · rw [max_eq_right (sub_nonneg.mpr ((div_le_one hX).mpr ha)), max_eq_right (sub_nonneg.mpr ha),
      mul_sub, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ hX.ne']
  · have ha' : X ≤ a := le_of_not_ge ha
    have hdiv : 1 ≤ a / X := (le_div_iff₀ hX).mpr (by simpa using ha')
    rw [max_eq_left (sub_nonpos.mpr hdiv), max_eq_left (sub_nonpos.mpr ha'), mul_zero]

/-- The tent sum times its width is the integral of the rectangular sum. -/
theorem tentWidth_mul_eq_integral (s : Finset ι) (shift weight : ι → ℝ) {X : ℝ} (hX : 0 < X) :
    X * tentWidthSum s shift weight X = ∫ t in (0 : ℝ)..X, rectangularWidthSum s shift weight t := by
  rw [integral_rectangularWidthSum s shift weight hX.le, tentWidthSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_tent_cutoff hX]

/-- The finite difference of the weighted tent sums integrates the rectangular
sum between the two widths, with the usual oriented integral. -/
theorem tentWidth_finite_difference_eq_integral (s : Finset ι) (shift weight : ι → ℝ)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    Y * tentWidthSum s shift weight Y - X * tentWidthSum s shift weight X =
      ∫ t in X..Y, rectangularWidthSum s shift weight t := by
  rw [tentWidth_mul_eq_integral s shift weight hY, tentWidth_mul_eq_integral s shift weight hX,
    ← intervalIntegral.integral_add_adjacent_intervals
      (rectangularWidthSum_intervalIntegrable s shift weight 0 X)
      (rectangularWidthSum_intervalIntegrable s shift weight X Y)]
  exact add_sub_cancel_left _ _

/-- The rectangular width average is the normalized finite difference. -/
theorem rectangularWidth_average_eq_tent_difference (s : Finset ι) (shift weight : ι → ℝ)
    {X Y : ℝ} (hX : 0 < X) (hXY : X < Y) :
    (∫ t in X..Y, rectangularWidthSum s shift weight t) / (Y - X) =
      (Y * tentWidthSum s shift weight Y - X * tentWidthSum s shift weight X) / (Y - X) := by
  rw [tentWidth_finite_difference_eq_integral s shift weight hX (hX.trans hXY)]

end MS
