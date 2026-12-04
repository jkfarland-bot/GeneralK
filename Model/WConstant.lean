module

public import Model.ImproperRiemann
public import Model.OnePoleRate
public import Model.TwoPoleConstant

@[expose] public section

/-!
# Finite term of the double-pole harmonic kernel

The error in the one-pole kernel has an integrable reciprocal-scale average.
This controls the constant term after convolving with one more harmonic factor.
-/

open Filter Topology Real MeasureTheory Set
namespace MS

private theorem Ls_eq_defects {Y : ℝ} (hY : 0 < Y) :
    Ls Y = Real.log (⌈Y⌉₊ - 1 : ℕ) ^ 2 / 2 + ∑ i ∈ Finset.range (⌈Y⌉₊ - 1), dl i := by
  let n := ⌈Y⌉₊ - 1
  have hceil : ⌈Y⌉₊ = n + 1 := (Nat.sub_add_cancel (Nat.ceil_pos.mpr hY)).symm
  rw [Ls, hceil, Finset.sum_range_succ', Nat.cast_zero, Real.log_zero, zero_div, add_zero]
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using sum_log_div n

private theorem log_ceil_sq_gap {Y : ℝ} (hY : 4 ≤ Y) :
    |Real.log (⌈Y⌉₊ - 1 : ℕ) ^ 2 / 2 - Real.log Y ^ 2 / 2| ≤ 2 * (Real.log Y / Y) := by
  have hY0 : 0 < Y := by linarith
  let n := ⌈Y⌉₊ - 1
  have hceil : (⌈Y⌉₊ : ℝ) = (n : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel (Nat.ceil_pos.mpr hY0) : ⌈Y⌉₊ - 1 + 1 = ⌈Y⌉₊).symm
  have hnY : (n : ℝ) < Y := ceil_sub_one_lt hY0
  have hYn : Y ≤ (n : ℝ) + 1 := hceil ▸ Nat.le_ceil Y
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlogs := Real.log_le_log hn0 hnY.le
  have hgap : Real.log Y - Real.log n ≤ 2 / Y := by
    rw [← Real.log_div hY0.ne' hn0.ne']
    calc Real.log (Y / n) ≤ Y / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (Y - n) / n := by rw [div_sub_one hn0.ne']
      _ ≤ 1 / (n : ℝ) := by gcongr; linarith
      _ ≤ 2 / Y := by rw [div_le_div_iff₀ hn0 hY0]; linarith
  change |Real.log n ^ 2 / 2 - Real.log Y ^ 2 / 2| ≤ _
  rw [abs_of_nonpos (by nlinarith)]
  have hp := mul_le_mul hgap (show Real.log Y + Real.log n ≤ 2 * Real.log Y by linarith)
    (show 0 ≤ Real.log Y + Real.log n by linarith) (by positivity : 0 ≤ 2 / Y)
  linarith only [show (Real.log Y - Real.log n) * (Real.log Y + Real.log n) =
    Real.log Y ^ 2 - Real.log n ^ 2 by ring, show (2 / Y) * (2 * Real.log Y) =
      4 * (Real.log Y / Y) by ring, hp]

private theorem tendsto_log_div :
    Tendsto (fun Y : ℝ => Real.log Y / Y) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)

private theorem tendsto_Ls_finite :
    Tendsto (fun Y : ℝ => Ls Y - Real.log Y ^ 2 / 2) atTop (𝓝 (∑' i : ℕ, dl i)) := by
  have hdefects : Summable dl := summable_dl.of_abs
  have hs := hdefects.hasSum.tendsto_sum_nat.comp GS.tendsto_ceil_sub_one
  have hg := tendsto_log_div.const_mul 2
  simp only [mul_zero] at hg
  have hgap : Tendsto (fun Y : ℝ => Real.log (⌈Y⌉₊ - 1 : ℕ) ^ 2 / 2 - Real.log Y ^ 2 / 2)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with Y hY
    rw [Real.norm_eq_abs]
    exact log_ceil_sq_gap hY
  have h := hgap.add hs
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  rw [Ls_eq_defects hY]
  simp only [Function.comp_apply]
  ring

private theorem tendsto_harmonic_finite :
    Tendsto (fun Y : ℝ =>
      (GS.c0 - Real.log Y) * (Hs Y - Real.log Y - eulerMascheroniConstant)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun Y : ℝ => |GS.c0| / Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hb := (hdiv.add tendsto_log_div).const_mul 2
  simp only [add_zero, mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with Y hY
  have hY0 : 0 < Y := by linarith
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have h₁ := abs_sub GS.c0 (Real.log Y)
  rw [abs_of_nonneg hlogY] at h₁
  have h₂ : |Hs Y - Real.log Y - eulerMascheroniConstant| ≤ 2 / Y := by
    rw [Hs_eq hY0]
    exact GS.abs_harmonic_ceil_sub_le hY
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ (|GS.c0| + Real.log Y) * (2 / Y) :=
    mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The one-pole remainder as an inverse-scale integral kernel. -/
noncomputable def inverseOnePoleRemainder (u : ℝ) : ℝ :=
  GS.rU (1 / u) / u

private theorem bound_inverseOnePoleRemainder {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |inverseOnePoleRemainder u| ≤ (7 + 2 * (3 + |GS.c0|)) / Real.sqrt u := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.2 hu.1
  have hru : |GS.rU (1 / u)| ≤ (7 + 2 * (3 + |GS.c0|)) * Real.sqrt u := by
    rcases le_or_gt u (1 / 4) with hl | hh
    · have hY : 4 ≤ 1 / u := by rw [le_div_iff₀ hu.1]; linarith
      have h := GS.abs_rU_le_sqrt hY
      have hsqrt : Real.sqrt (1 / u) = (Real.sqrt u)⁻¹ := by rw [one_div, Real.sqrt_inv]
      rw [hsqrt, div_inv_eq_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg GS.c0]) hs.le)
    · have hs₁ : 1 / 2 ≤ Real.sqrt u := by
        have := Real.sqrt_le_sqrt hh.le
        have h : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rwa [h] at this
      have h := abs_rU_le_K (show 1 ≤ 1 / u from (one_le_div hu.1).2 hu.2.le)
      refine h.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ 2 * (3 + |GS.c0|) by positivity)]
  rw [inverseOnePoleRemainder, abs_div, abs_of_pos hu.1]
  calc _ ≤ ((7 + 2 * (3 + |GS.c0|)) * Real.sqrt u) / u :=
    div_le_div_of_nonneg_right hru hu.1.le
    _ = _ := by field_simp [hu.1.ne', hs.ne']; exact Real.sq_sqrt hu.1.le

private theorem tendsto_Rs_finite :
    Tendsto Rs atTop (𝓝 (∫ u in Ioo (0 : ℝ) 1, inverseOnePoleRemainder u)) := by
  have hinv : ContinuousOn (fun u : ℝ => 1 / u) (Ioo 0 1) :=
    continuousOn_const.div continuousOn_id (fun _ hu => hu.1.ne')
  have hmap : MapsTo (fun u : ℝ => 1 / u) (Ioo 0 1) (Ioi 0) :=
    fun _ hu => one_div_pos.mpr hu.1
  have hf : ContinuousOn inverseOnePoleRemainder (Ioo 0 1) :=
    (GS.continuousOn_rU_Ioi.comp hinv hmap).div continuousOn_id (fun _ hu => hu.1.ne')
  have h := riemann_tendsto_invSqrt (C := 7 + 2 * (3 + |GS.c0|))
    (by positivity) hf (fun _ hu => bound_inverseOnePoleRemainder hu)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  let n := ⌈Y⌉₊ - 1
  have hceil : ⌈Y⌉₊ = n + 1 := (Nat.sub_add_cancel (Nat.ceil_pos.mpr hY)).symm
  rw [Rs, hceil, Finset.sum_range_succ']
  simp only [Nat.cast_zero, div_zero, zero_mul, add_zero, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one, Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [inverseOnePoleRemainder, one_div_div]
  field_simp

/-- The finite term of the basic two-pole kernel. -/
noncomputable def doublePoleKernelConstant : ℝ :=
  GS.c0 * eulerMascheroniConstant + (∑' i : ℕ, dl i) +
    (∫ u in Ioo (0 : ℝ) 1, inverseOnePoleRemainder u) - π ^ 2 / 6

/-- The basic two-pole kernel has a finite remainder after its logarithmic terms. -/
theorem tendsto_ρW_finite : Tendsto ρW atTop (𝓝 doublePoleKernelConstant) := by
  have hTl := GS.tendsto_Y_zTail.const_mul (-(π ^ 2 / 6))
  simp only [mul_one] at hTl
  have h := (((tendsto_harmonic_finite.add_const (GS.c0 * eulerMascheroniConstant)).add
    tendsto_Ls_finite).add tendsto_Rs_finite).add hTl
  simp only [zero_add, ← sub_eq_add_neg] at h
  rw [doublePoleKernelConstant]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  rw [ρW_eq hY, Tl]
  ring

/-- The two-pole model with its finite limit after subtracting the quadratic and
linear terms in the logarithm. -/
theorem modelSum_two_finite
    (g : ℕ → ℝ) (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) ^ 2 / d)
    (f : ℕ → ℝ) (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d * ((q / d).divisors.card : ℝ) / q) :
    Tendsto (fun X : ℝ => (∑' q : ℕ, f q * J0 (q / X)) +
      (∑' d : ℕ, g d / d) * (Real.log X ^ 2 / 2) -
      ((∑' d : ℕ, g d * Real.log d / d) + aW * (∑' d : ℕ, g d / d)) * Real.log X)
      atTop (𝓝 ((∑' d : ℕ, g d / d) * doublePoleKernelConstant +
        ∑' d : ℕ, g d / d * (-(Real.log d ^ 2 / 2) - aW * Real.log d))) :=
  modelSum_two_finite_of_remainder tendsto_ρW_finite g hg f hf

end MS
