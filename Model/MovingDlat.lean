module

public import Model.DlatDilation

@[expose] public section

/-!
# Lattice discrepancy with a moving phase

In a sector with a collision at a fixed fraction `θ` of the window, the phase
contains `θ/t`. The corresponding zero-residue discrepancy is a linear
combination of three zero-phase discrepancies at rescaled moduli.
-/

open MeasureTheory Set

namespace MS

/-- The lattice discrepancy evaluated at the moving phase `θ/t`. -/
noncomputable def movingDlat (θ t : ℝ) : ℝ := HypT.Dlat t (θ / t)

/-- The tent weight of a shift at position `θ` relative to the window. -/
noncomputable def collisionWeight (θ : ℝ) : ℝ := max 0 (1 - |θ|)

@[simp] theorem movingDlat_zero (t : ℝ) : movingDlat 0 t = HypT.Dlat t 0 := by
  simp [movingDlat]

@[simp] theorem collisionWeight_zero : collisionWeight 0 = 1 := by
  simp [collisionWeight]

theorem collisionWeight_abs_identity (θ : ℝ) :
    |θ - 1| / 2 + |θ + 1| / 2 - |θ| = collisionWeight θ := by
  unfold collisionWeight
  rcases le_total θ (-1) with h | h
  · rw [abs_of_nonpos (by linarith : θ - 1 ≤ 0), abs_of_nonpos (by linarith : θ + 1 ≤ 0),
      abs_of_nonpos (by linarith : θ ≤ 0), max_eq_left (by linarith)]
    ring
  · rcases le_total θ 0 with h₀ | h₀
    · rw [abs_of_nonpos (by linarith : θ - 1 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ θ + 1),
        abs_of_nonpos h₀, max_eq_right (by linarith)]
      ring
    · rcases le_total θ 1 with h₁ | h₁
      · rw [abs_of_nonpos (by linarith : θ - 1 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ θ + 1),
          abs_of_nonneg h₀, max_eq_right (by linarith)]
        ring
      · rw [abs_of_nonneg (by linarith : 0 ≤ θ - 1), abs_of_nonneg (by linarith : 0 ≤ θ + 1),
          abs_of_nonneg h₀, max_eq_left (by linarith)]
        ring

private lemma Dlat_zero_shape {t : ℝ} (ht : 0 < t) :
    HypT.Dlat t 0 = t * psiP (1 / t) := by
  have hz : psiP 0 = 0 := by simp [psiP]
  rw [Dlat_formula ht, zero_sub, zero_add, psiP_neg, hz]
  ring

private lemma psiP_abs (x : ℝ) : psiP |x| = psiP x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, psiP_neg]

private lemma scale_Dlat_zero {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |x| * HypT.Dlat (t / |x|) 0 = t * psiP (x / t) := by
  by_cases hx : x = 0
  · simp [hx, psiP]
  have hxabs := abs_pos.mpr hx
  rw [Dlat_zero_shape (div_pos ht hxabs)]
  rw [show 1 / (t / |x|) = |x| / t by field_simp [ht.ne', hxabs.ne']]
  rw [show |x| / t = |x / t| by rw [abs_div, abs_of_pos ht], psiP_abs]
  field_simp [hxabs.ne']

/-- Rescale the three terms in the second difference of the periodic quadratic. -/
theorem movingDlat_eq {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    movingDlat θ t =
      |θ - 1| * HypT.Dlat (t / |θ - 1|) 0 / 2 +
      |θ + 1| * HypT.Dlat (t / |θ + 1|) 0 / 2 -
      |θ| * HypT.Dlat (t / |θ|) 0 := by
  simp only [movingDlat, Dlat_formula ht, scale_Dlat_zero ht]
  rw [show θ / t - 1 / t = (θ - 1) / t by ring,
    show θ / t + 1 / t = (θ + 1) / t by ring]
  ring

private noncomputable def scaledDifference (a b t : ℝ) : ℝ :=
    b * ((HypT.Dlat (a * t / b) 0 - HypT.Dlat (t / b) 0) / t)

private theorem scaledDifference_integral {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    IntegrableOn (scaledDifference a b) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), scaledDifference a b t) = b * Real.log a := by
  rcases hb.eq_or_lt with rfl | hb
  · have hz : scaledDifference a 0 = 0 := by
      funext t
      simp [scaledDifference]
    rw [hz]
    exact ⟨integrableOn_zero, by simp⟩
  let f : ℝ → ℝ := fun t => (HypT.Dlat (a * t) 0 - HypT.Dlat t 0) / t
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := integrableOn_Dlat_dilation_sub ha
  have hscale : IntegrableOn (fun t => f (b⁻¹ * t)) (Ioi (0 : ℝ)) := by
    refine (integrableOn_Ioi_comp_mul_left_iff f 0 (inv_pos.mpr hb)).2 ?_
    simpa using hf
  have heq {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
      f (b⁻¹ * t) = scaledDifference a b t := by
    have ht' : 0 < t := ht
    have h1 : b⁻¹ * t = t / b := by ring
    have h2 : a * (t / b) = a * t / b := by ring
    simp only [f, h1, h2, scaledDifference]
    field_simp [hb.ne', ht'.ne']
  refine ⟨hscale.congr_fun (fun _ ht => heq ht) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht => (heq ht).symm)]
  have hInt : b⁻¹ * (∫ t in Ioi (0 : ℝ), f (b⁻¹ * t)) = Real.log a := by
    simpa [smul_eq_mul, f, integral_Dlat_dilation_sub ha] using
      integral_comp_mul_left_Ioi' f 0 (inv_pos.mpr hb)
  calc
    _ = b * (b⁻¹ * (∫ t in Ioi (0 : ℝ), f (b⁻¹ * t))) := by
      rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
    _ = _ := by rw [hInt]

/-- The logarithmic dilation integral for a moving phase. -/
theorem movingDlat_dilation_integral {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    IntegrableOn (fun t => (movingDlat θ (a * t) - movingDlat θ t) / t) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), (movingDlat θ (a * t) - movingDlat θ t) / t) =
        collisionWeight θ * Real.log a := by
  let A := scaledDifference a |θ - 1|
  let B := scaledDifference a |θ + 1|
  let C := scaledDifference a |θ|
  have hA := scaledDifference_integral ha (abs_nonneg (θ - 1))
  have hB := scaledDifference_integral ha (abs_nonneg (θ + 1))
  have hC := scaledDifference_integral ha (abs_nonneg θ)
  have hA' : IntegrableOn (fun t => A t / 2) (Ioi (0 : ℝ)) := hA.1.div_const _
  have hB' : IntegrableOn (fun t => B t / 2) (Ioi (0 : ℝ)) := hB.1.div_const _
  have hAB : IntegrableOn (fun t => A t / 2 + B t / 2) (Ioi (0 : ℝ)) := hA'.add hB'
  have hC' : IntegrableOn C (Ioi (0 : ℝ)) := hC.1
  have heq {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
      A t / 2 + B t / 2 - C t = (movingDlat θ (a * t) - movingDlat θ t) / t := by
    rw [movingDlat_eq (mul_pos ha ht), movingDlat_eq ht]
    simp only [A, B, C, scaledDifference]
    ring
  refine ⟨(hAB.sub hC').congr_fun (fun _ ht => heq ht) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht => (heq ht).symm),
    integral_sub hAB hC', integral_add hA' hB', integral_div, integral_div]
  change (∫ t in Ioi (0 : ℝ), A t) / 2 + (∫ t in Ioi (0 : ℝ), B t) / 2 -
      (∫ t in Ioi (0 : ℝ), C t) = _
  rw [hA.2, hB.2, hC.2, ← collisionWeight_abs_identity θ]
  ring

end MS
