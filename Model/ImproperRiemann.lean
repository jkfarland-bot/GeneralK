module

public import GS.Riemann

@[expose] public section

/-!
# Riemann sums with an integrable singularity

Right endpoints of the mesh below 1 give an integrable majorant for functions
bounded in absolute value by an inverse square root.
-/

open Filter Topology MeasureTheory Set
namespace MS

private noncomputable def meshCell (Y : ℝ) (k : ℕ) : Set ℝ :=
  Ioc ((k : ℝ) / Y) (((k : ℝ) + 1) / Y)

private noncomputable def meshSample (f : ℝ → ℝ) (Y u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌈Y⌉₊ - 1), (meshCell Y k).indicator
    (fun _ => f (((k : ℝ) + 1) / Y)) u

private lemma mem_meshCell {Y u : ℝ} (hY : 0 < Y) (k : ℕ) :
    u ∈ meshCell Y k ↔ ⌈Y * u⌉₊ = k + 1 := by
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
  simp only [meshCell, mem_Ioc, Nat.succ_sub_one, Nat.cast_succ]
  rw [div_lt_iff₀ hY, le_div_iff₀ hY, mul_comm u Y]

private lemma meshSample_eq {f : ℝ → ℝ} {Y u : ℝ} (hY : 0 < Y) (hu : 0 < u) :
    meshSample f Y u =
      if ⌈Y * u⌉₊ < ⌈Y⌉₊ then f ((⌈Y * u⌉₊ : ℝ) / Y) else 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (mul_pos hY hu)).ne'
  rw [meshSample, hk]
  by_cases h : k + 1 < ⌈Y⌉₊
  · have hm : k ∈ Finset.range (⌈Y⌉₊ - 1) := Finset.mem_range.mpr (by omega)
    simp only [h, ite_true]
    rw [Finset.sum_eq_single_of_mem k hm]
    · rw [indicator_of_mem ((mem_meshCell hY k).2 hk)]
      push_cast
      rfl
    · intro j _ hj
      apply indicator_of_notMem
      intro hjmem
      have hh := (mem_meshCell hY j).1 hjmem
      omega
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero (fun j hj => indicator_of_notMem (fun hjmem => ?_) _)
    have hh := (mem_meshCell hY j).1 hjmem
    have hJ := Finset.mem_range.mp hj
    omega

private theorem meshSample_integral (f : ℝ → ℝ) {Y : ℝ} (hY : 0 < Y) :
    (∫ u in Ioo (0 : ℝ) 1, meshSample f Y u) =
      (∑ k ∈ Finset.range (⌈Y⌉₊ - 1), f ((k + 1) / Y)) / Y := by
  have hmeas (k : ℕ) : MeasurableSet (meshCell Y k) := measurableSet_Ioc
  have hsub (k : ℕ) (hk : k ∈ Finset.range (⌈Y⌉₊ - 1)) :
      meshCell Y k ⊆ Ioo 0 1 := by
    have hK : k + 1 < ⌈Y⌉₊ := by have := Finset.mem_range.mp hk; omega
    have hKY : (k + 1 : ℝ) < Y := by
      simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_ceil.mp hK)
    intro u hu
    exact ⟨(by positivity : 0 ≤ (k : ℝ) / Y).trans_lt hu.1,
      hu.2.trans_lt ((div_lt_one hY).2 hKY)⟩
  have hIntegrable (k : ℕ) (_ : k ∈ Finset.range (⌈Y⌉₊ - 1)) :
      Integrable ((meshCell Y k).indicator (fun _ => f (((k : ℝ) + 1) / Y)))
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Ioo]⟩
    exact (integrable_const _).indicator (hmeas k)
  simp only [meshSample]
  rw [integral_finsetSum _ hIntegrable, Finset.sum_div]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hmeasure : (volume.restrict (Ioo (0 : ℝ) 1)).real (meshCell Y k) =
      volume.real (meshCell Y k) := by
    unfold Measure.real
    rw [Measure.restrict_apply (hmeas k), inter_eq_left.mpr (hsub k hk)]
  rw [integral_indicator_const _ (hmeas k), hmeasure, meshCell, Real.volume_real_Ioc, smul_eq_mul]
  have hlen : ((k : ℝ) + 1) / Y - (k : ℝ) / Y = 1 / Y := by ring
  rw [hlen, max_eq_left (by positivity : 0 ≤ 1 / Y)]
  ring

private theorem tendsto_meshRight {u : ℝ} (hu : 0 < u) :
    Tendsto (fun Y : ℝ => (⌈Y * u⌉₊ : ℝ) / Y) atTop (𝓝 u) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (max 1 (1 / ε))] with Y hY
  have hY0 : 0 < Y := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans hY
  have h₁ := Nat.le_ceil (Y * u)
  have h₂ := Nat.ceil_lt_add_one (mul_nonneg hY0.le hu.le)
  have hlo : u ≤ (⌈Y * u⌉₊ : ℝ) / Y := (le_div_iff₀ hY0).2 (by simpa [mul_comm] using h₁)
  have hup : (⌈Y * u⌉₊ : ℝ) / Y < u + 1 / Y := by
    rw [div_lt_iff₀ hY0]
    calc (⌈Y * u⌉₊ : ℝ) < Y * u + 1 := h₂
      _ = (u + 1 / Y) * Y := by field_simp
  have hyε : 1 / ε < Y := (le_max_right _ _).trans_lt hY
  have hεY : 1 / Y < ε := by
    rw [div_lt_iff₀ hY0]
    have h := (div_lt_iff₀ hε).1 hyε
    linarith [mul_comm Y ε]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- Mesh sums for a continuous function with at most an inverse square-root
singularity at the left endpoint. -/
theorem riemann_tendsto_invSqrt {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ContinuousOn f (Ioo 0 1)) (hb : ∀ u ∈ Ioo (0 : ℝ) 1, |f u| ≤ C / Real.sqrt u) :
    Tendsto (fun Y : ℝ => (∑ k ∈ Finset.range (⌈Y⌉₊ - 1), f ((k + 1) / Y)) / Y) atTop
      (𝓝 (∫ u in Ioo (0 : ℝ) 1, f u)) := by
  have hint : IntegrableOn (fun u : ℝ => C / Real.sqrt u) (Ioo 0 1) := by
    have h : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by norm_num)
    refine (h.const_mul C).congr ((ae_restrict_mem measurableSet_Ioo).mono (fun u hu => ?_))
    change C * u ^ (-(1 / 2) : ℝ) = C / Real.sqrt u
    rw [Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have had : Tendsto (fun Y : ℝ => ∫ u in Ioo (0 : ℝ) 1, meshSample f Y u) atTop
      (𝓝 (∫ u in Ioo (0 : ℝ) 1, f u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => C / Real.sqrt u)
      (Eventually.of_forall (fun Y => ?_)) ?_ hint ?_
    · apply Measurable.aestronglyMeasurable
      exact Finset.measurable_sum _ (fun _ _ => measurable_const.indicator measurableSet_Ioc)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      rw [meshSample_eq hY hu.1, Real.norm_eq_abs]
      split
      next hn =>
        have hn' : ((⌈Y * u⌉₊ : ℕ) : ℝ) < Y := Nat.lt_ceil.mp hn
        have hus : u ≤ (⌈Y * u⌉₊ : ℝ) / Y := (le_div_iff₀ hY).2 (by
          simpa [mul_comm] using Nat.le_ceil (Y * u))
        have hs : ((⌈Y * u⌉₊ : ℝ) / Y) ∈ Ioo (0 : ℝ) 1 :=
          ⟨hu.1.trans_le hus, (div_lt_one hY).2 hn'⟩
        exact (hb _ hs).trans
          (div_le_div_of_nonneg_left hC (Real.sqrt_pos.2 hu.1) (Real.sqrt_le_sqrt hus))
      next => rw [abs_zero]; positivity
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      have ht := tendsto_meshRight hu.1
      have hc := hf.continuousAt (isOpen_Ioo.mem_nhds hu)
      refine (hc.tendsto.comp ht).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (Ioo_mem_nhds hu.1 hu.2)]
        with Y hY hy
      have hn : ⌈Y * u⌉₊ < ⌈Y⌉₊ := Nat.lt_ceil.2 ((div_lt_one hY).1 hy.2)
      simp only [Function.comp_apply, meshSample_eq hY hu.1, hn, ite_true]
  refine had.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY using meshSample_integral f hY

end MS
