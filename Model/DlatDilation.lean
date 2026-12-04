module

public import Model.Shape

@[expose] public section

open Filter MeasureTheory Set Topology

open scoped Topology

namespace MS

private noncomputable def invAbove (u t : ℝ) : ℝ :=
  (Ioi u).indicator (fun x : ℝ => 1 / x) t

private noncomputable def centeredInv (t : ℝ) : ℝ := GS.psiInv t - invAbove 1 t

private lemma Dlat_div_eq_psiInv {t : ℝ} (ht : 0 < t) :
    HypT.Dlat t 0 / t = GS.psiInv t := by
  have hzero : psiP 0 = 0 := by simp [psiP]
  rw [Dlat_formula ht, zero_sub, zero_add, psiP_neg, hzero]
  change t * (GS.psiInv t / 2 + GS.psiInv t / 2 - 0) / t = GS.psiInv t
  field_simp [ht.ne']
  ring

private lemma integrableOn_centeredInv : IntegrableOn centeredInv (Ioi (0 : ℝ)) := by
  have hnear₀ : IntegrableOn GS.psiInv (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
      (GS.intervalIntegrable_psiInv le_rfl (by norm_num) le_rfl)
  have hnear : IntegrableOn centeredInv (Ioc (0 : ℝ) 1) :=
    hnear₀.congr_fun (fun t ht => by
      have ht' : t ∉ Ioi (1 : ℝ) := not_lt_of_ge ht.2
      simp [centeredInv, invAbove, Set.indicator_of_notMem ht']) measurableSet_Ioc
  have htendsto : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).neg
  have htail₀ : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (g := fun t : ℝ => -t⁻¹)
      (fun t ht => by
        have ht₀ : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht).ne'
        simpa only [neg_neg] using (hasDerivAt_inv ht₀).fun_neg)
      (fun _ _ => by positivity) htendsto
  have htail : IntegrableOn centeredInv (Ioi (1 : ℝ)) := by
    refine htail₀.neg.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht₀ : 0 < t := zero_lt_one.trans ht
    have ht_inv : 0 ≤ 1 / t := by positivity
    have ht₁ : 1 / t ≤ 1 := (div_le_iff₀ ht₀).2 (by
      simpa using (le_of_lt ht : (1 : ℝ) ≤ t))
    have hpsi := GS.psi_eq_of_mem (n := 0) (x := 1 / t) (by simpa using ht_inv)
      (by simpa using ht₁)
    rw [centeredInv, GS.psiInv, invAbove, Set.indicator_of_mem ht, hpsi]
    norm_num
    field_simp [ht₀.ne']
    ring
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact zero_lt_one.trans ht
    · intro ht
      exact (le_or_gt t 1).elim (fun h => Or.inl ⟨ht, h⟩) Or.inr
  rw [← hunion]
  exact hnear.union htail

private lemma mul_invAbove {a t : ℝ} (ha : 0 < a) :
    a * invAbove 1 (a * t) = invAbove (1 / a) t := by
  have hcut : 1 / a < t ↔ 1 < a * t := by rw [div_lt_iff₀ ha, mul_comm t a]
  by_cases ht : 1 / a < t
  · have ht₀ : 0 < t := (by positivity : (0 : ℝ) < 1 / a).trans ht
    simp only [invAbove, Set.indicator_of_mem (show a * t ∈ Ioi 1 from hcut.mp ht),
      Set.indicator_of_mem (show t ∈ Ioi (1 / a) from ht)]
    field_simp [ha.ne', ht₀.ne']
  · have h_at : a * t ∉ Ioi (1 : ℝ) := fun h => ht (hcut.mpr h)
    simp only [invAbove, Set.indicator_of_notMem h_at, mul_zero,
      Set.indicator_of_notMem (show t ∉ Ioi (1 / a) from ht)]

private lemma invAbove_sub {u v : ℝ} (h : u ≤ v) :
    (fun t => invAbove u t - invAbove v t) =
      (Ioc u v).indicator (fun t : ℝ => 1 / t) := by
  have heq : Ioi u \ Ioi v = Ioc u v := by
    ext t
    simp
  have hdiff := Set.indicator_sdiff (Ioi_subset_Ioi h) (fun t : ℝ => 1 / t)
  rw [heq] at hdiff
  simpa only [invAbove, Pi.sub_def] using hdiff.symm

private lemma invAbove_sub_integral_of_le {u v : ℝ} (hu : 0 < u) (h : u ≤ v) :
    IntegrableOn (fun t => invAbove u t - invAbove v t) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), invAbove u t - invAbove v t) = ∫ t in u..v, 1 / t := by
  have hint : IntervalIntegrable (fun t : ℝ => 1 / t) volume u v := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id ?_)
    rw [uIcc_of_le h]
    exact fun _ ht => (hu.trans_le ht.1).ne'
  have hsubset : Ioc u v ⊆ Ioi (0 : ℝ) := fun _ ht => hu.trans ht.1
  rw [invAbove_sub h]
  constructor
  · exact ((integrable_indicator_iff measurableSet_Ioc).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).1 hint)).integrableOn
  · rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsubset,
      intervalIntegral.integral_of_le h]

private lemma invAbove_sub_integral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun t => invAbove u t - invAbove v t) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), invAbove u t - invAbove v t) = ∫ t in u..v, 1 / t := by
  rcases le_total u v with h | h
  · exact invAbove_sub_integral_of_le hu h
  · have hrev := invAbove_sub_integral_of_le hv h
    have heq : (fun t => invAbove u t - invAbove v t) =
        fun t => -(invAbove v t - invAbove u t) := by
      funext t
      ring
    rw [heq]
    refine ⟨hrev.1.neg, ?_⟩
    rw [integral_neg, hrev.2]
    exact (intervalIntegral.integral_symm v u).symm

private lemma integrableOn_centeredInv_dilation {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => a * centeredInv (a * t)) (Ioi (0 : ℝ)) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff centeredInv 0 ha).2
    (by simpa using integrableOn_centeredInv)
  exact Integrable.const_mul h a

private lemma integral_centeredInv_dilation_sub {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), a * centeredInv (a * t) - centeredInv t) = 0 := by
  have hscale : (∫ t in Ioi (0 : ℝ), a * centeredInv (a * t)) =
      ∫ t in Ioi (0 : ℝ), centeredInv t := by
    rw [integral_const_mul]
    simpa [smul_eq_mul] using integral_comp_mul_left_Ioi' centeredInv 0 ha
  rw [integral_sub (integrableOn_centeredInv_dilation ha) integrableOn_centeredInv, hscale,
    sub_self]

private lemma Dlat_dilation_sub_eq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (HypT.Dlat (a * t) 0 - HypT.Dlat t 0) / t =
      (a * centeredInv (a * t) - centeredInv t) + (invAbove (1 / a) t - invAbove 1 t) := by
  calc
    _ = a * (HypT.Dlat (a * t) 0 / (a * t)) - HypT.Dlat t 0 / t := by
      field_simp [ha.ne', ht.ne']
    _ = _ := by
      rw [Dlat_div_eq_psiInv (mul_pos ha ht), Dlat_div_eq_psiInv ht, ← mul_invAbove ha]
      unfold centeredInv
      ring

/-- The zero-phase lattice discrepancy has an integrable difference under positive dilation,
with respect to the logarithmic weight `dt / t`. -/
theorem integrableOn_Dlat_dilation_sub {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => (HypT.Dlat (a * t) 0 - HypT.Dlat t 0) / t) (Ioi (0 : ℝ)) :=
  (((integrableOn_centeredInv_dilation ha).sub integrableOn_centeredInv).add
    (invAbove_sub_integral (u := 1 / a) (v := 1) (by positivity) zero_lt_one).1).congr_fun
      (fun _ ht => (Dlat_dilation_sub_eq ha ht).symm) measurableSet_Ioi

/-- Integrating the difference of zero-phase lattice discrepancies under dilation gives `log a`.
The proof subtracts the same reciprocal tail at both scales and integrates the residual interval. -/
theorem integral_Dlat_dilation_sub {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), (HypT.Dlat (a * t) 0 - HypT.Dlat t 0) / t) = Real.log a := by
  have hpos : 0 < 1 / a := by positivity
  have hstep := invAbove_sub_integral hpos zero_lt_one
  have hcentered : IntegrableOn (fun t => a * centeredInv (a * t) - centeredInv t) (Ioi (0 : ℝ)) :=
    (integrableOn_centeredInv_dilation ha).sub integrableOn_centeredInv
  calc
    _ = ∫ t in Ioi (0 : ℝ),
        (a * centeredInv (a * t) - centeredInv t) + (invAbove (1 / a) t - invAbove 1 t) :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ ht => Dlat_dilation_sub_eq ha ht)
    _ = (∫ t in Ioi (0 : ℝ), a * centeredInv (a * t) - centeredInv t) +
        ∫ t in Ioi (0 : ℝ), invAbove (1 / a) t - invAbove 1 t :=
      integral_add hcentered hstep.1
    _ = _ := by
      rw [integral_centeredInv_dilation_sub ha, zero_add, hstep.2,
        integral_one_div_of_pos hpos zero_lt_one]
      simp

end MS
