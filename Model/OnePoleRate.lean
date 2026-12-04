module

public import Model.Shape

@[expose] public section

/-!
# A quantitative rate for the one-pole model sum

The Riemann sum for `ψ(1/x)` is split at the index `⌊√Y⌋`. Boundedness controls the first
cells and the reciprocal variation controls the other cells by a telescoping sum.
-/

open Filter Finset MeasureTheory Real Set Topology

namespace GS

private noncomputable def cellError (Y : ℝ) (k : ℕ) : ℝ :=
  psiInv (((k : ℝ) + 1) / Y) / Y - ∫ u in ((k : ℝ) / Y)..(((k : ℝ) + 1) / Y), psiInv u

private lemma abs_cellError_le {Y C : ℝ} (hY : 0 < Y) {k : ℕ} (hkY : (k : ℝ) + 1 ≤ Y)
    (hC : ∀ u ∈ Ioc ((k : ℝ) / Y) (((k : ℝ) + 1) / Y),
      |psiInv (((k : ℝ) + 1) / Y) - psiInv u| ≤ C) :
    |cellError Y k| ≤ C / Y := by
  have hlength : ((k : ℝ) + 1) / Y - (k : ℝ) / Y = 1 / Y := by
    rw [← sub_div]
    ring_nf
  have hmul : (((k : ℝ) + 1) / Y - (k : ℝ) / Y) * psiInv (((k : ℝ) + 1) / Y) =
      psiInv (((k : ℝ) + 1) / Y) / Y := by rw [hlength]; ring
  have h := cell_bound continuousOn_psiInv abs_psiInv_le (by positivity)
    (div_le_div_of_nonneg_right (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) hY.le)
    ((div_le_one hY).2 hkY) hC
  rw [hmul, hlength] at h
  simpa only [cellError, mul_one_div] using h

private lemma abs_cellError_le_coarse {Y : ℝ} (hY : 0 < Y) {k : ℕ} (hkY : (k : ℝ) + 1 ≤ Y) :
    |cellError Y k| ≤ (1 / 2) / Y := by
  apply abs_cellError_le hY hkY
  intro u _
  refine (abs_sub _ _).trans ?_
  linarith only [abs_psiInv_le (((k : ℝ) + 1) / Y), abs_psiInv_le u]

private lemma abs_cellError_le_reciprocal {Y : ℝ} (hY : 0 < Y) {k : ℕ} (hk : 0 < k)
    (hkY : (k : ℝ) + 1 ≤ Y) :
    |cellError Y k| ≤ (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : 0 < (k : ℝ) / Y := div_pos hk' hY
  have h := abs_cellError_le hY hkY (C := Y / (k : ℝ) - Y / ((k : ℝ) + 1)) (fun u hu => by
    have hu₀ : 0 < u := ha.trans hu.1
    have hlower := one_div_le_one_div_of_le hu₀ hu.2
    have hupper := one_div_le_one_div_of_le ha hu.1.le
    calc |psiInv (((k : ℝ) + 1) / Y) - psiInv u|
        ≤ |1 / (((k : ℝ) + 1) / Y) - 1 / u| := MS.psiP_lip _ _
      _ = 1 / u - 1 / (((k : ℝ) + 1) / Y) := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hlower)]
      _ ≤ 1 / ((k : ℝ) / Y) - 1 / (((k : ℝ) + 1) / Y) := sub_le_sub_right hupper _
      _ = _ := by rw [one_div_div, one_div_div])
  convert h using 1
  field_simp [hY.ne', hk'.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]

private lemma sum_reciprocal_diffs {j n : ℕ} (hjn : j ≤ n) :
    (∑ k ∈ Ico j n, ((k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹)) = (j : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
  induction n, hjn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [sum_Ico_succ_top h, ih]
    push_cast
    ring

set_option maxHeartbeats 1000000 in
/-- The Riemann remainder in the one-pole calculation is at most `3 / √Y`. -/
theorem abs_R_sub_integral_le {Y : ℝ} (hY : 4 ≤ Y) :
    |R Y - ∫ u in (0 : ℝ)..1, psiInv u| ≤ 3 / Real.sqrt Y := by
  have hY₀ : 0 < Y := by linarith
  set n := ⌈Y⌉₊ - 1 with hn
  have hceil₁ : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp [hY₀])
  have hcast : (n : ℝ) = (⌈Y⌉₊ : ℝ) - 1 := by rw [hn, Nat.cast_sub hceil₁]; simp
  have hnY : (n : ℝ) < Y := by rw [hcast]; linarith [Nat.ceil_lt_add_one hY₀.le]
  have hYn : Y ≤ (n : ℝ) + 1 := by rw [hcast]; linarith [Nat.le_ceil Y]
  have hn₁ : (n : ℝ) / Y ≤ 1 := (div_le_one hY₀).2 hnY.le
  have hsplit : (∫ u in (0 : ℝ)..1, psiInv u) =
      (∫ u in (0 : ℝ)..((n : ℝ) / Y), psiInv u) + ∫ u in ((n : ℝ) / Y)..1, psiInv u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_psiInv le_rfl (by positivity) hn₁)
      (intervalIntegrable_psiInv (by positivity) hn₁ le_rfl)).symm
  have hR_eq : R Y - (∫ u in (0 : ℝ)..1, psiInv u) =
      (∑ k ∈ range n, cellError Y k) - ∫ u in ((n : ℝ) / Y)..1, psiInv u := by
    rw [R, ← hn, hsplit, integral_cells continuousOn_psiInv abs_psiInv_le hY₀ hnY.le, sum_div]
    simp only [cellError, sum_sub_distrib]
    ring
  have htail : |∫ u in ((n : ℝ) / Y)..1, psiInv u| ≤ (1 / 4) / Y := by
    have ht := intervalIntegral.norm_integral_le_of_norm_le_const (a := (n : ℝ) / Y) (b := 1)
      (f := psiInv) (C := 1 / 4) (fun u _ => by simpa only [Real.norm_eq_abs] using abs_psiInv_le u)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hn₁)] at ht
    have hlength : 1 - (n : ℝ) / Y ≤ 1 / Y := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hY₀, one_mul]
      linarith
    calc _ ≤ (1 / 4) * (1 - (n : ℝ) / Y) := ht
      _ ≤ _ := by simpa only [mul_one_div] using
        mul_le_mul_of_nonneg_left hlength (by norm_num : (0 : ℝ) ≤ 1 / 4)
  set s := Real.sqrt Y with hs
  have hs₀ : 0 < s := Real.sqrt_pos.2 hY₀
  have hs_sq : s ^ 2 = Y := Real.sq_sqrt hY₀.le
  have hs₂ : 2 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) hY₀.le]
    norm_num
    exact hY
  have hsY : s + 1 ≤ Y := by nlinarith [sq_nonneg (s - 2)]
  set j := ⌊s⌋₊ with hj
  have hjs : (j : ℝ) ≤ s := Nat.floor_le hs₀.le
  have hsj : s < (j : ℝ) + 1 := Nat.lt_floor_add_one s
  have hj₁ : 1 ≤ j := Nat.le_floor (by push_cast; linarith)
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast (Nat.zero_lt_one.trans_le hj₁)
  have hjn : j ≤ n := by exact_mod_cast (show (j : ℝ) ≤ n by linarith)
  have hfirst : (∑ k ∈ range j, |cellError Y k|) ≤ (j : ℝ) * ((1 / 2) / Y) := by
    calc _ ≤ ∑ k ∈ range j, (1 / 2 : ℝ) / Y := by
          refine sum_le_sum fun k hk => abs_cellError_le_coarse hY₀ ?_
          exact le_trans (by exact_mod_cast (Nat.succ_le_of_lt ((mem_range.1 hk).trans_le hjn))) hnY.le
      _ = _ := by simp
  have hrest : (∑ k ∈ Ico j n, |cellError Y k|) ≤ (j : ℝ)⁻¹ := by
    calc _ ≤ ∑ k ∈ Ico j n, ((k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹) := by
          refine sum_le_sum fun k hk => abs_cellError_le_reciprocal hY₀
            (Nat.zero_lt_one.trans_le (hj₁.trans (mem_Ico.1 hk).1)) ?_
          exact le_trans (by exact_mod_cast (Nat.succ_le_of_lt (mem_Ico.1 hk).2)) hnY.le
      _ = (j : ℝ)⁻¹ - (n : ℝ)⁻¹ := sum_reciprocal_diffs hjn
      _ ≤ _ := sub_le_self _ (by positivity)
  have hsum : |∑ k ∈ range n, cellError Y k| ≤ (j : ℝ) * ((1 / 2) / Y) + (j : ℝ)⁻¹ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpartition : (∑ k ∈ range n, |cellError Y k|) =
        (∑ k ∈ range j, |cellError Y k|) + ∑ k ∈ Ico j n, |cellError Y k| := by
      rw [sum_Ico_eq_sub _ hjn]
      ring
    rw [hpartition]
    exact add_le_add hfirst hrest
  have hfirst' : (j : ℝ) * ((1 / 2) / Y) ≤ (1 / 2) / s := by
    calc _ ≤ s * ((1 / 2) / Y) := mul_le_mul_of_nonneg_right hjs (by positivity)
      _ = _ := by rw [← hs_sq]; field_simp [hs₀.ne']
  have hrest' : (j : ℝ)⁻¹ ≤ 2 / s := by
    rw [← one_div, div_le_div_iff₀ hj₀ hs₀, one_mul]
    linarith
  have htail' : (1 / 4 : ℝ) / Y ≤ (1 / 4) / s :=
    div_le_div_of_nonneg_left (by norm_num) hs₀ (by linarith)
  rw [hR_eq]
  calc _ ≤ |∑ k ∈ range n, cellError Y k| + |∫ u in ((n : ℝ) / Y)..1, psiInv u| := abs_sub _ _
    _ ≤ ((1 / 2) / s + 2 / s) + (1 / 4) / s := by
      exact add_le_add (hsum.trans (add_le_add hfirst' hrest')) (htail.trans htail')
    _ ≤ 3 / Real.sqrt Y := by
      rw [← hs, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hs₀.le

/-- Replacing the harmonic number at `⌈Y⌉ - 1` by `log Y + γ` costs at most `2 / Y`. -/
theorem abs_harmonic_ceil_sub_le {Y : ℝ} (hY : 4 ≤ Y) :
    |(harmonic (⌈Y⌉₊ - 1) : ℝ) - Real.log Y - eulerMascheroniConstant| ≤ 2 / Y := by
  have hY₀ : 0 < Y := by linarith
  set n := ⌈Y⌉₊ - 1 with hn
  have hceil₁ : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp [hY₀])
  have hcast : (n : ℝ) = (⌈Y⌉₊ : ℝ) - 1 := by rw [hn, Nat.cast_sub hceil₁]; simp
  have hnY : (n : ℝ) < Y := by rw [hcast]; linarith [Nat.ceil_lt_add_one hY₀.le]
  have hYn : Y ≤ (n : ℝ) + 1 := by rw [hcast]; linarith [Nat.le_ceil Y]
  have hn₀ : (0 : ℝ) < n := by linarith
  have hn_ne : n ≠ 0 := by exact_mod_cast hn₀.ne'
  have hlo := (eulerMascheroniSeq_lt_eulerMascheroniConstant n).le
  have hhi := (eulerMascheroniConstant_lt_eulerMascheroniSeq' n).le
  rw [eulerMascheroniSeq] at hlo
  simp only [eulerMascheroniSeq', hn_ne, ite_false] at hhi
  have hl₁ := Real.log_le_log hn₀ hnY.le
  have hl₂ := Real.log_le_log hY₀ hYn
  have hgap : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by positivity) hn₀.ne']
    calc _ ≤ ((n : ℝ) + 1) / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = _ := by field_simp; ring
  have hinv : (1 : ℝ) / n ≤ 2 / Y := by
    rw [div_le_div_iff₀ hn₀ hY₀]
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma abs_Y_zTail_sub_one_le {Y : ℝ} (hY : 4 ≤ Y) :
    |Y * zTail ⌈Y⌉₊ - 1| ≤ 2 / Y := by
  have hY₀ : 0 < Y := by linarith
  obtain ⟨hc₁, hc₂⟩ := ceil_bounds hY₀
  have hM : 2 ≤ ⌈Y⌉₊ := by exact_mod_cast (show (2 : ℝ) ≤ ⌈Y⌉₊ by linarith)
  have hlow : Y / (Y + 1) ≤ Y * zTail ⌈Y⌉₊ := by
    calc _ ≤ Y / ⌈Y⌉₊ := div_le_div_of_nonneg_left hY₀.le (by positivity) hc₂.le
      _ = Y * (1 / ⌈Y⌉₊) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (zTail_lower _ (by omega)) hY₀.le
  have hhigh : Y * zTail ⌈Y⌉₊ ≤ Y / (Y - 1) := by
    calc _ ≤ Y * (1 / ((⌈Y⌉₊ : ℝ) - 1)) := mul_le_mul_of_nonneg_left (zTail_upper _ hM) hY₀.le
      _ = Y / ((⌈Y⌉₊ : ℝ) - 1) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left hY₀.le (by linarith) (by linarith)
  have hlow' : 1 - 2 / Y ≤ Y / (Y + 1) := by
    have hinv := one_div_le_one_div_of_le hY₀ (show Y ≤ Y + 1 by linarith)
    calc _ ≤ 1 - 1 / (Y + 1) := by
          rw [show (2 : ℝ) / Y = 2 * (1 / Y) by ring]
          linarith [show 0 < (1 : ℝ) / Y by positivity]
      _ = _ := by field_simp; ring
  have hhigh' : Y / (Y - 1) ≤ 1 + 2 / Y := by
    have hp : 0 < Y - 1 := by linarith
    have hinv : 1 / (Y - 1) ≤ 2 / Y := by
      rw [div_le_div_iff₀ hp hY₀]
      linarith
    calc _ = 1 + 1 / (Y - 1) := by field_simp; ring
      _ ≤ _ := by linarith
  rw [abs_le]
  constructor <;> linarith

/-- The one-pole remainder in `U` decays at least as fast as `Y⁻¹ᐟ²`. -/
theorem abs_rU_le_sqrt {Y : ℝ} (hY : 4 ≤ Y) : |rU Y| ≤ 7 / Real.sqrt Y := by
  have hY₀ : 0 < Y := by linarith
  have hdecomp : rU Y = (1 - Y * zTail ⌈Y⌉₊) -
      ((harmonic (⌈Y⌉₊ - 1) : ℝ) - Real.log Y - eulerMascheroniConstant) +
      (R Y - (2 - Real.log (2 * π))) := by rw [rU, U_decomp Y hY₀, c0]; ring
  have hz : |1 - Y * zTail ⌈Y⌉₊| ≤ 2 / Y := by rw [abs_sub_comm]; exact abs_Y_zTail_sub_one_le hY
  have hR := abs_R_sub_integral_le hY
  rw [integral_psiInv] at hR
  have hs₀ : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY₀
  have hs₂ : 2 ≤ Real.sqrt Y := by
    rw [Real.le_sqrt (by norm_num) hY₀.le]
    norm_num
    exact hY
  have hsY : Real.sqrt Y ≤ Y := by nlinarith [sq_nonneg (Real.sqrt Y - 2), Real.sq_sqrt hY₀.le]
  have hinv : 2 / Y ≤ 2 / Real.sqrt Y := div_le_div_of_nonneg_left (by norm_num) hs₀ hsY
  rw [hdecomp]
  calc _ ≤ (|1 - Y * zTail ⌈Y⌉₊| +
        |(harmonic (⌈Y⌉₊ - 1) : ℝ) - Real.log Y - eulerMascheroniConstant|) +
        |R Y - (2 - Real.log (2 * π))| := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (2 / Real.sqrt Y + 2 / Real.sqrt Y) + 3 / Real.sqrt Y :=
      add_le_add (add_le_add (hz.trans hinv) ((abs_harmonic_ceil_sub_le hY).trans hinv)) hR
    _ = _ := by ring

private lemma continuousAt_U_positive {Y : ℝ} (hY : 0 < Y) : ContinuousAt U Y := by
  have hTf : ContinuousOn Tf (Ioi (0 : ℝ)) := by
    unfold Tf
    exact (continuousOn_id.sub continuousOn_const).add
      (continuous_psi.continuousOn.div continuousOn_id (fun _ hy => ne_of_gt hy))
  obtain ⟨N, hN⟩ := exists_nat_gt Y
  have hterm (e : ℕ) :
      ContinuousOn (fun y : ℝ => 1 / (e : ℝ) * Tf (y / (e : ℝ))) (Ioo 0 (N : ℝ)) := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 (N : ℝ)))
    · have he' : (0 : ℝ) < e := by exact_mod_cast he
      refine continuousOn_const.mul (hTf.comp (continuousOn_id.div_const (e : ℝ)) ?_)
      exact fun _ hy => div_pos hy.1 he'
  have hsum (s : Finset ℕ) :
      ContinuousOn (fun y : ℝ => ∑ e ∈ s, 1 / (e : ℝ) * Tf (y / (e : ℝ))) (Ioo 0 (N : ℝ)) := by
    induction s using Finset.induction with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 (N : ℝ)))
    | insert e s hes ih => simpa only [Finset.sum_insert hes, Pi.add_def] using (hterm e).add ih
  apply ((hsum (range N)).continuousAt (Ioo_mem_nhds hY hN)).congr
  filter_upwards [Ioo_mem_nhds hY hN] with y hy
  exact sum_Tf_eq_U hy.1 hy.2.le

/-- The remainder in the one-pole model sum is continuous at every positive argument. -/
theorem continuousOn_rU_Ioi : ContinuousOn rU (Ioi (0 : ℝ)) := by
  intro Y hY
  unfold rU
  have hlin : ContinuousAt (fun y : ℝ => π ^ 2 / 6 * y) Y := continuousAt_const.mul continuousAt_id
  exact (((continuousAt_U_positive hY).sub hlin).add (Real.continuousAt_log (ne_of_gt hY))).sub
    continuousAt_const |>.continuousWithinAt

/-- The logarithmically weighted one-pole remainder is absolutely integrable at infinity. -/
theorem integrableOn_rU_div_Ioi : IntegrableOn (fun Y : ℝ => rU Y / Y) (Ioi 1) := by
  have hc : ContinuousOn (fun Y : ℝ => rU Y / Y) (Ioi (0 : ℝ)) :=
    continuousOn_rU_Ioi.div continuousOn_id (fun _ hY => ne_of_gt hY)
  have hlocal : IntegrableOn (fun Y : ℝ => rU Y / Y) (Ioc 1 4) :=
    (ContinuousOn.integrableOn_compact isCompact_Icc
      (hc.mono fun _ hY => zero_lt_one.trans_le hY.1)).mono_set Ioc_subset_Icc_self
  have hmajorant : IntegrableOn (fun Y : ℝ => 7 * Y ^ (-(3 / 2) : ℝ)) (Ioi 4) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)) 7
  have htail : IntegrableOn (fun Y : ℝ => rU Y / Y) (Ioi 4) := by
    refine Integrable.mono' hmajorant
      ((hc.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
    have hY' : 4 < Y := hY
    have hY₀ : 0 < Y := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hY₀]
    refine (div_le_div_of_nonneg_right (abs_rU_le_sqrt hY'.le) hY₀.le).trans ?_
    have hsqrt_mul : Real.sqrt Y * Y = Y ^ (3 / 2 : ℝ) := by
      calc _ = Y ^ (1 / 2 : ℝ) * Y ^ (1 : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hY₀]; norm_num
    rw [div_div, hsqrt_mul, Real.rpow_neg hY₀.le, div_eq_mul_inv]
  have hunion : Set.Ioc (1 : ℝ) 4 ∪ Set.Ioi 4 = Set.Ioi 1 := by
    ext Y
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h, _⟩ | h)
      · exact h
      · linarith
    · intro h
      exact (le_or_gt Y 4).elim (fun h' => Or.inl ⟨h, h'⟩) Or.inr
  rw [← hunion]
  exact hlocal.union htail

end GS
