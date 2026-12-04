module

public import GS.Psi
public import GS.Tail

@[expose] public section

open Filter Topology Real
namespace GS

/-- `U(Y) = ∑_{1 ≤ e < Y} (Y/e² - 1/e + ψ(Y/e)/Y)`. -/
noncomputable def U (Y : ℝ) : ℝ :=
  ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, (Y / (e:ℝ) ^ 2 - 1 / (e:ℝ) + psi (Y / e) / Y)

/-- The Riemann sum appearing in `U`. -/
noncomputable def R (Y : ℝ) : ℝ := (∑ k ∈ Finset.range (⌈Y⌉₊ - 1), psiInv ((k + 1) / Y)) / Y

lemma U_decomp (Y : ℝ) (hY : 0 < Y) :
    U Y = π ^ 2 / 6 * Y - Y * zTail ⌈Y⌉₊ - (harmonic (⌈Y⌉₊ - 1) : ℝ) + R Y := by
  have hM : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp [hY])
  have hsq : ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, 1 / (e:ℝ) ^ 2 = ∑ e ∈ Finset.range ⌈Y⌉₊, 1 / (e:ℝ) ^ 2 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < ⌈Y⌉₊ by omega)]; simp
  have hharm : (harmonic (⌈Y⌉₊ - 1) : ℝ) = ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, 1 / (e:ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast
    have : Finset.Icc 1 (⌈Y⌉₊ - 1) = Finset.Ico 1 ⌈Y⌉₊ := by ext; simp; omega
    rw [this]; simp
  have hpsi : ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, psi (Y / e) / Y = R Y := by
    rw [R, Finset.sum_div, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [psiInv, one_div_div]; push_cast; ring_nf
  have hz : zTail ⌈Y⌉₊ = π ^ 2 / 6 - ∑ e ∈ Finset.range ⌈Y⌉₊, 1 / (e:ℝ) ^ 2 := rfl
  rw [U, Finset.sum_add_distrib, Finset.sum_sub_distrib, hpsi, ← hharm, hz, ← hsq]
  have : ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, Y / (e:ℝ) ^ 2 = Y * ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, 1 / (e:ℝ) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [this]; ring

lemma tendsto_ceil_sub_one : Tendsto (fun Y : ℝ => ⌈Y⌉₊ - 1) atTop atTop :=
  (tendsto_sub_atTop_nat 1).comp tendsto_nat_ceil_atTop

lemma ceil_bounds {Y : ℝ} (hY : 0 < Y) : Y ≤ ⌈Y⌉₊ ∧ (⌈Y⌉₊ : ℝ) < Y + 1 :=
  ⟨Nat.le_ceil Y, Nat.ceil_lt_add_one hY.le⟩

/-- `Y · ∑_{e ≥ ⌈Y⌉} 1/e² → 1`. -/
lemma tendsto_Y_zTail : Tendsto (fun Y : ℝ => Y * zTail ⌈Y⌉₊) atTop (𝓝 1) := by
  have hlo : Tendsto (fun Y : ℝ => 1 / (1 + 1 / Y)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun Y : ℝ => 1 / Y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds.add h2).inv₀ (by norm_num : (1:ℝ) + 0 ≠ 0)
  have hhi : Tendsto (fun Y : ℝ => 1 / (1 - 2 / Y)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun Y : ℝ => 2 / Y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds.sub h2).inv₀ (by norm_num : (1:ℝ) - 0 ≠ 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with Y hY
    obtain ⟨h1, h2⟩ := ceil_bounds hY
    have hM : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp [hY])
    have := zTail_lower _ hM
    have hMpos : (0:ℝ) < ⌈Y⌉₊ := by positivity
    calc 1 / (1 + 1 / Y) = Y / (Y + 1) := by field_simp
      _ ≤ Y / ⌈Y⌉₊ := div_le_div_of_nonneg_left hY.le hMpos h2.le
      _ = Y * (1 / ⌈Y⌉₊) := by ring
      _ ≤ Y * zTail ⌈Y⌉₊ := mul_le_mul_of_nonneg_left this hY.le
  · filter_upwards [eventually_gt_atTop 2] with Y hY
    obtain ⟨h1, h2⟩ := ceil_bounds (by linarith : (0:ℝ) < Y)
    have hM : 2 ≤ ⌈Y⌉₊ := by
      have : (2:ℝ) < ⌈Y⌉₊ := by linarith
      exact_mod_cast this.le
    have := zTail_upper _ hM
    calc Y * zTail ⌈Y⌉₊ ≤ Y * (1 / ((⌈Y⌉₊ : ℝ) - 1)) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = Y / ((⌈Y⌉₊ : ℝ) - 1) := by ring
      _ ≤ Y / (Y - 2) := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      _ = 1 / (1 - 2 / Y) := by field_simp

/-- `H_{⌈Y⌉-1} - log Y → γ`. -/
lemma tendsto_harmonic_ceil : Tendsto (fun Y : ℝ => (harmonic (⌈Y⌉₊ - 1) : ℝ) - Real.log Y) atTop
    (𝓝 eulerMascheroniConstant) := by
  have h1 := tendsto_harmonic_sub_log_add_one.comp tendsto_ceil_sub_one
  have hratio : Tendsto (fun Y : ℝ => (⌈Y⌉₊ : ℝ) / Y) atTop (𝓝 1) := by
    have h2 : Tendsto (fun Y : ℝ => 1 + 1 / Y) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun Y : ℝ => (1:ℝ) / Y) atTop (𝓝 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with Y hY
      rw [le_div_iff₀ hY, one_mul]; exact (ceil_bounds hY).1
    · filter_upwards [eventually_gt_atTop 0] with Y hY
      rw [div_le_iff₀ hY]; have := (ceil_bounds hY).2; field_simp; linarith
  have hlog := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hratio
  rw [Real.log_one] at hlog
  have := h1.add hlog
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Y hY
  have hM : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp [hY])
  simp only [Function.comp_apply]
  rw [Nat.cast_sub hM, Real.log_div (by positivity) hY.ne']
  push_cast; ring_nf

/-- **M2.** `U(Y) - ζ(2) Y + log Y → 1 - γ - log 2π`. -/
theorem tendsto_U : Tendsto (fun Y : ℝ => U Y - π ^ 2 / 6 * Y + Real.log Y) atTop
    (𝓝 (1 - eulerMascheroniConstant - Real.log (2 * π))) := by
  have hR : Tendsto R atTop (𝓝 (2 - Real.log (2 * π))) := by
    rw [← integral_psiInv]; exact riemann_tendsto continuousOn_psiInv abs_psiInv_le
  have := ((tendsto_Y_zTail.neg).sub tendsto_harmonic_ceil).add hR
  have hlim : 1 - eulerMascheroniConstant - Real.log (2 * π)
      = -1 - eulerMascheroniConstant + (2 - Real.log (2 * π)) := by ring
  rw [hlim]
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Y hY
  rw [U_decomp Y hY]; ring

lemma U_of_le_one {Y : ℝ} (hY : Y ≤ 1) : U Y = 0 := by
  have : ⌈Y⌉₊ ≤ 1 := Nat.ceil_le.2 (by simpa using hY)
  rw [U, Finset.Ico_eq_empty (by omega), Finset.sum_empty]

/-- Uniform bound used for domination: `|U(Y) - ζ(2)Y + log Y| ≤ 3` for `Y ≥ 1`. -/
lemma abs_U_sub_le {Y : ℝ} (hY : 1 ≤ Y) : |U Y - π ^ 2 / 6 * Y + Real.log Y| ≤ 3 := by
  have hY0 : 0 < Y := by linarith
  obtain ⟨hc1, hc2⟩ := ceil_bounds hY0
  have hM : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp [hY0])
  have hMr : (1:ℝ) ≤ ⌈Y⌉₊ := by exact_mod_cast hM
  -- tail part
  have ht0 : 0 ≤ Y * zTail ⌈Y⌉₊ :=
    mul_nonneg hY0.le (le_trans (by positivity) (zTail_lower _ hM))
  have ht1 : Y * zTail ⌈Y⌉₊ ≤ 2 := by
    rcases Nat.lt_or_ge ⌈Y⌉₊ 2 with h | h
    · have h1 : ⌈Y⌉₊ = 1 := by omega
      have hY1 : Y = 1 := le_antisymm (by simpa [h1] using hc1) hY
      rw [h1, hY1, zTail]; simp
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    · have := zTail_upper _ h
      have h2 : (2:ℝ) ≤ ⌈Y⌉₊ := by exact_mod_cast h
      calc Y * zTail ⌈Y⌉₊ ≤ Y * (1 / ((⌈Y⌉₊ : ℝ) - 1)) := mul_le_mul_of_nonneg_left this hY0.le
        _ = Y / ((⌈Y⌉₊ : ℝ) - 1) := by ring
        _ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  -- harmonic part
  have hcast : (((⌈Y⌉₊ - 1 : ℕ) : ℝ)) = (⌈Y⌉₊ : ℝ) - 1 := by rw [Nat.cast_sub hM]; simp
  have hh0 : Real.log Y ≤ (harmonic (⌈Y⌉₊ - 1) : ℝ) := by
    have := log_add_one_le_harmonic (⌈Y⌉₊ - 1)
    rw [Nat.sub_add_cancel hM] at this
    exact (Real.log_le_log hY0 hc1).trans this
  have hh1 : (harmonic (⌈Y⌉₊ - 1) : ℝ) ≤ 1 + Real.log Y := by
    refine (harmonic_le_one_add_log _).trans ?_
    rw [hcast]
    rcases eq_or_lt_of_le hMr with h | h
    · rw [← h]; simp; exact Real.log_nonneg hY
    · have := Real.log_le_log (by linarith) (show (⌈Y⌉₊ : ℝ) - 1 ≤ Y by linarith)
      linarith
  -- Riemann part
  have hR0 : 0 ≤ R Y := by
    rw [R]; exact div_nonneg (Finset.sum_nonneg (fun k _ => psi_nonneg _)) hY0.le
  have hR1 : R Y ≤ 1 / 4 := by
    rw [R, div_le_iff₀ hY0]
    calc ∑ k ∈ Finset.range (⌈Y⌉₊ - 1), psiInv ((k + 1) / Y)
        ≤ ∑ k ∈ Finset.range (⌈Y⌉₊ - 1), (1 / 4 : ℝ) :=
          Finset.sum_le_sum (fun k _ => psi_le _)
      _ = ((⌈Y⌉₊ : ℝ) - 1) / 4 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcast]; ring
      _ ≤ 1 / 4 * Y := by linarith
  rw [U_decomp Y hY0, abs_le]
  constructor <;> linarith

end GS
