module

public import GS.Reduce
public import GS.Log

@[expose] public section

open Filter Topology Real
namespace GS

noncomputable def c0 : ℝ := 1 - eulerMascheroniConstant - Real.log (2 * π)

/-- Remainder in the asymptotic of `U`. -/
noncomputable def rU (Y : ℝ) : ℝ := U Y - π ^ 2 / 6 * Y + Real.log Y - c0

lemma tendsto_rU : Tendsto rU atTop (𝓝 0) := by
  have := tendsto_U.sub_const c0
  rw [show 1 - eulerMascheroniConstant - Real.log (2 * π) - c0 = 0 by rw [c0]; ring] at this
  exact this

lemma zeta_two_le : π ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- Domination: `|r(H/2d)| ≤ K (1 + log d)` for `H ≥ 1`, `d ≥ 1`. -/
lemma abs_rU_le {H : ℝ} (hH : 1 ≤ H) {d : ℕ} (hd : 1 ≤ d) :
    |rU (H / (2 * d))| ≤ (5 + |c0|) * (1 + Real.log d) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd'
  set Y := H / (2 * d) with hYdef
  have hY : 0 < Y := by positivity
  have hK : (3 + |c0|) + Real.log d ≤ (5 + |c0|) * (1 + Real.log d) := by
    nlinarith [abs_nonneg c0]
  refine le_trans ?_ hK
  rcases le_or_gt 1 Y with h1 | h1
  · have := abs_U_sub_le h1
    rw [rU]
    calc |U Y - π ^ 2 / 6 * Y + Real.log Y - c0| ≤ |U Y - π ^ 2 / 6 * Y + Real.log Y| + |c0| :=
          abs_sub _ _
      _ ≤ 3 + |c0| + Real.log d := by linarith
  · rw [rU, U_of_le_one h1.le, zero_sub]
    have hlogY : |Real.log Y| ≤ 1 + Real.log d := by
      rw [abs_of_neg (Real.log_neg hY h1)]
      have : 1 / Y ≤ 2 * d := by
        rw [hYdef, one_div_div, div_le_iff₀ (by linarith)]; nlinarith
      have h2 := Real.log_le_log (by positivity) this
      rw [Real.log_mul (by norm_num) (by linarith), one_div, Real.log_inv] at h2
      have : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      linarith
    have hz : |-(π ^ 2 / 6 * Y)| ≤ 2 := by
      rw [abs_neg, abs_of_pos (by positivity)]
      nlinarith [zeta_two_le, Real.pi_pos]
    calc |-(π ^ 2 / 6 * Y) + Real.log Y - c0| ≤ |-(π ^ 2 / 6 * Y)| + |Real.log Y| + |c0| := by
          have := abs_add_le (-(π ^ 2 / 6 * Y)) (Real.log Y)
          have := abs_sub (-(π ^ 2 / 6 * Y) + Real.log Y) c0
          linarith
      _ ≤ 3 + |c0| + Real.log d := by linarith

/-- The dominating sequence. -/
noncomputable def bnd (d : ℕ) : ℝ := (5 + |c0|) * (|hfun d| * (1 + Real.log d))

lemma summable_bnd : Summable bnd := summable_abs_hfun_log.mul_left _

lemma abs_term_le {H : ℝ} (hH : 1 ≤ H) (d : ℕ) : |hfun d * rU (H / (2 * d))| ≤ bnd d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [bnd]
  rw [abs_mul, bnd]
  have := abs_rU_le hH hd
  calc |hfun d| * |rU (H / (2 * d))| ≤ |hfun d| * ((5 + |c0|) * (1 + Real.log d)) :=
        mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = (5 + |c0|) * (|hfun d| * (1 + Real.log d)) := by ring

/-- The remainder sum. -/
noncomputable def Rsum (H : ℝ) : ℝ := ∑' d, hfun d * rU (H / (2 * d))

lemma summable_term {H : ℝ} (hH : 1 ≤ H) : Summable (fun d : ℕ => hfun d * rU (H / (2 * d))) :=
  Summable.of_norm_bounded summable_bnd (fun d => by rw [Real.norm_eq_abs]; exact abs_term_le hH d)

lemma tendsto_Rsum : Tendsto (fun H : ℕ => Rsum H) atTop (𝓝 0) := by
  have := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℕ))
    (f := fun (H : ℕ) (d : ℕ) => hfun d * rU ((H:ℝ) / (2 * d))) (g := fun _ => (0:ℝ))
    summable_bnd (fun d => ?_) ?_
  · simpa [Rsum] using this
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (0:ℝ) < 2 * d := by positivity
    have h1 : Tendsto (fun H : ℕ => (H:ℝ) / (2 * d)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const hd'
    have := (tendsto_rU.comp h1).const_mul (hfun d)
    rw [mul_zero] at this
    exact this
  · filter_upwards [eventually_ge_atTop 1] with H hH d
    rw [Real.norm_eq_abs]
    exact abs_term_le (by exact_mod_cast hH) d

/-- Pointwise splitting of `h(d) U(H/2d)`. -/
lemma term_split {H : ℝ} (hH : 0 < H) (d : ℕ) :
    hfun d * U (H / (2 * d)) = π ^ 2 / 6 * (H / 2) * (hfun d / d)
      + (c0 + Real.log 2 - Real.log H) * hfun d + hfun d * Real.log d
      + hfun d * rU (H / (2 * d)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hlog : Real.log (H / (2 * d)) = Real.log H - Real.log 2 - Real.log d := by
    rw [Real.log_div hH.ne' (by positivity), Real.log_mul (by norm_num) hd'.ne']; ring
  rw [rU, hlog]
  field_simp
  ring

theorem fejerSum_add_log_eq {H : ℕ} (hH : 1 ≤ H) :
    fejerSum H + Real.log H = 1 + c0 + 2 * twinPrimeConstant * Rsum H := by
  have hH0 : 0 < H := hH
  have hHr : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hHpos : (0:ℝ) < H := by linarith
  rw [fejerSum_eq hH0]
  have hfin : ∑ d ∈ Finset.range H, hfun d * U ((H:ℝ) / (2 * d))
      = ∑' d, hfun d * U ((H:ℝ) / (2 * d)) := by
    refine (tsum_eq_sum (fun d hd => ?_)).symm
    have hdH : H ≤ d := by simpa using hd
    have hdr : (H:ℝ) ≤ d := by exact_mod_cast hdH
    have hd0 : (0:ℝ) < d := by linarith
    rw [U_of_le_one, mul_zero]
    rw [div_le_one (by positivity)]; linarith
  have s1 : Summable (fun d : ℕ => hfun d / d) := by
    refine Summable.of_norm_bounded summable_abs_hfun (fun d => ?_)
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact div_le_self (abs_nonneg _) (by exact_mod_cast hd)
  have s3 : Summable (fun d : ℕ => hfun d * Real.log d) := by
    refine Summable.of_norm_bounded summable_abs_hfun_log (fun d => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    rw [abs_of_nonneg (Real.log_nonneg this)]
    nlinarith [abs_nonneg (hfun d)]
  have s4 := summable_term hHr
  rw [hfin, tsum_congr (term_split hHpos),
    ((s1.mul_left _).add (summable_hfun.mul_left _)).add s3 |>.tsum_add s4,
    ((s1.mul_left _).add (summable_hfun.mul_left _)).tsum_add s3,
    (s1.mul_left _).tsum_add (summable_hfun.mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_hfun_log]
  have hC := twinPrimeConstant_pos.ne'
  have hA0 := tsum_hfun
  have hA1 := tsum_hfun_div
  rw [← Rsum] at *
  set A0 := ∑' d, hfun d
  set A1 := ∑' d : ℕ, hfun d / d
  have e1 : 2 * twinPrimeConstant * (π ^ 2 / 6 * (H / 2) * A1) = H := by
    have : A1 * (π ^ 2 / 6) * twinPrimeConstant = 1 := by rw [hA1]; field_simp
    linear_combination (H:ℝ) * this
  have e2 : 2 * twinPrimeConstant * A0 = 1 := by rw [hA0]; field_simp
  linear_combination e1 + (c0 + Real.log 2 - Real.log H - Real.log 2) * e2

/-- **Main theorem** (Goldston 1992; Montgomery–Soundararajan 2004, k = 2). -/
theorem fejerSum_add_log_tendsto :
    Tendsto (fun H : ℕ => fejerSum H + Real.log H) atTop
      (𝓝 (2 - Real.eulerMascheroniConstant - Real.log (2 * π))) := by
  have := (tendsto_Rsum.const_mul (2 * twinPrimeConstant)).const_add (1 + c0)
  rw [mul_zero, add_zero, show 1 + c0 = 2 - eulerMascheroniConstant - Real.log (2 * π) by
    rw [c0]; ring] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with H hH
  rw [fejerSum_add_log_eq hH]
  simp [c0]; ring

end GS
