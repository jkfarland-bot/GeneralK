module

public import Model.One
public import Model.LogSum

@[expose] public section

open Filter Topology Real
namespace MS

/-- `W(Y) = ∑_{n ≥ 1} V(Y/n)/n = ∑_q τ(q)/q · J₀(q/Y)` (the `j = 2` model sum with `g = δ`). -/
noncomputable def W (Y : ℝ) : ℝ := ∑' n : ℕ, 1 / (n:ℝ) * V (Y / n)

lemma termW_tail {Y : ℝ} (hY : 0 < Y) {m : ℕ} (hm : Y ≤ m) :
    1 / (m:ℝ) * V (Y / m) = -(π ^ 2 / 6) * Y * (1 / (m:ℝ) ^ 2) := by
  have hm' : 0 < (m:ℝ) := lt_of_lt_of_le hY hm
  rw [V_of_le_one (by positivity) ((div_le_one hm').2 hm)]; field_simp

lemma hasSum_W_tail {Y : ℝ} (hY : 0 < Y) :
    HasSum (fun k : ℕ => 1 / ((k + ⌈Y⌉₊ : ℕ) : ℝ) * V (Y / ((k + ⌈Y⌉₊ : ℕ) : ℝ)))
      (-(π ^ 2 / 6) * Y * GS.zTail ⌈Y⌉₊) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) ⌈Y⌉₊).2 hasSum_zeta_two
  have h2 := h.mul_left (-(π ^ 2 / 6) * Y)
  convert h2 using 1
  · funext k
    exact termW_tail hY (by push_cast; have := Nat.le_ceil Y; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  · rfl

lemma summable_W {Y : ℝ} (hY : 0 < Y) : Summable (fun n : ℕ => 1 / (n:ℝ) * V (Y / n)) :=
  (summable_nat_add_iff ⌈Y⌉₊).1 (hasSum_W_tail hY).summable

lemma W_of_le_one {Y : ℝ} (hY : 0 < Y) (hY1 : Y ≤ 1) : W Y = -(π ^ 2 / 6) ^ 2 * Y := by
  have : ∀ n : ℕ, 1 / (n:ℝ) * V (Y / n) = -(π ^ 2 / 6) * Y * (1 / (n:ℝ) ^ 2) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    exact termW_tail hY (by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                            linarith)
  rw [W, tsum_congr this, tsum_mul_left, hasSum_zeta_two.tsum_eq]; ring

/-- Harmonic piece. -/
noncomputable def Hs (Y : ℝ) : ℝ := ∑ n ∈ Finset.range ⌈Y⌉₊, 1 / (n:ℝ)
/-- Log piece. -/
noncomputable def Ls (Y : ℝ) : ℝ := ∑ n ∈ Finset.range ⌈Y⌉₊, Real.log n / n
/-- Remainder piece. -/
noncomputable def Rs (Y : ℝ) : ℝ := ∑ n ∈ Finset.range ⌈Y⌉₊, 1 / (n:ℝ) * GS.rU (Y / n)
/-- Tail piece. -/
noncomputable def Tl (Y : ℝ) : ℝ := -(π ^ 2 / 6) * Y * GS.zTail ⌈Y⌉₊

lemma W_eq_pieces {Y : ℝ} (hY : 0 < Y) :
    W Y = (GS.c0 - Real.log Y) * Hs Y + Ls Y + Rs Y + Tl Y := by
  rw [W, ← (summable_W hY).sum_add_tsum_nat_add ⌈Y⌉₊, (hasSum_W_tail hY).tsum_eq, Hs, Ls, Rs, Tl,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [V_eq_rU (by positivity), Real.log_div hY.ne' hn'.ne']
  field_simp; ring

lemma Hs_eq {Y : ℝ} (hY : 0 < Y) : Hs Y = (harmonic (⌈Y⌉₊ - 1) : ℝ) := by
  have hM : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp [hY])
  rw [Hs, harmonic_eq_sum_Icc]; push_cast
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [Nat.cast_zero, div_zero, zero_add]
  have : Finset.Icc 1 (⌈Y⌉₊ - 1) = Finset.Ico 1 ⌈Y⌉₊ := by ext; simp; omega
  rw [this]; simp

lemma ceil_sub_one_lt {Y : ℝ} (hY : 0 < Y) : ((⌈Y⌉₊ - 1 : ℕ) : ℝ) < Y := by
  have hM : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp [hY])
  rw [Nat.cast_sub hM]; have := Nat.ceil_lt_add_one hY.le; push_cast; linarith

lemma Hs_bounds {Y : ℝ} (hY : 1 ≤ Y) : Real.log Y ≤ Hs Y ∧ Hs Y ≤ 1 + Real.log Y := by
  have hY0 : 0 < Y := by linarith
  have hM : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp [hY0])
  rw [Hs_eq hY0]
  constructor
  · have := log_add_one_le_harmonic (⌈Y⌉₊ - 1)
    rw [Nat.sub_add_cancel hM] at this
    exact (Real.log_le_log hY0 (Nat.le_ceil Y)).trans this
  · refine (harmonic_le_one_add_log _).trans ?_
    have hlt := ceil_sub_one_lt hY0
    rcases Nat.eq_zero_or_pos (⌈Y⌉₊ - 1) with h0 | hpos
    · rw [h0]; simp; exact Real.log_nonneg hY
    · have : (0:ℝ) < ((⌈Y⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hpos
      linarith [Real.log_le_log this hlt.le]

lemma tendsto_Hs : Tendsto (fun Y => Hs Y - Real.log Y) atTop (𝓝 eulerMascheroniConstant) := by
  refine GS.tendsto_harmonic_ceil.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Y hY
  rw [Hs_eq hY]

/-- `D = ∑ |dl|`. -/
noncomputable def Dl : ℝ := ∑' i, |dl i|

lemma Ls_bound {Y : ℝ} (hY : 1 ≤ Y) : |Ls Y - Real.log Y ^ 2 / 2| ≤ Dl + 1 := by
  have hY0 : 0 < Y := by linarith
  have h1 := abs_sum_log_sub_le ⌈Y⌉₊
  have hM : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp [hY0])
  set x : ℝ := (⌈Y⌉₊ : ℝ) - 1 with hx
  have hxlt : x < Y := by have := Nat.ceil_lt_add_one hY0.le; rw [hx]; linarith
  have hxge : Y - 1 ≤ x := by have := Nat.le_ceil Y; rw [hx]; linarith
  have h2 : |Real.log x ^ 2 / 2 - Real.log Y ^ 2 / 2| ≤ 1 := by
    have hlY := Real.log_nonneg hY
    rcases le_or_gt Y 2 with hY2 | hY2
    · -- x is 0 or 1, so log x = 0
      have hx01 : Real.log x = 0 := by
        have hc : ⌈Y⌉₊ ≤ 2 := Nat.ceil_le.2 (by simpa using hY2)
        interval_cases h : ⌈Y⌉₊ <;> simp [hx] at hM ⊢ <;> norm_num
      rw [hx01]
      have : Real.log Y ≤ Real.log 2 := Real.log_le_log hY0 hY2
      have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      rw [abs_le]; constructor <;> nlinarith
    · have hx1 : 1 < x := by linarith
      have hx0 : 0 < x := by linarith
      have hlx := Real.log_nonneg hx1.le
      have hle : Real.log x ≤ Real.log Y := Real.log_le_log hx0 hxlt.le
      have hdiff : Real.log Y - Real.log x ≤ 1 / (Y - 1) := by
        rw [← Real.log_div hY0.ne' hx0.ne']
        have := Real.log_le_sub_one_of_pos (show 0 < Y / x by positivity)
        have : Y / x - 1 ≤ 1 / (Y - 1) := by
          rw [div_sub_one hx0.ne', div_le_div_iff₀ hx0 (by linarith)]; nlinarith
        linarith
      have hlogY : Real.log Y ≤ Y - 1 := Real.log_le_sub_one_of_pos hY0
      have hprod : (Real.log Y - Real.log x) * (Real.log Y + Real.log x) ≤ 2 := by
        have h1' : (Real.log Y - Real.log x) * (Y - 1) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hdiff (by linarith : (0:ℝ) ≤ Y - 1)
          rwa [one_div, inv_mul_cancel₀ (by linarith)] at this
        nlinarith
      rw [abs_le]; constructor <;> nlinarith
  calc |Ls Y - Real.log Y ^ 2 / 2|
      = |(∑ n ∈ Finset.range ⌈Y⌉₊, Real.log n / n - Real.log x ^ 2 / 2)
          + (Real.log x ^ 2 / 2 - Real.log Y ^ 2 / 2)| := by rw [Ls]; ring_nf
    _ ≤ Dl + 1 := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- `K = 3 + |c₀|` bounds `|rU|` on `[1, ∞)`. -/
lemma abs_rU_le_K {y : ℝ} (hy : 1 ≤ y) : |GS.rU y| ≤ 3 + |GS.c0| := by
  have := GS.abs_U_sub_le hy
  rw [GS.rU]
  calc |GS.U y - π ^ 2 / 6 * y + Real.log y - GS.c0|
      ≤ |GS.U y - π ^ 2 / 6 * y + Real.log y| + |GS.c0| := abs_sub _ _
    _ ≤ 3 + |GS.c0| := by linarith

lemma abs_term_Rs_le {Y : ℝ} (hY : 0 < Y) {n : ℕ} (hn : n ∈ Finset.range ⌈Y⌉₊) :
    |1 / (n:ℝ) * GS.rU (Y / n)| ≤ (3 + |GS.c0|) * (1 / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hnY : (n:ℝ) < Y := by
    have h1 : n ≤ ⌈Y⌉₊ - 1 := by have := Finset.mem_range.1 hn; omega
    exact lt_of_le_of_lt (by exact_mod_cast h1) (ceil_sub_one_lt hY)
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / n), mul_comm]
  gcongr
  exact abs_rU_le_K ((one_le_div hn').2 hnY.le)

lemma Rs_bound {Y : ℝ} (hY : 1 ≤ Y) : |Rs Y| ≤ (3 + |GS.c0|) * (1 + Real.log Y) := by
  have hY0 : 0 < Y := by linarith
  calc |Rs Y| ≤ ∑ n ∈ Finset.range ⌈Y⌉₊, |1 / (n:ℝ) * GS.rU (Y / n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range ⌈Y⌉₊, (3 + |GS.c0|) * (1 / n) :=
        Finset.sum_le_sum (fun n hn => abs_term_Rs_le hY0 hn)
    _ = (3 + |GS.c0|) * Hs Y := by rw [Hs, Finset.mul_sum]
    _ ≤ (3 + |GS.c0|) * (1 + Real.log Y) := by gcongr; exact (Hs_bounds hY).2

/-- The Cesàro step: `Rs(Y) = o(log Y)`. -/
lemma tendsto_Rs : Tendsto (fun Y => Rs Y / Real.log Y) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K := 3 + |GS.c0| with hK
  have hK0 : 0 < K := by positivity
  set e := ε / 4 with he
  have he0 : 0 < e := by positivity
  obtain ⟨y1, hy1⟩ := Filter.eventually_atTop.1
    ((GS.tendsto_rU).eventually (Metric.closedBall_mem_nhds (0:ℝ) he0))
  set y0 := max y1 2 with hy0
  have hy02 : 2 ≤ y0 := le_max_right _ _
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (1:ℝ), hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (2 * K * y0 / e)] with Y hY hl1 hl2
  have hY0 : 0 < Y := by linarith
  have hlpos : 0 < Real.log Y := by linarith
  -- per-term bound
  have hterm : ∀ n ∈ Finset.range ⌈Y⌉₊,
      |1 / (n:ℝ) * GS.rU (Y / n)| ≤ e * (1 / n) + K * y0 / Y := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp; positivity
    have hn' : (0:ℝ) < n := by exact_mod_cast hn0
    rcases le_or_gt y0 (Y / n) with hbig | hsmall
    · have := hy1 (Y / n) ((le_max_left _ _).trans hbig)
      rw [dist_zero_right, Real.norm_eq_abs] at this
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / n)]
      have : 1 / (n:ℝ) * |GS.rU (Y / n)| ≤ e * (1 / n) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right this (by positivity)
      have : 0 ≤ K * y0 / Y := by positivity
      linarith
    · have h1 := abs_term_Rs_le hY0 hn
      have h2 : 1 / (n:ℝ) ≤ y0 / Y := by
        rw [div_lt_iff₀ hn'] at hsmall
        rw [div_le_div_iff₀ hn' hY0]; linarith
      have : K * (1 / n) ≤ K * y0 / Y := by rw [mul_div_assoc]; gcongr
      have : 0 ≤ e * (1 / (n:ℝ)) := by positivity
      linarith
  have hcard : ((⌈Y⌉₊ : ℕ) : ℝ) ≤ 2 * Y := by have := Nat.ceil_lt_add_one hY0.le; linarith
  have hsum : |Rs Y| ≤ e * (1 + Real.log Y) + 2 * K * y0 := by
    calc |Rs Y| ≤ ∑ n ∈ Finset.range ⌈Y⌉₊, |1 / (n:ℝ) * GS.rU (Y / n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range ⌈Y⌉₊, (e * (1 / n) + K * y0 / Y) := Finset.sum_le_sum hterm
      _ = e * Hs Y + ⌈Y⌉₊ * (K * y0 / Y) := by
          rw [Finset.sum_add_distrib, Hs, Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ e * (1 + Real.log Y) + 2 * K * y0 := by
          have h1 : e * Hs Y ≤ e * (1 + Real.log Y) := by gcongr; exact (Hs_bounds hY).2
          have h2 : (⌈Y⌉₊ : ℝ) * (K * y0 / Y) ≤ 2 * K * y0 := by
            have hKy : 0 ≤ K * y0 := by positivity
            rw [mul_div_assoc', div_le_iff₀ hY0]; nlinarith [mul_le_mul_of_nonneg_right hcard hKy]
          linarith
  have h2Ky : 2 * K * y0 ≤ e * Real.log Y := by
    rw [div_le_iff₀ he0] at hl2; linarith
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hlpos, div_lt_iff₀ hlpos]
  have h3 : e * (1 + Real.log Y) ≤ 2 * e * Real.log Y := by nlinarith
  have h4 : |Rs Y| ≤ 3 * e * Real.log Y := by linarith
  have h5 : 3 * e * Real.log Y < ε * Real.log Y := by rw [he]; nlinarith
  linarith

lemma Tl_bound {Y : ℝ} (hY : 1 ≤ Y) : |Tl Y| ≤ 4 := by
  have hY0 : 0 < Y := by linarith
  have hM : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp [hY0])
  have hz0 : 0 ≤ GS.zTail ⌈Y⌉₊ := le_trans (by positivity) (GS.zTail_lower _ hM)
  have hYz : Y * GS.zTail ⌈Y⌉₊ ≤ 2 := by
    rcases Nat.lt_or_ge ⌈Y⌉₊ 2 with h | h
    · have h1 : ⌈Y⌉₊ = 1 := by omega
      have hY1 : Y ≤ 1 := by have := Nat.le_ceil Y; rw [h1] at this; simpa using this
      have hYe : Y = 1 := le_antisymm hY1 hY
      rw [h1, hYe, GS.zTail]; simp; exact GS.zeta_two_le
    · have hup := GS.zTail_upper _ h
      have h2 : (2:ℝ) ≤ ⌈Y⌉₊ := by exact_mod_cast h
      have hYc : Y ≤ ⌈Y⌉₊ := Nat.le_ceil Y
      have : Y * GS.zTail ⌈Y⌉₊ ≤ Y * (1 / ((⌈Y⌉₊ : ℝ) - 1)) := by gcongr
      have : Y * (1 / ((⌈Y⌉₊ : ℝ) - 1)) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
      linarith
  rw [Tl, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < π ^ 2 / 6),
    abs_of_pos hY0, abs_of_nonneg hz0]
  have := GS.zeta_two_le
  have : 0 ≤ Y * GS.zTail ⌈Y⌉₊ := by positivity
  nlinarith [Real.pi_pos]

/-- The `j = 2` coefficient `a = c₀ - γ = 1 - 2γ - log 2π`. -/
noncomputable def aW : ℝ := GS.c0 - eulerMascheroniConstant

/-- Remainder of `W(Y) = -½ log² Y + a log Y + ρ(Y)`. -/
noncomputable def ρW (Y : ℝ) : ℝ := W Y + Real.log Y ^ 2 / 2 - aW * Real.log Y

lemma ρW_eq {Y : ℝ} (hY : 0 < Y) : ρW Y = (GS.c0 - Real.log Y) * (Hs Y - Real.log Y - eulerMascheroniConstant)
    + GS.c0 * eulerMascheroniConstant + (Ls Y - Real.log Y ^ 2 / 2) + Rs Y + Tl Y := by
  rw [ρW, W_eq_pieces hY, aW]; ring

/-- The constant in `|ρ(Y)| ≤ Cρ (1 + log Y)`. -/
noncomputable def Cρ : ℝ := 2 * |GS.c0| + Dl + (3 + |GS.c0|) + 6

lemma abs_ρW_le {Y : ℝ} (hY : 1 ≤ Y) : |ρW Y| ≤ Cρ * (1 + Real.log Y) := by
  have hY0 : 0 < Y := by linarith
  have hl := Real.log_nonneg hY
  have hH := Hs_bounds hY
  have hγ1 := Real.one_half_lt_eulerMascheroniConstant
  have hγ2 := Real.eulerMascheroniConstant_lt_two_thirds
  have hHg : |Hs Y - Real.log Y - eulerMascheroniConstant| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hH.1, hH.2]
  have h1 : |(GS.c0 - Real.log Y) * (Hs Y - Real.log Y - eulerMascheroniConstant)| ≤ |GS.c0| + Real.log Y := by
    rw [abs_mul]
    have : |GS.c0 - Real.log Y| ≤ |GS.c0| + Real.log Y := by
      have := abs_sub GS.c0 (Real.log Y); rwa [abs_of_nonneg hl] at this
    calc |GS.c0 - Real.log Y| * |Hs Y - Real.log Y - eulerMascheroniConstant|
        ≤ (|GS.c0| + Real.log Y) * 1 := mul_le_mul this hHg (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have h2 : |GS.c0 * eulerMascheroniConstant| ≤ |GS.c0| := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < eulerMascheroniConstant)]
    nlinarith [abs_nonneg GS.c0]
  have h3 := Ls_bound hY
  have h4 := Rs_bound hY
  have h5 := Tl_bound hY
  have hD : 0 ≤ Dl := tsum_nonneg (fun _ => abs_nonneg _)
  rw [ρW_eq hY0]
  have htri : |(GS.c0 - Real.log Y) * (Hs Y - Real.log Y - eulerMascheroniConstant)
      + GS.c0 * eulerMascheroniConstant + (Ls Y - Real.log Y ^ 2 / 2) + Rs Y + Tl Y|
      ≤ |(GS.c0 - Real.log Y) * (Hs Y - Real.log Y - eulerMascheroniConstant)|
        + |GS.c0 * eulerMascheroniConstant| + |Ls Y - Real.log Y ^ 2 / 2| + |Rs Y| + |Tl Y| := by
    refine (abs_add_le _ _).trans ?_; gcongr
    refine (abs_add_le _ _).trans ?_; gcongr
    refine (abs_add_le _ _).trans ?_; gcongr
    exact abs_add_le _ _
  refine htri.trans ?_
  rw [Cρ]
  nlinarith [abs_nonneg GS.c0]

lemma tendsto_ρW : Tendsto (fun Y => ρW Y / Real.log Y) atTop (𝓝 0) := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  -- bounded part over log
  have hB : Tendsto (fun Y => (GS.c0 * eulerMascheroniConstant + (Ls Y - Real.log Y ^ 2 / 2) + Tl Y)
      / Real.log Y) atTop (𝓝 0) := by
    set B := |GS.c0 * eulerMascheroniConstant| + (Dl + 1) + 4
    have hb : Tendsto (fun Y => B / Real.log Y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (1:ℝ), hlog.eventually_gt_atTop 0] with Y hY hl
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hl]
    gcongr
    refine (abs_add_le _ _).trans ?_
    have := Tl_bound hY
    have := Ls_bound hY
    have := abs_add_le (GS.c0 * eulerMascheroniConstant) (Ls Y - Real.log Y ^ 2 / 2)
    linarith
  have hA : Tendsto (fun Y => (GS.c0 / Real.log Y - 1) * (Hs Y - Real.log Y - eulerMascheroniConstant))
      atTop (𝓝 ((0 - 1) * 0)) := by
    refine ((tendsto_const_nhds.div_atTop hlog).sub tendsto_const_nhds).mul ?_
    simpa using tendsto_Hs.sub_const eulerMascheroniConstant
  rw [show ((0:ℝ) - 1) * 0 = 0 by ring] at hA
  have := (hA.add hB).add tendsto_Rs
  rw [add_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ), hlog.eventually_gt_atTop 0] with Y hY hl
  rw [ρW_eq (by linarith)]
  field_simp
  ring

end MS
