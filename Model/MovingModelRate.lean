module

public import Model.MovingModel
public import Model.OnePoleRate
public import Model.Masses

@[expose] public section

/-!
# Uniform error for the moving one-pole model

An absolute quarter moment of the convolution coefficient bounds the error
uniformly in the position of the collision, including the window endpoints.
-/

open Real

namespace MS

private noncomputable def rateConstant : ℝ := 10 + 2 * |GS.c0|

private lemma rateConstant_nonneg : 0 ≤ rateConstant := by
  unfold rateConstant
  positivity

private lemma abs_rU_le_quarter {Y : ℝ} (hY : 0 < Y) :
    |GS.rU Y| ≤ rateConstant * Y ^ (-(1 / 4) : ℝ) := by
  rcases le_or_gt 4 Y with hlarge | hlarge
  · have hp : Y ^ (-(1 / 2) : ℝ) ≤ Y ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc
      _ ≤ 7 / Real.sqrt Y := GS.abs_rU_le_sqrt hlarge
      _ = 7 * Y ^ (-(1 / 2) : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hY.le, div_eq_mul_inv]
      _ ≤ rateConstant * Y ^ (-(1 / 4) : ℝ) := by
        have hK : (7 : ℝ) ≤ rateConstant := by
          unfold rateConstant
          linarith [abs_nonneg GS.c0]
        exact mul_le_mul hK hp (Real.rpow_nonneg hY.le _) rateConstant_nonneg
  rcases le_or_gt 1 Y with hmid | hsmall
  · have hp : Y ^ (1 / 4 : ℝ) ≤ 2 := calc
      _ ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hmid (by norm_num)
      _ = Real.sqrt Y := Real.sqrt_eq_rpow Y |>.symm
      _ ≤ 2 := by nlinarith [Real.sq_sqrt hY.le, Real.sqrt_nonneg Y]
    have hinv : 1 / 2 ≤ Y ^ (-(1 / 4) : ℝ) := by
      rw [Real.rpow_neg hY.le, ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hY _) hp
    calc
      |GS.rU Y| ≤ 3 + |GS.c0| := by
        unfold GS.rU
        exact (abs_sub _ _).trans (add_le_add (GS.abs_U_sub_le hmid) le_rfl)
      _ ≤ rateConstant * (1 / 2) := by unfold rateConstant; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv rateConstant_nonneg
  have hp : 1 ≤ Y ^ (-(1 / 4) : ℝ) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hY hsmall.le
      (by norm_num : -(1 / 4 : ℝ) ≤ 0)
  have hlog : |Real.log Y| ≤ 4 * Y ^ (-(1 / 4) : ℝ) := by
    rw [abs_of_nonpos (Real.log_nonpos hY.le hsmall.le), ← Real.log_inv]
    have h := Real.log_le_rpow_div (inv_nonneg.mpr hY.le) (show 0 < (1 / 4 : ℝ) by norm_num)
    rw [Real.inv_rpow hY.le, ← Real.rpow_neg hY.le] at h
    linarith
  have hpi : (π : ℝ) ^ 2 / 6 * Y ≤ 3 := by
    have hπ : (π : ℝ) ^ 2 / 6 ≤ 3 := by
      nlinarith [Real.pi_pos, Real.pi_lt_d2]
    simpa using mul_le_mul hπ hsmall.le hY.le (by norm_num : (0 : ℝ) ≤ 3)
  rw [GS.rU, GS.U_of_le_one hsmall.le, zero_sub]
  calc
    _ ≤ |-(π ^ 2 / 6 * Y)| + |Real.log Y| + |GS.c0| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 3 + 4 * Y ^ (-(1 / 4) : ℝ) + |GS.c0| := by
      rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ π ^ 2 / 6 * Y)]
      exact add_le_add (add_le_add hpi hlog) le_rfl
    _ ≤ rateConstant * Y ^ (-(1 / 4) : ℝ) := by
      unfold rateConstant
      nlinarith [abs_nonneg GS.c0, mul_nonneg (abs_nonneg GS.c0) (sub_nonneg.mpr hp)]

private lemma logMoment_of_quarterMoment (g : ℕ → ℝ)
    (hg : Summable fun d : ℕ => |g d| * (d : ℝ) ^ (1 / 4 : ℝ) / d) :
    Summable fun d : ℕ => |g d| * (1 + Real.log d) / d := by
  refine (hg.mul_left 5).of_nonneg_of_le (fun d => ?_) (fun d => ?_)
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_nonneg (mul_nonneg (abs_nonneg _) (by linarith [Real.log_nonneg hd₁])) (by positivity)
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hpow : 1 ≤ (d : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hd₁ (by norm_num)
    have hlog := Real.log_le_rpow_div hd'.le (show 0 < (1 / 4 : ℝ) by norm_num)
    have hb : 1 + Real.log d ≤ 5 * (d : ℝ) ^ (1 / 4 : ℝ) := by linarith
    calc
      _ ≤ |g d| * (5 * (d : ℝ) ^ (1 / 4 : ℝ)) / d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hd'.le
      _ = _ := by ring

private noncomputable def onePoleError (g f : ℕ → ℝ) (X : ℝ) : ℝ :=
  (∑' q : ℕ, f q * J0 (q / X)) +
    (∑' d : ℕ, g d / d) * (Real.log X + eulerMascheroniConstant + Real.log (2 * π) - 1) -
      ∑' d : ℕ, g d * Real.log d / d

private lemma abs_onePoleError_le (g f : ℕ → ℝ)
    (hg : Summable fun d : ℕ => |g d| * (d : ℝ) ^ (1 / 4 : ℝ) / d)
    (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q)
    {X : ℝ} (hX : 0 < X) :
    |onePoleError g f X| ≤ rateConstant * X ^ (-(1 / 4) : ℝ) *
      ∑' d : ℕ, |g d| * (d : ℝ) ^ (1 / 4 : ℝ) / d := by
  have hbound (d : ℕ) : |g d / d * GS.rU (X / d)| ≤
      (rateConstant * X ^ (-(1 / 4) : ℝ)) * (|g d| * (d : ℝ) ^ (1 / 4 : ℝ) / d) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hscale : (X / d) ^ (-(1 / 4) : ℝ) = X ^ (-(1 / 4) : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.div_rpow hX.le hd'.le, div_eq_mul_inv, ← Real.rpow_neg hd'.le, neg_neg]
    rw [abs_mul, abs_div, abs_of_pos hd']
    calc
      _ ≤ |g d| / d * (rateConstant * (X / d) ^ (-(1 / 4) : ℝ)) :=
        mul_le_mul_of_nonneg_left (abs_rU_le_quarter (div_pos hX hd')) (by positivity)
      _ = _ := by rw [hscale]; ring
  have hmajorant := hg.mul_left (rateConstant * X ^ (-(1 / 4) : ℝ))
  have hsR : Summable (fun d : ℕ => g d / d * GS.rU (X / d)) :=
    Summable.of_norm_bounded hmajorant (fun d => by simpa only [Real.norm_eq_abs] using hbound d)
  have hgLog := logMoment_of_quarterMoment g hg
  have hsE : Summable (fun d : ℕ => g d / d) :=
    Summable.of_norm_bounded hgLog (fun d => by rw [Real.norm_eq_abs]; exact le_a g d)
  have hsL : Summable (fun d : ℕ => g d * Real.log d / d) :=
    Summable.of_norm_bounded hgLog (fun d => by rw [Real.norm_eq_abs]; exact le_a_log g d)
  have herror : onePoleError g f X = ∑' d : ℕ, g d / d * GS.rU (X / d) := by
    rw [onePoleError, modelSum_eq_V g hgLog f hf hX]
    have hsplit (d : ℕ) : g d / d * V (X / d) =
        (GS.c0 - Real.log X) * (g d / d) + g d * Real.log d / d + g d / d * GS.rU (X / d) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      rw [V_eq_rU (div_pos hX hd'), Real.log_div hX.ne' hd'.ne']
      ring
    simp_rw [hsplit]
    rw [(hsE.mul_left _).add hsL |>.tsum_add hsR, (hsE.mul_left _).tsum_add hsL,
      tsum_mul_left, GS.c0]
    ring
  have hsAbs : Summable (fun d : ℕ => |g d / d * GS.rU (X / d)|) := by
    simpa only [Real.norm_eq_abs] using hsR.norm
  rw [herror]
  calc
    _ ≤ ∑' d : ℕ, |g d / d * GS.rU (X / d)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsR.norm
    _ ≤ ∑' d : ℕ, (rateConstant * X ^ (-(1 / 4) : ℝ)) *
        (|g d| * (d : ℝ) ^ (1 / 4 : ℝ) / d) := hsAbs.tsum_le_tsum hbound hmajorant
    _ = _ := tsum_mul_left

private lemma abs_movingScaleError_le (g f : ℕ → ℝ)
    (hg : Summable fun d : ℕ => |g d| * (d : ℝ) ^ (1 / 4 : ℝ) / d)
    (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q)
    {b X : ℝ} (hb : 0 ≤ b) (hX : 0 < X) :
    |movingScaleError g f b X| ≤ rateConstant * X ^ (-(1 / 4) : ℝ) *
      (∑' d : ℕ, |g d| * (d : ℝ) ^ (1 / 4 : ℝ) / d) * b ^ (3 / 4 : ℝ) := by
  rcases hb.eq_or_lt with rfl | hb
  · simp [movingScaleError, movingScaleSummand, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
  have hscale : movingScaleError g f b X = b * onePoleError g f (X * b) := by
    simp only [movingScaleError, movingScaleSummand, tsum_mul_left, onePoleError,
      Real.log_mul hX.ne' hb.ne']
    ring
  have hpow : b * b ^ (-(1 / 4) : ℝ) = b ^ (3 / 4 : ℝ) := calc
    _ = b ^ (1 : ℝ) * b ^ (-(1 / 4) : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hb]; norm_num
  rw [hscale, abs_mul, abs_of_pos hb]
  calc
    _ ≤ b * (rateConstant * (X * b) ^ (-(1 / 4) : ℝ) *
        ∑' d : ℕ, |g d| * (d : ℝ) ^ (1 / 4 : ℝ) / d) :=
      mul_le_mul_of_nonneg_left (abs_onePoleError_le g f hg hf (mul_pos hX hb)) hb.le
    _ = _ := by rw [Real.mul_rpow hX.le hb.le, ← hpow]; ring

/-- The centered moving model has a uniform quantitative one-pole error. -/
theorem movingModel_one_error_bound (g f : ℕ → ℝ)
    (hg : Summable fun d : ℕ => |g d| * (d : ℝ) ^ (1 / 4 : ℝ) / d)
    (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q)
    {X : ℝ} (hX : 0 < X) (θ : ℝ) :
    |(∑' q : ℕ, f q * movingJ0 θ (q / X)) +
      collisionWeight θ * ((∑' d : ℕ, g d / d) *
        (Real.log X + eulerMascheroniConstant + Real.log (2 * π) - 1) -
          ∑' d : ℕ, g d * Real.log d / d) +
      (∑' d : ℕ, g d / d) * collisionScaleLog θ| ≤
      2 * (10 + 2 * |GS.c0|) * X ^ (-(1 / 4) : ℝ) *
        (∑' d : ℕ, |g d| * (d : ℝ) ^ (1 / 4 : ℝ) / d) * (1 + |θ|) ^ (3 / 4 : ℝ) := by
  have hsplit : (∑' q : ℕ, f q * movingJ0 θ (q / X)) +
      collisionWeight θ * ((∑' d : ℕ, g d / d) *
        (Real.log X + eulerMascheroniConstant + Real.log (2 * π) - 1) -
          ∑' d : ℕ, g d * Real.log d / d) +
      (∑' d : ℕ, g d / d) * collisionScaleLog θ =
      movingScaleError g f |θ - 1| X / 2 + movingScaleError g f |θ + 1| X / 2 -
        movingScaleError g f |θ| X := by
    rw [movingModel_eq g f (logMoment_of_quarterMoment g hg) hf hX θ,
      ← collisionWeight_abs_identity]
    unfold movingScaleError collisionScaleLog
    ring
  let A := rateConstant * X ^ (-(1 / 4) : ℝ) *
    ∑' d : ℕ, |g d| * (d : ℝ) ^ (1 / 4 : ℝ) / d
  have hA : 0 ≤ A := by
    refine mul_nonneg (mul_nonneg rateConstant_nonneg (Real.rpow_nonneg hX.le _)) ?_
    exact tsum_nonneg fun _ => by positivity
  have hscaled {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 + |θ|) :
      |movingScaleError g f b X| ≤ A * (1 + |θ|) ^ (3 / 4 : ℝ) :=
    (abs_movingScaleError_le g f hg hf hb hX).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hb' (by norm_num)) hA)
  have hminus : |θ - 1| ≤ 1 + |θ| := by simpa [add_comm] using abs_sub θ 1
  have hplus : |θ + 1| ≤ 1 + |θ| := by simpa [add_comm] using abs_add_le θ 1
  have hθ : |θ| ≤ 1 + |θ| := by linarith
  rw [hsplit]
  calc
    _ ≤ |movingScaleError g f |θ - 1| X| / 2 + |movingScaleError g f |θ + 1| X| / 2 +
        |movingScaleError g f |θ| X| := by
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans_eq ?_) le_rfl)
      simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ A * (1 + |θ|) ^ (3 / 4 : ℝ) / 2 + A * (1 + |θ|) ^ (3 / 4 : ℝ) / 2 +
        A * (1 + |θ|) ^ (3 / 4 : ℝ) :=
      add_le_add (add_le_add
        (div_le_div_of_nonneg_right (hscaled (abs_nonneg _) hminus) (by norm_num))
        (div_le_div_of_nonneg_right (hscaled (abs_nonneg _) hplus) (by norm_num)))
        (hscaled (abs_nonneg _) hθ)
    _ = _ := by unfold A rateConstant; ring

/-- The uniform estimate in the normalization of Dirichlet convolution by (1/n). -/
theorem movingModel_one_error_bound_convolution (e : ArithmeticFunction ℝ)
    (he : Summable fun d : ℕ => |e d| * (d : ℝ) ^ (1 / 4 : ℝ))
    {X : ℝ} (hX : 0 < X) (θ : ℝ) :
    |(∑' q : ℕ, (sζ * e) q * movingJ0 θ (q / X)) +
      collisionWeight θ * ((∑' d : ℕ, e d) *
        (Real.log X + eulerMascheroniConstant + Real.log (2 * π) - 1) -
          ∑' d : ℕ, e d * Real.log d) +
      (∑' d : ℕ, e d) * collisionScaleLog θ| ≤
      2 * (10 + 2 * |GS.c0|) * X ^ (-(1 / 4) : ℝ) *
        (∑' d : ℕ, |e d| * (d : ℝ) ^ (1 / 4 : ℝ)) * (1 + |θ|) ^ (3 / 4 : ℝ) := by
  let g (d : ℕ) : ℝ := (d : ℝ) * e d
  have hcoeff (d : ℕ) : g d / d = e d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [g]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    dsimp [g]
    field_simp
  have hmoment (d : ℕ) :
      |g d| * (d : ℝ) ^ (1 / 4 : ℝ) / d = |e d| * (d : ℝ) ^ (1 / 4 : ℝ) := by
    have hdiv := abs_div (g d) (d : ℝ)
    have hdabs : |(d : ℝ)| = d := abs_of_nonneg (Nat.cast_nonneg d)
    rw [hdabs] at hdiv
    rw [mul_div_right_comm, ← hdiv, hcoeff]
  have hconv (q : ℕ) : (sζ * e) q = ∑ d ∈ q.divisors, g d / q := by
    rw [mul_comm sζ e, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b => e a * sζ b)]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hq : 0 < q := Nat.pos_of_ne_zero (Nat.mem_divisors.1 hd).2
    have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos hdvd hq
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd₀.ne'
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [sζ_apply (Nat.div_pos (Nat.le_of_dvd hq hdvd) hd₀), Nat.cast_div hdvd hd']
    dsimp [g]
    field_simp
  have hb := movingModel_one_error_bound g (fun q => (sζ * e) q)
    (by simpa only [hmoment] using he) hconv hX θ
  simpa only [hmoment, mul_div_right_comm (g _) (Real.log _) _, hcoeff] using hb

/-- The pure moving one-pole model for the squarefree weight (v). -/
theorem movingModel_v_error_bound {k : ℤ} (hk : k ≠ 0)
    {X : ℝ} (hX : 0 < X) (θ : ℝ) :
    let e := e1 (fun p => HypT.v p) (6 * k.natAbs)
    |(∑' q : ℕ, gv k q * movingJ0 θ (q / X)) +
      collisionWeight θ * ((∑' d : ℕ, e d) *
        (Real.log X + eulerMascheroniConstant + Real.log (2 * π) - 1) -
          ∑' d : ℕ, e d * Real.log d) +
      (∑' d : ℕ, e d) * collisionScaleLog θ| ≤
      2 * (10 + 2 * |GS.c0|) * X ^ (-(1 / 4) : ℝ) *
        (∑' d : ℕ, |e d| * (d : ℝ) ^ (1 / 4 : ℝ)) * (1 + |θ|) ^ (3 / 4 : ℝ) := by
  have hgv (q : ℕ) : (sζ * e1 (fun p => HypT.v p) (6 * k.natAbs)) q = gv k q := by
    simpa only [pow_one] using (gv_eq k q).symm
  simpa only [hgv] using
    movingModel_one_error_bound_convolution (e1 (fun p => HypT.v p) (6 * k.natAbs))
      (summable_e1_v hk (by norm_num) (by norm_num)) hX θ

end MS
