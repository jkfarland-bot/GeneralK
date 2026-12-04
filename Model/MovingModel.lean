module

public import Model.MovingDlat
public import Model.One

@[expose] public section

/-!
# The centered one-pole model for moving collisions

Rescaling the three tent endpoints gives the model asymptotic at every fixed
position, including the two window endpoints and positions outside the window.
-/

open Filter Topology Real
namespace MS

/-- The centered moving lattice discrepancy. -/
noncomputable def movingJ0 (θ t : ℝ) : ℝ := movingDlat θ t - collisionWeight θ

/-- The logarithmic term contributed by the rescaled tent endpoints. -/
noncomputable def collisionScaleLog (θ : ℝ) : ℝ :=
  |θ - 1| * Real.log |θ - 1| / 2 + |θ + 1| * Real.log |θ + 1| / 2 -
    |θ| * Real.log |θ|

@[simp] theorem movingJ0_zero (t : ℝ) : movingJ0 0 t = J0 t := by
  simp [movingJ0, J0, HypT.Dlat]

@[simp] theorem collisionScaleLog_zero : collisionScaleLog 0 = 0 := by
  simp [collisionScaleLog]

theorem movingJ0_eq {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    movingJ0 θ t =
      |θ - 1| * J0 (t / |θ - 1|) / 2 +
      |θ + 1| * J0 (t / |θ + 1|) / 2 -
      |θ| * J0 (t / |θ|) := by
  rw [movingJ0, movingDlat_eq ht, ← collisionWeight_abs_identity]
  simp only [J0, HypT.Dlat, add_zero]
  ring

/-- A summand of the one-pole model rescaled by one tent endpoint. -/
noncomputable def movingScaleSummand (f : ℕ → ℝ) (b X : ℝ) (q : ℕ) : ℝ :=
  b * (f q * J0 (q / (X * b)))

private theorem summable_movingScaleSummand (g f : ℕ → ℝ)
    (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d)
    (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q)
    {X b : ℝ} (hX : 0 < X) (hb : 0 ≤ b) : Summable (movingScaleSummand f b X) := by
  rcases hb.eq_or_lt with rfl | hb
  · have hzero : movingScaleSummand f 0 X = fun _ => 0 := by
      funext q
      simp [movingScaleSummand]
    rw [hzero]
    exact summable_zero
  exact (summable_modelSum_one g hg f hf (mul_pos hX hb)).mul_left b

private theorem movingSummand_eq (g f : ℕ → ℝ)
    (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q) {X : ℝ} (hX : 0 < X)
    (θ : ℝ) (q : ℕ) :
    f q * movingJ0 θ (q / X) =
      movingScaleSummand f |θ - 1| X q / 2 + movingScaleSummand f |θ + 1| X q / 2 -
        movingScaleSummand f |θ| X q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hzero : f 0 = 0 := by rw [hf]; simp
    simp [movingScaleSummand, hzero]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [movingJ0_eq (div_pos hqR hX), movingScaleSummand, movingScaleSummand, movingScaleSummand]
  simp only [div_div]
  ring

/-- The moving one-pole model is absolutely convergent at every positive scale. -/
theorem summable_movingModel_one (g f : ℕ → ℝ)
    (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d)
    (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q)
    {X : ℝ} (hX : 0 < X) (θ : ℝ) :
    Summable fun q : ℕ => f q * movingJ0 θ (q / X) := by
  simp_rw [movingSummand_eq g f hf hX θ]
  have h₁ := (summable_movingScaleSummand g f hg hf hX (abs_nonneg (θ - 1))).div_const 2
  have h₂ := (summable_movingScaleSummand g f hg hf hX (abs_nonneg (θ + 1))).div_const 2
  exact (h₁.add h₂).sub (summable_movingScaleSummand g f hg hf hX (abs_nonneg θ))

/-- The centered moving sum splits into three scaled one-pole sums. -/
theorem movingModel_eq (g f : ℕ → ℝ)
    (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d)
    (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q)
    {X : ℝ} (hX : 0 < X) (θ : ℝ) :
    (∑' q : ℕ, f q * movingJ0 θ (q / X)) =
      (∑' q : ℕ, movingScaleSummand f |θ - 1| X q) / 2 +
      (∑' q : ℕ, movingScaleSummand f |θ + 1| X q) / 2 -
      (∑' q : ℕ, movingScaleSummand f |θ| X q) := by
  simp_rw [movingSummand_eq g f hf hX θ]
  have h₁ := (summable_movingScaleSummand g f hg hf hX (abs_nonneg (θ - 1))).div_const 2
  have h₂ := (summable_movingScaleSummand g f hg hf hX (abs_nonneg (θ + 1))).div_const 2
  rw [(h₁.add h₂).tsum_sub (summable_movingScaleSummand g f hg hf hX (abs_nonneg θ)),
    h₁.tsum_add h₂, tsum_div_const, tsum_div_const]

/-- The one-pole error after the logarithm of the endpoint scale is separated. -/
noncomputable def movingScaleError (g f : ℕ → ℝ) (b X : ℝ) : ℝ :=
  (∑' q : ℕ, movingScaleSummand f b X q) + b *
    ((∑' d : ℕ, g d / d) *
        (Real.log X + eulerMascheroniConstant + Real.log (2 * π) - 1 + Real.log b) -
      ∑' d : ℕ, g d * Real.log d / d)

private theorem tendsto_movingScaleError (g f : ℕ → ℝ)
    (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d)
    (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q)
    {b : ℝ} (hb : 0 ≤ b) : Tendsto (movingScaleError g f b) atTop (𝓝 0) := by
  rcases hb.eq_or_lt with rfl | hb
  · have hzero : movingScaleError g f 0 = fun _ => 0 := by
      funext X
      simp [movingScaleError, movingScaleSummand]
    rw [hzero]
    exact tendsto_const_nhds
  have hscale : Tendsto (fun X : ℝ => X * b) atTop atTop := by
    refine tendsto_atTop.2 (fun y => ?_)
    filter_upwards [eventually_ge_atTop (y / b)] with X hX
    exact (div_le_iff₀ hb).1 hX
  have h := ((modelSum_one g hg f hf).comp hscale).const_mul b
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hX0 : 0 < X := by linarith
  simp only [Function.comp_apply, movingScaleError, movingScaleSummand, tsum_mul_left,
    Real.log_mul hX0.ne' hb.ne']
  ring

/-- The one-pole asymptotic at a fixed moving-phase position.

The logarithmic coefficient is the tent weight of the collision. The finite
term also records the logarithms of the three scaling factors.
-/
theorem movingModel_one (g f : ℕ → ℝ)
    (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d)
    (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q) (θ : ℝ) :
    Tendsto (fun X : ℝ => (∑' q : ℕ, f q * movingJ0 θ (q / X)) +
      collisionWeight θ * ((∑' d : ℕ, g d / d) *
        (Real.log X + eulerMascheroniConstant + Real.log (2 * π) - 1) -
          ∑' d : ℕ, g d * Real.log d / d) +
      (∑' d : ℕ, g d / d) * collisionScaleLog θ) atTop (𝓝 0) := by
  have h₁ := (tendsto_movingScaleError g f hg hf (abs_nonneg (θ - 1))).div_const 2
  have h₂ := (tendsto_movingScaleError g f hg hf (abs_nonneg (θ + 1))).div_const 2
  have h := (h₁.add h₂).sub (tendsto_movingScaleError g f hg hf (abs_nonneg θ))
  simp only [zero_div, add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hX0 : 0 < X := by linarith
  rw [movingModel_eq g f hg hf hX0, ← collisionWeight_abs_identity]
  unfold movingScaleError collisionScaleLog
  ring

/-- On or outside the edge of the window, the moving model has a finite limit. -/
theorem movingModel_one_tendsto_outside (g f : ℕ → ℝ)
    (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d)
    (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q) {θ : ℝ} (hθ : 1 ≤ |θ|) :
    Tendsto (fun X : ℝ => ∑' q : ℕ, f q * movingJ0 θ (q / X)) atTop
      (𝓝 (-(∑' d : ℕ, g d / d) * collisionScaleLog θ)) := by
  have hw : collisionWeight θ = 0 := by
    exact max_eq_left (sub_nonpos.mpr hθ)
  have h := (movingModel_one g f hg hf θ).sub_const
    ((∑' d : ℕ, g d / d) * collisionScaleLog θ)
  simpa only [hw, zero_mul, add_zero, add_sub_cancel_right, zero_sub, neg_mul] using h

end MS
