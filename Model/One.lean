module

public import Model.V
public import Model.Conv

@[expose] public section

open Filter Topology Real
namespace MS

lemma abs_rU_div_le {X : ℝ} (hX : 1 ≤ X) {d : ℕ} (hd : 1 ≤ d) :
    |GS.rU (X / d)| ≤ (5 + |GS.c0|) * (1 + Real.log d) := by
  have := GS.abs_rU_le (H := 2 * X) (by linarith) hd
  rwa [mul_div_mul_left _ _ (two_ne_zero)] at this

lemma V_eq_rU {Y : ℝ} (hY : 0 < Y) : V Y = -Real.log Y + GS.c0 + GS.rU Y := by
  rw [V_eq hY, GS.rU]; ring

/-- The weight `a(d) = |g d| (1 + log d) / d` dominates the pieces. -/
lemma le_a (g : ℕ → ℝ) (d : ℕ) : |g d / d| ≤ |g d| * (1 + Real.log d) / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < d)]
  gcongr
  have := Real.log_nonneg hd'
  nlinarith [abs_nonneg (g d)]

lemma le_a_log (g : ℕ → ℝ) (d : ℕ) : |g d * Real.log d / d| ≤ |g d| * (1 + Real.log d) / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl := Real.log_nonneg hd'
  rw [abs_div, abs_mul, abs_of_nonneg hl, abs_of_pos (by linarith : (0:ℝ) < d)]
  gcongr
  nlinarith [abs_nonneg (g d)]

lemma le_a_sq (g : ℕ → ℝ) (d : ℕ) : |g d| / (d:ℝ) ^ 2 ≤ |g d| * (1 + Real.log d) / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl := Real.log_nonneg hd'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h0 := abs_nonneg (g d)
  have : |g d| * d ≤ |g d| * (1 + Real.log d) * d ^ 2 := by
    have : (d:ℝ) ≤ (1 + Real.log d) * d ^ 2 := by nlinarith
    nlinarith
  linarith

/-- Convolution form of `f = (g/n) ⋆ (1/n)`. -/
lemma f_conv (g f : ℕ → ℝ) (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q) (q : ℕ) :
    f q = ∑ x ∈ q.divisorsAntidiagonal, g x.1 / x.1 * (1 / (x.2 : ℝ)) := by
  rw [hf, Nat.sum_divisorsAntidiagonal (fun a b => g a / a * (1 / (b : ℝ)))]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdq := Nat.dvd_of_mem_divisors hd
  have hq : q ≠ 0 := (Nat.mem_divisors.1 hd).2
  have hd0 : (d:ℝ) ≠ 0 := by
    have : d ≠ 0 := fun h => hq (Nat.eq_zero_of_zero_dvd (h ▸ hdq)); exact_mod_cast this
  rw [Nat.cast_div hdq hd0]
  have : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  field_simp

private lemma summable_onePole_product (g : ℕ → ℝ)
    (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d) {X : ℝ} (hX : 0 < X) :
    Summable (fun p : ℕ × ℕ => g p.1 / p.1 * (1 / (p.2 : ℝ)) * J0 ((p.1 * p.2 : ℕ) / X)) := by
  have hb : Summable (fun p : ℕ × ℕ =>
      (2 * X) * ((|g p.1| * (1 + Real.log p.1) / p.1) * (1 / (p.2 : ℝ) ^ 2))) :=
    ((hg.mul_of_nonneg (Real.summable_one_div_nat_pow.2 one_lt_two)
      (fun d => by positivity) (fun e => by positivity))).mul_left _
  refine Summable.of_norm_bounded hb (fun ⟨d, e⟩ => ?_)
  rw [Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hJ := abs_J0_le_div (t := ((d * e : ℕ) : ℝ) / X) (by positivity)
  rw [div_div_eq_mul_div] at hJ
  simp only
  rw [abs_mul, abs_mul, abs_div, abs_of_pos hd', abs_of_pos (by positivity : (0:ℝ) < 1 / e)]
  calc |g d| / d * (1 / e) * |J0 (((d * e : ℕ) : ℝ) / X)|
      ≤ |g d| / d * (1 / e) * (2 * X / ((d * e : ℕ) : ℝ)) := by gcongr
    _ = (2 * X) * ((|g d| / (d:ℝ) ^ 2) * (1 / (e:ℝ) ^ 2)) := by push_cast; field_simp
    _ ≤ (2 * X) * ((|g d| * (1 + Real.log d) / d) * (1 / (e:ℝ) ^ 2)) := by
        have := le_a_sq g d
        have h2 : (0:ℝ) ≤ 1 / (e:ℝ) ^ 2 := by positivity
        have h3 := mul_le_mul_of_nonneg_right this h2
        nlinarith

/-- The one-pole model sum converges absolutely at every positive scale. -/
theorem summable_modelSum_one (g : ℕ → ℝ)
    (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d)
    (f : ℕ → ℝ) (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q) {X : ℝ} (hX : 0 < X) :
    Summable fun q : ℕ => f q * J0 (q / X) := by
  simp_rw [f_conv g f hf]
  exact summable_conv
    (fun d => g d / d) (fun e => 1 / (e : ℝ)) (fun q => J0 (q / X)) (by simp) (by simp)
    (summable_onePole_product g hg hX)

/-- The `j = 1` model sum equals `∑_d g(d)/d · V(X/d)`. -/
lemma modelSum_eq_V (g : ℕ → ℝ) (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d)
    (f : ℕ → ℝ) (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q) {X : ℝ} (hX : 0 < X) :
    ∑' q : ℕ, f q * J0 (q / X) = ∑' d : ℕ, g d / d * V (X / d) := by
  simp_rw [f_conv g f hf]
  have hs := summable_onePole_product g hg hX
  have := tsum_conv (fun d => g d / d) (fun e => 1 / (e : ℝ)) (fun q => J0 (q / X)) (by simp) (by simp) hs
  rw [this]
  refine tsum_congr (fun d => ?_)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [V]; congr 1
  refine tsum_congr (fun e => ?_)
  congr 2; push_cast; field_simp

/-- **Model sum, one pole**: the one-pole analogue of Merdy's Prop. 3.4 (which treats two poles): if `f = (g/n) ⋆ (1/n)` with
`∑ |g(d)| (1 + log d)/d < ∞`, `E = ∑ g(d)/d` and `L = ∑ g(d) log d / d = -E'(0)`, then
`∑_q f(q) J₀(q/X) = -E (log X + γ + log 2π - 1) + L + o(1)`. -/
theorem modelSum_one (g : ℕ → ℝ) (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d)
    (f : ℕ → ℝ) (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q) :
    Tendsto (fun X : ℝ => ∑' q : ℕ, f q * J0 (q / X)
      + (∑' d : ℕ, g d / d) * (Real.log X + eulerMascheroniConstant + Real.log (2 * π) - 1)
      - ∑' d : ℕ, g d * Real.log d / d) atTop (𝓝 0) := by
  set K := 5 + |GS.c0|
  have hsE : Summable (fun d : ℕ => g d / d) :=
    Summable.of_norm_bounded hg (fun d => by rw [Real.norm_eq_abs]; exact le_a g d)
  have hsL : Summable (fun d : ℕ => g d * Real.log d / d) :=
    Summable.of_norm_bounded hg (fun d => by rw [Real.norm_eq_abs]; exact le_a_log g d)
  have hbound : ∀ X : ℝ, 1 ≤ X → ∀ d : ℕ, ‖g d / d * GS.rU (X / d)‖ ≤ K * (|g d| * (1 + Real.log d) / d) := by
    intro X hX d
    rw [Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    rw [abs_mul]
    have h1 := le_a g d
    have h2 := abs_rU_div_le hX hd
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    calc |g d / d| * |GS.rU (X / d)| ≤ (|g d| / d) * (K * (1 + Real.log d)) := by
          rw [abs_div, abs_of_pos hd']; gcongr
      _ = K * (|g d| * (1 + Real.log d) / d) := by ring
  have hR : Tendsto (fun X : ℝ => ∑' d : ℕ, g d / d * GS.rU (X / d)) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℝ))
      (f := fun (X : ℝ) (d : ℕ) => g d / d * GS.rU (X / d)) (g := fun _ => (0:ℝ))
      (hg.mul_left K) (fun d => ?_) ?_
    · simpa using this
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      have hd' : (0:ℝ) < d := by exact_mod_cast hd
      have := (GS.tendsto_rU.comp (tendsto_id.atTop_div_const hd')).const_mul (g d / d)
      rw [mul_zero] at this; exact this
    · filter_upwards [eventually_ge_atTop 1] with X hX d using hbound X hX d
  refine hR.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hX0 : 0 < X := by linarith
  have hsR : Summable (fun d : ℕ => g d / d * GS.rU (X / d)) :=
    Summable.of_norm_bounded (hg.mul_left K) (hbound X hX)
  rw [modelSum_eq_V g hg f hf hX0]
  have hsplit : ∀ d : ℕ, g d / d * V (X / d)
      = (GS.c0 - Real.log X) * (g d / d) + g d * Real.log d / d + g d / d * GS.rU (X / d) := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    rw [V_eq_rU (by positivity), Real.log_div hX0.ne' hd'.ne']; ring
  simp_rw [hsplit]
  rw [(hsE.mul_left _).add hsL |>.tsum_add hsR, (hsE.mul_left _).tsum_add hsL, tsum_mul_left, GS.c0]
  ring

end MS
