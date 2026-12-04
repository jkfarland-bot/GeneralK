module

public import Model.Two

@[expose] public section

/-!
# Transfer of a finite double-pole remainder

A finite limit of the basic harmonic-convolution remainder propagates through
an arbitrary Dirichlet convolution with finite second logarithmic moment.
-/

open Filter Topology Real
namespace MS

private theorem bounded_ρW_of_tendsto {C : ℝ} (hC : Tendsto ρW atTop (𝓝 C)) :
    ∃ K ≥ 0, ∀ Y ≥ 1, |ρW Y| ≤ K := by
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1
    (hC.eventually (Metric.closedBall_mem_nhds C (by norm_num : (0 : ℝ) < 1)))
  let K := max (1 + |C|) (Cρ * (1 + Real.log (max Y₀ 1)))
  refine ⟨K, (by positivity : 0 ≤ 1 + |C|).trans (le_max_left _ _), ?_⟩
  intro Y hY
  rcases le_or_gt Y₀ Y with hlarge | hsmall
  · have h := hY₀ Y hlarge
    rw [Real.dist_eq] at h
    have htri : |ρW Y| ≤ |ρW Y - C| + |C| := by
      simpa only [sub_add_cancel] using abs_add_le (ρW Y - C) C
    exact (htri.trans (add_le_add_left h _)).trans (le_max_left _ _)
  · refine (abs_ρW_le hY).trans ((mul_le_mul_of_nonneg_left ?_ Cρ_nonneg).trans
      (le_max_right _ _))
    exact add_le_add_right (Real.log_le_log (by linarith) (hsmall.le.trans (le_max_left _ _))) 1

private theorem bound_ρW_at_dilation {K : ℝ} (hK : 0 ≤ K)
    (hρ : ∀ Y ≥ 1, |ρW Y| ≤ K) {X : ℝ} (hX : 1 ≤ X) {d : ℕ} (hd : 1 ≤ d) :
    |ρW (X / d)| ≤ (K + 5 + |aW|) * (1 + Real.log d) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hld : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hsq : (1 : ℝ) ≤ (1 + Real.log d) ^ 2 := by nlinarith
  rcases le_or_gt 1 (X / d) with hY | hY
  · refine (hρ (X / d) hY).trans ?_
    calc K ≤ K + 5 + |aW| := by linarith [abs_nonneg aW]
      _ ≤ (K + 5 + |aW|) * (1 + Real.log d) ^ 2 :=
        le_mul_of_one_le_right (by positivity) hsq
  · have hY0 : 0 < X / d := div_pos (by linarith) hd0
    have hlog := Real.log_div (show X ≠ 0 by linarith) hd0.ne'
    have habsl : |Real.log (X / d)| ≤ Real.log d := by
      rw [abs_of_neg (Real.log_neg hY0 hY), hlog]
      linarith [Real.log_nonneg hX]
    have hWb : |W (X / d)| ≤ 4 := by
      rw [W_of_le_one hY0 hY.le, abs_mul, abs_neg,
        abs_of_nonneg (by positivity), abs_of_pos hY0]
      have hz : (π ^ 2 / 6) ^ 2 ≤ 4 := by
        nlinarith [GS.zeta_two_le, show 0 ≤ π ^ 2 / 6 by positivity]
      calc (π ^ 2 / 6) ^ 2 * (X / d) ≤ (π ^ 2 / 6) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hY.le (by positivity)
        _ ≤ 4 := by simpa only [mul_one]
    have hsqY : Real.log (X / d) ^ 2 ≤ Real.log d ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habsl 2
    have hlin : |aW| * |Real.log (X / d)| ≤ |aW| * Real.log d :=
      mul_le_mul_of_nonneg_left habsl (abs_nonneg _)
    have h₂ := abs_add_le (W (X / d)) (Real.log (X / d) ^ 2 / 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.log (X / d) ^ 2 / 2)] at h₂
    have h₃ := abs_sub (W (X / d) + Real.log (X / d) ^ 2 / 2) (aW * Real.log (X / d))
    rw [abs_mul] at h₃
    calc
      |ρW (X / d)| ≤ 4 + Real.log d ^ 2 / 2 + |aW| * Real.log d := by
        dsimp only [ρW]
        linarith
      _ ≤ (K + 5 + |aW|) * (1 + Real.log d) ^ 2 := by
        have hl₁ : Real.log d ≤ (1 + Real.log d) ^ 2 := by nlinarith
        have hl₂ : Real.log d ^ 2 ≤ (1 + Real.log d) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hl₁ (abs_nonneg aW),
          mul_nonneg hK (sq_nonneg (1 + Real.log d))]

/-- The finite term of a two-pole model, given the finite limit of the basic kernel. -/
theorem modelSum_two_finite_of_remainder {C : ℝ} (hC : Tendsto ρW atTop (𝓝 C))
    (g : ℕ → ℝ) (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) ^ 2 / d)
    (f : ℕ → ℝ) (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d * ((q / d).divisors.card : ℝ) / q) :
    Tendsto (fun X : ℝ => (∑' q : ℕ, f q * J0 (q / X)) +
      (∑' d : ℕ, g d / d) * (Real.log X ^ 2 / 2) -
      ((∑' d : ℕ, g d * Real.log d / d) + aW * (∑' d : ℕ, g d / d)) * Real.log X)
      atTop (𝓝 ((∑' d : ℕ, g d / d) * C +
        ∑' d : ℕ, g d / d * (-(Real.log d ^ 2 / 2) - aW * Real.log d))) := by
  have hg₁ : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun d => ?_) hg
    have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    gcongr
    nlinarith
  have hsE : Summable (fun d : ℕ => g d / d) :=
    Summable.of_norm_bounded hg₁ (fun d => by rw [Real.norm_eq_abs]; exact le_a g d)
  have hsL : Summable (fun d : ℕ => g d * Real.log d / d) :=
    Summable.of_norm_bounded hg₁ (fun d => by rw [Real.norm_eq_abs]; exact le_a_log g d)
  have hsQ : Summable (fun d : ℕ => g d / d * (-(Real.log d ^ 2 / 2) - aW * Real.log d)) := by
    refine Summable.of_norm_bounded (hg.mul_left (1 + |aW|)) (fun d => ?_)
    have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast]
    calc |g d| / d * |-(Real.log d ^ 2 / 2) - aW * Real.log d|
        ≤ |g d| / d * ((1 + |aW|) * (1 + Real.log d) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h₁ := abs_sub (-(Real.log d ^ 2 / 2)) (aW * Real.log d)
          rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.log d ^ 2 / 2),
            abs_of_nonneg hlog] at h₁
          have h₂ : Real.log d ≤ (1 + Real.log d) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h₂ (abs_nonneg aW)]
      _ = _ := by ring
  obtain ⟨K, hK, hρ⟩ := bounded_ρW_of_tendsto hC
  have hbound (X : ℝ) (hX : 1 ≤ X) (d : ℕ) :
      ‖g d / d * ρW (X / d)‖ ≤ (K + 5 + |aW|) * (|g d| * (1 + Real.log d) ^ 2 / d) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast]
    calc |g d| / d * |ρW (X / d)| ≤ |g d| / d * ((K + 5 + |aW|) * (1 + Real.log d) ^ 2) :=
      mul_le_mul_of_nonneg_left (bound_ρW_at_dilation hK hρ hX hd) (by positivity)
      _ = _ := by ring
  have hR : Tendsto (fun X : ℝ => ∑' d : ℕ, g d / d * ρW (X / d)) atTop
      (𝓝 (∑' d : ℕ, g d / d * C)) := by
    refine tendsto_tsum_of_dominated_convergence (hg.mul_left (K + 5 + |aW|)) (fun d => ?_) ?_
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      exact (hC.comp (tendsto_id.atTop_div_const hd')).const_mul (g d / d)
    · filter_upwards [eventually_ge_atTop 1] with X hX d using hbound X hX d
  rw [tsum_mul_right] at hR
  refine (hR.add_const _).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hX0 : 0 < X := by linarith
  have hsR := Summable.of_norm_bounded (hg.mul_left (K + 5 + |aW|)) (hbound X hX)
  rw [modelSum2_eq_W g hg₁ f hf hX]
  have hsplit (d : ℕ) : g d / d * W (X / d) =
      (-(Real.log X ^ 2 / 2)) * (g d / d) +
      Real.log X * (g d * Real.log d / d + aW * (g d / d)) +
      g d / d * (-(Real.log d ^ 2 / 2) - aW * Real.log d) +
      g d / d * ρW (X / d) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [ρW, Real.log_div hX0.ne' hd'.ne']
    ring
  simp_rw [hsplit]
  rw [((((hsE.mul_left _).add ((hsL.add (hsE.mul_left aW)).mul_left _)).add hsQ).tsum_add hsR),
    (((hsE.mul_left _).add ((hsL.add (hsE.mul_left aW)).mul_left _)).tsum_add hsQ),
    ((hsE.mul_left _).tsum_add ((hsL.add (hsE.mul_left aW)).mul_left _)),
    tsum_mul_left, tsum_mul_left, hsL.tsum_add (hsE.mul_left aW), tsum_mul_left]
  ring

end MS
