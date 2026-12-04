module

public import GS.M1
public import GS.Riemann

@[expose] public section

open Filter Topology Real MeasureTheory Set
namespace GS

/-- `ψ(x) = {x}(1 - {x})`. -/
noncomputable def psi (x : ℝ) : ℝ := Int.fract x * (1 - Int.fract x)

lemma continuous_psi : Continuous psi := by
  have : ContinuousOn (fun t : ℝ => t * (1 - t)) (Icc 0 1) := by fun_prop
  exact this.comp_fract'' (by norm_num)

lemma psi_nonneg (x : ℝ) : 0 ≤ psi x :=
  mul_nonneg (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

lemma psi_le (x : ℝ) : psi x ≤ 1 / 4 := by
  unfold psi; nlinarith [sq_nonneg (Int.fract x - 1 / 2)]

lemma abs_psi_le (x : ℝ) : |psi x| ≤ 1 / 4 := by
  rw [abs_of_nonneg (psi_nonneg x)]; exact psi_le x

lemma psi_eq_of_mem {n : ℤ} {x : ℝ} (h1 : (n : ℝ) ≤ x) (h2 : x ≤ n + 1) :
    psi x = (x - n) * (n + 1 - x) := by
  rcases h2.lt_or_eq with h2 | h2
  · have : Int.fract x = x - n := by
      rw [Int.fract_eq_iff]; refine ⟨by linarith, by linarith, n, by ring⟩
    unfold psi; rw [this]; ring
  · subst h2
    have : Int.fract ((n : ℝ) + 1) = 0 := by exact_mod_cast Int.fract_intCast (n + 1)
    unfold psi; rw [this]; ring

/-- The Riemann-sum integrand `u ↦ ψ(1/u)`. -/
noncomputable def psiInv (u : ℝ) : ℝ := psi (1 / u)

lemma continuousOn_psiInv : ContinuousOn psiInv (Ioc 0 1) :=
  continuous_psi.comp_continuousOn
    (continuousOn_const.div continuousOn_id (fun _ hu => (ne_of_gt hu.1)))

lemma abs_psiInv_le (u : ℝ) : |psiInv u| ≤ 1 / 4 := abs_psi_le _

/-- One piece: `∫_{1/(n+1)}^{1/n} ψ(1/u) du = (2n+1) log(1+1/n) - 2`. -/
lemma integral_piece (n : ℕ) (hn : 0 < n) :
    ∫ u in (1 / ((n:ℝ) + 1))..(1 / n), psiInv u
      = (2 * (n:ℝ) + 1) * Real.log (1 + 1 / n) - 2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
  have hab : 1 / ((n:ℝ) + 1) ≤ 1 / n := one_div_le_one_div_of_le hn' (by linarith)
  have hpos : ∀ u ∈ uIcc (1 / ((n:ℝ) + 1)) (1 / n), 0 < u := by
    intro u hu; rw [uIcc_of_le hab] at hu; linarith [hu.1]
  have hcongr : ∀ u ∈ uIcc (1 / ((n:ℝ) + 1)) (1 / n),
      psiInv u = -(u ^ 2)⁻¹ + (2 * n + 1) * u⁻¹ - n * (n + 1) := by
    intro u hu
    have hu0 := hpos u hu
    rw [uIcc_of_le hab] at hu
    have h1 : (n:ℝ) ≤ 1 / u := by
      rw [le_div_iff₀ hu0]; have := hu.2; rw [le_div_iff₀ hn'] at this; linarith
    have h2 : 1 / u ≤ (n:ℝ) + 1 := by
      rw [div_le_iff₀ hu0]; have := hu.1; rw [div_le_iff₀ (by linarith)] at this; linarith
    unfold psiInv
    rw [psi_eq_of_mem (n := (n:ℤ)) (by exact_mod_cast h1) (by exact_mod_cast h2)]
    push_cast; field_simp; ring
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ u ∈ uIcc (1 / ((n:ℝ) + 1)) (1 / n),
      HasDerivAt (fun u => u⁻¹ + (2 * n + 1) * Real.log u - n * (n + 1) * u)
        (-(u ^ 2)⁻¹ + (2 * n + 1) * u⁻¹ - n * (n + 1)) u := by
    intro u hu
    have hu0 := (hpos u hu).ne'
    have := ((hasDerivAt_inv hu0).add ((Real.hasDerivAt_log hu0).const_mul (2 * (n:ℝ) + 1))).sub
      ((hasDerivAt_id u).const_mul ((n:ℝ) * (n + 1)))
    convert this using 1
    · ext y; simp
    · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · have e1 : Real.log (1 / (n:ℝ)) - Real.log (1 / ((n:ℝ) + 1)) = Real.log (1 + 1 / n) := by
      rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
    have e2 : (2 * (n:ℝ) + 1) * Real.log (1 / n) - (2 * n + 1) * Real.log (1 / ((n:ℝ) + 1))
        = (2 * n + 1) * Real.log (1 + 1 / n) := by rw [← mul_sub, e1]
    have key : ∀ L1 L2 : ℝ, ((1 / (n:ℝ))⁻¹ + (2 * n + 1) * L1 - n * (n + 1) * (1 / n))
        - ((1 / ((n:ℝ) + 1))⁻¹ + (2 * n + 1) * L2 - n * (n + 1) * (1 / ((n:ℝ) + 1)))
        = ((2 * n + 1) * L1 - (2 * n + 1) * L2) - 2 := by
      intro L1 L2; field_simp; ring
    rw [key, e2]
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
    · exact (continuousOn_pow 2).inv₀ (fun u hu => pow_ne_zero 2 (hpos u hu).ne') |>.neg
    · exact continuousOn_const.mul (continuousOn_inv₀.mono (fun u hu => (hpos u hu).ne'))

lemma intervalIntegrable_psiInv {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable psiInv volume a b :=
  intervalIntegrable_of_bdd continuousOn_psiInv abs_psiInv_le ha hab hb

lemma integral_from_inv (m : ℕ) :
    ∫ u in (1 / ((m:ℝ) + 1))..1, psiInv u
      = ∑ k ∈ Finset.range m, ((2 * ((k:ℝ) + 1) + 1) * Real.log (1 + 1 / ((k:ℝ) + 1)) - 2) := by
  have hint : ∀ k < m, IntervalIntegrable psiInv volume (1 / (((k:ℕ):ℝ) + 1)) (1 / (((k+1:ℕ):ℝ) + 1)) := by
    intro k _
    refine (intervalIntegrable_psiInv (by positivity) ?_ ?_).symm
    · push_cast; exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · push_cast; rw [div_le_one (by positivity)]; linarith
  have := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => 1 / ((k:ℝ) + 1)) (f := psiInv) (μ := volume) (n := m) hint
  simp only [Nat.cast_zero, zero_add, div_one] at this
  rw [intervalIntegral.integral_symm, ← this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [intervalIntegral.integral_symm, neg_neg]
  have := integral_piece (k + 1) (Nat.succ_pos k)
  push_cast at this ⊢
  exact this

lemma partial_sum_eq (m : ℕ) :
    ∑ k ∈ Finset.range m, ((2 * ((k:ℝ) + 1) + 1) * Real.log (1 + 1 / ((k:ℝ) + 1)) - 2)
      = (2 * (((m + 1 : ℕ) : ℝ)) + 1) * Real.log ((m + 1 : ℕ) : ℝ)
        - 2 * Real.log ((m + 1).factorial) - 2 * (((m + 1 : ℕ) : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ (m + 1)]
    have h1 : (0:ℝ) < m + 1 := by positivity
    have hl : Real.log (1 + 1 / ((m:ℝ) + 1)) = Real.log ((m:ℝ) + 2) - Real.log ((m:ℝ) + 1) := by
      rw [← Real.log_div (by positivity) h1.ne']; congr 1; field_simp; ring
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), hl]
    ring_nf

/-- `∫_0^1 ψ(1/u) du = 2 - log 2π`. -/
theorem integral_psiInv : ∫ u in (0:ℝ)..1, psiInv u = 2 - Real.log (2 * π) := by
  have hS : Tendsto (fun m : ℕ => ∫ u in (1 / ((m:ℝ) + 1))..1, psiInv u) atTop
      (𝓝 (2 - Real.log (2 * π))) := by
    have := m1_tendsto.comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun m => ?_)
    simp only [Function.comp_apply]
    rw [integral_from_inv, partial_sum_eq]
  have hI : Tendsto (fun m : ℕ => ∫ u in (1 / ((m:ℝ) + 1))..1, psiInv u) atTop
      (𝓝 (∫ u in (0:ℝ)..1, psiInv u)) := by
    have hsplit : ∀ m : ℕ, ∫ u in (0:ℝ)..1, psiInv u
        = (∫ u in (0:ℝ)..(1 / ((m:ℝ) + 1)), psiInv u) + ∫ u in (1 / ((m:ℝ) + 1))..1, psiInv u :=
      fun m => (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_psiInv le_rfl (by positivity) (by rw [div_le_one (by positivity)]; linarith))
        (intervalIntegrable_psiInv (by positivity) (by rw [div_le_one (by positivity)]; linarith) le_rfl)).symm
    have hsmall : Tendsto (fun m : ℕ => ∫ u in (0:ℝ)..(1 / ((m:ℝ) + 1)), psiInv u) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
        ((tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 4) |>.trans (by simp))
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1 / ((m:ℝ) + 1))
        (f := psiInv) (C := 1 / 4) (fun u _ => by simpa [Real.norm_eq_abs] using abs_psiInv_le u)
      simpa [abs_of_nonneg (show (0:ℝ) ≤ 1 / ((m:ℝ) + 1) by positivity),
        abs_of_pos (show (0:ℝ) < (m:ℝ) + 1 by positivity)] using this
    have := hsmall.const_sub (∫ u in (0:ℝ)..1, psiInv u)
    rw [sub_zero] at this
    exact this.congr (fun m => by rw [hsplit m]; ring)
  exact tendsto_nhds_unique hI hS

end GS
