module

public import GS.M1
public import Model.Shape

@[expose] public section

open Finset Filter MeasureTheory Real Set Topology
open scoped Interval

namespace MS

private noncomputable def cutoffTent (a t : ℝ) : ℝ := max 0 (1 - t * a) / t

private lemma cutoffTent_integrable (a : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (cutoffTent a) volume u v := by
  apply ContinuousOn.intervalIntegrable
  unfold cutoffTent
  refine (show Continuous fun t : ℝ => max 0 (1 - t * a) by fun_prop).continuousOn.div
    continuousOn_id ?_
  intro t ht
  exact ne_of_gt ((lt_min hu hv).trans_le ht.1)

private lemma cutoffTent_integral {a u v : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hua : u ≤ a⁻¹) (hav : a⁻¹ ≤ v) :
    (∫ t in u..v, cutoffTent a t) = Real.log (a⁻¹ / u) - 1 + a * u := by
  have hi : 0 < a⁻¹ := inv_pos.mpr ha
  have hv := hi.trans_le hav
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cutoffTent_integrable a hu hi) (cutoffTent_integrable a hi hv)]
  have hleft : (∫ t in u..a⁻¹, cutoffTent a t) = ∫ t in u..a⁻¹, (t⁻¹ - a) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hua] at ht
    have ht0 := hu.trans_le ht.1
    have hta : t * a ≤ 1 := by
      simpa [ha.ne'] using mul_le_mul_of_nonneg_right ht.2 ha.le
    rw [cutoffTent, max_eq_right (sub_nonneg.mpr hta)]
    field_simp
  have hright : (∫ t in a⁻¹..v, cutoffTent a t) = 0 := by
    calc
      _ = ∫ t in a⁻¹..v, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hav] at ht
        have hta : 1 ≤ t * a := by
          simpa [ha.ne'] using mul_le_mul_of_nonneg_right ht.1 ha.le
        rw [cutoffTent, max_eq_left (sub_nonpos.mpr hta), zero_div]
      _ = 0 := by simp
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume u a⁻¹ :=
    (continuousOn_inv₀.mono fun t ht => by
      rw [uIcc_of_le hua] at ht
      simpa using (hu.trans_le ht.1).ne').intervalIntegrable
  rw [hleft, hright, add_zero, intervalIntegral.integral_sub hinv intervalIntegrable_const,
    integral_inv_of_pos hu hi, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

private lemma cutoffInvIntegral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ t in u..v, (t⁻¹) / t) = u⁻¹ - v⁻¹ := by
  have hzero : (0 : ℝ) ∉ [[u, v]] := fun h => (lt_min hu hv).not_ge h.1
  calc
    _ = ∫ t in u..v, t ^ (-2 : ℤ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 := (lt_min hu hv).trans_le ht.1
      norm_num [zpow_neg, pow_two]
      field_simp [ht0.ne']
    _ = _ := by
      rw [integral_zpow (Or.inr ⟨by norm_num, hzero⟩)]
      norm_num [zpow_neg]
      ring

private lemma cutoffDlat {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hs' : s < 1)
    (N : ℕ) (hN : (N : ℝ)⁻¹ ≤ t) (hN0 : N ≠ 0) :
    HypT.Dlat t s / t =
      (∑ j ∈ range N, (cutoffTent (j + s) t + cutoffTent (j + 1 - s) t)) - (t⁻¹) / t := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hmul : 1 ≤ t * N := (inv_le_iff_one_le_mul₀ hn).1 hN
  have hvanish (j : ℕ) (hj : j ∉ range N) :
      max 0 (1 - t * ((j : ℝ) + s)) = 0 ∧
      max 0 (1 - t * ((j : ℝ) + 1 - s)) = 0 := by
    have hj' : (N : ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_gt (fun h => hj (mem_range.2 h))
    constructor
    · apply max_eq_left
      have ha : t * (N : ℝ) ≤ t * ((j : ℝ) + s) := mul_le_mul_of_nonneg_left (by linarith) ht.le
      linarith
    · apply max_eq_left
      have ha : t * (N : ℝ) ≤ t * ((j : ℝ) + 1 - s) :=
        mul_le_mul_of_nonneg_left (by linarith) ht.le
      linarith
  have hp : HasSum (fun j : ℕ => max 0 (1 - t * |(((j : ℤ) : ℝ)) + s|))
      (∑ j ∈ range N, max 0 (1 - t * ((j : ℝ) + s))) := by
    have he (j : ℕ) : |(((j : ℤ) : ℝ)) + s| = (j : ℝ) + s := by
      push_cast
      exact abs_of_nonneg (by positivity)
    simp_rw [he]
    exact hasSum_sum_of_ne_finset_zero fun j hj => (hvanish j hj).1
  have hm : HasSum (fun j : ℕ => max 0 (1 - t * |(((-((j : ℤ) + 1) : ℤ)) : ℝ) + s|))
      (∑ j ∈ range N, max 0 (1 - t * ((j : ℝ) + 1 - s))) := by
    have he (j : ℕ) : |(((-((j : ℤ) + 1) : ℤ)) : ℝ) + s| = (j : ℝ) + 1 - s := by
      push_cast
      rw [show -((j : ℝ) + 1) + s = -((j : ℝ) + 1 - s) by ring, abs_neg,
        abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])]
    simp_rw [he]
    exact hasSum_sum_of_ne_finset_zero fun j hj => (hvanish j hj).2
  unfold HypT.Dlat
  rw [(HasSum.of_nat_of_neg_add_one
    (f := fun j : ℤ => max 0 (1 - t * |(j : ℝ) + s|)) hp hm).tsum_eq,
    sub_div, add_div, sum_div, sum_div, ← sum_add_distrib, one_div]
  simp only [cutoffTent]

/-- Truncated integral of the shifted lattice discrepancy. The last term is the
remaining endpoint contribution from integrating `-t⁻²`. -/
theorem Dlat_logSine_finite {s B : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hBs : s⁻¹ ≤ B) (hBt : (1 - s)⁻¹ ≤ B) (n : ℕ) :
    (∫ t in ((n + 1 : ℕ) : ℝ)⁻¹..B, HypT.Dlat t s / t) =
      2 * (n + 1 : ℝ) * (Real.log (n + 1) - 1) -
        (∑ j ∈ range (n + 1), (Real.log (j + s) + Real.log (j + 1 - s))) + B⁻¹ := by
  let N := n + 1
  let u := ((N : ℕ) : ℝ)⁻¹
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hu : 0 < u := inv_pos.mpr hN
  have hb : 0 < B := (inv_pos.mpr hs).trans_le hBs
  have huB : u ≤ B := by
    have hsN : s ≤ (N : ℝ) := by
      dsimp [N]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ((inv_le_inv₀ hN hs).2 hsN).trans hBs
  have ht (j : ℕ) (hj : j ∈ range N) :
      u ≤ ((j : ℝ) + s)⁻¹ ∧ u ≤ ((j : ℝ) + 1 - s)⁻¹ := by
    have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (mem_range.1 hj)
    exact ⟨(inv_le_inv₀ hN (by positivity)).2 (by linarith),
      (inv_le_inv₀ hN (by linarith [Nat.cast_nonneg (α := ℝ) j])).2 (by linarith)⟩
  have hnorm (a : ℝ) (ha : 0 < a) : Real.log (a⁻¹ / u) = Real.log N - Real.log a := by
    rw [Real.log_div (inv_ne_zero ha.ne') (inv_ne_zero hN.ne'), Real.log_inv, Real.log_inv]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹ / t) volume u B := by
    apply ContinuousOn.intervalIntegrable
    have hzero (t : ℝ) (ht : t ∈ [[u, B]]) : t ≠ 0 := ne_of_gt ((lt_min hu hb).trans_le ht.1)
    exact (continuousOn_inv₀.mono fun t ht => by simpa using hzero t ht).div continuousOn_id hzero
  have hsum : IntervalIntegrable (fun t : ℝ =>
      ∑ j ∈ range N, (cutoffTent (j + s) t + cutoffTent (j + 1 - s) t)) volume u B := by
    convert (IntervalIntegrable.sum (range N) (fun j _ =>
      (cutoffTent_integrable ((j : ℝ) + s) hu hb).add (cutoffTent_integrable ((j : ℝ) + 1 - s) hu hb))) using 1
    ext t
    simp only [Finset.sum_apply]
  change (∫ t in u..B, HypT.Dlat t s / t) = _
  calc
    _ = ∫ t in u..B,
        (∑ j ∈ range N, (cutoffTent (j + s) t + cutoffTent (j + 1 - s) t)) - t⁻¹ / t := by
      apply intervalIntegral.integral_congr
      intro t hm
      rw [uIcc_of_le huB] at hm
      exact cutoffDlat (hu.trans_le hm.1) hs hs' N hm.1 (by simp [N])
    _ = (∑ j ∈ range N, ((∫ t in u..B, cutoffTent (j + s) t) +
          ∫ t in u..B, cutoffTent (j + 1 - s) t)) - (u⁻¹ - B⁻¹) := by
      rw [intervalIntegral.integral_sub hsum hint, cutoffInvIntegral hu hb,
        intervalIntegral.integral_finsetSum (f := fun (j : ℕ) t =>
          cutoffTent ((j : ℝ) + s) t + cutoffTent ((j : ℝ) + 1 - s) t)]
      · congr 1
        exact sum_congr rfl fun j _ => intervalIntegral.integral_add
          (cutoffTent_integrable _ hu hb) (cutoffTent_integrable _ hu hb)
      · intro j _
        exact (cutoffTent_integrable _ hu hb).add (cutoffTent_integrable _ hu hb)
    _ = _ := by
      have he (j : ℕ) (hj : j ∈ range N) :
          (∫ t in u..B, cutoffTent (j + s) t) + (∫ t in u..B, cutoffTent (j + 1 - s) t) =
          (2 * Real.log N - 2 + ((2 : ℝ) * j + 1) * u) -
            (Real.log (j + s) + Real.log (j + 1 - s)) := by
        have hpos₁ : 0 < (j : ℝ) + s := by positivity
        have hpos₂ : 0 < (j : ℝ) + 1 - s := by linarith [Nat.cast_nonneg (α := ℝ) j]
        have hB₁ : ((j : ℝ) + s)⁻¹ ≤ B :=
          ((inv_le_inv₀ hpos₁ hs).2 (by linarith [Nat.cast_nonneg (α := ℝ) j])).trans hBs
        have hB₂ : ((j : ℝ) + 1 - s)⁻¹ ≤ B :=
          ((inv_le_inv₀ hpos₂ (sub_pos.mpr hs')).2 (by linarith [Nat.cast_nonneg (α := ℝ) j])).trans hBt
        rw [cutoffTent_integral hpos₁ hu (ht j hj).1 hB₁, cutoffTent_integral hpos₂ hu (ht j hj).2 hB₂,
          hnorm _ hpos₁, hnorm _ hpos₂]
        ring
      rw [sum_congr rfl he, sum_sub_distrib]
      have hsum' : (∑ j ∈ range N, (2 * Real.log N - 2 + (2 * (j : ℝ) + 1) * u)) =
          N * (2 * Real.log N - 2 + u) + (2 * u) * (N * (N - 1) / 2) := by
        calc
          _ = ∑ j ∈ range N, ((2 * Real.log N - 2 + u) - (-(2 * u)) * j) :=
            sum_congr rfl fun j _ => by ring
          _ = _ := by rw [sum_lin]; ring
      rw [hsum']
      dsimp [u, N] at *
      push_cast
      field_simp
      ring

private noncomputable def sinePartialProduct (s : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ range n, (1 - s ^ 2 / ((j : ℝ) + 1) ^ 2)

private lemma sineFactor_pos {s : ℝ} (hs : 0 < s) (hs' : s < 1) (j : ℕ) :
    0 < 1 - s ^ 2 / ((j : ℝ) + 1) ^ 2 := by
  have hj : 0 < (j : ℝ) + 1 := by positivity
  rw [sub_pos, div_lt_one (sq_pos_of_pos hj)]
  exact (sq_lt_sq₀ hs.le hj.le).2 (by linarith [Nat.cast_nonneg (α := ℝ) j])

private lemma log_factorial_sum (n : ℕ) :
    (∑ j ∈ range n, Real.log ((j : ℝ) + 1)) = Real.log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero n)]
    push_cast
    ring

private lemma log_shifted_sum {s : ℝ} (hs : 0 < s) (hs' : s < 1) (n : ℕ) :
    (∑ j ∈ range (n + 1), (Real.log (j + s) + Real.log (j + 1 - s))) =
      Real.log s + Real.log (n + 1 - s) +
        2 * Real.log n.factorial + Real.log (sinePartialProduct s n) := by
  have he (j : ℕ) : Real.log ((j : ℝ) + 1 + s) + Real.log ((j : ℝ) + 1 - s) =
      2 * Real.log ((j : ℝ) + 1) + Real.log (1 - s ^ 2 / ((j : ℝ) + 1) ^ 2) := by
    have hj : 0 < (j : ℝ) + 1 := by positivity
    have h₁ : 0 < (j : ℝ) + 1 + s := by positivity
    have h₂ : 0 < (j : ℝ) + 1 - s := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hlog : Real.log (((j : ℝ) + 1) ^ 2) = 2 * Real.log ((j : ℝ) + 1) := by
      simp
    rw [← Real.log_mul h₁.ne' h₂.ne',
      ← hlog, ← Real.log_mul (pow_ne_zero _ hj.ne') (sineFactor_pos hs hs' j).ne']
    congr 1
    field_simp
    ring
  rw [sum_add_distrib, sum_range_succ' (f := fun j : ℕ => Real.log (j + s)),
    sum_range_succ (f := fun j : ℕ => Real.log (j + 1 - s))]
  push_cast
  simp only [zero_add]
  calc
    _ = Real.log s + Real.log (n + 1 - s) +
        ∑ j ∈ range n, (Real.log ((j : ℝ) + 1 + s) + Real.log ((j : ℝ) + 1 - s)) := by
      rw [sum_add_distrib]; ring
    _ = _ := by
      simp_rw [he, sum_add_distrib, ← mul_sum, log_factorial_sum, sinePartialProduct,
        Real.log_prod (fun j _ => (sineFactor_pos hs hs' j).ne')]
      ring

private lemma log_shifted_calculation {s B : ℝ} (hs : 0 < s) (hs' : s < 1) (n : ℕ) :
    2 * (n + 1 : ℝ) * (Real.log (n + 1) - 1) -
      (∑ j ∈ range (n + 1), (Real.log (j + s) + Real.log (j + 1 - s))) + B⁻¹ =
      ((2 * (n + 1 : ℝ) + 1) * Real.log (n + 1) -
        2 * Real.log ((n + 1 : ℕ).factorial) - 2 * ((n + 1 : ℝ) - 1)) -
        2 - Real.log (s * (1 - s / (n + 1)) * sinePartialProduct s n) + B⁻¹ := by
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have hn' : 0 < (n + 1 : ℝ) - s := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsdiv : 0 < 1 - s / (n + 1) := sub_pos.mpr ((div_lt_one hn).2 (by linarith))
  have hprod : 0 < sinePartialProduct s n := prod_pos fun j _ => sineFactor_pos hs hs' j
  have hrewrite : 1 - s / (n + 1) = ((n + 1 : ℝ) - s) / (n + 1) := by field_simp
  have hfac : Real.log ((n + 1 : ℕ).factorial) = Real.log (n + 1) + Real.log n.factorial := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero n)]
    norm_cast
  rw [log_shifted_sum hs hs' n, Real.log_mul (mul_pos hs hsdiv).ne' hprod.ne',
    Real.log_mul hs.ne' hsdiv.ne', hrewrite, Real.log_div hn'.ne' hn.ne', hfac]
  ring

/-- The finite-cutoff lattice integrals converge to the log-sine value plus the
explicit contribution of the fixed upper endpoint. -/
theorem Dlat_logSine_cutoff_tendsto {s B : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hBs : s⁻¹ ≤ B) (hBt : (1 - s)⁻¹ ≤ B) :
    Tendsto (fun n : ℕ => ∫ t in ((n + 1 : ℕ) : ℝ)⁻¹..B, HypT.Dlat t s / t)
      atTop (𝓝 (-Real.log (2 * Real.sin (π * s)) + B⁻¹)) := by
  have hsin : 0 < Real.sin (π * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs)
      (by simpa using mul_lt_mul_of_pos_left hs' Real.pi_pos)
  have heuler : Tendsto (fun n => s * sinePartialProduct s n) atTop
      (𝓝 (Real.sin (π * s) / π)) := by
    refine ((Real.tendsto_euler_sin_prod s).div_const π).congr fun n => ?_
    unfold sinePartialProduct
    field_simp [Real.pi_ne_zero]
  have hn : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hd : Tendsto (fun n : ℕ => 1 - s / (n + 1 : ℝ)) atTop (𝓝 1) := by
    simpa [Nat.cast_add, div_eq_mul_inv] using (hn.const_mul s).const_sub 1
  have hl : Tendsto (fun n : ℕ => Real.log (s * (1 - s / (n + 1 : ℝ)) * sinePartialProduct s n))
      atTop (𝓝 (Real.log (Real.sin (π * s) / π))) := by
    have h := (heuler.mul hd).log (mul_ne_zero (div_pos hsin Real.pi_pos).ne' one_ne_zero)
    simpa only [mul_one, one_mul, mul_assoc, mul_left_comm, mul_comm] using h
  have h := (((GS.m1_tendsto.comp (tendsto_add_atTop_nat 1)).sub_const 2).sub hl).add_const B⁻¹
  have hconst : 2 - Real.log (2 * π) - 2 - Real.log (Real.sin (π * s) / π) + B⁻¹ =
      -Real.log (2 * Real.sin (π * s)) + B⁻¹ := by
    rw [Real.log_div hsin.ne' Real.pi_ne_zero,
      Real.log_mul (by norm_num) Real.pi_ne_zero, Real.log_mul (by norm_num) hsin.ne']
    ring
  rw [← hconst]
  refine h.congr (fun n => ?_)
  rw [Dlat_logSine_finite hs hs' hBs hBt n, log_shifted_calculation hs hs' n]
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]

private lemma cutoffDlat_abs {s t : ℝ} (ht : 0 ≤ t) : |HypT.Dlat t s / t| ≤ 1 / 4 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    simpa [div_eq_mul_inv, mul_comm] using Dlat_abs_le ht s

private lemma cutoffDlat_integrable_bounded (s : ℝ) (B : ℝ) :
    IntegrableOn (fun t : ℝ => HypT.Dlat t s / t) (Ioc 0 B) := by
  have hpsi : Continuous psiP := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [Real.dist_eq] using psiP_lip x y).continuous
  have hinv : ContinuousOn (fun t : ℝ => 1 / t) (Ioc 0 B) :=
    continuousOn_const.div continuousOn_id (fun _ ht => ht.1.ne')
  have hphase : ContinuousOn (fun _ : ℝ => s) (Ioc 0 B) := continuousOn_const
  have hvalue : ContinuousOn (fun _ : ℝ => psiP s) (Ioc 0 B) := continuousOn_const
  have hcont : ContinuousOn (fun t : ℝ => HypT.Dlat t s / t) (Ioc 0 B) := by
    refine (((hpsi.comp_continuousOn (hphase.sub hinv)).div_const 2).add
      ((hpsi.comp_continuousOn (hphase.add hinv)).div_const 2)).sub hvalue |>.congr ?_
    intro t ht
    change HypT.Dlat t s / t = psiP (s - 1 / t) / 2 + psiP (s + 1 / t) / 2 - psiP s
    rw [Dlat_formula ht.1]
    field_simp [ht.1.ne']
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) B)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  refine Integrable.of_bound (hcont.aestronglyMeasurable measurableSet_Ioc) (1 / 4) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs]
  exact cutoffDlat_abs (s := s) ht.1.le

private lemma cutoffDlat_tail {s B : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hB1 : 1 ≤ B) (hBs : s⁻¹ ≤ B) (hBt : (1 - s)⁻¹ ≤ B) :
    IntegrableOn (fun t : ℝ => HypT.Dlat t s / t) (Ioi B) ∧
      (∫ t in Ioi B, HypT.Dlat t s / t) = -B⁻¹ := by
  have he (t : ℝ) (ht : t ∈ Ioi B) : HypT.Dlat t s / t = -(t ^ (-2 : ℝ)) := by
    have ht1 : (1 : ℝ) ≤ t := hB1.trans ht.le
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have hts : 1 ≤ t * s := (inv_le_iff_one_le_mul₀ hs).1 (hBs.trans ht.le)
    have htt : 1 ≤ t * (1 - s) := (inv_le_iff_one_le_mul₀ (sub_pos.mpr hs')).1 (hBt.trans ht.le)
    rw [cutoffDlat ht0 hs hs' 1 (by simpa using ht1) (by decide)]
    simp only [sum_range_one, Nat.cast_zero, zero_add, cutoffTent, max_eq_left (sub_nonpos.mpr hts),
      max_eq_left (sub_nonpos.mpr htt), zero_div, add_zero, zero_sub, Real.rpow_neg ht0.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [ht0.ne']
  have hb : 0 < B := zero_lt_one.trans_le hB1
  have hi := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hb
  constructor
  · exact hi.neg.congr_fun (fun t ht => (he t ht).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi he, integral_neg,
      integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hb]
    norm_num [Real.rpow_neg_one]

/-- **Shifted log-sine integral.** The lattice discrepancy at a phase in `(0,1)`,
integrated against `dt/t`, is `-log (2 sin (πs))`. -/
theorem Dlat_logSine {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (∫ t in Ioi (0 : ℝ), HypT.Dlat t s / t) = -Real.log (2 * Real.sin (π * s)) := by
  let B := max s⁻¹ (1 - s)⁻¹
  let f := fun t : ℝ => HypT.Dlat t s / t
  have hBs : s⁻¹ ≤ B := le_max_left _ _
  have hBt : (1 - s)⁻¹ ≤ B := le_max_right _ _
  have hB1 : 1 ≤ B := by
    have h := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1) hs).2 hs'.le
    exact (by simpa using h : 1 ≤ s⁻¹).trans hBs
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have htail := cutoffDlat_tail hs hs' hB1 hBs hBt
  have hBint : IntegrableOn f (Ioc 0 B) := cutoffDlat_integrable_bounded s B
  have hBi : IntervalIntegrable f volume 0 B :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hB0.le).2 hBint
  have hbig : IntegrableOn f (Ioi 0) :=
    Ioc_union_Ioi_eq_Ioi hB0.le ▸ hBint.union htail.1
  let u := fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹
  have hu : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hu0 (n : ℕ) : 0 < u n := by dsimp [u]; positivity
  have huB (n : ℕ) : u n ≤ B := by
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact ((inv_le_one₀ (zero_lt_one.trans_le hn)).2 hn).trans hB1
  have hint (n : ℕ) : IntervalIntegrable f volume 0 (u n) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hu0 n).le).2
      (hBint.mono_set (Ioc_subset_Ioc_right (huB n)))
  have hint' (n : ℕ) : IntervalIntegrable f volume (u n) B :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (huB n)).2
      (hBint.mono_set (Ioc_subset_Ioc_left (hu0 n).le))
  have hsmall : Tendsto (fun n => ∫ t in 0..u n, f t) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hu.div_const 4)
    have hj : ‖∫ t in 0..u n, f t‖ ≤ (1 / 4) * |u n - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
        rw [uIoc_of_le (hu0 n).le] at ht
        rw [Real.norm_eq_abs]
        exact cutoffDlat_abs (s := s) ht.1.le)
    simpa [abs_of_pos (hu0 n), div_eq_mul_inv, mul_comm] using hj
  have hlim : Tendsto (fun n => ∫ t in u n..B, f t) atTop (𝓝 (∫ t in 0..B, f t)) := by
    have h := hsmall.const_sub (∫ t in 0..B, f t)
    simp only [sub_zero] at h
    refine h.congr fun n => ?_
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint n) (hint' n)]
  have he : (∫ t in 0..B, f t) = -Real.log (2 * Real.sin (π * s)) + B⁻¹ :=
    tendsto_nhds_unique hlim (Dlat_logSine_cutoff_tendsto hs hs' hBs hBt)
  rw [← intervalIntegral.integral_interval_add_Ioi hbig htail.1, he, htail.2]
  ring

/-- The log-sine integral at any nonintegral phase, using the period of the
lattice discrepancy and the absolute value of the sine. -/
theorem Dlat_logAbsSine {s : ℝ} (hs : Int.fract s ≠ 0) :
    (∫ t in Ioi (0 : ℝ), HypT.Dlat t s / t) = -Real.log |2 * Real.sin (π * s)| := by
  have h0 : 0 < Int.fract s := lt_of_le_of_ne (Int.fract_nonneg s) hs.symm
  have h1 : Int.fract s < 1 := Int.fract_lt_one s
  have hsin : 0 < Real.sin (π * Int.fract s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
      (by simpa using mul_lt_mul_of_pos_left h1 Real.pi_pos)
  have harg : π * s = π * Int.fract s + (⌊s⌋ : ℝ) * π := calc
    _ = π * ((⌊s⌋ : ℝ) + Int.fract s) := by rw [Int.floor_add_fract]
    _ = _ := by ring
  have he : |Real.sin (π * s)| = Real.sin (π * Int.fract s) := by
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_of_pos hsin, abs_zpow]
    norm_num
  calc
    _ = ∫ t in Ioi (0 : ℝ), HypT.Dlat t (Int.fract s) / t :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [Dlat_fract t s]
    _ = -Real.log (2 * Real.sin (π * Int.fract s)) := Dlat_logSine h0 h1
    _ = _ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he]

end MS
