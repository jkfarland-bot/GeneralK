module

public import Model.MovingDlat
public import Model.Outer
public import Model.UnitPhaseAverage
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section

/-!
# Integrated unit averages at a moving phase

The unit average retains the logarithmic integral of the fixed phase,
multiplied by the tent weight of the corresponding collision.
-/

open Finset MeasureTheory Set
open scoped ArithmeticFunction.Moebius

namespace MS

/-- The lattice distribution relation with an arbitrary translation. -/
theorem Dlat_dist_translate {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) (s : ℝ) :
    ∑ c ∈ range n, HypT.Dlat t (s + c / n) = HypT.Dlat (t / n) (n * s) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Dlat_formula ht, Dlat_formula (div_pos ht hnR)]
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div]
  have h₁ : ∀ c : ℕ, s + c / (n : ℝ) - 1 / t = (s - 1 / t) + c / n := by
    intro c
    ring
  have h₂ : ∀ c : ℕ, s + c / (n : ℝ) + 1 / t = (s + 1 / t) + c / n := by
    intro c
    ring
  simp only [h₁, h₂]
  rw [psiP_dist hn (s - 1 / t), psiP_dist hn (s + 1 / t), psiP_dist hn s]
  rw [show (n : ℝ) * (s - 1 / t) = n * s - 1 / (t / n) by field_simp [ht.ne', hnR.ne'],
    show (n : ℝ) * (s + 1 / t) = n * s + 1 / (t / n) by field_simp [ht.ne', hnR.ne']]
  field_simp [hnR.ne']
  ring

/-- The translated unit sum is a Möbius combination of translated lattice sums. -/
theorem Dlat_units_translate {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    ∑ c ∈ unitsMod m, HypT.Dlat t (s + c / m) =
      ∑ d ∈ m.divisors, (μ d : ℝ) * HypT.Dlat (t * d / m) (((m : ℝ) / d) * s) := by
  rw [sum_units_moebius hm]
  refine sum_congr rfl (fun d hd => ?_)
  have hdv := (Nat.mem_divisors.mp hd).1
  have hdp := Nat.pos_of_dvd_of_pos hdv hm
  have hq := Nat.div_pos (Nat.le_of_dvd hm hdv) hdp
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdp.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmd : ((m / d : ℕ) : ℝ) = m / d := Nat.cast_div hdv hdR
  congr 1
  rw [show t * d / (m : ℝ) = t / ((m / d : ℕ) : ℝ) by rw [hmd]; field_simp,
    ← hmd, ← Dlat_dist_translate ht hq s]
  refine sum_congr rfl (fun c _ => ?_)
  congr 1
  rw [hmd]
  push_cast
  field_simp [hdR, hmR]

private theorem moving_units_div_eq_sum {n : ℕ} (hn : 1 < n) {t : ℝ} (ht : 0 < t)
    (θ : ℝ) :
    (∑ c ∈ unitsMod n, HypT.Dlat t (θ / t + c / n)) / t =
      ∑ d ∈ n.divisors, (μ d : ℝ) *
        ((movingDlat θ ((d / (n : ℝ)) * t) - movingDlat θ t) / t) := by
  have hn0 : 0 < n := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hzero : ∑ d ∈ n.divisors, (μ d : ℝ) = 0 := by
    simpa [hn.ne'] using sum_divisors_moebius hn0
  rw [Dlat_units_translate hn0 ht]
  calc
    _ = ((∑ d ∈ n.divisors, (μ d : ℝ) * HypT.Dlat (t * d / n) ((n / d) * (θ / t))) -
        (∑ d ∈ n.divisors, (μ d : ℝ)) * movingDlat θ t) / t := by
      rw [hzero, zero_mul, sub_zero]
    _ = _ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hdR : (d : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn0).ne'
      rw [show t * d / (n : ℝ) = (d / (n : ℝ)) * t by ring,
        show ((n : ℝ) / d) * (θ / t) = θ / ((d / (n : ℝ)) * t) by
          field_simp [hnR, hdR, ht.ne'],
        ← movingDlat, ← mul_sub, mul_div_assoc]

/-- The moving reduced-residue lattice integral and its absolute integrability. -/
theorem Dlat_moving_units_integral {n : ℕ} (hn : 1 < n) (θ : ℝ) :
    IntegrableOn (fun t : ℝ => (∑ c ∈ unitsMod n, HypT.Dlat t (θ / t + c / n)) / t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), (∑ c ∈ unitsMod n, HypT.Dlat t (θ / t + c / n)) / t) =
        -collisionWeight θ * ArithmeticFunction.vonMangoldt n := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hdpos (d : ℕ) (hd : d ∈ n.divisors) : (0 : ℝ) < d := by
    exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn0
  let kernel (d : ℕ) (t : ℝ) :=
    (μ d : ℝ) * ((movingDlat θ ((d / (n : ℝ)) * t) - movingDlat θ t) / t)
  have hkernel (d : ℕ) (hd : d ∈ n.divisors) :
      Integrable (kernel d) (volume.restrict (Ioi (0 : ℝ))) :=
    (movingDlat_dilation_integral (div_pos (hdpos d hd) hnR) θ).1.const_mul (μ d : ℝ)
  have heq : (fun t : ℝ => (∑ c ∈ unitsMod n, HypT.Dlat t (θ / t + c / n)) / t) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] (fun t => ∑ d ∈ n.divisors, kernel d t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => moving_units_div_eq_sum hn ht θ
  refine ⟨(integrable_finsetSum n.divisors hkernel).congr heq.symm, ?_⟩
  calc
    _ = ∫ t in Ioi (0 : ℝ), ∑ d ∈ n.divisors, kernel d t := integral_congr_ae heq
    _ = ∑ d ∈ n.divisors, ∫ t in Ioi (0 : ℝ), kernel d t :=
      integral_finsetSum n.divisors hkernel
    _ = collisionWeight θ * ∑ d ∈ n.divisors, (μ d : ℝ) * (Real.log d - Real.log n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      simp only [kernel]
      rw [integral_const_mul, (movingDlat_dilation_integral (div_pos (hdpos d hd) hnR) θ).2,
        Real.log_div (hdpos d hd).ne' hnR.ne']
      ring
    _ = collisionWeight θ * ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log d := by
      simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, sum_divisors_moebius hn0,
        ite_eq_right hn.ne', zero_mul, sub_zero]
    _ = _ := by
      have h : (∑ d ∈ n.divisors, (μ d : ℝ) * Real.log d) = -ArithmeticFunction.vonMangoldt n :=
        ArithmeticFunction.sum_moebius_mul_log_eq
      rw [h, mul_neg, neg_mul]

/-- The integrated moving unit average with the usual normalization by Euler's totient. -/
theorem Dlat_moving_unitAverage_integral {n : ℕ} (hn : 1 < n) (θ : ℝ) :
    (∫ t in Ioi (0 : ℝ), ((∑ c ∈ unitsMod n, HypT.Dlat t (θ / t + c / n)) / t) /
      n.totient) = -collisionWeight θ * ArithmeticFunction.vonMangoldt n / n.totient := by
  rw [integral_div, (Dlat_moving_units_integral hn θ).2]

/-- The actual moving inverse phase, averaged over the original CRT modulus. -/
noncomputable def inverseResidueDlatAverage (b : ℕ) (δ : ℤ) (θ t : ℝ) : ℝ :=
  (∑ x ∈ unitsMod b, HypT.Dlat t
    (θ / t + (δ : ℝ) * (ZMod.val ((x : ZMod b)⁻¹) : ℝ) / (b : ℝ))) /
      (b.totient : ℝ)

/-- Averaging the actual inverse phase reduces to the average at its denominator. -/
theorem inverseResidueDlatAverage_eq {b : ℕ} [NeZero b] (hb : Squarefree b)
    (δ : ℤ) (θ t : ℝ) :
    let n := b / b.gcd δ.natAbs
    inverseResidueDlatAverage b δ θ t =
      (∑ j ∈ unitsMod n, HypT.Dlat t (θ / t + j / n)) / (n.totient : ℝ) := by
  have hp : Function.Periodic (HypT.Dlat t) 1 := by
    intro z
    rw [Dlat_fract t (z + 1), Dlat_fract t z]
    exact congrArg (HypT.Dlat t) (by simp)
  simpa only [inverseResidueDlatAverage, unitsMod] using
    real_inverseResidue_average_squarefree hb δ (HypT.Dlat t) hp (θ / t)

/-- The integrated CRT-sector average in its original modulus, for a nontrivial denominator. -/
theorem inverseResidueDlatAverage_integral {b : ℕ} [NeZero b] (hb : Squarefree b)
    (δ : ℤ) (h : 1 < b / b.gcd δ.natAbs) (θ : ℝ) :
    let n := b / b.gcd δ.natAbs
    IntegrableOn (fun t => inverseResidueDlatAverage b δ θ t / t) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), inverseResidueDlatAverage b δ θ t / t) =
        -collisionWeight θ * ArithmeticFunction.vonMangoldt n / n.totient := by
  dsimp only
  simp_rw [inverseResidueDlatAverage_eq hb δ θ]
  simp_rw [div_right_comm _ (↑(b / b.gcd δ.natAbs).totient : ℝ)]
  exact ⟨(Dlat_moving_units_integral h θ).1.div_const _,
    Dlat_moving_unitAverage_integral h θ⟩

/-- A denominator of one is the anchored phase. -/
theorem inverseResidueDlatAverage_anchor {b : ℕ} [NeZero b] (hb : Squarefree b)
    (δ : ℤ) (h : b / b.gcd δ.natAbs = 1) (θ t : ℝ) :
    inverseResidueDlatAverage b δ θ t = movingDlat θ t := by
  rw [inverseResidueDlatAverage_eq hb, h]
  simp [unitsMod, movingDlat]

end MS
