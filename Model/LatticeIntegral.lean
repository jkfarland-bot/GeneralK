module

public import Model.DlatDilation
public import Model.Outer
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section

/-!
# The lattice-discrepancy integral over reduced residues

The integral of the reduced-residue sum of `D(t, c/n)/t` is `-Λ(n)`.
Möbius inversion turns the sum into finitely many integrable dilation differences.
-/

open Finset MeasureTheory Set
open scoped ArithmeticFunction.Moebius

namespace MS

private theorem Dlat_units_div_eq_sum {n : ℕ} (hn : 1 < n) {t : ℝ} (ht : 0 < t) :
    (∑ c ∈ unitsMod n, HypT.Dlat t (c / n)) / t =
      ∑ d ∈ n.divisors, (μ d : ℝ) * ((HypT.Dlat ((d / (n : ℝ)) * t) 0 - HypT.Dlat t 0) / t) := by
  have hn0 : 0 < n := by omega
  have hzero : ∑ d ∈ n.divisors, (μ d : ℝ) = 0 := by
    simpa [hn.ne'] using sum_divisors_moebius hn0
  rw [Dlat_units hn0 ht]
  calc
    _ = ((∑ d ∈ n.divisors, (μ d : ℝ) * HypT.Dlat (t * d / n) 0) -
        (∑ d ∈ n.divisors, (μ d : ℝ)) * HypT.Dlat t 0) / t := by
      rw [hzero, zero_mul, sub_zero]
    _ = _ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [show t * d / (n : ℝ) = (d / (n : ℝ)) * t by ring, ← mul_sub, mul_div_assoc]

/-- The reduced-residue lattice integral before division by Euler's totient. -/
theorem Dlat_units_integral {n : ℕ} (hn : 1 < n) :
    IntegrableOn (fun t : ℝ => (∑ c ∈ unitsMod n, HypT.Dlat t (c / n)) / t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), (∑ c ∈ unitsMod n, HypT.Dlat t (c / n)) / t) =
        -ArithmeticFunction.vonMangoldt n := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hdpos (d : ℕ) (hd : d ∈ n.divisors) : (0 : ℝ) < d := by
    exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn0
  let kernel (d : ℕ) (t : ℝ) :=
    (μ d : ℝ) * ((HypT.Dlat ((d / (n : ℝ)) * t) 0 - HypT.Dlat t 0) / t)
  have hkernel (d : ℕ) (hd : d ∈ n.divisors) :
      Integrable (kernel d) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_Dlat_dilation_sub (div_pos (hdpos d hd) hnR)).const_mul (μ d : ℝ)
  have heq : (fun t : ℝ => (∑ c ∈ unitsMod n, HypT.Dlat t (c / n)) / t) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] (fun t => ∑ d ∈ n.divisors, kernel d t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => Dlat_units_div_eq_sum hn ht
  refine ⟨(integrable_finsetSum n.divisors hkernel).congr heq.symm, ?_⟩
  calc
    _ = ∫ t in Ioi (0 : ℝ), ∑ d ∈ n.divisors, kernel d t := integral_congr_ae heq
    _ = ∑ d ∈ n.divisors, ∫ t in Ioi (0 : ℝ), kernel d t :=
      integral_finsetSum n.divisors hkernel
    _ = ∑ d ∈ n.divisors, (μ d : ℝ) * (Real.log d - Real.log n) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      simp only [kernel]
      rw [integral_const_mul, integral_Dlat_dilation_sub (div_pos (hdpos d hd) hnR),
        Real.log_div (hdpos d hd).ne' hnR.ne']
    _ = ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log d := by
      simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, sum_divisors_moebius hn0,
        ite_eq_right hn.ne', zero_mul, sub_zero]
    _ = -ArithmeticFunction.vonMangoldt n := ArithmeticFunction.sum_moebius_mul_log_eq

/-- The integrated unit average, in the normalization used for the unequal-gap constant. -/
theorem Dlat_unitAverage_integral {n : ℕ} (hn : 1 < n) :
    (∫ t in Ioi (0 : ℝ), ((∑ c ∈ unitsMod n, HypT.Dlat t (c / n)) / t) / n.totient) =
      -ArithmeticFunction.vonMangoldt n / n.totient := by
  rw [integral_div, (Dlat_units_integral hn).2]

end MS
