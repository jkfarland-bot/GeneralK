module

public import Model.MovingLatticeIntegral

@[expose] public section

/-!
# The lattice-discrepancy integral over reduced residues

The integral of the reduced-residue sum of `D(t, c/n)/t` is `-Λ(n)`.
This is the zero-displacement specialization of the moving-phase integral.
-/

open Finset MeasureTheory Set

namespace MS

/-- The reduced-residue lattice integral before division by Euler's totient. -/
theorem Dlat_units_integral {n : ℕ} (hn : 1 < n) :
    IntegrableOn (fun t : ℝ => (∑ c ∈ unitsMod n, HypT.Dlat t (c / n)) / t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), (∑ c ∈ unitsMod n, HypT.Dlat t (c / n)) / t) =
        -ArithmeticFunction.vonMangoldt n := by
  simpa using Dlat_moving_units_integral hn 0

/-- The integrated unit average, in the normalization used for the unequal-gap constant. -/
theorem Dlat_unitAverage_integral {n : ℕ} (hn : 1 < n) :
    (∫ t in Ioi (0 : ℝ), ((∑ c ∈ unitsMod n, HypT.Dlat t (c / n)) / t) / n.totient) =
      -ArithmeticFunction.vonMangoldt n / n.totient := by
  rw [integral_div, (Dlat_units_integral hn).2]

end MS
