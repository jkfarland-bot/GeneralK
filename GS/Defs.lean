module

public import Mathlib

@[expose] public section

open Filter Topology Real
namespace GS
/-- The twin prime constant `C₂ = ∏_{p > 2} (1 - 1/(p-1)²)`, as an unconditional product over odd primes. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p : ℝ) - 1) ^ 2)

/-- The Hardy–Littlewood singular series of the pair `{0, h}`:
`𝔖(h) = 2 C₂ ∏_{p ∣ h, p > 2} (p-1)/(p-2)` for even `h ≠ 0`, and `0` for odd `h`. -/
noncomputable def pairSingularSeries (h : ℤ) : ℝ :=
  if h ≠ 0 ∧ Even h then
    2 * twinPrimeConstant * ∏ p ∈ h.natAbs.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  else 0

/-- Fejér-weighted sum `∑_{0<|h|<H} (1 - |h|/H) (𝔖(h) - 1)`. -/
noncomputable def fejerSum (H : ℕ) : ℝ :=
  ∑ h ∈ (Finset.Ioo (-(H : ℤ)) H).filter (· ≠ 0), (1 - |(h : ℝ)| / H) * (pairSingularSeries h - 1)

end GS
