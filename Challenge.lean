module

public import Mathlib

@[expose] public section

/-!
# Second-order average of the pair singular series (Goldston; Montgomery–Soundararajan, k = 2)

`𝔖(h)` is the Hardy–Littlewood singular series of the pair `{0, h}`:
`𝔖(h) = 2 C₂ ∏_{p ∣ h, p > 2} (p - 1)/(p - 2)` for even `h ≠ 0`, and `0` otherwise, where
`C₂ = ∏_{p > 2} (1 - 1/(p - 1)²)` is the twin prime constant.

The statement below is the Fejér-weighted second-order average
`∑_{0 < |h| < H} (1 - |h|/H) (𝔖(h) - 1) = -log H + 2 - γ - log 2π + o(1)`,
which is the case `k = 2` of Montgomery–Soundararajan (2004): their
`R₂(H) = ∑_{0<|h|<H} (H - |h|)(𝔖(h) - 1)` is exactly `H` times this sum. At the main-term level it is
equivalent to Goldston's (1992) `∑_{h < H} (H - h)(𝔖(h) - 1) = -½ H log H + ½(2 - γ - log 2π) H + o(H)`
(equivalently `∑_{h < H} (H - h) 𝔖(h) = ½H² - ½ H log H + ½(1 - γ - log 2π) H + o(H)`).
-/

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

/-- **Main theorem.** `∑_{0<|h|<H} (1 - |h|/H)(𝔖(h) - 1) + log H → 2 - γ - log 2π`. -/
theorem fejerSum_asymptotic :
    Tendsto (fun H : ℕ => fejerSum H + Real.log H) atTop
      (𝓝 (2 - Real.eulerMascheroniConstant - Real.log (2 * π))) := by
  sorry

end GS
