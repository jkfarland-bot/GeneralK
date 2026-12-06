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

/-!
# Model sums for one and two zeta poles

K. L. Merdy's lattice discrepancy at `s = 0` is `D(t, 0) = ∑_{j ∈ ℤ} (1 - t|j|)₊ - 1/t`, and
`J₀(t) = D(t, 0) - 1` (Merdy, Zenodo 24741964, Section 2). His Proposition 3.4 evaluates the
two-pole model sum `∑_q f(q) J₀(q/X)` for his weights `u` and `z`, whose Dirichlet series are
`ζ(1+s)² E_f(s)`. The `j = 2` statement below is a general-weight form of it (through the `log X`
term), and the `j = 1` statement is the one-pole analogue, which Merdy does not state.

We write `E(s) = ∑_d g(d) d^{-1-s}`, so `E(0) = ∑ g(d)/d` and `-E'(0) = ∑ g(d) log d / d`.

* `j = 1`: `f = (g/n) ⋆ (1/n)`, i.e. `f(q) = ∑_{d ∣ q} g(d)/q`, and
  `∑_q f(q) J₀(q/X) = -E(0) (log X + γ + log 2π - 1) - E'(0) + o(1)`.
* `j = 2`: `f = (g/n) ⋆ (τ(n)/n)`, i.e. `f(q) = ∑_{d ∣ q} g(d) τ(q/d)/q`, and
  `∑_q f(q) J₀(q/X) = -½ E(0) log² X - (E(0)(2γ + log 2π - 1) + E'(0)) log X + o(log X)`.

The `j = 2` sum carries the leading `-½ log² H` term of the GeneralK paper's Theorem A (T*).
-/

namespace MS

/-- Merdy's lattice discrepancy at `s = 0`, shifted: `J₀(t) = ∑_{j∈ℤ} (1 - t|j|)₊ - 1/t - 1`. -/
noncomputable def J0 (t : ℝ) : ℝ := (∑' j : ℤ, max 0 (1 - t * |(j : ℝ)|)) - 1 / t - 1

/-- **One pole.** -/
theorem model_sum_one_pole (g : ℕ → ℝ) (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d)
    (f : ℕ → ℝ) (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q) :
    Tendsto (fun X : ℝ => ∑' q : ℕ, f q * J0 (q / X)
      + (∑' d : ℕ, g d / d) * (Real.log X + eulerMascheroniConstant + Real.log (2 * π) - 1)
      - ∑' d : ℕ, g d * Real.log d / d) atTop (𝓝 0) := by
  sorry

/-- **Two poles**, to `o(log X)`. -/
theorem model_sum_two_poles (g : ℕ → ℝ) (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) ^ 2 / d)
    (f : ℕ → ℝ) (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d * ((q / d).divisors.card : ℝ) / q) :
    Tendsto (fun X : ℝ => (∑' q : ℕ, f q * J0 (q / X) + (∑' d : ℕ, g d / d) / 2 * Real.log X ^ 2)
        / Real.log X) atTop
      (𝓝 (∑' d : ℕ, g d * Real.log d / d
        - (∑' d : ℕ, g d / d) * (2 * eulerMascheroniConstant + Real.log (2 * π) - 1))) := by
  sorry

end MS
