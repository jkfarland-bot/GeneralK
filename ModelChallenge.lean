module

public import Mathlib

@[expose] public section

/-!
# Merdy's model sums for one and two zeta poles

K. L. Merdy's lattice discrepancy at `s = 0` is `D(t, 0) = ∑_{j ∈ ℤ} (1 - t|j|)₊ - 1/t`, and
`J₀(t) = D(t, 0) - 1` (Merdy, Zenodo 24741964, Section 2). His Proposition 3.4 evaluates the
model sums `∑_q f(q) J₀(q/X)` for weights with `∑_q f(q) q^{-s} = ζ(1+s)^j E(s)`.

We write `E(s) = ∑_d g(d) d^{-1-s}`, so `E(0) = ∑ g(d)/d` and `-E'(0) = ∑ g(d) log d / d`.

* `j = 1`: `f = g ⋆ (1/n)`, i.e. `f(q) = ∑_{d ∣ q} g(d)/q`, and
  `∑_q f(q) J₀(q/X) = -E(0) (log X + γ + log 2π - 1) - E'(0) + o(1)`.
* `j = 2`: `f = g ⋆ (τ(n)/n)`, i.e. `f(q) = ∑_{d ∣ q} g(d) τ(q/d)/q`, and
  `∑_q f(q) J₀(q/X) = -½ E(0) log² X - (E(0)(2γ + log 2π - 1) + E'(0)) log X + o(log X)`.

The `j = 2` sum carries the leading `-½ log² H` term of the GeneralK paper's Theorem A (T*).
-/

open Filter Topology Real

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
