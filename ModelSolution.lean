module

public import Model

public section

/-!
# Proof of the model-sum statements

`MS.modelSum_one` (`Model/One.lean`) and `MS.modelSum_two` (`Model/Two.lean`) are the full proofs;
this file restates them under the names `ModelChallenge.lean` advertises.
-/

open Filter Topology Real

namespace MS

theorem model_sum_one_pole (g : ℕ → ℝ) (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d)
    (f : ℕ → ℝ) (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d / q) :
    Tendsto (fun X : ℝ => ∑' q : ℕ, f q * J0 (q / X)
      + (∑' d : ℕ, g d / d) * (Real.log X + eulerMascheroniConstant + Real.log (2 * π) - 1)
      - ∑' d : ℕ, g d * Real.log d / d) atTop (𝓝 0) :=
  modelSum_one g hg f hf

theorem model_sum_two_poles (g : ℕ → ℝ) (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) ^ 2 / d)
    (f : ℕ → ℝ) (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d * ((q / d).divisors.card : ℝ) / q) :
    Tendsto (fun X : ℝ => (∑' q : ℕ, f q * J0 (q / X) + (∑' d : ℕ, g d / d) / 2 * Real.log X ^ 2)
        / Real.log X) atTop
      (𝓝 (∑' d : ℕ, g d * Real.log d / d
        - (∑' d : ℕ, g d / d) * (2 * eulerMascheroniConstant + Real.log (2 * π) - 1))) :=
  modelSum_two g hg f hf

end MS
