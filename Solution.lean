module

public import GS
public import Model

public section

/-!
# Proof of the advertised statement

`GS.fejerSum_add_log_tendsto` (in `GS/Main.lean`), `MS.modelSum_one` and `MS.modelSum_two` (in `Model/`)
are the full proofs; this file restates them under the names `Challenge.lean` advertises, so Comparator can check that the statements agree.
-/

open Filter Topology Real

namespace GS

theorem fejerSum_asymptotic :
    Tendsto (fun H : ℕ => fejerSum H + Real.log H) atTop
      (𝓝 (2 - Real.eulerMascheroniConstant - Real.log (2 * π))) :=
  fejerSum_add_log_tendsto

end GS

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
