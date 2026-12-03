module

public import Mathlib
public import HypT.Local

@[expose] public section

/-!
# Phase 1: local identities behind the closed form of `β_k`
-/

namespace HypT

/-- Second log-derivative coefficient (divided by `log² p`) of the generic Euler factor
`(1 + z p^{-s})(1 - p^{-1-s})^2` at `s = 0`, with `z = 2/(p-3)`: equals `-6/(p-1)^2` (Merdy). -/
theorem generic_second_logderiv (p : ℝ) (hp : 5 ≤ p) :
    (2 / (p - 3)) / (1 + 2 / (p - 3)) ^ 2 - 2 * p / (p - 1) ^ 2 = -6 / (p - 1) ^ 2 := by
  have h3 : p - 3 ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  have h' : p - 3 + 2 ≠ 0 := by linarith
  field_simp
  ring

/-- New at `p ∣ k`: with `z = 1/(p-2)` the coefficient is `-(p+2)/(p-1)^2`. -/
theorem dividing_second_logderiv (p : ℝ) (hp : 3 ≤ p) :
    (1 / (p - 2)) / (1 + 1 / (p - 2)) ^ 2 - 2 * p / (p - 1) ^ 2 = -(p + 2) / (p - 1) ^ 2 := by
  have h2 : p - 2 ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  have h' : p - 2 + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The unit-averaged degenerate family has limit 0: local factor
`(1 + v/(p-1)) (1 - v/(p-1+v)) = 1`. -/
theorem averaged_degenerate_local (p : ℝ) (hp : 5 ≤ p) :
    (1 + v p / (p - 1)) * (1 - v p / (p - 1 + v p)) = 1 := by
  have h4 : p - 4 ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  have hv : 0 < v p := by unfold v; apply div_pos one_pos; linarith
  have h' : p - 1 + v p ≠ 0 := by linarith
  field_simp
  ring

/-- Sector weight for residual modulus `n' = p` when `3 ∣ k`: `(u + v)/(1 + v) = 3/(p-3)`. -/
theorem sector_weight (p : ℝ) (hp : 5 ≤ p) : (u p + v p) / (1 + v p) = 3 / (p - 3) := by
  have h4 : p - 4 ≠ 0 := by linarith
  have h3 : p - 3 ≠ 0 := by linarith
  have hpos : 0 < p - 4 := by linarith
  have hv : (1:ℝ) + 1 / (p - 4) ≠ 0 := by positivity
  unfold u v
  field_simp
  ring

/-- Generic factor of the sector/`T_k` weight `A_p (1+v)(1-1/p) = 1 - 1/(p-2)^2`. -/
theorem sector_generic_factor (p : ℝ) (hp : 5 ≤ p) :
    p * (p - 4) / (p - 2) ^ 2 * (1 + v p) * (1 - 1 / p) = 1 - 1 / (p - 2) ^ 2 := by
  have h4 : p - 4 ≠ 0 := by linarith
  have h2 : p - 2 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  unfold v; field_simp; ring

/-- At `p ∣ k` the same weight is `1`: `c_p (1 + u') (1 - 1/p) = 1`. -/
theorem sector_dividing_factor (p : ℝ) (hp : 3 ≤ p) :
    cp p * (1 + u' p) * (1 - 1 / p) = 1 := (Tk_local_dividing p hp).1

end HypT
