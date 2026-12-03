module

public import Mathlib

@[expose] public section

/-!
# Tier 1, part 1: local (prime-by-prime) identities for Theorem T*

All statements are exact algebraic identities in a real variable `p`
(think: a prime, `p ≥ 5`). They cover the general-k changes to Merdy's
argument (Zenodo 24741964): the weights `u, v, w, z`, the new weight
`u' = 1/(p-2)` at primes dividing `k`, the mean-one normalisations, the
logarithmic-derivative values of the Euler factors, and the local form
of the identity that produces the `T_k log H` term.
-/

namespace HypT

open Real

/-! ## Generic primes (Merdy's weights) -/

/-- Merdy's `u(p) = 2/(p-4)`. -/
noncomputable def u (p : ℝ) : ℝ := 2 / (p - 4)
/-- Merdy's `v(p) = 1/(p-4)`. -/
noncomputable def v (p : ℝ) : ℝ := 1 / (p - 4)
/-- `w(p) = u(p)/(p-1)`. -/
noncomputable def w (p : ℝ) : ℝ := u p / (p - 1)
/-- `z(p) = (u(p) - w(p)) / (1 + w(p))`. -/
noncomputable def z (p : ℝ) : ℝ := (u p - w p) / (1 + w p)

section generic
variable (p : ℝ) (hp : 5 ≤ p)
include hp

lemma w_eq : w p = 2 / ((p - 4) * (p - 1)) := by
  have h4 : p - 4 ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  unfold w u; field_simp

/-- Merdy, Prop. 3.2: `z(p) = 2/(p-3)`. -/
theorem z_eq : z p = 2 / (p - 3) := by
  have h4 : p - 4 ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  have h3 : p - 3 ≠ 0 := by linarith
  have hw : 1 + w p ≠ 0 := by
    rw [w_eq p hp]; have : 0 < (p - 4) * (p - 1) := by nlinarith
    positivity
  unfold z; rw [w_eq p hp]; unfold u
  have hden : (1:ℝ) + 2 / ((p - 4) * (p - 1)) = ((p - 2) * (p - 3)) / ((p - 4) * (p - 1)) := by
    field_simp; try ring
  have h2 : p - 2 ≠ 0 := by linarith
  rw [hden]
  field_simp
  ring

/-- `(1 + w)(1 + z) = 1 + u` (remark after Merdy's master identity). -/
theorem one_add_w_mul_one_add_z : (1 + w p) * (1 + z p) = 1 + u p := by
  rw [z_eq p hp, w_eq p hp]; unfold u
  have h4 : p - 4 ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  have h3 : p - 3 ≠ 0 := by linarith
  field_simp; try ring

/-- Local generic factor `p(p-4)/(p-2)^2` times `1 + 2u/p + ...` has mean one:
`A_p (1 + 4/(p(p-4))) = 1` (each prime: classes 0, +k, -k). -/
theorem generic_mean_one :
    p * (p - 4) / (p - 2) ^ 2 * (1 + u p / p + 2 * (v p / p)) = 1 := by
  have h4 : p - 4 ≠ 0 := by linarith
  have h2 : p - 2 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  unfold u v; field_simp; try ring

/-- The factorisation reproduces the singular-series local factors:
at `h ≡ 0`: `(1-2/p)/(1-2/p)^2 = A_p (1+u)`. -/
theorem generic_rho_zero :
    (1 - 2 / p) / (1 - 2 / p) ^ 2 = p * (p - 4) / (p - 2) ^ 2 * (1 + u p) := by
  have h4 : p - 4 ≠ 0 := by linarith
  have h2 : p - 2 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  unfold u; field_simp; try ring

/-- at `h ≡ ±k`: `(1-3/p)/(1-2/p)^2 = A_p (1+v)`. -/
theorem generic_rho_pmk :
    (1 - 3 / p) / (1 - 2 / p) ^ 2 = p * (p - 4) / (p - 2) ^ 2 * (1 + v p) := by
  have h4 : p - 4 ≠ 0 := by linarith
  have h2 : p - 2 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  unfold v; field_simp; try ring

/-- elsewhere: `(1-4/p)/(1-2/p)^2 = A_p`. -/
theorem generic_rho_other :
    (1 - 4 / p) / (1 - 2 / p) ^ 2 = p * (p - 4) / (p - 2) ^ 2 := by
  have h2 : p - 2 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  field_simp; try ring

end generic

/-! ## Primes dividing `k` (new for general k) -/

/-- New weight at `p ∣ k`: `u'(p) = 1/(p-2)`. -/
noncomputable def u' (p : ℝ) : ℝ := 1 / (p - 2)
/-- Constant local factor at `p ∣ k`: `c_p = p(p-2)/(p-1)^2`. -/
noncomputable def cp (p : ℝ) : ℝ := p * (p - 2) / (p - 1) ^ 2

section dividing
variable (p : ℝ) (hp : 3 ≤ p)
include hp

/-- At `p ∣ k` the local factor is `p/(p-1)` on `p ∣ i` and `p(p-2)/(p-1)^2` elsewhere,
i.e. `c_p (1 + u' · 1_{p∣i})`. -/
theorem dividing_rho_zero :
    (1 - 1 / p) / (1 - 1 / p) ^ 2 = cp p * (1 + u' p) := by
  have h2 : p - 2 ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  unfold cp u'; field_simp; try ring

theorem dividing_rho_other :
    (1 - 2 / p) / (1 - 1 / p) ^ 2 = cp p := by
  have h1 : p - 1 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  unfold cp; field_simp; try ring

/-- Mean one at `p ∣ k`: `c_p (1 + u'/p) = 1`. -/
theorem dividing_mean_one : cp p * (1 + u' p / p) = 1 := by
  have h2 : p - 2 ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  unfold cp u'; field_simp; try ring

/-- At `p ∣ k` there is no b/c part, so `w = 0` and `z = u' = 1/(p-2)`; the
first-order coefficient of the log-derivative of the Euler factor
`(1 + p^{-s}/(p-2)) (1 - p^{-1-s})^2` at `s = 0`, divided by `log p`:
`-(1/(p-2))/(1 + 1/(p-2)) + 2 (1/p)/(1 - 1/p) = 1/(p-1)`. -/
theorem dividing_logderiv_coeff :
    -(u' p) / (1 + u' p) + 2 * (1 / p) / (1 - 1 / p) = 1 / (p - 1) := by
  have h2 : p - 2 ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  have h1' : -1 + p ≠ 0 := by linarith
  unfold u'; field_simp; try ring
  try (field_simp; ring)

end dividing

/-- Generic primes: the same coefficient for `z = 2/(p-3)` vanishes (Merdy, Lemma 3.3). -/
theorem generic_logderiv_coeff (p : ℝ) (hp : 5 ≤ p) :
    -(2 / (p - 3)) / (1 + 2 / (p - 3)) + 2 * (1 / p) / (1 - 1 / p) = 0 := by
  have h3 : p - 3 ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  have h' : p - 3 + 2 ≠ 0 := by linarith
  field_simp; try ring

/-! ## The `T_k` identity, prime by prime -/

/-- Generic prime: `A_p (1 + v)(1 - 1/p) = [(1-3/p)(1-1/p)^{-3}] / [(1-2/p)(1-1/p)^{-2}]^2`. -/
theorem Tk_local_generic (p : ℝ) (hp : 5 ≤ p) :
    p * (p - 4) / (p - 2) ^ 2 * (1 + v p) * (1 - 1 / p)
      = ((1 - 3 / p) / (1 - 1 / p) ^ 3) / ((1 - 2 / p) / (1 - 1 / p) ^ 2) ^ 2 := by
  have h4 : p - 4 ≠ 0 := by linarith
  have h2 : p - 2 ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  unfold v; field_simp; try ring

/-- Odd prime dividing `k`: `c_p (1 + u')(1 - 1/p) = 1 = [(1-1/p)(1-1/p)^{-3}] / [(1-1/p)(1-1/p)^{-2}]^2`. -/
theorem Tk_local_dividing (p : ℝ) (hp : 3 ≤ p) :
    cp p * (1 + u' p) * (1 - 1 / p) = 1 ∧
      ((1 - 1 / p) / (1 - 1 / p) ^ 3) / ((1 - 1 / p) / (1 - 1 / p) ^ 2) ^ 2 = 1 := by
  have h2 : p - 2 ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  have h0 : p ≠ 0 := by linarith
  constructor
  · unfold cp u'; field_simp; try ring
  · field_simp

/-- The prime 2 (lattice factor 2, two families ±): `2 · 2 · (1 - 1/2) = 2`, and the singular-series side
`2 · [(1-1/2)(1-1/2)^{-3}] / [(1-1/2)(1-1/2)^{-2}]^2 = 2`. -/
theorem Tk_local_two :
    (2 : ℝ) * 2 * (1 - 1 / 2) = 2 ∧
      (2 : ℝ) * (((1 - 1 / 2) / (1 - 1 / 2) ^ 3) / ((1 - 1 / 2) / (1 - 1 / 2) ^ 2) ^ 2) = 2 := by
  constructor <;> norm_num

/-! ## The box partition identity (Merdy App. A.5) -/

theorem partition_identity (G G' : ℝ) :
    G + G' - G * G' + (1 - G) * (1 - G') = 1 := by ring

end HypT
