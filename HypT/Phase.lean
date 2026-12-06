module

public import Mathlib

@[expose] public section

/-!
# Tier 1, part 2: the reciprocity law, the general-k phase formula,
the unit-average bijection, and the exact shape of `J_0`.
-/

namespace HypT

/-- Reciprocity: if `a U ≡ 1 (mod V)` and `b V ≡ 1 (mod U)` with `U, V` coprime, then
`a/V + b/U - 1/(UV)` is an integer. -/
theorem reciprocity (U V a b : ℤ) (hU : U ≠ 0) (hV : V ≠ 0) (hcop : IsCoprime U V)
    (ha : V ∣ a * U - 1) (hb : U ∣ b * V - 1) :
    ∃ n : ℤ, (a : ℚ) / V + (b : ℚ) / U - 1 / ((U : ℚ) * V) = n := by
  have h1 : U ∣ a * U + b * V - 1 := by
    have : a * U + b * V - 1 = U * a + (b * V - 1) := by ring
    rw [this]; exact dvd_add (dvd_mul_right U a) hb
  have h2 : V ∣ a * U + b * V - 1 := by
    have : a * U + b * V - 1 = V * b + (a * U - 1) := by ring
    rw [this]; exact dvd_add (dvd_mul_right V b) ha
  obtain ⟨n, hn⟩ := hcop.mul_dvd h1 h2
  refine ⟨n, ?_⟩
  have hU' : (U : ℚ) ≠ 0 := by exact_mod_cast hU
  have hV' : (V : ℚ) ≠ 0 := by exact_mod_cast hV
  have hq : ((a * U + b * V - 1 : ℤ) : ℚ) = ((U * V * n : ℤ) : ℚ) := by rw [hn]
  push_cast at hq
  field_simp
  linarith [hq]

/-- General-k phase formula (lattice `L`, shift `k`).
Let the CRT root `r` satisfy `a ∣ r`, `b ∣ L r - k`, `c ∣ L r + k`; let `binv` be an inverse of `b`
modulo `n = L a c`, and `κ ≡ 1 (mod L a)`, `κ ≡ 2 (mod c)`. Then
`r/(abc) ≡ k/(L abc) - k κ binv/(L a c)  (mod 1)`.
(For `k = 2, L = 6` this is Merdy's Lemma A.2(ii) after the factor 2 is cancelled.) -/
theorem phase_formula (L k a b c r binv κ : ℤ)
    (hL : L ≠ 0) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hcop1 : IsCoprime (L * a) c) (hcop2 : IsCoprime (L * a * c) b)
    (har : a ∣ r) (hbr : b ∣ L * r - k) (hcr : c ∣ L * r + k)
    (hbinv : L * a * c ∣ binv * b - 1)
    (hk1 : L * a ∣ κ - 1) (hk2 : c ∣ κ - 2) :
    ∃ n : ℤ, (r : ℚ) / (a * b * c) - ((k : ℚ) / (L * a * b * c) - k * κ * binv / (L * a * c)) = n := by
  -- X = L r - k + k κ binv b is divisible by L a b c
  set X : ℤ := L * r - k + k * κ * binv * b with hX
  have hLa : L * a ∣ L * r - k + k * κ := by
    obtain ⟨t, ht⟩ := har
    have : L * r - k + k * κ = L * a * t + k * (κ - 1) := by rw [ht]; ring
    rw [this]; exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hk1 k)
  have hc : c ∣ L * r - k + k * κ := by
    have : L * r - k + k * κ = (L * r + k) + k * (κ - 2) := by ring
    rw [this]; exact dvd_add hcr (dvd_mul_of_dvd_right hk2 k)
  have hLac0 : L * a * c ∣ L * r - k + k * κ := hcop1.mul_dvd hLa hc
  have hLac : L * a * c ∣ X := by
    have : X = (L * r - k + k * κ) + k * κ * (binv * b - 1) := by rw [hX]; ring
    rw [this]; exact dvd_add hLac0 (dvd_mul_of_dvd_right hbinv _)
  have hb : b ∣ X := by
    have : X = (L * r - k) + b * (k * κ * binv) := by rw [hX]; ring
    rw [this]; exact dvd_add hbr (dvd_mul_right _ _)
  obtain ⟨n, hn⟩ := hcop2.mul_dvd hLac hb
  refine ⟨n, ?_⟩
  have hL' : (L : ℚ) ≠ 0 := by exact_mod_cast hL
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
  have hq : ((X : ℤ) : ℚ) = ((L * a * c * b * n : ℤ) : ℚ) := by rw [hn]
  rw [hX] at hq; push_cast at hq
  field_simp
  linarith [hq]

/-- Unit-average bijection: multiplication by a unit permutes the units mod `m`
(used with the unit `k · L⁻¹ · s⁻¹` modulo a generic modulus). -/
theorem unit_bijection (m : ℕ) (t : (ZMod m)ˣ) :
    Function.Bijective (fun x : (ZMod m)ˣ => t * x) :=
  (Equiv.mulLeft t).bijective

/-- Shape of `J_0` (Merdy Lemma 2.2(iii)): for `x = 1/t ≥ 1` with `n = ⌊x⌋`, `f = x - n`,
`J_0 + 1 = (f - f²)/x` with `J_0 = 1 + 2 Σ_{j=1}^{n} (1 - j/x) - x - 1`, i.e. `J_0(t) + 1 = t {1/t} (1 - {1/t})`. -/
theorem J0_shape (x : ℝ) (hx : 1 ≤ x) :
    let n := ⌊x⌋₊
    let f := x - n
    (1 + 2 * (∑ j ∈ Finset.range n, (1 - ((j : ℝ) + 1) / x)) - x - 1) + 1 = (f - f ^ 2) / x := by
  intro n f
  have hx0 : x ≠ 0 := by linarith
  have hsum : ∑ j ∈ Finset.range n, (1 - ((j : ℝ) + 1) / x)
      = n - ((n : ℝ) * (n + 1) / 2) / x := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_div]
    congr 2
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [hsum]
  simp only [f]
  field_simp
  ring

/-- `J_0(t) = -1/t` for `t > 1` (only the term `j = 0` survives): for `0 < x < 1`,
`⌊x⌋ = 0`, so the sum over `1 ≤ j ≤ ⌊x⌋` is empty. -/
theorem J0_large (x : ℝ) (_hx0 : 0 < x) (hx1 : x < 1) : ⌊x⌋₊ = 0 :=
  Nat.floor_eq_zero.mpr hx1

end HypT
