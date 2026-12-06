module

public import Model.Mult

@[expose] public section

/-!
# Euler decomposition of Merdy's weights, general `k`

With `Wg = gfun φ M` (squarefree, coprime to `M`, `∏_{p∣n} φ(p)`), write `s f (n) = f(n)/n`.
Then `Wg = s ζ * e₁` with `e₁ = Wg * s μ`, and `Wg = s ζ * s ζ * e₂` with `e₂ = Wg * s μ * s μ`
(one and two zeta poles). The local values of `e₁, e₂` are explicit, and for the weights
`v = 1/(p-4)`, `u = 2/(p-4)` with `M = 6|k|` one has `Σ |e(n)| n^δ < ∞` for `0 ≤ δ < 1/2`
(Merdy, Lemma 3.2: `u = (τ(n)/n) * e`).
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace MS

/-- `f(n)/n`. -/
noncomputable def scale (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ := ⟨fun n => f n / n, by simp⟩

lemma scale_apply (f : ArithmeticFunction ℝ) (n : ℕ) : scale f n = f n / n := rfl

lemma scale_mul (f g : ArithmeticFunction ℝ) : scale (f * g) = scale f * scale g := by
  ext n
  simp only [scale_apply, ArithmeticFunction.mul_apply, Finset.sum_div]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx1, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
  rw [← hx1]; push_cast
  rw [mul_div_mul_comm]

lemma scale_one : scale 1 = 1 := by
  ext n; simp only [scale_apply, ArithmeticFunction.one_apply]
  split_ifs with h <;> simp [h]

lemma scale_mult {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) :
    (scale f).IsMultiplicative :=
  ⟨by simp [scale_apply, hf.map_one], fun {m n} hmn => by
    simp only [scale_apply, hf.map_mul_of_coprime hmn]; push_cast; rw [mul_div_mul_comm]⟩

/-- `1/n`. -/
noncomputable def sζ : ArithmeticFunction ℝ := scale (ζ : ArithmeticFunction ℝ)
/-- `μ(n)/n`. -/
noncomputable def sμ : ArithmeticFunction ℝ := scale (μ : ArithmeticFunction ℝ)

lemma sζ_mul_sμ : sζ * sμ = 1 := by
  rw [sζ, sμ, ← scale_mul, coe_zeta_mul_coe_moebius, scale_one]

lemma sμ_mult : sμ.IsMultiplicative := scale_mult isMultiplicative_moebius.intCast

lemma mul_apply_prime_pow (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ i ∈ range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b), Nat.divisors_prime_pow hp,
    sum_map]
  refine sum_congr rfl fun i hi => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (Nat.lt_succ_iff.1 (mem_range.1 hi)) hp.pos]

lemma sμ_prime_pow {p : ℕ} (hp : p.Prime) (m : ℕ) :
    sμ (p ^ m) = if m = 0 then 1 else if m = 1 then -1 / (p : ℝ) else 0 := by
  rw [sμ, scale_apply, intCoe_apply]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [moebius_apply_prime_pow hp hm.ne', if_neg hm.ne']
    split_ifs with h1
    · subst h1; simp
    · simp

/-- Convolution with `μ(n)/n` at a prime power: `(f * sμ)(p^{j+1}) = f(p^{j+1}) - f(p^j)/p`. -/
lemma mul_sμ_succ (f : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (f * sμ) (p ^ (j + 1)) = f (p ^ (j + 1)) - f (p ^ j) / p := by
  rw [mul_apply_prime_pow _ _ hp, sum_range_succ, sum_range_succ]
  rw [sum_eq_zero fun i hi => by
    rw [sμ_prime_pow hp, if_neg (by have := mem_range.1 hi; omega),
      if_neg (by have := mem_range.1 hi; omega), mul_zero]]
  rw [sμ_prime_pow hp, sμ_prime_pow hp, if_neg (by omega), if_pos (by omega),
    show j + 1 - (j + 1) = 0 by omega, if_pos rfl]
  ring

lemma mul_sμ_one (f : ArithmeticFunction ℝ) (hf : f 1 = 1) : (f * sμ) 1 = 1 := by
  rw [show (1 : ℕ) = 1 ^ 1 from rfl]
  simp [ArithmeticFunction.mul_apply, hf, sμ, scale_apply]

/-! ## The weight `gfun φ M` as a multiplicative arithmetic function -/

lemma gfun_zero (φ : ℕ → ℝ) (M : ℕ) : gfun φ M 0 = 0 := by simp [gfun]

/-- The weight `n ↦ [n squarefree, (n, M) = 1] ∏_{p∣n} φ(p)`. -/
noncomputable def Wg (φ : ℕ → ℝ) (M : ℕ) : ArithmeticFunction ℝ := ⟨gfun φ M, gfun_zero φ M⟩

lemma W_apply (φ : ℕ → ℝ) (M n : ℕ) : Wg φ M n = gfun φ M n := rfl

lemma W_mult (φ : ℕ → ℝ) (M : ℕ) : (Wg φ M).IsMultiplicative := by
  refine ⟨by simp [W_apply, gfun], fun {m n} hmn => ?_⟩
  simp only [W_apply, gfun]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  simp only [Nat.squarefree_mul hmn, Nat.coprime_mul_iff_left]
  rw [hmn.primeFactors_mul, prod_union ((Nat.disjoint_primeFactors hm.ne' hn.ne').2 hmn)]
  split_ifs <;> first | rfl | (exfalso; tauto) | simp

lemma W_one (φ : ℕ → ℝ) (M : ℕ) : Wg φ M 1 = 1 := (W_mult φ M).map_one

lemma W_prime (φ : ℕ → ℝ) (M : ℕ) {p : ℕ} (hp : p.Prime) :
    Wg φ M p = if p ∣ M then 0 else φ p := by
  rw [W_apply, gfun, hp.primeFactors, prod_singleton]
  simp only [Nat.Prime.coprime_iff_not_dvd hp]
  by_cases h : p ∣ M
  · simp [h]
  · simp [h, hp.squarefree]

lemma W_prime_pow (φ : ℕ → ℝ) (M : ℕ) {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 2 ≤ j) :
    Wg φ M (p ^ j) = 0 := by
  rw [W_apply, gfun, if_neg]
  rintro ⟨hs, -⟩
  have := hs p (by rw [← pow_two]; exact pow_dvd_pow p hj)
  exact hp.one_lt.ne' (Nat.isUnit_iff.1 this)

/-- `e₁ = Wg * (μ/n)`: one zeta pole removed. -/
noncomputable def e1 (φ : ℕ → ℝ) (M : ℕ) : ArithmeticFunction ℝ := Wg φ M * sμ
/-- `e₂ = Wg * (μ/n) * (μ/n)`: two zeta poles removed. -/
noncomputable def e2 (φ : ℕ → ℝ) (M : ℕ) : ArithmeticFunction ℝ := Wg φ M * sμ * sμ

theorem W_eq_one_pole (φ : ℕ → ℝ) (M : ℕ) : sζ * e1 φ M = Wg φ M := by
  rw [e1, show sζ * (Wg φ M * sμ) = Wg φ M * (sζ * sμ) by ring, sζ_mul_sμ, mul_one]

theorem W_eq_two_poles (φ : ℕ → ℝ) (M : ℕ) : sζ * sζ * e2 φ M = Wg φ M := by
  rw [e2, show sζ * sζ * (Wg φ M * sμ * sμ) = Wg φ M * (sζ * sμ) * (sζ * sμ) by ring, sζ_mul_sμ,
    mul_one, mul_one]

lemma e1_mult (φ : ℕ → ℝ) (M : ℕ) : (e1 φ M).IsMultiplicative := (W_mult φ M).mul sμ_mult
lemma e2_mult (φ : ℕ → ℝ) (M : ℕ) : (e2 φ M).IsMultiplicative := (e1_mult φ M).mul sμ_mult

section local_values
variable (φ : ℕ → ℝ) (M : ℕ) {p : ℕ} (hp : p.Prime)
include hp

lemma e1_p : e1 φ M p = Wg φ M p - 1 / p := by
  have := mul_sμ_succ (Wg φ M) hp 0
  simp only [zero_add, pow_one, pow_zero, W_one] at this
  rw [e1, this]

lemma e1_p2 : e1 φ M (p ^ 2) = -(Wg φ M p / p) := by
  rw [e1, mul_sμ_succ _ hp 1, W_prime_pow φ M hp le_rfl, pow_one]; ring

lemma e1_high (i : ℕ) : e1 φ M (p ^ (i + 3)) = 0 := by
  rw [e1, show i + 3 = (i + 2) + 1 by ring, mul_sμ_succ _ hp, W_prime_pow φ M hp (by omega),
    W_prime_pow φ M hp (by omega)]; ring

lemma e2_p : e2 φ M p = Wg φ M p - 2 / p := by
  have := mul_sμ_succ (e1 φ M) hp 0
  simp only [zero_add, pow_one, pow_zero, (e1_mult φ M).map_one] at this
  rw [e2, ← e1, this, e1_p φ M hp]; ring

lemma e2_p2 : e2 φ M (p ^ 2) = -(2 * Wg φ M p / p) + 1 / p ^ 2 := by
  rw [e2, ← e1, mul_sμ_succ _ hp 1, pow_one, e1_p2 φ M hp, e1_p φ M hp]
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp; ring

lemma e2_p3 : e2 φ M (p ^ 3) = Wg φ M p / p ^ 2 := by
  rw [e2, ← e1, mul_sμ_succ _ hp 2, e1_p2 φ M hp,
    show (p ^ 3 : ℕ) = p ^ (0 + 3) by ring, e1_high φ M hp 0]
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp; ring

lemma e2_high (i : ℕ) : e2 φ M (p ^ (i + 4)) = 0 := by
  rw [e2, ← e1, show i + 4 = (i + 3) + 1 by ring, mul_sμ_succ _ hp,
    show i + 3 + 1 = (i + 1) + 3 by ring, e1_high φ M hp, e1_high φ M hp]; ring

end local_values

/-! ## Absolute convergence: `Σ |e(n)| n^δ < ∞` for `0 ≤ δ < 1/2` -/

/-- `|e(n)| n^δ`. -/
noncomputable def absW (e : ArithmeticFunction ℝ) (δ : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => |e n| * (n : ℝ) ^ δ, by simp⟩

lemma absW_apply (e : ArithmeticFunction ℝ) (δ : ℝ) (n : ℕ) : absW e δ n = |e n| * (n : ℝ) ^ δ := rfl

lemma absW_mult {e : ArithmeticFunction ℝ} (he : e.IsMultiplicative) (δ : ℝ) :
    (absW e δ).IsMultiplicative :=
  ⟨by simp [absW_apply, he.map_one], fun {m n} hmn => by
    rw [absW_apply, absW_apply, absW_apply, he.map_mul_of_coprime hmn, abs_mul, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]; ring⟩

lemma absW_nonneg (e : ArithmeticFunction ℝ) (δ : ℝ) (n : ℕ) : 0 ≤ absW e δ n := by
  rw [absW_apply]; positivity

lemma cast_pow_rpow (p j : ℕ) (δ : ℝ) : ((p ^ j : ℕ) : ℝ) ^ δ = ((p : ℝ) ^ δ) ^ j := by
  push_cast
  rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]

lemma rpow_two_delta {x δ : ℝ} (hx : 0 < x) : x ^ (2 * δ - 2) = (x ^ δ) ^ 2 / x ^ 2 := by
  rw [show 2 * δ - 2 = δ * ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_sub hx,
    Real.rpow_mul_natCast hx.le, Real.rpow_natCast]

/-- A prime not dividing `6|k|` is at least 5. -/
lemma five_le_of_not_dvd {k : ℤ} {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ 6 * k.natAbs) : (5 : ℝ) ≤ p := by
  have h2 : p ≠ 2 := by rintro rfl; exact h (Dvd.dvd.mul_right (by norm_num) _)
  have h3 : p ≠ 3 := by rintro rfl; exact h (Dvd.dvd.mul_right (by norm_num) _)
  have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  have := hp.two_le
  exact_mod_cast (show 5 ≤ p by omega)

/-- **One-pole analogue of Merdy, Lemma 3.2 (general `k`).** For `v = 1/(p-4)` on squarefree `n` coprime to `6k`,
`v = (1/n) * e₁` with `Σ |e₁(n)| n^δ < ∞` for `0 ≤ δ < 1/2`. -/
theorem summable_e1_v {k : ℤ} (hk : k ≠ 0) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) :
    Summable fun n : ℕ => |e1 (fun p => HypT.v p) (6 * k.natAbs) n| * (n : ℝ) ^ δ := by
  set M := 6 * k.natAbs with hMdef
  have hM : 0 < M := by have := Int.natAbs_pos.2 hk; omega
  refine summable_of_local (absW (e1 _ M) δ) (absW_mult (e1_mult _ M) δ) (absW_nonneg _ δ) 2
    (fun p j hp hj => by rw [absW_apply, show j = (j - 3) + 3 by omega, e1_high _ _ hp]; simp) ?_
  refine Summable.of_nonneg_of_le (fun p => sum_nonneg fun j _ => absW_nonneg _ δ _) (fun p => ?_)
    ((Nat.Primes.summable_rpow.2 (show 2 * δ - 2 < -1 by linarith)).mul_left (25 + (M : ℝ)))
  have hp := p.prop
  rw [show Icc 1 2 = {1, 2} by ext j; simp; omega, sum_pair (by norm_num), absW_apply, absW_apply,
    pow_one, cast_pow_rpow, e1_p _ _ hp, e1_p2 _ _ hp, W_prime _ _ hp, rpow_two_delta (by exact_mod_cast hp.pos)]
  set x : ℝ := ((p : ℕ) : ℝ) with hx
  have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast hp.one_lt.le
  set a := x ^ δ with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow hx1 hδ0
  have haa : a ≤ a ^ 2 := by nlinarith
  have hxpos : 0 < x := by linarith
  by_cases hd : (p : ℕ) ∣ M
  · rw [if_pos hd]
    have hpM : x ≤ M := by rw [hx]; exact_mod_cast Nat.le_of_dvd hM hd
    simp only [zero_sub, zero_div, neg_zero, abs_zero, zero_mul, add_zero, abs_neg]
    rw [abs_of_pos (by positivity)]
    have : x * a ≤ M * a ^ 2 := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hxpos]
    have h2 : (25 + (M : ℝ)) * (a ^ 2 / x ^ 2) * x = (25 + M) * a ^ 2 / x := by field_simp
    rw [h2, le_div_iff₀ hxpos]; nlinarith
  · rw [if_neg hd]
    have h5 := five_le_of_not_dvd hp hd
    simp only [HypT.v]
    have b1 : |1 / (x - 4) - 1 / x| ≤ 20 / x ^ 2 := by
      rw [abs_of_nonneg (by rw [div_sub_div _ _ (by linarith) (by linarith)]; apply div_nonneg <;> nlinarith),
        div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    have b2 : |-(1 / (x - 4) / x)| ≤ 5 / x ^ 2 := by
      rw [abs_neg, abs_of_nonneg (by apply div_nonneg <;> [apply div_nonneg <;> linarith; linarith]),
        div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    calc |1 / (x - 4) - 1 / x| * a + |-(1 / (x - 4) / x)| * a ^ 2
        ≤ 20 / x ^ 2 * a ^ 2 + 5 / x ^ 2 * a ^ 2 := by
          gcongr
      _ = 25 * (a ^ 2 / x ^ 2) := by ring
      _ ≤ (25 + M) * (a ^ 2 / x ^ 2) := by gcongr; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

/-- **Merdy, Lemma 3.2, two poles (general `k`).** For `u = 2/(p-4)` on squarefree `n` coprime to
`6k`, `u = (1/n) * (1/n) * e₂` with `Σ |e₂(n)| n^δ < ∞` for `0 ≤ δ < 1/2`. -/
theorem summable_e2_u {k : ℤ} (hk : k ≠ 0) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) :
    Summable fun n : ℕ => |e2 (fun p => HypT.u p) (6 * k.natAbs) n| * (n : ℝ) ^ δ := by
  set M := 6 * k.natAbs with hMdef
  have hM : 0 < M := by have := Int.natAbs_pos.2 hk; omega
  refine summable_of_local (absW (e2 _ M) δ) (absW_mult (e2_mult _ M) δ) (absW_nonneg _ δ) 3
    (fun p j hp hj => by rw [absW_apply, show j = (j - 4) + 4 by omega, e2_high _ _ hp]; simp) ?_
  refine Summable.of_nonneg_of_le (fun p => sum_nonneg fun j _ => absW_nonneg _ δ _) (fun p => ?_)
    ((Nat.Primes.summable_rpow.2 (show 2 * δ - 2 < -1 by linarith)).mul_left (71 + 2 * (M : ℝ)))
  have hp := p.prop
  rw [show Icc 1 3 = {1, 2, 3} by ext j; simp; omega, sum_insert (by simp), sum_pair (by norm_num),
    absW_apply, absW_apply, absW_apply, pow_one, cast_pow_rpow, cast_pow_rpow, e2_p _ _ hp,
    e2_p2 _ _ hp, e2_p3 _ _ hp, W_prime _ _ hp, rpow_two_delta (by exact_mod_cast hp.pos)]
  set x : ℝ := ((p : ℕ) : ℝ) with hx
  have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast hp.one_lt.le
  set a := x ^ δ with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow hx1 hδ0
  have hax : a ≤ x := by
    rw [ha]; calc x ^ δ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have haa : a ≤ a ^ 2 := by nlinarith
  have hxpos : 0 < x := by linarith
  by_cases hd : (p : ℕ) ∣ M
  · rw [if_pos hd]
    have hpM : x ≤ M := by rw [hx]; exact_mod_cast Nat.le_of_dvd hM hd
    simp only [zero_sub, mul_zero, zero_div, neg_zero, zero_add, abs_zero, zero_mul, add_zero, abs_neg]
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have e : 2 / x * a + 1 / x ^ 2 * a ^ 2 = (2 * x * a + a ^ 2) / x ^ 2 := by field_simp
    rw [e, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  · rw [if_neg hd]
    have h5 := five_le_of_not_dvd hp hd
    simp only [HypT.u]
    have b1 : |2 / (x - 4) - 2 / x| ≤ 40 / x ^ 2 := by
      rw [abs_of_nonneg (by rw [div_sub_div _ _ (by linarith) (by linarith)]; apply div_nonneg <;> nlinarith),
        div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    have b2 : |-(2 * (2 / (x - 4)) / x) + 1 / x ^ 2| ≤ 21 / x ^ 2 := by
      have c1 : 0 ≤ 2 * (2 / (x - 4)) / x := by
        apply div_nonneg _ hxpos.le; apply mul_nonneg (by norm_num); apply div_nonneg <;> linarith
      have c2 : 2 * (2 / (x - 4)) / x ≤ 20 / x ^ 2 := by
        rw [mul_div_assoc', div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith
      have c3 : 0 ≤ 1 / x ^ 2 := by positivity
      rw [abs_le]; constructor
      · rw [show -(21 / x ^ 2) = -(20 / x ^ 2) - 1 / x ^ 2 by ring]; linarith
      · rw [show (21 : ℝ) / x ^ 2 = 20 / x ^ 2 + 1 / x ^ 2 by ring]; linarith
    have b3 : |2 / (x - 4) / x ^ 2| ≤ 10 / x ^ 3 := by
      rw [abs_of_nonneg (by apply div_nonneg <;> [apply div_nonneg <;> linarith; positivity]),
        div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    have t3 : 10 / x ^ 3 * a ^ 3 ≤ 10 * (a ^ 2 / x ^ 2) := by
      rw [show 10 / x ^ 3 * a ^ 3 = 10 * (a ^ 2 / x ^ 2) * (a / x) by field_simp]
      have : a / x ≤ 1 := (div_le_one hxpos).2 hax
      have : 0 ≤ 10 * (a ^ 2 / x ^ 2) := by positivity
      nlinarith
    calc |2 / (x - 4) - 2 / x| * a + (|-(2 * (2 / (x - 4)) / x) + 1 / x ^ 2| * a ^ 2
          + |2 / (x - 4) / x ^ 2| * a ^ 3)
        ≤ 40 / x ^ 2 * a ^ 2 + (21 / x ^ 2 * a ^ 2 + 10 / x ^ 3 * a ^ 3) := by
          gcongr
      _ ≤ 40 / x ^ 2 * a ^ 2 + (21 / x ^ 2 * a ^ 2 + 10 * (a ^ 2 / x ^ 2)) := by gcongr
      _ = 71 * (a ^ 2 / x ^ 2) := by ring
      _ ≤ (71 + 2 * M) * (a ^ 2 / x ^ 2) := by gcongr; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

end MS
