module

public import GS.Defs
public import GS.H

@[expose] public section

open Filter Topology Real ArithmeticFunction
namespace GS

/-- `h` as an arithmetic function. -/
noncomputable def hA : ArithmeticFunction ℝ := ⟨hfun, hfun_zero⟩
/-- `n ↦ 1/n`. -/
noncomputable def iA : ArithmeticFunction ℝ := ⟨fun n => (n:ℝ)⁻¹, by simp⟩
/-- `g = h ⋆ (1/n)`. -/
noncomputable def gA : ArithmeticFunction ℝ := hA * iA
/-- `Φ = g ⋆ 1`, so `Φ(m) = ∑_{n ∣ m} g(n)`. -/
noncomputable def PhiA : ArithmeticFunction ℝ := gA * (zeta : ArithmeticFunction ℝ)

lemma hA_apply (n : ℕ) : hA n = hfun n := rfl
lemma iA_apply (n : ℕ) : iA n = (n:ℝ)⁻¹ := rfl

lemma isMultiplicative_hA : IsMultiplicative hA := ⟨hfun_one, fun hmn => hfun_mul hmn⟩
lemma isMultiplicative_iA : IsMultiplicative iA :=
  ⟨by simp [iA_apply], fun {m n} _ => by simp only [iA_apply]; push_cast; rw [mul_inv]⟩
lemma isMultiplicative_PhiA : IsMultiplicative PhiA :=
  (isMultiplicative_hA.mul isMultiplicative_iA).mul isMultiplicative_zeta.natCast

lemma gA_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    gA (p ^ i) = ∑ j ∈ Finset.range (i + 1), hfun (p ^ j) * ((p:ℝ) ^ (i - j))⁻¹ := by
  rw [gA, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => hA a * iA b),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [hA_apply, iA_apply, Nat.pow_div hj' hp.pos]; push_cast; rfl

lemma gA_one : gA 1 = 1 := (isMultiplicative_hA.mul isMultiplicative_iA).1

lemma gA_prime {p : ℕ} (hp : p.Prime) : gA p = (p:ℝ)⁻¹ + hloc p 1 := by
  have := gA_prime_pow hp 1
  rw [pow_one] at this
  rw [this, Finset.sum_range_succ, Finset.sum_range_one, hfun_prime_pow hp, hfun_prime_pow hp]
  simp [hloc]

lemma gA_prime_pow_ge_two {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : 2 ≤ i) : gA (p ^ i) = 0 := by
  rw [gA_prime_pow hp]
  have hsub : Finset.range 3 ⊆ Finset.range (i + 1) := Finset.range_subset_range.2 (by omega)
  rw [← Finset.sum_subset hsub (fun j hj hj3 => by
    rw [hfun_prime_pow hp, hloc_eq_zero (by simpa using hj3), zero_mul])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    hfun_prime_pow hp]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [show k + 2 - 0 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
    show k + 2 - 2 = k by omega]
  simp only [hloc]
  by_cases h2 : p = 2
  · subst h2; norm_num; field_simp; ring
  · have hp3 : (3:ℝ) ≤ p := by
      have : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h2); exact_mod_cast this
    have : (p:ℝ) - 2 ≠ 0 := by linarith
    simp [h2]; field_simp; ring

/-- Local value of `Φ` at `p^a`, `a ≥ 1`. -/
lemma PhiA_prime_pow {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : 1 ≤ a) :
    PhiA (p ^ a) = if p = 2 then 1 else ((p:ℝ) - 1) / (p - 2) := by
  rw [PhiA, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  have hsub : Finset.range 2 ⊆ Finset.range (a + 1) := Finset.range_subset_range.2 (by omega)
  rw [← Finset.sum_subset hsub (fun i hi hi2 => gA_prime_pow_ge_two hp (by simp at hi2; omega))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, gA_one,
    gA_prime hp, hloc]
  by_cases h2 : p = 2
  · subst h2; norm_num
  · have hp3 : (3:ℝ) ≤ p := by
      have : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h2); exact_mod_cast this
    have : (p:ℝ) - 2 ≠ 0 := by linarith
    have : (p:ℝ) ≠ 0 := by linarith
    simp [h2]; field_simp; ring

/-- Product formula: `Φ(m) = ∏_{p ∣ m, p > 2} (p-1)/(p-2)`. -/
lemma PhiA_eq_prod {m : ℕ} (hm : m ≠ 0) :
    PhiA m = ∏ p ∈ m.primeFactors.filter (2 < ·), ((p:ℝ) - 1) / ((p:ℝ) - 2) := by
  rw [isMultiplicative_PhiA.multiplicative_factorization _ hm, Finsupp.prod,
    Nat.support_factorization, Finset.prod_filter]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [PhiA_prime_pow hpp (Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization])))]
  by_cases h2 : p = 2
  · simp [h2]
  · have : 2 < p := lt_of_le_of_ne hpp.two_le (Ne.symm h2)
    simp [h2, this]

/-- `𝔖(h) = 2 C₂ Φ(|h|/2)` for even `h ≠ 0`. -/
lemma pairSingularSeries_eq {h : ℤ} (h0 : h ≠ 0) (he : Even h) :
    pairSingularSeries h = 2 * twinPrimeConstant * PhiA (h.natAbs / 2) := by
  obtain ⟨m, hm⟩ : ∃ m, h.natAbs = 2 * m := by
    have : Even h.natAbs := Int.natAbs_even.2 he
    obtain ⟨m, hm⟩ := this; exact ⟨m, by omega⟩
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact h0 hm
  rw [pairSingularSeries, if_pos ⟨h0, he⟩, hm, Nat.mul_div_cancel_left _ (by norm_num),
    PhiA_eq_prod hm0, Nat.primeFactors_mul (by norm_num) hm0, Finset.filter_union,
    Nat.Prime.primeFactors Nat.prime_two]
  congr 1

end GS
