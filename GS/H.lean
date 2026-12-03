module

public import Mathlib

@[expose] public section

open Filter Topology Real
namespace GS

/-- Local values of `h` at `p^k`. -/
noncomputable def hloc (p k : ℕ) : ℝ :=
  if k = 0 then 1
  else if p = 2 then (if k = 1 then -1 / 2 else 0)
  else if k = 1 then 2 / ((p:ℝ) * (p - 2))
  else if k = 2 then -1 / ((p:ℝ) * (p - 2)) else 0

/-- The multiplicative function `h` with `g = (1/n) ⋆ h`. -/
noncomputable def hfun (d : ℕ) : ℝ := if d = 0 then 0 else d.factorization.prod hloc

@[simp] lemma hfun_zero : hfun 0 = 0 := by simp [hfun]
@[simp] lemma hfun_one : hfun 1 = 1 := by simp [hfun]

/-- A generic multiplicativity lemma for functions defined from the factorization. -/
lemma prod_factorization_mul {β : Type*} [CommMonoid β] (g : ℕ → ℕ → β) {m n : ℕ}
    (hmn : Nat.Coprime m n) :
    (m * n).factorization.prod g = m.factorization.prod g * n.factorization.prod g := by
  rw [Nat.factorization_mul_of_coprime hmn]
  refine Finsupp.prod_add_index_of_disjoint ?_ g
  rw [Nat.support_factorization, Nat.support_factorization]
  exact hmn.disjoint_primeFactors

lemma hfun_mul {m n : ℕ} (hmn : Nat.Coprime m n) : hfun (m * n) = hfun m * hfun n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [hfun, mul_ne_zero hm hn, hm, hn, if_false]
  exact prod_factorization_mul hloc hmn

lemma hfun_prime_pow {p k : ℕ} (hp : p.Prime) : hfun (p ^ k) = hloc p k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [hloc]
  rw [hfun, if_neg (pow_ne_zero _ hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index (by simp [hloc])]

lemma hloc_eq_zero {p k : ℕ} (hk : 3 ≤ k) : hloc p k = 0 := by
  unfold hloc; split_ifs <;> first | rfl | omega

/-- `h(d) ≠ 0` forces every exponent to be at most `2`. -/
lemma factorization_le_two_of_hfun_ne {d p : ℕ} (hd : hfun d ≠ 0) : d.factorization p ≤ 2 := by
  by_contra hlt
  push Not at hlt
  apply hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  rw [hfun, if_neg hd0, Finsupp.prod]
  apply Finset.prod_eq_zero (i := p)
  · rw [Finsupp.mem_support_iff]; omega
  · exact hloc_eq_zero hlt

end GS
