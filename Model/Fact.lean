module

public import Mathlib

@[expose] public section

open Finset
namespace MS

/-- Sum over squarefree divisors coprime to `M` of a prime-multiplicative weight. -/
theorem sum_sqfree_divisors (φ : ℕ → ℝ) {n : ℕ} (M : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d.Coprime M), ∏ p ∈ d.primeFactors, φ p
      = ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ M), (1 + φ p) := by
  rw [prod_one_add]
  refine Finset.sum_nbij' (fun d => d.primeFactors) (fun t => ∏ p ∈ t, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    rw [mem_powerset]
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    simp only [mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨hpp, hpd.trans hd.1.1, hn⟩, fun hpM => ?_⟩
    exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hpd hd.2.2) hpM)
  · intro t ht
    rw [mem_powerset] at ht
    have hprime : ∀ p ∈ t, p.Prime := fun p hp => by
      have := ht hp; simp only [mem_filter, Nat.mem_primeFactors] at this; exact this.1.1
    simp only [mem_filter, Nat.mem_divisors]
    refine ⟨⟨Finset.prod_primes_dvd n (fun p hp => (hprime p hp).prime) (fun p hp => by
        have := ht hp; simp only [mem_filter, Nat.mem_primeFactors] at this; exact this.1.2.1), hn⟩, ?_, ?_⟩
    · exact Finset.squarefree_prod_of_pairwise_isCoprime
        (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp <|
          (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq)
        (fun p hp => (hprime p hp).prime.squarefree)
    · refine Nat.Coprime.prod_left (fun p hp => ?_)
      have := ht hp; simp only [mem_filter] at this
      exact (Nat.Prime.coprime_iff_not_dvd (hprime p hp)).2 this.2
  · intro d hd
    simp only [mem_filter] at hd
    exact Nat.prod_primeFactors_of_squarefree hd.2.1
  · intro t ht
    rw [mem_powerset] at ht
    exact Nat.primeFactors_prod (fun p hp => by
      have := ht hp; simp only [mem_filter, Nat.mem_primeFactors] at this; exact this.1.1)
  · intro d _; rfl

end MS
