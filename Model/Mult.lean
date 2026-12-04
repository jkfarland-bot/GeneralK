module

public import Model.Shape

@[expose] public section

/-!
# Summability of multiplicative functions from local bounds

For a nonnegative multiplicative `h` vanishing on `p^j` for `j > K`, the partial sums are bounded by
the Euler product `∏_{p<N} Σ_{j≤K} h(p^j)`; so `Σ_p Σ_{1≤j≤K} h(p^j) < ∞` implies `Σ_n h(n) < ∞`.
-/

open Finset ArithmeticFunction
namespace MS

theorem sum_range_le_prod (h : ArithmeticFunction ℝ) (hm : h.IsMultiplicative) (h0 : ∀ n, 0 ≤ h n)
    (K : ℕ) (hK : ∀ p j : ℕ, p.Prime → K < j → h (p ^ j) = 0) (N : ℕ) :
    ∑ n ∈ range N, h n ≤ ∏ p ∈ N.primesBelow, ∑ j ∈ range (K + 1), h (p ^ j) := by
  set Q := ∏ p ∈ N.primesBelow, p ^ K with hQ
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primesBelow hp).ne_zero
  have step1 : ∑ n ∈ range N, h n ≤ ∑ d ∈ Q.divisors, h d := by
    rw [← sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ => h0 d
    intro n hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨hnN, hn0⟩ := hn
    have hn0' : n ≠ 0 := by rintro rfl; exact hn0 (by simp)
    refine Nat.mem_divisors.2 ⟨?_, hQ0⟩
    have hle : ∀ p ∈ n.primeFactors, n.factorization p ≤ K := by
      intro p hp
      by_contra hc; push Not at hc
      apply hn0
      rw [hm.multiplicative_factorization h hn0', Finsupp.prod]
      exact Finset.prod_eq_zero (by simpa using hp) (hK p _ (Nat.prime_of_mem_primeFactors hp) hc)
    calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0']
          rw [Finsupp.prod, Nat.support_factorization]
      _ ∣ ∏ p ∈ n.primeFactors, p ^ K :=
          Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (hle p hp)
      _ ∣ Q := by
          apply Finset.prod_dvd_prod_of_subset
          intro p hp
          have hpn : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0') (Nat.dvd_of_mem_primeFactors hp)
          exact Nat.mem_primesBelow.2 ⟨by omega, Nat.prime_of_mem_primeFactors hp⟩
  have step2 : ∑ d ∈ Q.divisors, h d = ∏ p ∈ N.primesBelow, ∑ j ∈ range (K + 1), h (p ^ j) := by
    rw [← coe_mul_zeta_apply, hQ, (hm.mul isMultiplicative_zeta.natCast).map_prod]
    · refine prod_congr rfl fun p hp => ?_
      rw [coe_mul_zeta_apply, Nat.divisors_prime_pow (Nat.prime_of_mem_primesBelow hp), sum_map]
      rfl
    · intro p hp q hq hpq
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primesBelow hp)
        (Nat.prime_of_mem_primesBelow hq)).2 hpq)
  linarith

theorem summable_of_local (h : ArithmeticFunction ℝ) (hm : h.IsMultiplicative) (h0 : ∀ n, 0 ≤ h n)
    (K : ℕ) (hK : ∀ p j : ℕ, p.Prime → K < j → h (p ^ j) = 0)
    (hS : Summable fun p : Nat.Primes => ∑ j ∈ Icc 1 K, h ((p : ℕ) ^ j)) :
    Summable fun n => h n := by
  set a : ℕ → ℝ := fun p => ∑ j ∈ Icc 1 K, h (p ^ j) with ha
  have ha0 : ∀ p, 0 ≤ a p := fun p => sum_nonneg fun j _ => h0 _
  have hloc : ∀ p, ∑ j ∈ range (K + 1), h (p ^ j) = 1 + a p := by
    intro p
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), pow_zero, hm.map_one]
    rfl
  refine summable_of_sum_range_le h0 (c := Real.exp (∑' p : Nat.Primes, a p)) fun N => ?_
  calc ∑ n ∈ range N, h n ≤ ∏ p ∈ N.primesBelow, ∑ j ∈ range (K + 1), h (p ^ j) :=
        sum_range_le_prod h hm h0 K hK N
    _ = ∏ p ∈ N.primesBelow, (1 + a p) := prod_congr rfl fun p _ => hloc p
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (a p) :=
        prod_le_prod₀ (fun p _ => by linarith [ha0 p]) fun p _ => by
          linarith [Real.add_one_le_exp (a p)]
    _ = Real.exp (∑ p ∈ N.primesBelow, a p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' p : Nat.Primes, a p) := by
        apply Real.exp_le_exp.2
        have hinj : Set.InjOn (fun p : Nat.Primes => (p : ℕ))
            ((fun p : Nat.Primes => (p : ℕ)) ⁻¹' (N.primesBelow : Set ℕ)) :=
          Subtype.val_injective.injOn
        rw [← sum_preimage (fun p : Nat.Primes => (p : ℕ)) N.primesBelow hinj a fun x hx hr =>
          absurd ⟨⟨x, Nat.prime_of_mem_primesBelow hx⟩, rfl⟩ hr]
        exact hS.sum_le_tsum _ (fun p _ => ha0 p)

end MS
