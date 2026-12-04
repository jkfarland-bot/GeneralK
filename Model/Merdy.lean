module

public import Model.Rho
public import Model.Fact

@[expose] public section

open Filter Topology Real Finset
namespace MS

/-- `p = 2`, or `p = 3 ∤ k`: the primes where the local factor is not of Merdy's product type. -/
def special (k : ℤ) (p : ℕ) : Prop := p = 2 ∨ (p = 3 ∧ ¬ (3 : ℤ) ∣ k)

instance (k : ℤ) (p : ℕ) : Decidable (special k p) := by unfold special; infer_instance

lemma ek_special {k h : ℤ} {p : ℕ} (hs : special k p) : ek k h p = rloc k h p := by
  unfold special at hs; unfold ek; rw [if_pos hs]

lemma ek_dividing {k h : ℤ} {p : ℕ} (hs : ¬ special k p) (hk : (p : ℤ) ∣ k) :
    ek k h p = if (p : ℤ) ∣ h then 1 + HypT.u' p else 1 := by
  unfold special at hs; unfold ek; rw [if_neg hs, if_pos hk]; split_ifs <;> ring

/-- At a generic prime the three classes `0, k, -k` are exclusive, so the sum factorises. -/
lemma ek_generic {k h : ℤ} {p : ℕ} (hp : p.Prime) (hs : ¬ special k p) (hk : ¬ (p : ℤ) ∣ k) :
    ek k h p = (if (p : ℤ) ∣ h then 1 + HypT.u p else 1)
      * (if (p : ℤ) ∣ h - k then 1 + HypT.v p else 1)
      * (if (p : ℤ) ∣ h + k then 1 + HypT.v p else 1) := by
  have hp2 : p ≠ 2 := fun e => hs (Or.inl e)
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hk2 : ¬ (p : ℤ) ∣ 2 * k := by
    intro hd
    rcases hp'.dvd_or_dvd hd with h2 | h2
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h2))
    · exact hk h2
  unfold special at hs; unfold ek; rw [if_neg hs, if_neg hk]
  by_cases a : (p : ℤ) ∣ h
  · have b : ¬ (p : ℤ) ∣ h - k := fun e => hk (by have := dvd_sub a e; simpa using this)
    have c : ¬ (p : ℤ) ∣ h + k := fun e => hk (by have := dvd_sub e a; simpa using this)
    simp [a, b, c]
  · by_cases b : (p : ℤ) ∣ h - k
    · have c : ¬ (p : ℤ) ∣ h + k := fun e => hk2 (by
        have := dvd_sub e b; ring_nf at this ⊢; simpa [mul_comm] using this)
      simp [a, b, c]
    · simp only [a, b, if_false]; split_ifs <;> ring

/-- `N = 6 |h (h - k)(h + k)|`. -/
def bigN (k h : ℤ) : ℕ := 6 * (h * (h - k) * (h + k)).natAbs

lemma tprod_ek_eq_prod {k h : ℤ} (h0 : h ≠ 0) (h1 : h ≠ k) (h2 : h ≠ -k) :
    ∏' p : Nat.Primes, ek k h p = ∏ q ∈ (bigN k h).primeFactors, ek k h q := by
  rw [tprod_eq_prod (ek_hasFinite k h (natAbs_ne h0 h1 h2))]
  exact prod_preimage (fun p : Nat.Primes => (p : ℕ)) _ _ (ek k h) (fun x hx hr =>
    absurd ⟨⟨x, Nat.prime_of_mem_primeFactors hx⟩, rfl⟩ hr)

/-- `Σ_{d ∣ n, d squarefree, (d, M) = 1} ∏_{p ∣ d} φ(p)`. -/
noncomputable def sqfSum (φ : ℕ → ℝ) (n M : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d.Coprime M), ∏ p ∈ d.primeFactors, φ p

lemma two_dvd_iff' {q : ℕ} (hq : q.Prime) : q ∣ 2 ↔ q = 2 :=
  Nat.prime_dvd_prime_iff_eq hq Nat.prime_two

lemma six_dvd_iff {q : ℕ} (hq : q.Prime) (k : ℤ) :
    q ∣ 6 * k.natAbs ↔ q = 2 ∨ q = 3 ∨ (q : ℤ) ∣ k := by
  rw [Nat.Prime.dvd_mul hq, show (6 : ℕ) = 2 * 3 from rfl, Nat.Prime.dvd_mul hq,
    Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
    Int.ofNat_dvd_left]
  tauto

/-- Five-factor form of the local factor at a prime `q`. -/
lemma ek_five {k h : ℤ} {q : ℕ} (hq : q.Prime) :
    ek k h q = (if special k q then rloc k h q else 1)
      * (if q ∣ h.natAbs ∧ q ∣ k.natAbs ∧ ¬ q ∣ 2 then 1 + HypT.u' q else 1)
      * (if q ∣ h.natAbs ∧ ¬ q ∣ 6 * k.natAbs then 1 + HypT.u q else 1)
      * (if q ∣ (h - k).natAbs ∧ ¬ q ∣ 6 * k.natAbs then 1 + HypT.v q else 1)
      * (if q ∣ (h + k).natAbs ∧ ¬ q ∣ 6 * k.natAbs then 1 + HypT.v q else 1) := by
  by_cases hs : special k q
  · rw [ek_special hs]
    have h6 : q ∣ 6 * k.natAbs := by
      rw [six_dvd_iff hq]; rcases hs with e | ⟨e, -⟩ <;> simp [e]
    have hd : ¬ (q ∣ h.natAbs ∧ q ∣ k.natAbs ∧ ¬ q ∣ 2) := by
      rintro ⟨-, hk, h2⟩
      rw [two_dvd_iff' hq] at h2
      rcases hs with e | ⟨rfl, h3⟩
      · exact h2 e
      · exact h3 (by exact_mod_cast Int.ofNat_dvd_left.2 hk)
    simp [hs, h6, hd]
  · have h2 : ¬ q ∣ 2 := by rw [two_dvd_iff' hq]; exact fun e => hs (Or.inl e)
    by_cases hk : (q : ℤ) ∣ k
    · rw [ek_dividing hs hk]
      have h6 : q ∣ 6 * k.natAbs := (six_dvd_iff hq k).2 (Or.inr (Or.inr hk))
      have hk' : q ∣ k.natAbs := Int.ofNat_dvd_left.1 hk
      simp only [hs, h6, h2, hk', ← Int.ofNat_dvd_left, ite_false, not_true, and_false, and_true,
        not_false_eq_true, mul_one, one_mul]
    · have h6 : ¬ q ∣ 6 * k.natAbs := by
        rw [six_dvd_iff hq]
        rintro (e | e | e)
        · exact hs (Or.inl e)
        · subst e; exact hs (Or.inr ⟨rfl, by exact_mod_cast hk⟩)
        · exact hk e
      have hk' : ¬ q ∣ k.natAbs := fun e => hk (Int.ofNat_dvd_left.2 e)
      rw [ek_generic hq hs hk]
      simp only [hs, h6, h2, hk', ← Int.ofNat_dvd_left, ite_false, and_false,
        not_false_eq_true, and_true, one_mul]

lemma bigN_ne {k h : ℤ} (h0 : h ≠ 0) (h1 : h ≠ k) (h2 : h ≠ -k) : bigN k h ≠ 0 := by
  unfold bigN; have := natAbs_ne h0 h1 h2; omega

lemma dvd_bigN_h (k h : ℤ) : h.natAbs ∣ bigN k h := by
  unfold bigN; rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _) _

lemma dvd_bigN_hk (k h : ℤ) : (h - k).natAbs ∣ bigN k h := by
  unfold bigN; rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_left dvd_rfl _) _) _

lemma dvd_bigN_hk' (k h : ℤ) : (h + k).natAbs ∣ bigN k h := by
  unfold bigN; rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_left dvd_rfl _) _

lemma filter_pf {N n M : ℕ} (hN : N ≠ 0) (hn : n ≠ 0) (hd : n ∣ N) :
    N.primeFactors.filter (fun q => q ∣ n ∧ ¬ q ∣ M) = n.primeFactors.filter (fun q => ¬ q ∣ M) := by
  ext q; simp only [mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hq, -, -⟩, hqn, hM⟩; exact ⟨⟨hq, hqn, hn⟩, hM⟩
  · rintro ⟨⟨hq, hqn, -⟩, hM⟩; exact ⟨⟨hq, hqn.trans hd, hN⟩, hqn, hM⟩

/-- **Merdy's factorisation of `ρ_k(h)`'s variable part into squarefree divisor sums.**
`∏_p e_k(h, p) = (local factors at 2, 3) · Σ_{d ∣ (h,k)} u'(d) · Σ_{a ∣ h} u(a) · Σ_{b ∣ h-k} v(b)
· Σ_{c ∣ h+k} v(c)`, with `d` odd squarefree and `a, b, c` squarefree coprime to `6k`. -/
theorem tprod_ek_merdy {k h : ℤ} (h0 : h ≠ 0) (h1 : h ≠ k) (h2 : h ≠ -k) :
    ∏' p : Nat.Primes, ek k h p
      = (rloc k h 2 * (if (3 : ℤ) ∣ k then 1 else rloc k h 3))
        * sqfSum (fun p => HypT.u' p) (Nat.gcd h.natAbs k.natAbs) 2
        * sqfSum (fun p => HypT.u p) h.natAbs (6 * k.natAbs)
        * sqfSum (fun p => HypT.v p) (h - k).natAbs (6 * k.natAbs)
        * sqfSum (fun p => HypT.v p) (h + k).natAbs (6 * k.natAbs) := by
  have hN := bigN_ne h0 h1 h2
  have ha : h.natAbs ≠ 0 := Int.natAbs_ne_zero.2 h0
  have hb : (h - k).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (sub_ne_zero.2 h1)
  have hc : (h + k).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (fun e => h2 (eq_neg_of_add_eq_zero_left e))
  have hg : Nat.gcd h.natAbs k.natAbs ≠ 0 := Nat.gcd_ne_zero_left ha
  rw [tprod_ek_eq_prod h0 h1 h2,
    prod_congr rfl (fun q hq => ek_five (Nat.prime_of_mem_primeFactors hq)),
    prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib]
  unfold sqfSum
  rw [sum_sqfree_divisors _ _ hg, sum_sqfree_divisors _ _ ha, sum_sqfree_divisors _ _ hb,
    sum_sqfree_divisors _ _ hc]
  simp only [← prod_filter]
  rw [filter_pf hN ha (dvd_bigN_h k h), filter_pf hN hb (dvd_bigN_hk k h),
    filter_pf hN hc (dvd_bigN_hk' k h)]
  congr 4
  · -- the special primes 2 and 3
    have h2N : 2 ∈ (bigN k h).primeFactors :=
      Nat.mem_primeFactors.2 ⟨Nat.prime_two, Dvd.dvd.mul_right (by norm_num) _, hN⟩
    have h3N : 3 ∈ (bigN k h).primeFactors :=
      Nat.mem_primeFactors.2 ⟨Nat.prime_three, Dvd.dvd.mul_right (by norm_num) _, hN⟩
    by_cases h3 : (3 : ℤ) ∣ k
    · have : (bigN k h).primeFactors.filter (special k) = {2} := by
        ext q; simp only [mem_filter, mem_singleton, special]
        constructor
        · rintro ⟨-, e | ⟨-, e⟩⟩; exact e; exact absurd h3 e
        · rintro rfl; exact ⟨h2N, Or.inl rfl⟩
      rw [this, prod_singleton, if_pos h3, mul_one]
    · have : (bigN k h).primeFactors.filter (special k) = {2, 3} := by
        ext q; simp only [mem_filter, mem_insert, mem_singleton, special]
        constructor
        · rintro ⟨-, e | ⟨e, -⟩⟩; exact Or.inl e; exact Or.inr e
        · rintro (rfl | rfl); exact ⟨h2N, Or.inl rfl⟩; exact ⟨h3N, Or.inr ⟨rfl, h3⟩⟩
      rw [this, prod_pair (by norm_num), if_neg h3]
  · -- primes dividing `k`
    refine prod_congr ?_ (fun _ _ => rfl)
    ext q; simp only [mem_filter, Nat.mem_primeFactors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hq, -, -⟩, hh, hk, h2'⟩; exact ⟨⟨hq, ⟨hh, hk⟩, hg⟩, h2'⟩
    · rintro ⟨⟨hq, ⟨hh, hk⟩, -⟩, h2'⟩; exact ⟨⟨hq, hh.trans (dvd_bigN_h k h), hN⟩, hh, hk, h2'⟩

end MS
