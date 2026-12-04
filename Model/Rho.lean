module

public import Model.Lattice

@[expose] public section

open Filter Topology Real
namespace MS

/-- Number of residues of `S` modulo `p`. -/
noncomputable def nu (p : ℕ) (S : Finset ℤ) : ℕ := (S.image (fun x : ℤ => (x : ZMod p))).card

/-- Local ratio `(1 - ν_p({0,k,h,h+k})/p) / (1 - ν_p({0,k})/p)²` of `𝔖({0,k,h,h+k}) / 𝔖({0,k})²`
(the `(1 - 1/p)^{-4}` normalisations cancel). -/
noncomputable def rloc (k h : ℤ) (p : ℕ) : ℝ :=
  (1 - (nu p {0, k, h, h + k} : ℝ) / p) / (1 - (nu p {0, k} : ℝ) / p) ^ 2

/-- `ρ_k(h) = 𝔖({0,k,h,h+k}) / 𝔖({0,k})²`, as an Euler product of local ratios. -/
noncomputable def rho (k h : ℤ) : ℝ := ∏' p : Nat.Primes, rloc k h p

section local_values
variable {p : ℕ} [hp : Fact p.Prime] {k h : ℤ}

lemma cast_eq_zero_iff (x : ℤ) : (x : ZMod p) = 0 ↔ (p : ℤ) ∣ x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd x p

lemma nu_pair_of_not_dvd (hk : ¬ (p : ℤ) ∣ k) : nu p {0, k} = 2 := by
  rw [nu, Finset.image_insert, Finset.image_singleton, Int.cast_zero]
  rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_singleton]; intro h0; exact hk ((cast_eq_zero_iff k).1 h0.symm))]
  simp

lemma nu_pair_of_dvd (hk : (p : ℤ) ∣ k) : nu p {0, k} = 1 := by
  rw [nu, Finset.image_insert, Finset.image_singleton, Int.cast_zero, (cast_eq_zero_iff k).2 hk]
  simp

/-- At a generic prime the four points are distinct. -/
lemma nu_four_generic (hp2 : p ≠ 2) (hk : ¬ (p : ℤ) ∣ k) (h0 : ¬ (p : ℤ) ∣ h)
    (h1 : ¬ (p : ℤ) ∣ h - k) (h2 : ¬ (p : ℤ) ∣ h + k) : nu p {0, k, h, h + k} = 4 := by
  rw [nu]
  simp only [Finset.image_insert, Finset.image_singleton, Int.cast_zero, Int.cast_add]
  have hk' : (k : ZMod p) ≠ 0 := fun e => hk ((cast_eq_zero_iff k).1 e)
  have hh' : (h : ZMod p) ≠ 0 := fun e => h0 ((cast_eq_zero_iff h).1 e)
  have hhk : (h : ZMod p) ≠ k := fun e => h1 ((cast_eq_zero_iff (h - k)).1 (by push_cast; rw [e, sub_self]))
  have hhk2 : (h : ZMod p) + k ≠ 0 := fun e => h2 ((cast_eq_zero_iff (h + k)).1 (by push_cast; exact e))
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp only [Finset.mem_singleton]; intro e
    apply hk'; have : (h : ZMod p) + k - h = h - h := by rw [← e]
    simpa using this
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun e => hhk e.symm, fun e => ?_⟩
    apply hh'; have : (k : ZMod p) - k = h + k - k := by rw [← e]
    simpa using this.symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => hk' e.symm, fun e => hh' e.symm, fun e => hhk2 e.symm⟩

lemma nu_four_zero (hk : ¬ (p : ℤ) ∣ k) (h0 : (p : ℤ) ∣ h) : nu p {0, k, h, h + k} = 2 := by
  have e : (h : ZMod p) = 0 := (cast_eq_zero_iff h).2 h0
  have : nu p {0, k, h, h + k} = nu p {0, k} := by
    rw [nu, nu]; simp only [Finset.image_insert, Finset.image_singleton, Int.cast_zero,
      Int.cast_add, e, zero_add]
    congr 1; ext x; simp
  rw [this, nu_pair_of_not_dvd hk]

lemma nu_four_pm (hp2 : p ≠ 2) (hk : ¬ (p : ℤ) ∣ k) (hpm : (p : ℤ) ∣ h - k ∨ (p : ℤ) ∣ h + k) :
    nu p {0, k, h, h + k} = 3 := by
  have hk' : (k : ZMod p) ≠ 0 := fun e => hk ((cast_eq_zero_iff k).1 e)
  have h2k : (2 : ZMod p) * k ≠ 0 := by
    refine mul_ne_zero ?_ hk'
    intro e
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast e
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
  rw [nu]
  simp only [Finset.image_insert, Finset.image_singleton, Int.cast_zero, Int.cast_add]
  rcases hpm with hm | hm
  · have e : (h : ZMod p) = k := by
      have := (cast_eq_zero_iff (h - k)).2 hm; push_cast at this; exact sub_eq_zero.1 this
    rw [e]
    set K : ZMod p := (k : ZMod p)
    have : ({0, K, K, K + K} : Finset (ZMod p)) = {0, K, K + K} := by
      ext x; simp
    rw [this, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; intro e2; apply hk'
      have : (k : ZMod p) + k - k = k - k := by rw [← e2]
      simpa using this
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun e2 => hk' e2.symm, fun e2 => h2k ?_⟩; rw [two_mul]; exact e2.symm
  · have e : (h : ZMod p) = -k := by
      have := (cast_eq_zero_iff (h + k)).2 hm; push_cast at this; exact eq_neg_of_add_eq_zero_left this
    rw [e, neg_add_cancel]
    set K : ZMod p := (k : ZMod p)
    have : ({0, K, -K, 0} : Finset (ZMod p)) = {0, K, -K} := by
      ext x; simp; tauto
    rw [this, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; intro e2; apply h2k
      rw [two_mul]; nth_rewrite 2 [e2]; simp
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e2 => hk' e2.symm, fun e2 => hk' (neg_eq_zero.1 e2.symm)⟩

lemma nu_four_dvd_k (hk : (p : ℤ) ∣ k) : nu p {0, k, h, h + k} = if (p : ℤ) ∣ h then 1 else 2 := by
  have ek : (k : ZMod p) = 0 := (cast_eq_zero_iff k).2 hk
  rw [nu]
  simp only [Finset.image_insert, Finset.image_singleton, Int.cast_zero, Int.cast_add, ek, add_zero]
  split_ifs with h0
  · rw [(cast_eq_zero_iff h).2 h0]; simp
  · have : (h : ZMod p) ≠ 0 := fun e => h0 ((cast_eq_zero_iff h).1 e)
    set Hh : ZMod p := (h : ZMod p)
    have hs : ({0, 0, Hh, Hh} : Finset (ZMod p)) = {0, Hh} := by ext x; simp
    rw [hs, Finset.card_insert_of_notMem (by simpa using this.symm)]; simp

end local_values

/-- Generic local constant `A_p = p(p-4)/(p-2)²`. -/
noncomputable def Ap (p : ℝ) : ℝ := p * (p - 4) / (p - 2) ^ 2

/-- The constant part of the local ratio. -/
noncomputable def gk (k : ℤ) (p : ℕ) : ℝ :=
  if p = 2 ∨ (p = 3 ∧ ¬ (3 : ℤ) ∣ k) then 1 else if (p : ℤ) ∣ k then HypT.cp p else Ap p

/-- The `h`-dependent part of the local ratio. -/
noncomputable def ek (k h : ℤ) (p : ℕ) : ℝ :=
  if p = 2 ∨ (p = 3 ∧ ¬ (3 : ℤ) ∣ k) then rloc k h p
  else if (p : ℤ) ∣ k then 1 + (if (p : ℤ) ∣ h then HypT.u' p else 0)
  else 1 + (if (p : ℤ) ∣ h then HypT.u p else 0) + (if (p : ℤ) ∣ h - k then HypT.v p else 0)
    + (if (p : ℤ) ∣ h + k then HypT.v p else 0)

lemma five_le {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : 5 ≤ p := by
  have := hp.two_le
  rcases Nat.lt_or_ge p 5 with h | h
  · interval_cases p <;> simp_all <;> exact absurd hp (by decide)
  · exact h

lemma three_le_of_odd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 3 ≤ p := by
  have := hp.two_le; omega

/-- Local factorisation `r_p = g_p e_p` (Merdy's local table). -/
theorem rloc_eq (k h : ℤ) (p : Nat.Primes) : rloc k h p = gk k p * ek k h p := by
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hp := p.2
  unfold gk ek
  by_cases h1 : (p : ℕ) = 2 ∨ ((p : ℕ) = 3 ∧ ¬ (3 : ℤ) ∣ k)
  · rw [if_pos h1, if_pos h1]; ring
  rw [if_neg h1, if_neg h1]
  by_cases h2 : ((p : ℕ) : ℤ) ∣ k
  · rw [if_pos h2, if_pos h2]
    have h2' : (p : ℕ) ≠ 2 := fun e => h1 (Or.inl e)
    have hp3 : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast three_le_of_odd hp h2'
    rw [rloc, nu_pair_of_dvd h2, nu_four_dvd_k h2]
    by_cases h0 : ((p : ℕ) : ℤ) ∣ h
    · rw [if_pos h0, if_pos h0]; push_cast; exact HypT.dividing_rho_zero _ hp3
    · rw [if_neg h0, if_neg h0]; push_cast; rw [add_zero, mul_one]; exact HypT.dividing_rho_other _ hp3
  · rw [if_neg h2, if_neg h2]
    have h2' : (p : ℕ) ≠ 2 := fun e => h1 (Or.inl e)
    have h3' : (p : ℕ) ≠ 3 := by
      intro e; apply h1; right; refine ⟨e, fun h3 => h2 ?_⟩; rw [e]; exact_mod_cast h3
    have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast five_le hp h2' h3'
    rw [rloc, nu_pair_of_not_dvd h2, Ap]
    by_cases h0 : ((p : ℕ) : ℤ) ∣ h
    · have hm : ¬ ((p : ℕ) : ℤ) ∣ h - k := fun e => h2 (by
        have := dvd_sub h0 e; simpa using this)
      have hp' : ¬ ((p : ℕ) : ℤ) ∣ h + k := fun e => h2 (by
        have := dvd_sub e h0; simpa using this)
      rw [nu_four_zero h2 h0, if_pos h0, if_neg hm, if_neg hp']
      push_cast; rw [add_zero, add_zero]; exact HypT.generic_rho_zero _ hp5
    · by_cases hm : ((p : ℕ) : ℤ) ∣ h - k
      · have hp' : ¬ ((p : ℕ) : ℤ) ∣ h + k := fun e => by
          have h2k : ((p : ℕ) : ℤ) ∣ 2 * k := by have := dvd_sub e hm; ring_nf at this ⊢; simpa [mul_comm] using this
          rcases (Int.Prime.dvd_mul' hp h2k) with h22 | h22
          · have : (p : ℕ) ∣ 2 := by exact_mod_cast h22
            exact h2' ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
          · exact h2 h22
        rw [nu_four_pm h2' h2 (Or.inl hm), if_neg h0, if_pos hm, if_neg hp']
        push_cast; rw [add_zero, add_zero]; exact HypT.generic_rho_pmk _ hp5
      · by_cases hp' : ((p : ℕ) : ℤ) ∣ h + k
        · rw [nu_four_pm h2' h2 (Or.inr hp'), if_neg h0, if_neg hm, if_pos hp']
          push_cast; rw [add_zero, add_zero]; exact HypT.generic_rho_pmk _ hp5
        · rw [nu_four_generic h2' h2 h0 hm hp', if_neg h0, if_neg hm, if_neg hp']
          push_cast; rw [add_zero, add_zero, add_zero, mul_one]; exact HypT.generic_rho_other _ hp5


/-- Primes dividing `n`, as a finset of `Nat.Primes`. -/
noncomputable def primesOf (n : ℕ) : Finset Nat.Primes :=
  n.primeFactors.preimage (fun p : Nat.Primes => (p : ℕ)) (Subtype.val_injective.injOn)

lemma mem_primesOf {n : ℕ} (hn : n ≠ 0) (p : Nat.Primes) : p ∈ primesOf n ↔ (p : ℕ) ∣ n := by
  unfold primesOf
  refine (Finset.mem_preimage (f := fun p : Nat.Primes => (p : ℕ))).trans ?_
  rw [Nat.mem_primeFactors]
  exact ⟨fun h => h.2.1, fun h => ⟨p.2, h, hn⟩⟩

lemma dvd_of_int_dvd {p : ℕ} {x : ℤ} (h : (p : ℤ) ∣ x) : p ∣ x.natAbs := by
  exact Int.natCast_dvd.1 h |>.trans (dvd_refl _) |> fun h' => by simpa using h'

/-- `e_p = 1` off the primes dividing `6 h (h - k)(h + k)`. -/
lemma ek_eq_one (k h : ℤ) (p : Nat.Primes)
    (hp : ¬ (p : ℕ) ∣ 6 * (h * (h - k) * (h + k)).natAbs) : ek k h p = 1 := by
  have hp2 : (p : ℕ) ≠ 2 := by
    intro e; apply hp; rw [e]; exact dvd_mul_of_dvd_left (by norm_num) _
  have hp3 : (p : ℕ) ≠ 3 := by
    intro e; apply hp; rw [e]; exact dvd_mul_of_dvd_left (by norm_num) _
  have hdiv : ∀ x : ℤ, x ∣ h * (h - k) * (h + k) → ¬ ((p : ℕ) : ℤ) ∣ x := by
    intro x hx hpx
    apply hp
    apply dvd_mul_of_dvd_right
    have : ((p : ℕ) : ℤ) ∣ h * (h - k) * (h + k) := hpx.trans hx
    exact Int.natCast_dvd.1 this
  have h0 := hdiv h ⟨(h - k) * (h + k), by ring⟩
  have h1 := hdiv (h - k) ⟨h * (h + k), by ring⟩
  have h2 := hdiv (h + k) ⟨h * (h - k), by ring⟩
  unfold ek
  rw [if_neg (by rintro (e | ⟨e, -⟩) <;> contradiction)]
  split_ifs <;> simp_all

lemma ek_hasFinite (k h : ℤ) (hN : 6 * (h * (h - k) * (h + k)).natAbs ≠ 0) :
    ∀ p ∉ primesOf (6 * (h * (h - k) * (h + k)).natAbs), ek k h p = 1 :=
  fun p hp => ek_eq_one k h p (fun hd => hp ((mem_primesOf hN p).2 hd))

lemma natAbs_ne {k h : ℤ} (h0 : h ≠ 0) (h1 : h ≠ k) (h2 : h ≠ -k) :
    6 * (h * (h - k) * (h + k)).natAbs ≠ 0 := by
  have : h * (h - k) * (h + k) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.2 h1)) (fun e => h2 (eq_neg_of_add_eq_zero_left e))
  simp [this]

lemma Ap_sub_one_le {p : ℝ} (hp : 4 ≤ p) : |Ap p - 1| ≤ 16 * p ^ (-2 : ℝ) := by
  have h2 : p - 2 ≠ 0 := by linarith
  have hA : Ap p - 1 = -(4 / (p - 2) ^ 2) := by rw [Ap]; field_simp; ring
  rw [hA, abs_neg, abs_of_nonneg (by positivity), Real.rpow_neg (by linarith), Real.rpow_two]
  rw [div_le_iff₀ (by positivity)]
  have : p ^ 2 ≤ 4 * (p - 2) ^ 2 := by nlinarith
  have hp0 : 0 < p ^ 2 := by positivity
  field_simp
  nlinarith

lemma gk_eq_Ap (k : ℤ) (p : Nat.Primes) (hp : ¬ (p : ℕ) ∣ 6 * k.natAbs) : gk k p = Ap p := by
  have hp2 : (p : ℕ) ≠ 2 := by
    intro e; apply hp; rw [e]; exact dvd_mul_of_dvd_left (by norm_num) _
  have hp3 : (p : ℕ) ≠ 3 := by
    intro e; apply hp; rw [e]; exact dvd_mul_of_dvd_left (by norm_num) _
  have hk : ¬ ((p : ℕ) : ℤ) ∣ k := fun h => hp (dvd_mul_of_dvd_right (Int.natCast_dvd.1 h) _)
  unfold gk
  rw [if_neg (by rintro (e | ⟨e, -⟩) <;> contradiction), if_neg hk]

lemma multipliable_gk {k : ℤ} (hk : k ≠ 0) : Multipliable (fun p : Nat.Primes => gk k p) := by
  have hs : Summable (fun p : Nat.Primes => gk k p - 1) := by
    refine Summable.of_norm_bounded_eventually
      ((Nat.Primes.summable_rpow.2 (by norm_num : (-2 : ℝ) < -1)).mul_left 16) ?_
    have hN : 6 * k.natAbs ≠ 0 := by simp [hk]
    rw [Filter.eventually_cofinite]
    refine (Finset.finite_toSet (primesOf (6 * k.natAbs))).subset ?_
    intro p hp
    simp only [Set.mem_setOf_eq] at hp
    simp only [Finset.mem_coe]
    by_contra hpm
    apply hp
    · have hpd : ¬ (p : ℕ) ∣ 6 * k.natAbs := fun h => hpm ((mem_primesOf hN p).2 h)
      have hp4 : (4 : ℝ) ≤ (p : ℕ) := by
        have h2 : (p : ℕ) ≠ 2 := by
          intro e; apply hpd; rw [e]; exact dvd_mul_of_dvd_left (by norm_num) _
        have h3 : (p : ℕ) ≠ 3 := by
          intro e; apply hpd; rw [e]; exact dvd_mul_of_dvd_left (by norm_num) _
        exact_mod_cast (five_le p.2 h2 h3).trans' (by norm_num)
      rw [Real.norm_eq_abs]
      rw [gk_eq_Ap k p hpd]
      exact Ap_sub_one_le hp4
  have := Real.multipliable_one_add_of_summable hs
  simpa using this

lemma multipliable_ek {k h : ℤ} (h0 : h ≠ 0) (h1 : h ≠ k) (h2 : h ≠ -k) :
    Multipliable (fun p : Nat.Primes => ek k h p) :=
  multipliable_of_ne_finset_one (ek_hasFinite k h (natAbs_ne h0 h1 h2))

/-- **Euler-product split**: `ρ_k(h) = (∏_p g_p) · ∏_p e_p(h)`, the second product being finite. -/
theorem rho_eq_mul {k h : ℤ} (hk : k ≠ 0) (h0 : h ≠ 0) (h1 : h ≠ k) (h2 : h ≠ -k) :
    rho k h = (∏' p : Nat.Primes, gk k p) * ∏' p : Nat.Primes, ek k h p := by
  rw [rho, ← (multipliable_gk hk).tprod_mul (multipliable_ek h0 h1 h2)]
  exact tprod_congr (fun p => rloc_eq k h p)

end MS
