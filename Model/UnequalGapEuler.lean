module

public import Model.CRTResidueMean
public import Model.Rho
public import Model.UnequalGapLocal

@[expose] public section

/-!
# Euler-product splitting for unequal prime-pair gaps

The generic baseline omits the primes at which two collision labels can
coincide. Away from the four exceptional shifts, only finitely many primes
contribute to the correction.
-/

open Finset
namespace MS

/-- Normalized local factor for the patterns `{0, k₁}` and `{h, h + k₂}`. -/
noncomputable def unequalGapResidueFactor (k₁ k₂ : ℤ) (p : Nat.Primes)
    (h : ZMod (p : ℕ)) : ℝ := by
  letI : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
  exact patternLocalFactor {0, (k₁ : ZMod (p : ℕ))} {0, (k₂ : ZMod (p : ℕ))} h

/-- The local residue factor evaluated at an integer shift. -/
noncomputable def unequalGapLocalFactor (k₁ k₂ h : ℤ) (p : Nat.Primes) : ℝ :=
  unequalGapResidueFactor k₁ k₂ p (h : ZMod (p : ℕ))

private theorem pairCard_lt_prime (p : Nat.Primes) (k : ℤ) (hk : Even k) :
    ({0, (k : ZMod (p : ℕ))} : Finset (ZMod (p : ℕ))).card < (p : ℕ) := by
  by_cases hp : (p : ℕ) = 2
  · have hz : (k : ZMod (p : ℕ)) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd k (p : ℕ)).mpr
      simpa [hp] using (even_iff_two_dvd.mp hk)
    rw [hz]
    simp [hp]
  · exact (Finset.card_insert_le _ _).trans_lt (by simpa using
      (lt_of_le_of_ne p.2.two_le (Ne.symm hp)))

/-- The normalized local residue factor has mean one for even gaps,
including at the prime 2. -/
theorem unequalGapResidueFactor_mean (k₁ k₂ : ℤ) (hk₁ : Even k₁) (hk₂ : Even k₂)
    (p : Nat.Primes) :
    letI : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
    residueMean (unequalGapResidueFactor k₁ k₂ p) = 1 := by
  let : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
  exact ZMod_patternLocalFactor_mean _ _ (pairCard_lt_prime p k₁ hk₁) (pairCard_lt_prime p k₂ hk₂)

/-- The density of the finite Euler product is exactly one on the product
modulus, so its tent sum can be centered by the unweighted density. -/
theorem unequalGapEuler_truncated_mean_one (P : Finset Nat.Primes) (k₁ k₂ : ℤ)
    (hk₁ : Even k₁) (hk₂ : Even k₂) :
    letI : NeZero (∏ p ∈ P, (p : ℕ)) := ⟨(Finset.prod_pos (fun p _ => p.2.pos)).ne'⟩
    residueMean (m := ∏ p ∈ P, (p : ℕ))
      (fun h => ∏ p ∈ P, unequalGapResidueFactor k₁ k₂ p (ZMod.cast h)) = 1 := by
  have hcop : (P : Set Nat.Primes).Pairwise fun p q => (p : ℕ).Coprime (q : ℕ) :=
    fun {p} _ {q} _ hpq => (Nat.coprime_primes p.2 q.2).mpr (fun he => hpq (Subtype.ext he))
  rw [residueMean_prod_crt_on P (fun p => (p : ℕ)) (fun p _ => p.2.pos) hcop]
  exact Finset.prod_eq_one (fun p _ => unequalGapResidueFactor_mean k₁ k₂ hk₁ hk₂ p)

/-- Singular-series ratio for the two unequal-gap pairs, as an Euler product. -/
noncomputable def unequalGapRho (k₁ k₂ h : ℤ) : ℝ :=
  ∏' p : Nat.Primes, unequalGapLocalFactor k₁ k₂ h p

/-- The collision labels are distinct away from the prime divisors
of this product. -/
def unequalGapBadProduct (k₁ k₂ : ℤ) : ℤ :=
  k₁ * k₂ * (k₁ - k₂) * (k₁ + k₂)

/-- The generic product's local factor, with small and exceptional primes
assigned to the correction instead. -/
noncomputable def unequalGapBaseline (k₁ k₂ : ℤ) (p : Nat.Primes) : ℝ :=
  if 4 < (p : ℕ) ∧ ¬ ((p : ℕ) : ℤ) ∣ unequalGapBadProduct k₁ k₂ then
    pairGenericFactor p
  else 1

noncomputable def unequalGapCorrection (k₁ k₂ h : ℤ) (p : Nat.Primes) : ℝ :=
  unequalGapLocalFactor k₁ k₂ h p / unequalGapBaseline k₁ k₂ p

/-- An integer whose prime factors include every prime needed in the
finite Euler correction. -/
def unequalGapCorrectionSupport (k₁ k₂ h : ℤ) : ℕ :=
  6 * (unequalGapBadProduct k₁ k₂ *
    ∏ c : Fin 4, (h - unequalGapRoots k₁ k₂ c)).natAbs

private theorem unequalGapBaseline_pos (k₁ k₂ : ℤ) (p : Nat.Primes) :
    0 < unequalGapBaseline k₁ k₂ p := by
  unfold unequalGapBaseline
  split
  next hp =>
    have hpR : (4 : ℝ) < (p : ℕ) := by exact_mod_cast hp.1
    have hp₀ : (0 : ℝ) < (p : ℕ) := by linarith
    have hp₂ : (0 : ℝ) < (p : ℕ) - 2 := by linarith
    unfold pairGenericFactor
    exact div_pos (mul_pos hp₀ (sub_pos.mpr hpR)) (pow_pos hp₂ 2)
  next => norm_num

theorem multipliable_unequalGapBaseline (k₁ k₂ : ℤ) :
    Multipliable (unequalGapBaseline k₁ k₂) := by
  have hs : Summable (fun p : Nat.Primes => unequalGapBaseline k₁ k₂ p - 1) := by
    refine Summable.of_norm_bounded
      ((Nat.Primes.summable_rpow.2 (by norm_num : (-2 : ℝ) < -1)).mul_left 16) ?_
    intro p
    rw [Real.norm_eq_abs]
    unfold unequalGapBaseline
    split
    next hp =>
      have hpR : (4 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hp.1.le
      exact Ap_sub_one_le hpR
    next => simp
  simpa using Real.multipliable_one_add_of_summable hs

theorem unequalGapCorrection_eq_one (k₁ k₂ h : ℤ) (p : Nat.Primes)
    (hp : ¬ (p : ℕ) ∣ unequalGapCorrectionSupport k₁ k₂ h) :
    unequalGapCorrection k₁ k₂ h p = 1 := by
  let : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
  have hp2 : (p : ℕ) ≠ 2 := by
    intro e
    apply hp
    rw [e, unequalGapCorrectionSupport]
    exact dvd_mul_of_dvd_left (by norm_num) _
  have hp3 : (p : ℕ) ≠ 3 := by
    intro e
    apply hp
    rw [e, unequalGapCorrectionSupport]
    exact dvd_mul_of_dvd_left (by norm_num) _
  have hp4 : 4 < (p : ℕ) := five_le p.2 hp2 hp3
  have hdiv (x : ℤ) (hx : x ∣ unequalGapBadProduct k₁ k₂ *
      ∏ c : Fin 4, (h - unequalGapRoots k₁ k₂ c)) : ¬ ((p : ℕ) : ℤ) ∣ x := by
    intro hd
    exact hp (dvd_mul_of_dvd_right (dvd_of_int_dvd (hd.trans hx)) _)
  have hgood := hdiv (unequalGapBadProduct k₁ k₂) (dvd_mul_right _ _)
  have hshift (c : Fin 4) : ¬ ((p : ℕ) : ℤ) ∣ h - unequalGapRoots k₁ k₂ c :=
    hdiv _ (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ c)) _)
  have hnone : (h : ZMod (p : ℕ)) ∉ Set.range
      (pairCollisionLabels (k₁ : ZMod (p : ℕ)) (k₂ : ZMod (p : ℕ))) := by
    rintro ⟨c, hc⟩
    have hc' : (unequalGapRoots k₁ k₂ c : ZMod (p : ℕ)) = (h : ZMod (p : ℕ)) := by
      fin_cases c <;> simpa [unequalGapRoots, pairCollisionLabels] using hc
    exact hshift c ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc')
  unfold unequalGapCorrection unequalGapLocalFactor unequalGapResidueFactor unequalGapBaseline
  rw [ite_eq_left ⟨hp4, hgood⟩, unequalGap_local_generic_of_avoids hp4 _ _ _ hgood,
    ite_eq_right hnone, zero_div, add_zero, mul_one]
  apply div_self
  have hpos := (unequalGapBaseline_pos k₁ k₂ p).ne'
  rwa [unequalGapBaseline, ite_eq_left ⟨hp4, hgood⟩] at hpos

private theorem unequalGapCorrectionSupport_ne_zero {k₁ k₂ h : ℤ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hne : k₁ ≠ k₂) (hopp : k₁ ≠ -k₂)
    (hh : ∀ c, h ≠ unequalGapRoots k₁ k₂ c) :
    unequalGapCorrectionSupport k₁ k₂ h ≠ 0 := by
  have hbad : unequalGapBadProduct k₁ k₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hk₁ hk₂) (sub_ne_zero.mpr hne))
      (fun he => hopp (eq_neg_of_add_eq_zero_left he))
  have hprod : (∏ c : Fin 4, (h - unequalGapRoots k₁ k₂ c)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun c _ => sub_ne_zero.mpr (hh c))
  simp [unequalGapCorrectionSupport, hbad, hprod]

/-- Any finite prime set containing the correction support gives the
same Euler product. -/
theorem unequalGapRho_eq_mul_finset {k₁ k₂ h : ℤ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hne : k₁ ≠ k₂) (hopp : k₁ ≠ -k₂) (hh : ∀ c, h ≠ unequalGapRoots k₁ k₂ c)
    (P : Finset Nat.Primes) (hP : primesOf (unequalGapCorrectionSupport k₁ k₂ h) ⊆ P) :
    unequalGapRho k₁ k₂ h = (∏' p : Nat.Primes, unequalGapBaseline k₁ k₂ p) *
      ∏ p ∈ P, unequalGapCorrection k₁ k₂ h p := by
  have hs := unequalGapCorrectionSupport_ne_zero hk₁ hk₂ hne hopp hh
  have hfinite : ∀ p ∉ P, unequalGapCorrection k₁ k₂ h p = 1 := by
    intro p hp
    exact unequalGapCorrection_eq_one k₁ k₂ h p (fun hd => hp (hP ((mem_primesOf hs p).mpr hd)))
  have hc : Multipliable (unequalGapCorrection k₁ k₂ h) :=
    multipliable_of_ne_finset_one hfinite
  have hfinprod : (∏' p : Nat.Primes, unequalGapCorrection k₁ k₂ h p) =
      ∏ p ∈ P, unequalGapCorrection k₁ k₂ h p :=
    tprod_eq_prod hfinite
  rw [← hfinprod, ← (multipliable_unequalGapBaseline k₁ k₂).tprod_mul hc]
  apply tprod_congr
  intro p
  unfold unequalGapCorrection
  field_simp [(unequalGapBaseline_pos k₁ k₂ p).ne']

/-- The unequal-gap singular-series ratio is the universal generic
product for the gap pair times a finite correction at the shift. -/
theorem unequalGapRho_eq_mul {k₁ k₂ h : ℤ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hne : k₁ ≠ k₂) (hopp : k₁ ≠ -k₂) (hh : ∀ c, h ≠ unequalGapRoots k₁ k₂ c) :
    unequalGapRho k₁ k₂ h = (∏' p : Nat.Primes, unequalGapBaseline k₁ k₂ p) *
      ∏ p ∈ primesOf (unequalGapCorrectionSupport k₁ k₂ h), unequalGapCorrection k₁ k₂ h p :=
  unequalGapRho_eq_mul_finset hk₁ hk₂ hne hopp hh _ (Finset.Subset.refl _)

end MS
