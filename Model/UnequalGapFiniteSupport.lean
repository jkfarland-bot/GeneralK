module

public import Model.UnequalGapEuler
public import Model.UnequalGapReduction
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common finite prime set for unequal-gap correlations

A finite shift window uses only finitely many corrections to the generic
Euler product. The exceptional local factors can be included in the
weight, and the remaining factors have the form of the finite residue
expansion.
-/

open Finset
namespace MS

/-- A finite window avoiding the collision roots admits one generic
prime set for its entire local-factor expansion. The coefficient times
the product of the selected generic baselines is the full baseline. -/
theorem unequalGapRho_finite_on
    (shifts : Finset ℤ) {k₁ k₂ : ℤ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hne : k₁ ≠ k₂) (hopp : k₁ ≠ -k₂) (hh : ∀ h ∈ shifts, ∀ c, h ≠ unequalGapRoots k₁ k₂ c) :
    ∃ (G : Finset {n : ℕ // 4 < n}) (E : Finset Nat.Primes) (C : ℝ),
      (∀ p ∈ G, p.1.Prime ∧ ¬ (p.1 : ℤ) ∣ unequalGapBadProduct k₁ k₂) ∧
      (∀ p ∈ E, (p : ℕ) ≤ 4 ∨ ((p : ℕ) : ℤ) ∣ unequalGapBadProduct k₁ k₂) ∧
      C * (∏ p ∈ G, pairGenericFactor p.1) = (∏' p : Nat.Primes, unequalGapBaseline k₁ k₂ p) ∧
      ∀ h ∈ shifts, unequalGapRho k₁ k₂ h = C *
        (∏ p ∈ E, unequalGapLocalFactor k₁ k₂ h p) * (∏ p ∈ G, pairLocalFactor p k₁ k₂ h) := by
  classical
  let P := shifts.biUnion (fun h => primesOf (unequalGapCorrectionSupport k₁ k₂ h))
  let good (p : Nat.Primes) := 4 < (p : ℕ) ∧ ¬ ((p : ℕ) : ℤ) ∣ unequalGapBadProduct k₁ k₂
  let goodPrimes := P.filter good
  let E := P.filter (fun p => ¬ good p)
  have hgood (p : goodPrimes) : good p.1 := (Finset.mem_filter.mp p.2).2
  let index : goodPrimes ↪ {n : ℕ // 4 < n} :=
    ⟨fun p => ⟨(p.1 : ℕ), (hgood p).1⟩, by
      intro p q he
      apply Subtype.ext (Subtype.ext _)
      exact congrArg (fun n : {n : ℕ // 4 < n} => n.1) he⟩
  let G := goodPrimes.attach.map index
  have hpart : goodPrimes ∪ E = P := by
    ext p
    by_cases hp : good p <;> simp [goodPrimes, E, hp]
  have hdisjoint : Disjoint goodPrimes E := by
    refine Finset.disjoint_left.mpr (fun p hp he => ?_)
    exact (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hp).2
  have hgeneric : ∀ p ∈ G, p.1.Prime ∧ ¬ (p.1 : ℤ) ∣ unequalGapBadProduct k₁ k₂ := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
    exact ⟨q.1.2, (hgood q).2⟩
  have hexceptional : ∀ p ∈ E, (p : ℕ) ≤ 4 ∨ ((p : ℕ) : ℤ) ∣ unequalGapBadProduct k₁ k₂ := by
    intro p hp
    have hn : ¬ good p := (Finset.mem_filter.mp hp).2
    by_cases hp' : 4 < (p : ℕ)
    · exact Or.inr (by
        by_contra h
        exact hn ⟨hp', h⟩)
    · exact Or.inl (Nat.le_of_not_gt hp')
  let B := ∏' p : Nat.Primes, unequalGapBaseline k₁ k₂ p
  let b := ∏ p ∈ G, pairGenericFactor p.1
  have hb : 0 < b := by
    refine Finset.prod_pos (fun p _ => ?_)
    have hp : (4 : ℝ) < p.1 := by exact_mod_cast p.2
    unfold pairGenericFactor
    exact div_pos (mul_pos ((by norm_num : (0 : ℝ) < 4).trans hp) (sub_pos.mpr hp))
      (pow_pos (sub_pos.mpr ((by norm_num : (2 : ℝ) < 4).trans hp)) 2)
  refine ⟨G, E, B / b, hgeneric, hexceptional, div_mul_cancel₀ _ hb.ne', ?_⟩
  intro h hhS
  have hP : primesOf (unequalGapCorrectionSupport k₁ k₂ h) ⊆ P := by
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨h, hhS, hp⟩
  have hG : (∏ p ∈ goodPrimes, unequalGapCorrection k₁ k₂ h p) =
      (∏ p ∈ G, pairLocalFactor p k₁ k₂ h) / b := by
    dsimp only [b, G]
    rw [← Finset.prod_div_distrib, Finset.prod_map]
    rw [← Finset.prod_attach goodPrimes (unequalGapCorrection k₁ k₂ h)]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    have hp : good p.1 := hgood p
    unfold unequalGapCorrection unequalGapBaseline
    rw [ite_eq_left hp]
    rfl
  have hE : (∏ p ∈ E, unequalGapCorrection k₁ k₂ h p) = ∏ p ∈ E, unequalGapLocalFactor k₁ k₂ h p := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hn : ¬ good p := (Finset.mem_filter.mp hp).2
    unfold unequalGapCorrection unequalGapBaseline
    rw [ite_eq_right hn, div_one]
  rw [unequalGapRho_eq_mul_finset hk₁ hk₂ hne hopp (hh h hhS) P hP,
    ← hpart, Finset.prod_union hdisjoint, hG, hE]
  change B * ((∏ p ∈ G, pairLocalFactor p k₁ k₂ h) / b * (∏ p ∈ E, unequalGapLocalFactor k₁ k₂ h p)) = _
  ring

/-- The weighted sum of the full unequal-gap singular series is a finite
residue expansion. Exceptional local factors are included in the shift
weight. -/
theorem unequalGapRho_weighted_residue_expansion
    (shifts : Finset ℤ) (w : ℤ → ℝ) {k₁ k₂ : ℤ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hne : k₁ ≠ k₂) (hopp : k₁ ≠ -k₂) (hh : ∀ h ∈ shifts, ∀ c, h ≠ unequalGapRoots k₁ k₂ c) :
    ∃ (G : Finset {n : ℕ // 4 < n}) (E : Finset Nat.Primes),
      (∀ p ∈ G, p.1.Prime ∧ ¬ (p.1 : ℤ) ∣ unequalGapBadProduct k₁ k₂) ∧
      (∀ p ∈ E, (p : ℕ) ≤ 4 ∨ ((p : ℕ) : ℤ) ∣ unequalGapBadProduct k₁ k₂) ∧
      (∑ h ∈ shifts, w h * unequalGapRho k₁ k₂ h) =
        (∏' p : Nat.Primes, unequalGapBaseline k₁ k₂ p) *
          ∑ A ∈ Fintype.piFinset (fun _ : Fin 4 => G.powerset),
            (∏ c, ∏ p ∈ A c, 1 / ((p.1 : ℝ) - 4)) *
              ∑ h ∈ shifts.filter (fun h => ∀ c, ∀ p ∈ A c, pairCollisionMod k₁ k₂ h p c),
                w h * (∏ p ∈ E, unequalGapLocalFactor k₁ k₂ h p) := by
  obtain ⟨G, E, C, hG, hE, hC, hfactor⟩ := unequalGapRho_finite_on shifts hk₁ hk₂ hne hopp hh
  refine ⟨G, E, hG, hE, ?_⟩
  let weighted (h : ℤ) := w h * (∏ p ∈ E, unequalGapLocalFactor k₁ k₂ h p)
  have hsum : (∑ h ∈ shifts, w h * unequalGapRho k₁ k₂ h) =
      C * (∑ h ∈ shifts, weighted h * (∏ p ∈ G, pairLocalFactor p k₁ k₂ h)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h hm => ?_)
    rw [hfactor h hm]
    dsimp [weighted]
    ring
  rw [hsum, unequalGap_finite_residue_reduction G shifts k₁ k₂ weighted (fun p hp => (hG p hp).2),
    ← mul_assoc, hC]

/-- The exceptional factors are constant on each class of the product
modulus of the exceptional prime set. -/
theorem unequalGapExceptionalProduct_eq_of_modEq (E : Finset Nat.Primes) (k₁ k₂ : ℤ)
    {h h' : ℤ} (hmod : h ≡ h' [ZMOD (∏ p ∈ E, (p : ℕ) : ℕ)]) :
    (∏ p ∈ E, unequalGapLocalFactor k₁ k₂ h p) =
      ∏ p ∈ E, unequalGapLocalFactor k₁ k₂ h' p := by
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp' : (p : ℕ) ∣ ∏ q ∈ E, (q : ℕ) :=
    Finset.dvd_prod_of_mem (fun q : Nat.Primes => (q : ℕ)) hp
  have hr : h ≡ h' [ZMOD (p : ℕ)] := hmod.of_dvd (by exact_mod_cast hp')
  unfold unequalGapLocalFactor
  rw [(ZMod.intCast_eq_intCast_iff h h' (p : ℕ)).mpr hr]

/-- A selected generic prime is coprime to the combined exceptional
modulus. -/
theorem unequalGapExceptionalModulus_coprime (E : Finset Nat.Primes) (k₁ k₂ : ℤ)
    (hE : ∀ p ∈ E, (p : ℕ) ≤ 4 ∨ ((p : ℕ) : ℤ) ∣ unequalGapBadProduct k₁ k₂)
    {p : {n : ℕ // 4 < n}} (hp : p.1.Prime) (havoid : ¬ (p.1 : ℤ) ∣ unequalGapBadProduct k₁ k₂) :
    (∏ q ∈ E, (q : ℕ)).Coprime p.1 := by
  refine Nat.coprime_prod_left_iff.mpr (fun q hq => (Nat.coprime_primes q.2 hp).mpr ?_)
  intro he
  rcases hE q hq with hs | hs
  · exact (not_le_of_gt p.2) (he ▸ hs)
  · exact havoid (he ▸ hs)

end MS
