module

public import Model.UnequalGapDiscrepancy
public import Model.UnequalGapFiniteSupport

@[expose] public section

/-!
# The full unequal-gap Euler correlation on a tent window

On a fixed window the infinite product has a common finite correction.
The exceptional factors are constant on their combined residue class.
The remaining factors give a finite sum of CRT lattice discrepancies.
-/

open Finset
namespace MS

/-- Each exceptional residue class in a finite shifted tent window has
an exact lattice expansion of the full unequal-gap Euler correlation. -/
theorem unequalGapRho_tent_discrepancy_on_classes
    {k₁ k₂ : ℤ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hne : k₁ ≠ k₂) (hopp : k₁ ≠ -k₂)
    {H : ℝ} (hH : 0 < H) (y : ℝ) (excluded : Finset ℤ)
    (hroots : ∀ c, unequalGapRoots k₁ k₂ c ∈ excluded) :
    ∃ (G : Finset {n : ℕ // 4 < n}) (E : Finset Nat.Primes),
      let L := ∏ p ∈ E, (p : ℕ)
      let assignments := unequalGapDisjointAssignments G
      let modulus (A : Fin 4 → Finset {n : ℕ // 4 < n}) := L * (∏ p ∈ Finset.univ.biUnion A, p.1)
      ∀ l : ℤ,
        let meets (A : Fin 4 → Finset {n : ℕ // 4 < n}) (h : ℤ) :=
          (h ≡ l [ZMOD L]) ∧ ∀ c, ∀ p ∈ A c, pairCollisionMod k₁ k₂ h p c
        ∃ R : (Fin 4 → Finset {n : ℕ // 4 < n}) → ℤ,
          (∀ A ∈ assignments, 0 ≤ R A ∧ R A < modulus A ∧
            ∀ h : ℤ, meets A h ↔ h ≡ R A [ZMOD modulus A]) ∧
          (∑ h ∈ ((shiftedTentSupport H y) \ excluded).filter (fun h => h ≡ l [ZMOD L]),
            shiftedTent H y h * unequalGapRho k₁ k₂ h) =
            ((∏' p : Nat.Primes, unequalGapBaseline k₁ k₂ p) *
              (∏ p ∈ E, unequalGapLocalFactor k₁ k₂ l p)) *
              ∑ A ∈ assignments, (∏ c, ∏ p ∈ A c, 1 / ((p.1 : ℝ) - 4)) *
                (H / modulus A + HypT.Dlat (modulus A / H) (((R A : ℝ) - y) / modulus A) -
                  ∑ h ∈ excluded.filter (meets A), shiftedTent H y h) := by
  let shifts := shiftedTentSupport H y \ excluded
  have hh : ∀ h ∈ shifts, ∀ c, h ≠ unequalGapRoots k₁ k₂ c := by
    intro h hm c heq
    exact (Finset.mem_sdiff.mp hm).2 (heq.symm ▸ hroots c)
  obtain ⟨G, E, C, hG, hE, hC, hfactor⟩ := unequalGapRho_finite_on shifts hk₁ hk₂ hne hopp hh
  refine ⟨G, E, ?_⟩
  dsimp only
  intro l
  let L := ∏ p ∈ E, (p : ℕ)
  have hL : 0 < L := Finset.prod_pos (fun p _ => p.2.pos)
  let S := shifts.filter (fun h => h ≡ l [ZMOD L])
  let El := ∏ p ∈ E, unequalGapLocalFactor k₁ k₂ l p
  obtain ⟨R, hR, hdisc⟩ := unequalGap_finite_tent_discrepancy G k₁ k₂ L l hL
    (fun p hp => (hG p hp).1)
    (fun p hp => unequalGapExceptionalModulus_coprime E k₁ k₂ hE (hG p hp).1 (hG p hp).2)
    (fun p hp => (hG p hp).2) hH y excluded
  refine ⟨R, hR, ?_⟩
  have hsum : (∑ h ∈ S, shiftedTent H y h * unequalGapRho k₁ k₂ h) =
      (C * El) * (∑ h ∈ S, shiftedTent H y h * (∏ p ∈ G, pairLocalFactor p k₁ k₂ h)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h hm => ?_)
    obtain ⟨hmem, hmod⟩ := Finset.mem_filter.mp hm
    rw [hfactor h hmem, unequalGapExceptionalProduct_eq_of_modEq E k₁ k₂ hmod]
    dsimp [El]
    ac_rfl
  have hscale : (C * El) * (∏ p ∈ G, pairGenericFactor p.1) =
      (∏' p : Nat.Primes, unequalGapBaseline k₁ k₂ p) * El := by
    rw [← hC]
    ac_rfl
  change (∑ h ∈ S, shiftedTent H y h * unequalGapRho k₁ k₂ h) = _
  rw [hsum]
  dsimp only [S, shifts]
  rw [hdisc, ← mul_assoc, hscale]

end MS
