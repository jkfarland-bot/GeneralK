module

public import Model.SelectedPrimeCRT
public import Model.UnequalGapReduction

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The selected residue classes in the unequal-gap expansion

The four collision predicates are the integer congruences at the four
labelled roots. Disjoint assignments give a single CRT class, and a shared
prime outside the exceptional product cannot realize two labels.
-/

open Finset

namespace MS

/-- The collision predicate in the finite reduction is the corresponding
integer congruence at that collision root. -/
theorem pairCollisionMod_iff_intModEq (k₁ k₂ h : ℤ) (p : {n : ℕ // 4 < n}) (c : Fin 4) :
    pairCollisionMod k₁ k₂ h p c ↔ h ≡ unequalGapRoots k₁ k₂ c [ZMOD p.1] := by
  have hmap : pairCollisionLabels (k₁ : ZMod p.1) (k₂ : ZMod p.1) c =
      (unequalGapRoots k₁ k₂ c : ZMod p.1) := by
    fin_cases c <;> simp [unequalGapRoots, pairCollisionLabels]
  rw [pairCollisionMod, hmap]
  exact ZMod.intCast_eq_intCast_iff _ _ _

/-- A shift realizing an assignment of generic primes forces its four
selected prime sets to be pairwise disjoint. -/
theorem unequalGap_assignment_disjoint_of_active
    (A : Fin 4 → Finset {n : ℕ // 4 < n}) (k₁ k₂ h : ℤ)
    (havoid : ∀ p ∈ Finset.univ.biUnion A, ¬ (p.1 : ℤ) ∣ k₁ * k₂ * (k₁ - k₂) * (k₁ + k₂))
    (hactive : ∀ c, ∀ p ∈ A c, pairCollisionMod k₁ k₂ h p c) :
    Pairwise fun c d => Disjoint (A c) (A d) := by
  intro c d hcd
  apply Finset.disjoint_left.mpr
  intro p hpc hpd
  have hp : p ∈ Finset.univ.biUnion A := Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hpc⟩
  exact hcd (pairCollisionLabels_injective_of_avoids k₁ k₂ (havoid p hp)
    ((hactive c p hpc).symm.trans (hactive d p hpd)))

/-- Assignments sharing a generic prime across distinct labels have an
empty active shift set. -/
theorem unequalGap_assignment_filter_eq_empty_of_not_disjoint
    (A : Fin 4 → Finset {n : ℕ // 4 < n}) (k₁ k₂ : ℤ) (shifts : Finset ℤ)
    (havoid : ∀ p ∈ Finset.univ.biUnion A, ¬ (p.1 : ℤ) ∣ k₁ * k₂ * (k₁ - k₂) * (k₁ + k₂))
    (hnot : ¬ Pairwise fun c d => Disjoint (A c) (A d)) :
    shifts.filter (fun h => ∀ c, ∀ p ∈ A c, pairCollisionMod k₁ k₂ h p c) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro h hh
  exact hnot (unequalGap_assignment_disjoint_of_active A k₁ k₂ h havoid (Finset.mem_filter.mp hh).2)

/-- The shifted tent formula for one active assignment of the finite
unequal-gap expansion, with the fixed base class and excluded shifts. -/
theorem shiftedLattice_unequalGapAssignment_classSum_excluded
    (A : Fin 4 → Finset {n : ℕ // 4 < n}) (k₁ k₂ : ℤ) (L : ℕ) (l : ℤ) (hL : 0 < L)
    (hdisj : Pairwise fun c d => Disjoint (A c) (A d))
    (hprime : ∀ p ∈ Finset.univ.biUnion A, p.1.Prime)
    (hLcop : ∀ p ∈ Finset.univ.biUnion A, L.Coprime p.1)
    {H : ℝ} (hH : 0 < H) (y : ℝ) (excluded : Finset ℤ) :
    let M := L * (∏ p ∈ Finset.univ.biUnion A, p.1)
    ∃ R : ℤ, 0 ≤ R ∧ R < M ∧
      (∀ h : ℤ, ((h ≡ l [ZMOD L]) ∧ ∀ c, ∀ p ∈ A c, pairCollisionMod k₁ k₂ h p c) ↔
        h ≡ R [ZMOD M]) ∧
      (∑ h ∈ ((shiftedTentSupport H y) \ excluded).filter
        (fun h => (h ≡ l [ZMOD L]) ∧ ∀ c, ∀ p ∈ A c, pairCollisionMod k₁ k₂ h p c), shiftedTent H y h) =
        H / M + HypT.Dlat (M / H) (((R : ℝ) - y) / M) -
          ∑ h ∈ excluded.filter (fun h => (h ≡ l [ZMOD L]) ∧ ∀ c, ∀ p ∈ A c, pairCollisionMod k₁ k₂ h p c),
            shiftedTent H y h := by
  let number : {n : ℕ // 4 < n} ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let selected (c : Fin 4) := (A c).map number
  have hunion : Finset.univ.biUnion selected = (Finset.univ.biUnion A).map number := by
    ext q
    simp only [selected, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun ⟨c, p, hp, he⟩ => ⟨p, ⟨c, hp⟩, he⟩, fun ⟨p, ⟨c, hp⟩, he⟩ => ⟨c, p, hp, he⟩⟩
  have hdisj' : Pairwise fun c d => Disjoint (selected c) (selected d) := by
    intro c d hcd
    exact (Finset.disjoint_map number).mpr (hdisj hcd)
  have hprime' (q : ℕ) (hq : q ∈ Finset.univ.biUnion selected) : q.Prime := by
    rw [hunion] at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact hprime p hp
  have hLcop' (q : ℕ) (hq : q ∈ Finset.univ.biUnion selected) : L.Coprime q := by
    rw [hunion] at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact hLcop p hp
  have hcop : (↑(Finset.univ.biUnion selected) : Set ℕ).Pairwise fun p q => p.Coprime q := by
    intro p hp q hq hpq
    refine (hprime' p hp).coprime_iff_not_dvd.mpr fun he => hpq ?_
    exact ((Nat.dvd_prime (hprime' q hq)).mp he).resolve_left (hprime' p hp).ne_one
  have hproduct : (∏ q ∈ Finset.univ.biUnion selected, q) = ∏ p ∈ Finset.univ.biUnion A, p.1 := by
    rw [hunion]
    exact Finset.prod_map _ number id
  have hpredicate (h : ℤ) :
      ((h ≡ l [ZMOD L]) ∧ ∀ c, ∀ q ∈ selected c, h ≡ unequalGapRoots k₁ k₂ c [ZMOD q]) ↔
        ((h ≡ l [ZMOD L]) ∧ ∀ c, ∀ p ∈ A c, pairCollisionMod k₁ k₂ h p c) := by
    constructor
    · rintro ⟨hl, hs⟩
      exact ⟨hl, fun c p hp => (pairCollisionMod_iff_intModEq k₁ k₂ h p c).mpr
        (hs c p.1 (Finset.mem_map.mpr ⟨p, hp, rfl⟩))⟩
    · rintro ⟨hl, hs⟩
      refine ⟨hl, fun c q hq => ?_⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      exact (pairCollisionMod_iff_intModEq k₁ k₂ h p c).mp (hs c p hp)
  simpa only [hproduct, hpredicate] using
    shiftedLattice_selectedClassSum_excluded selected (unequalGapRoots k₁ k₂) L l hL hdisj'
      (fun q hq => (hprime' q hq).pos) hLcop' hcop hH y excluded

end MS
