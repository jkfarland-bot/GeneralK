module

public import Model.UnequalGapSelectedLattice

@[expose] public section

/-!
# The finite unequal-gap tent sum as a sum of lattice discrepancies

An active assignment uses each generic prime at most once. Each disjoint
assignment gives one CRT class, whose shifted tent sum is its lattice mean
plus the discrepancy and the subtraction of the excluded shifts.
-/

open Finset

namespace MS

/-- Assignments of subsets of the finite generic prime set to the four
collision labels, with each prime used at most once. -/
noncomputable def unequalGapDisjointAssignments (primes : Finset {n : ℕ // 4 < n}) :
    Finset (Fin 4 → Finset {n : ℕ // 4 < n}) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin 4 => primes.powerset)).filter
    (fun A => Pairwise fun c d => Disjoint (A c) (A d))

/-- The finite generic Euler product tent sum on a fixed base class,
with excluded shifts removed, is the weighted sum of the exact CRT lattice
formulas over all disjoint assignments. -/
theorem unequalGap_finite_tent_discrepancy
    (primes : Finset {n : ℕ // 4 < n}) (k₁ k₂ : ℤ) (L : ℕ) (l : ℤ) (hL : 0 < L)
    (hprime : ∀ p ∈ primes, p.1.Prime) (hLcop : ∀ p ∈ primes, L.Coprime p.1)
    (havoid : ∀ p ∈ primes, ¬ (p.1 : ℤ) ∣ k₁ * k₂ * (k₁ - k₂) * (k₁ + k₂))
    {H : ℝ} (hH : 0 < H) (y : ℝ) (excluded : Finset ℤ) :
    let assignments := unequalGapDisjointAssignments primes
    let modulus (A : Fin 4 → Finset {n : ℕ // 4 < n}) := L * (∏ p ∈ Finset.univ.biUnion A, p.1)
    let meets (A : Fin 4 → Finset {n : ℕ // 4 < n}) (h : ℤ) :=
      (h ≡ l [ZMOD L]) ∧ ∀ c, ∀ p ∈ A c, pairCollisionMod k₁ k₂ h p c
    ∃ R : (Fin 4 → Finset {n : ℕ // 4 < n}) → ℤ,
      (∀ A ∈ assignments, 0 ≤ R A ∧ R A < modulus A ∧
        ∀ h : ℤ, meets A h ↔ h ≡ R A [ZMOD modulus A]) ∧
      (∑ h ∈ ((shiftedTentSupport H y) \ excluded).filter (fun h => h ≡ l [ZMOD L]),
        shiftedTent H y h * (∏ p ∈ primes, pairLocalFactor p k₁ k₂ h)) =
        (∏ p ∈ primes, pairGenericFactor p.1) *
          ∑ A ∈ assignments, (∏ c, ∏ p ∈ A c, 1 / ((p.1 : ℝ) - 4)) *
            (H / modulus A + HypT.Dlat (modulus A / H) (((R A : ℝ) - y) / modulus A) -
              ∑ h ∈ excluded.filter (meets A), shiftedTent H y h) := by
  classical
  let raw := Fintype.piFinset (fun _ : Fin 4 => primes.powerset)
  let assignments := unequalGapDisjointAssignments primes
  let S := ((shiftedTentSupport H y) \ excluded).filter (fun h => h ≡ l [ZMOD L])
  let active (A : Fin 4 → Finset {n : ℕ // 4 < n}) (h : ℤ) :=
    ∀ c, ∀ p ∈ A c, pairCollisionMod k₁ k₂ h p c
  let meets (A : Fin 4 → Finset {n : ℕ // 4 < n}) (h : ℤ) := (h ≡ l [ZMOD L]) ∧ active A h
  let modulus (A : Fin 4 → Finset {n : ℕ // 4 < n}) := L * (∏ p ∈ Finset.univ.biUnion A, p.1)
  let weight (A : Fin 4 → Finset {n : ℕ // 4 < n}) := ∏ c, ∏ p ∈ A c, 1 / ((p.1 : ℝ) - 4)
  let lattice (A : Fin 4 → Finset {n : ℕ // 4 < n}) (r : ℤ) :=
    H / modulus A + HypT.Dlat (modulus A / H) (((r : ℝ) - y) / modulus A) -
      ∑ h ∈ excluded.filter (meets A), shiftedTent H y h
  let realizes (A : Fin 4 → Finset {n : ℕ // 4 < n}) (r : ℤ) :=
    0 ≤ r ∧ r < modulus A ∧ (∀ h : ℤ, meets A h ↔ h ≡ r [ZMOD modulus A]) ∧
      (∑ h ∈ S.filter (active A), shiftedTent H y h) = lattice A r
  have hparts (A : Fin 4 → Finset {n : ℕ // 4 < n}) :
      A ∈ assignments ↔ A ∈ raw ∧ Pairwise fun c d => Disjoint (A c) (A d) := by
    simp only [assignments, unequalGapDisjointAssignments, Finset.mem_filter, raw]
  have hsubset (A : Fin 4 → Finset {n : ℕ // 4 < n}) (hA : A ∈ raw) :
      Finset.univ.biUnion A ⊆ primes := by
    intro p hp
    obtain ⟨c, _, hpc⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_powerset.mp ((Fintype.mem_piFinset.mp hA) c)) hpc
  have hfilter (A : Fin 4 → Finset {n : ℕ // 4 < n}) :
      S.filter (active A) = ((shiftedTentSupport H y) \ excluded).filter (meets A) := by
    ext h
    simp only [S, meets, Finset.mem_filter, and_assoc]
  have hexists (A : Fin 4 → Finset {n : ℕ // 4 < n}) (hA : A ∈ assignments) : ∃ r, realizes A r := by
    obtain ⟨hraw, hdisj⟩ := (hparts A).mp hA
    have hsub := hsubset A hraw
    obtain ⟨r, hlo, hhi, hclass, hsum⟩ :=
      shiftedLattice_unequalGapAssignment_classSum_excluded A k₁ k₂ L l hL hdisj
        (fun p hp => hprime p (hsub hp)) (fun p hp => hLcop p (hsub hp)) hH y excluded
    exact ⟨r, hlo, hhi, hclass, by simpa only [hfilter A] using hsum⟩
  let R (A : Fin 4 → Finset {n : ℕ // 4 < n}) :=
    if hA : A ∈ assignments then Classical.choose (hexists A hA) else 0
  have hR (A : Fin 4 → Finset {n : ℕ // 4 < n}) (hA : A ∈ assignments) : realizes A (R A) := by
    simpa only [R, dite_eq_left hA] using Classical.choose_spec (hexists A hA)
  have hrestrict :
      (∑ A ∈ assignments, weight A * (∑ h ∈ S.filter (active A), shiftedTent H y h)) =
        ∑ A ∈ raw, weight A * (∑ h ∈ S.filter (active A), shiftedTent H y h) := by
    refine Finset.sum_subset (fun A hA => ((hparts A).mp hA).1) fun A hA hnot => ?_
    have hnon : ¬ Pairwise fun c d => Disjoint (A c) (A d) := fun h => hnot ((hparts A).mpr ⟨hA, h⟩)
    have hnone : S.filter (active A) = ∅ :=
      unequalGap_assignment_filter_eq_empty_of_not_disjoint A k₁ k₂ S
        (fun p hp => havoid p (hsubset A hA hp)) hnon
    rw [hnone, Finset.sum_empty, mul_zero]
  refine ⟨R, fun A hA => ⟨(hR A hA).1, (hR A hA).2.1, (hR A hA).2.2.1⟩, ?_⟩
  calc
    _ = (∏ p ∈ primes, pairGenericFactor p.1) *
          ∑ A ∈ raw, weight A * (∑ h ∈ S.filter (active A), shiftedTent H y h) :=
      unequalGap_finite_residue_reduction primes S k₁ k₂ (shiftedTent H y) havoid
    _ = (∏ p ∈ primes, pairGenericFactor p.1) *
          ∑ A ∈ assignments, weight A * (∑ h ∈ S.filter (active A), shiftedTent H y h) := by
      rw [hrestrict]
    _ = _ := by
      apply congrArg ((∏ p ∈ primes, pairGenericFactor p.1) * ·)
      exact Finset.sum_congr rfl fun A hA => congrArg (weight A * ·) (hR A hA).2.2.2

end MS
