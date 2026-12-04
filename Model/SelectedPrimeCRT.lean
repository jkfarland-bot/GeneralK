module

public import Model.CRTShiftedLattice

import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

/-!
# CRT classes for disjoint selected prime sets

The factors assigned to each label carry the same residue. Grouping them
first gives one modulus per label. The fixed base modulus is then included
as a separate CRT factor.
-/

open Finset

namespace MS

/-- The base congruence and all selected congruences are one class modulo the
base times the product of the distinct selected factors. -/
theorem exists_int_crt_root_selected {C : Type*} [Fintype C]
    (selected : C → Finset ℕ) (root : C → ℤ) (L : ℕ) (l : ℤ) (hL : 0 < L)
    (hdisj : Pairwise fun c d => Disjoint (selected c) (selected d))
    (hpos : ∀ p ∈ Finset.univ.biUnion selected, 0 < p)
    (hLcop : ∀ p ∈ Finset.univ.biUnion selected, L.Coprime p)
    (hcop : (↑(Finset.univ.biUnion selected) : Set ℕ).Pairwise fun p q => p.Coprime q) :
    let M := L * (∏ p ∈ Finset.univ.biUnion selected, p)
    ∃ R : ℤ, 0 ≤ R ∧ R < M ∧
      ∀ h : ℤ, ((h ≡ l [ZMOD L]) ∧ ∀ c, ∀ p ∈ selected c, h ≡ root c [ZMOD p]) ↔
        h ≡ R [ZMOD M] := by
  let s := Finset.insertNone (Finset.univ : Finset C)
  let groupModulus (c : C) := ∏ p ∈ selected c, p
  let m (o : Option C) := o.elim L groupModulus
  let r (o : Option C) := o.elim l root
  have hmem (c : C) {p : ℕ} (hp : p ∈ selected c) : p ∈ Finset.univ.biUnion selected :=
    Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hp⟩
  have hbase (c : C) : L.Coprime (groupModulus c) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => hLcop p (hmem c hp)
  have hgroups (c d : C) (hcd : c ≠ d) : (groupModulus c).Coprime (groupModulus d) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    apply hcop (hmem c hp) (hmem d hq)
    intro he
    subst q
    exact Finset.disjoint_left.mp (hdisj hcd) hp hq
  have hm : ∀ o ∈ s, 0 < m o := by
    intro o _
    cases o with
    | none => exact hL
    | some c => exact Finset.prod_pos (fun p hp => hpos p (hmem c hp))
  have hpair : (s : Set (Option C)).Pairwise fun i j => (m i).Coprime (m j) := by
    intro i _ j _ hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some d => exact hbase d
    | some c =>
      cases j with
      | none => exact (hbase c).symm
      | some d => exact hgroups c d (fun he => hij (congrArg some he))
  have hproduct : (∏ o ∈ s, m o) = L * (∏ p ∈ Finset.univ.biUnion selected, p) := by
    have hdisj' : (↑(Finset.univ : Finset C) : Set C).PairwiseDisjoint selected :=
      fun _ _ _ _ h => hdisj h
    change (∏ o ∈ Finset.insertNone (Finset.univ : Finset C), m o) = _
    rw [Finset.prod_insertNone, Finset.prod_biUnion hdisj']
    rfl
  have hgroup (c : C) (h : ℤ) : (h ≡ root c [ZMOD groupModulus c]) ↔
      ∀ p ∈ selected c, h ≡ root c [ZMOD p] :=
    intModEq_prod_iff (selected c) id (fun _ hp _ hq hpq => hcop (hmem c hp) (hmem c hq) hpq) h (root c)
  have hconstraints (h : ℤ) :
      ((h ≡ l [ZMOD L]) ∧ ∀ c, ∀ p ∈ selected c, h ≡ root c [ZMOD p]) ↔
        ∀ o ∈ s, h ≡ r o [ZMOD m o] := by
    constructor
    · rintro ⟨hl, hselected⟩ o _
      cases o with
      | none => exact hl
      | some c => exact (hgroup c h).mpr (hselected c)
    · intro ho
      exact ⟨ho none (by simp [s]), fun c => (hgroup c h).mp (ho (some c) (by simp [s]))⟩
  obtain ⟨R, hlo, hhi, hR⟩ := exists_int_crt_root s m r hm hpair
  rw [hproduct] at hhi hR
  exact ⟨R, hlo, hhi, fun h => (hconstraints h).trans (hR h)⟩

/-- The shifted tent sum on the selected congruences is the sum on their
single CRT class, with the exact excluded weights removed. -/
theorem shiftedLattice_selectedClassSum_excluded {C : Type*} [Fintype C]
    (selected : C → Finset ℕ) (root : C → ℤ) (L : ℕ) (l : ℤ) (hL : 0 < L)
    (hdisj : Pairwise fun c d => Disjoint (selected c) (selected d))
    (hpos : ∀ p ∈ Finset.univ.biUnion selected, 0 < p)
    (hLcop : ∀ p ∈ Finset.univ.biUnion selected, L.Coprime p)
    (hcop : (↑(Finset.univ.biUnion selected) : Set ℕ).Pairwise fun p q => p.Coprime q)
    {H : ℝ} (hH : 0 < H) (y : ℝ) (excluded : Finset ℤ) :
    let M := L * (∏ p ∈ Finset.univ.biUnion selected, p)
    ∃ R : ℤ, 0 ≤ R ∧ R < M ∧
      (∀ h : ℤ, ((h ≡ l [ZMOD L]) ∧ ∀ c, ∀ p ∈ selected c, h ≡ root c [ZMOD p]) ↔
        h ≡ R [ZMOD M]) ∧
      (∑ h ∈ ((shiftedTentSupport H y) \ excluded).filter
        (fun h => (h ≡ l [ZMOD L]) ∧ ∀ c, ∀ p ∈ selected c, h ≡ root c [ZMOD p]), shiftedTent H y h) =
        H / M + HypT.Dlat (M / H) (((R : ℝ) - y) / M) -
          ∑ h ∈ excluded.filter (fun h => (h ≡ l [ZMOD L]) ∧ ∀ c, ∀ p ∈ selected c, h ≡ root c [ZMOD p]),
            shiftedTent H y h := by
  obtain ⟨R, hlo, hhi, hR⟩ := exists_int_crt_root_selected selected root L l hL hdisj hpos hLcop hcop
  refine ⟨R, hlo, hhi, hR, ?_⟩
  have hM : 0 < L * (∏ p ∈ Finset.univ.biUnion selected, p) := Nat.mul_pos hL (Finset.prod_pos hpos)
  simpa only [hR] using shiftedLattice_classSum_excluded hH hM R y excluded

end MS
