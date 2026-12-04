module

public import Model.ShiftedLattice
import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section

/-!
# Simultaneous integer congruences in shifted tent sums

Integer roots modulo a finite family of pairwise coprime positive moduli
give one residue class modulo their product. The translated tent sum uses
the finite class formula at this product modulus.
-/

open Finset

namespace MS

/-- Congruence modulo the product is equivalent to congruence modulo each
of the pairwise coprime factors. -/
theorem intModEq_prod_iff {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i j => (m i).Coprime (m j)) (a b : ℤ) :
    a ≡ b [ZMOD (∏ i ∈ s, m i : ℕ)] ↔ ∀ i ∈ s, a ≡ b [ZMOD m i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.modEq_one]
  | @insert i s hi ih =>
    have hiProd : (m i).Coprime (∏ j ∈ s, m j) := Nat.coprime_prod_right_iff.mpr fun j hj =>
      hcop (by simp) (by simp [hj]) (by rintro rfl; exact hi hj)
    have hs : (s : Set ι).Pairwise fun i j => (m i).Coprime (m j) := by
      intro j hj k hk hjk
      exact hcop (by simp [hj]) (by simp [hk]) hjk
    have hiProd' : ((m i : ℕ) : ℤ).natAbs.Coprime (((∏ j ∈ s, m j : ℕ) : ℤ).natAbs) := by
      simpa only [Int.natAbs_natCast] using hiProd
    rw [prod_insert hi, Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul hiProd', ih hs]
    simp only [Finset.forall_mem_insert]

/-- Simultaneous integer congruences have a representative in the standard
half-open interval modulo the product. -/
theorem exists_int_crt_root {ι : Type*} (s : Finset ι) (m : ι → ℕ) (r : ι → ℤ)
    (hm : ∀ i ∈ s, 0 < m i)
    (hcop : (s : Set ι).Pairwise fun i j => (m i).Coprime (m j)) :
    ∃ R : ℤ, 0 ≤ R ∧ R < (∏ i ∈ s, m i : ℕ) ∧
      ∀ h : ℤ, (∀ i ∈ s, h ≡ r i [ZMOD m i]) ↔ h ≡ R [ZMOD (∏ i ∈ s, m i : ℕ)] := by
  let a (i : ι) : ℕ := (r i : ZMod (m i)).val
  have hm₀ : ∀ i ∈ s, m i ≠ 0 := fun i hi => (hm i hi).ne'
  let R := Nat.chineseRemainderOfFinset a m s hm₀ hcop
  have hR (i : ι) (hi : i ∈ s) : (R.val : ℤ) ≡ r i [ZMOD m i] := by
    have : NeZero (m i) := ⟨hm₀ i hi⟩
    apply (ZMod.intCast_eq_intCast_iff _ _ _).1
    rw [Int.cast_natCast, ← ZMod.natCast_zmod_val (r i : ZMod (m i))]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (R.property i hi)
  refine ⟨(R.val : ℤ), Int.natCast_nonneg _, ?_, fun h => ?_⟩
  · exact_mod_cast Nat.chineseRemainderOfFinset_lt_prod a m hm₀ hcop
  · rw [intModEq_prod_iff s m hcop]
    exact ⟨fun hh i hi => (hh i hi).trans (hR i hi).symm,
      fun hh i hi => (hh i hi).trans (hR i hi)⟩

/-- The shifted tent formula for simultaneous CRT constraints, with the exact
weights of a finite set of excluded shifts subtracted. -/
theorem shiftedLattice_crtClassSum_excluded {ι : Type*} (s : Finset ι)
    (m : ι → ℕ) (r : ι → ℤ) (hm : ∀ i ∈ s, 0 < m i)
    (hcop : (s : Set ι).Pairwise fun i j => (m i).Coprime (m j))
    {H : ℝ} (hH : 0 < H) (y : ℝ) (excluded : Finset ℤ) :
    let M := ∏ i ∈ s, m i
    ∃ R : ℤ,
      (∀ h : ℤ, (∀ i ∈ s, h ≡ r i [ZMOD m i]) ↔ h ≡ R [ZMOD M]) ∧
      (∑ h ∈ ((shiftedTentSupport H y) \ excluded).filter (fun h => ∀ i ∈ s, h ≡ r i [ZMOD m i]),
        shiftedTent H y h) =
        H / M + HypT.Dlat (M / H) (((R : ℝ) - y) / M) -
          ∑ h ∈ excluded.filter (fun h => ∀ i ∈ s, h ≡ r i [ZMOD m i]), shiftedTent H y h := by
  obtain ⟨R, -, -, hR⟩ := exists_int_crt_root s m r hm hcop
  refine ⟨R, hR, ?_⟩
  simpa only [hR] using shiftedLattice_classSum_excluded hH (Finset.prod_pos hm) R y excluded

end MS
