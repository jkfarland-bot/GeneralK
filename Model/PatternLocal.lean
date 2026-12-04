module

public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

@[expose] public section

/-!
# Local overlap factors for finite residue patterns

The overlap of two translated residue sets counts distinct residues. Summing
these overlaps over every translation gives the product of the two pattern
sizes and hence a local normalized factor of mean one.
-/

namespace MS

variable {G : Type*} [AddCommGroup G]

/-- Translate each member of a finite pattern by `h`. -/
def translatePattern (B : Finset G) (h : G) : Finset G :=
  B.map (Equiv.addLeft h).toEmbedding

@[simp] theorem mem_translatePattern {B : Finset G} {h a : G} :
    a ∈ translatePattern B h ↔ a - h ∈ B := by
  unfold translatePattern
  constructor
  · rintro ha
    obtain ⟨b, hb, he⟩ := Finset.mem_map.mp ha
    change h + b = a at he
    rw [← he, add_comm h b, add_sub_cancel_right]
    exact hb
  · intro ha
    refine Finset.mem_map.mpr ⟨a - h, ha, ?_⟩
    change h + (a - h) = a
    rw [add_comm h, sub_add_cancel]

@[simp] theorem card_translatePattern (B : Finset G) (h : G) :
    (translatePattern B h).card = B.card := by simp [translatePattern]

variable [DecidableEq G]

/-- The number of residues common to `A` and the translate `h + B`. -/
def patternOverlap (A B : Finset G) (h : G) : ℕ := (A ∩ translatePattern B h).card

/-- The translations at which the two patterns overlap. -/
def patternCollisionLabels (A B : Finset G) : Finset G :=
  (A ×ˢ B).image (fun pair => pair.1 - pair.2)

theorem patternOverlap_pos_iff (A B : Finset G) (h : G) :
    0 < patternOverlap A B h ↔ h ∈ patternCollisionLabels A B := by
  rw [patternOverlap, Finset.card_pos, patternCollisionLabels]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨haA, haB⟩ := Finset.mem_inter.mp ha
    refine Finset.mem_image.mpr ⟨(a, a - h),
      Finset.mem_product.mpr ⟨haA, mem_translatePattern.mp haB⟩, sub_sub_cancel a h⟩
  · intro hh
    obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp hh
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    refine ⟨a, Finset.mem_inter.mpr ⟨ha, mem_translatePattern.mpr ?_⟩⟩
    change a - b = h at he
    rwa [← he, sub_sub_cancel]

/-- Inclusion–exclusion for the local union support. -/
theorem card_patternUnion_add_overlap (A B : Finset G) (h : G) :
    (A ∪ translatePattern B h).card + patternOverlap A B h = A.card + B.card := by
  simpa only [patternOverlap, card_translatePattern] using
    Finset.card_union_add_card_inter A (translatePattern B h)

/-- The local union support size after coincident residues have merged. -/
theorem card_patternUnion (A B : Finset G) (h : G) :
    (A ∪ translatePattern B h).card = A.card + B.card - patternOverlap A B h :=
  Nat.eq_sub_of_add_eq (card_patternUnion_add_overlap A B h)

/-- Express the residue overlap as a sum of membership indicators. -/
theorem patternOverlap_eq_sum (A B : Finset G) (h : G) :
    patternOverlap A B h = ∑ a ∈ A, if a - h ∈ B then (1 : ℕ) else 0 := by
  have hset : A ∩ translatePattern B h = A.filter (fun a => a - h ∈ B) := by
    ext a
    simp
  rw [patternOverlap, hset, Finset.sum_boole, Nat.cast_id]

private theorem card_patternUnion_real (A B : Finset G) (h : G) :
    ((A ∪ translatePattern B h).card : ℝ) = A.card + B.card - patternOverlap A B h := by
  apply eq_sub_of_add_eq
  exact_mod_cast card_patternUnion_add_overlap A B h

variable [Fintype G]

/-- Every ordered pair from the two patterns contributes to exactly one
translation. The proof counts the distinct members of the residue sets. -/
theorem sum_patternOverlap (A B : Finset G) :
    (∑ h : G, patternOverlap A B h) = A.card * B.card := by
  classical
  have hsum (a : G) : (∑ h : G, if a - h ∈ B then (1 : ℕ) else 0) = B.card := by
    calc
      _ = ∑ b : G, if b ∈ B then (1 : ℕ) else 0 := by
        refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addLeft a)) _ _ (fun h => ?_)
        simp [sub_eq_add_neg]
      _ = _ := by
        have hset : Finset.univ.filter (fun b => b ∈ B) = B := by ext b; simp
        rw [Finset.sum_boole, hset, Nat.cast_id]
  simp_rw [patternOverlap_eq_sum]
  rw [Finset.sum_comm]
  simp only [hsum, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

theorem sum_card_patternUnion_real (A B : Finset G) :
    (∑ h : G, ((A ∪ translatePattern B h).card : ℝ)) =
      (Fintype.card G : ℝ) * ((A.card : ℝ) + B.card) - (A.card : ℝ) * B.card := by
  classical
  have hover : (∑ h : G, (patternOverlap A B h : ℝ)) = (A.card : ℝ) * B.card := by
    rw [← Nat.cast_sum, sum_patternOverlap A B, Nat.cast_mul]
  simp_rw [card_patternUnion_real]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hover]

/-- The normalized local ratio for the two patterns. In the application the
ambient group is `ZMod p`, so its cardinality is the prime `p`. -/
noncomputable def patternLocalFactor (A B : Finset G) (h : G) : ℝ :=
  (1 - ((A ∪ translatePattern B h).card : ℝ) / (Fintype.card G : ℝ)) /
    ((1 - (A.card : ℝ) / (Fintype.card G : ℝ)) *
      (1 - (B.card : ℝ) / (Fintype.card G : ℝ)))

/-- The sum of the normalized ratios is the size of the ambient group.
Each pattern only needs to miss a residue. -/
theorem sum_patternLocalFactor (A B : Finset G)
    (hA : A.card < Fintype.card G) (hB : B.card < Fintype.card G) :
    (∑ h : G, patternLocalFactor A B h) = Fintype.card G := by
  classical
  have hN : (0 : ℝ) < Fintype.card G := by
    exact_mod_cast (Nat.zero_le A.card).trans_lt hA
  have hA' : (A.card : ℝ) < Fintype.card G := by exact_mod_cast hA
  have hB' : (B.card : ℝ) < Fintype.card G := by exact_mod_cast hB
  have hden : (1 - (A.card : ℝ) / Fintype.card G) *
      (1 - (B.card : ℝ) / Fintype.card G) ≠ 0 :=
    (mul_pos (sub_pos.mpr ((div_lt_one hN).2 hA')) (sub_pos.mpr ((div_lt_one hN).2 hB'))).ne'
  unfold patternLocalFactor
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, sum_card_patternUnion_real,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply (div_eq_iff hden).2
  field_simp [hN.ne']
  ring1

/-- For `p` above the combined local support size, factor the normalized
ratio into its zero-overlap value times `1 + overlap/(p - |A| - |B|)`. -/
theorem patternLocalFactor_factorization (A B : Finset G) (h : G)
    (hNsum : A.card + B.card < Fintype.card G) :
    patternLocalFactor A B h =
      ((1 - ((A.card : ℝ) + B.card) / (Fintype.card G : ℝ)) /
        ((1 - (A.card : ℝ) / (Fintype.card G : ℝ)) *
          (1 - (B.card : ℝ) / (Fintype.card G : ℝ)))) *
        (1 + (patternOverlap A B h : ℝ) /
          ((Fintype.card G : ℝ) - A.card - B.card)) := by
  have hSum : (A.card : ℝ) + B.card < Fintype.card G := by exact_mod_cast hNsum
  have hN : (0 : ℝ) < Fintype.card G := by
    exact_mod_cast (Nat.zero_le (A.card + B.card)).trans_lt hNsum
  have hgap : (Fintype.card G : ℝ) - A.card - B.card ≠ 0 := (by linarith :
    (0 : ℝ) < (Fintype.card G : ℝ) - A.card - B.card).ne'
  unfold patternLocalFactor
  rw [card_patternUnion_real, div_mul_eq_mul_div]
  congr 1
  field_simp [hN.ne', hgap]
  ring1

/-- The normalized local factor has mean one over all residues modulo `p`. -/
theorem ZMod_patternLocalFactor_mean {p : ℕ} [NeZero p] (A B : Finset (ZMod p))
    (hA : A.card < p) (hB : B.card < p) :
    (∑ h : ZMod p, patternLocalFactor A B h) / (p : ℝ) = 1 := by
  have ha : A.card < Fintype.card (ZMod p) := by simpa only [ZMod.card] using hA
  have hb : B.card < Fintype.card (ZMod p) := by simpa only [ZMod.card] using hB
  rw [sum_patternLocalFactor A B ha hb, ZMod.card, div_self (Nat.cast_ne_zero.mpr (NeZero.ne p))]

/-- The collision labels and multiplicities of the two different triplets. -/
theorem mixedTriplet_overlap_table :
    let A : Finset ℤ := {0, 2, 6}
    let B : Finset ℤ := {0, 2, 8}
    patternCollisionLabels A B = {-8, -6, -2, 0, 2, 4, 6} ∧
      ([-8, -6, -2, 0, 2, 4, 6] : List ℤ).map (patternOverlap A B) = [1, 1, 2, 2, 1, 1, 1] := by
  decide

/-- The collision labels and multiplicities of the reflected triplet. -/
theorem reflectedTriplet_overlap_table :
    let A : Finset ℤ := {0, 2, 6}
    let B : Finset ℤ := {0, 4, 6}
    patternCollisionLabels A B = {-6, -4, -2, 0, 2, 6} ∧
      ([-6, -4, -2, 0, 2, 6] : List ℤ).map (patternOverlap A B) = [1, 2, 1, 2, 2, 1] := by
  decide

/-- At three, the two triplet pairs have different admissible residue classes. -/
theorem triplet_overlap_mod_three :
    let A := ({0, 2, 6} : Finset ℤ).image (fun x : ℤ => (x : ZMod 3))
    let B := ({0, 2, 8} : Finset ℤ).image (fun x : ℤ => (x : ZMod 3))
    let C := ({0, 4, 6} : Finset ℤ).image (fun x : ℤ => (x : ZMod 3))
    ([0, 1, 2] : List (ZMod 3)).map (patternOverlap A B) = [2, 1, 1] ∧
      ([0, 1, 2] : List (ZMod 3)).map (patternOverlap A C) = [1, 1, 2] := by
  decide

/-- At five, the reflected anchor `-4` has three matching residues. -/
theorem reflectedTriplet_overlap_mod_five :
    let A := ({0, 2, 6} : Finset ℤ).image (fun x : ℤ => (x : ZMod 5))
    let B := ({0, 4, 6} : Finset ℤ).image (fun x : ℤ => (x : ZMod 5))
    ([0, 1, 2, 3, 4] : List (ZMod 5)).map (patternOverlap A B) = [2, 3, 2, 1, 1] := by
  decide

end MS
