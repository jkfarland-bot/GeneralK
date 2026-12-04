module

public import Model.AveragedGapLocal

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Local anchor factors for proportional gaps

For two anchored pairs, the coefficient at zero depends on whether either
pair is a singleton and whether the two nonzero residues agree. Reflecting
both pairs relates the four collision labels without assuming they are
distinct modulo the local modulus.
-/

namespace MS

variable {p : ℕ} [NeZero p]

omit [NeZero p] in
private theorem translateAnchoredGap_eq (b h : ZMod p) :
    translatePattern (anchoredGapPattern b) h = {h, h + b} := by
  ext z
  simp only [mem_translatePattern, anchoredGapPattern, Finset.mem_insert, Finset.mem_singleton,
    sub_eq_iff_eq_add, zero_add, add_comm b h]

omit [NeZero p] in
private theorem card_anchoredGap_nonzero {a : ZMod p} (ha : a ≠ 0) :
    (anchoredGapPattern a).card = 2 := by
  simp [anchoredGapPattern, Ne.symm ha, Finset.card_insert_of_notMem]

/-- The normalized coefficient at zero for every modulus greater than two. -/
theorem proportionalAnchor_at_zero (hp : 2 < p) (a b : ZMod p) :
    (1 - 1 / (p : ℝ)) * patternLocalFactor (anchoredGapPattern a) (anchoredGapPattern b) 0 =
      if a = 0 ∨ b = 0 then 1
      else if a = b then 1 + 1 / ((p : ℝ) - 2)
      else 1 - 1 / ((p : ℝ) - 2) ^ 2 := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hp₀ : (p : ℝ) ≠ 0 := by linarith
  have hp₁ : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp₂ : (p : ℝ) - 2 ≠ 0 := by linarith
  have htranslate : translatePattern (anchoredGapPattern b) (0 : ZMod p) =
      anchoredGapPattern b := by rw [translateAnchoredGap_eq, zero_add, anchoredGapPattern]
  rw [patternLocalFactor, htranslate, ZMod.card]
  by_cases ha : a = 0
  · subst a
    have hUnion : ({0} : Finset (ZMod p)) ∪ anchoredGapPattern b = anchoredGapPattern b :=
      Finset.union_eq_right.mpr (by simp [anchoredGapPattern])
    rw [anchoredGapPattern_zero, hUnion, Finset.card_singleton]
    by_cases hb : b = 0
    · simp only [hb, anchoredGapPattern_zero, Finset.card_singleton, Nat.cast_one, true_or, ite_true]
      field_simp [hp₀, hp₁]
    · simp only [card_anchoredGap_nonzero hb, Nat.cast_one, Nat.cast_ofNat, true_or, ite_true]
      field_simp [hp₀, hp₁, hp₂]
  by_cases hb : b = 0
  · subst b
    have hUnion : anchoredGapPattern a ∪ ({0} : Finset (ZMod p)) = anchoredGapPattern a :=
      Finset.union_eq_left.mpr (by simp [anchoredGapPattern])
    rw [anchoredGapPattern_zero, hUnion, Finset.card_singleton, card_anchoredGap_nonzero ha]
    simp only [Nat.cast_one, Nat.cast_ofNat, or_true, ite_true]
    field_simp [hp₀, hp₁, hp₂]
  by_cases hab : a = b
  · subst b
    rw [Finset.union_self, card_anchoredGap_nonzero ha]
    simp only [ha, false_or, ↓reduceIte, Nat.cast_ofNat]
    field_simp [hp₀, hp₂]
    ring1
  have hUnion : anchoredGapPattern a ∪ anchoredGapPattern b = {0, a, b} := by
    ext z
    simp only [anchoredGapPattern, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hCard : (anchoredGapPattern a ∪ anchoredGapPattern b).card = 3 := by
    rw [hUnion, Finset.card_insert_of_notMem (by simp [Ne.symm ha, Ne.symm hb]),
      Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  simp only [hCard, card_anchoredGap_nonzero ha, card_anchoredGap_nonzero hb, Nat.cast_ofNat,
    ha, hb, hab, or_self, ↓reduceIte]
  field_simp [hp₀, hp₂]
  ring1

/-- Simultaneous reflection pairs the local factors at `h` and `a - b - h`. -/
theorem proportionalPair_reflection (a b h : ZMod p) :
    patternLocalFactor (anchoredGapPattern a) (anchoredGapPattern b) h =
      patternLocalFactor (anchoredGapPattern a) (anchoredGapPattern b) (a - b - h) := by
  let e : ZMod p ≃ ZMod p := (Equiv.neg _).trans (Equiv.addLeft a)
  have he (z : ZMod p) : e z = a - z := by simp [e, sub_eq_add_neg]
  have hmap (x y : ZMod p) : ({x, y} : Finset (ZMod p)).map e.toEmbedding = {e x, e y} := by
    simp [Finset.map_insert]
  have hA : (anchoredGapPattern a).map e.toEmbedding = anchoredGapPattern a := by
    rw [anchoredGapPattern, hmap, he, he, sub_zero, sub_self, Finset.pair_comm]
  have hB : (translatePattern (anchoredGapPattern b) h).map e.toEmbedding =
      translatePattern (anchoredGapPattern b) (a - b - h) := by
    rw [translateAnchoredGap_eq, translateAnchoredGap_eq, hmap, he, he,
      show a - (h + b) = a - b - h by abel, show a - b - h + b = a - h by abel,
      Finset.pair_comm]
  have hCard : (anchoredGapPattern a ∪ translatePattern (anchoredGapPattern b) h).card =
      (anchoredGapPattern a ∪ translatePattern (anchoredGapPattern b) (a - b - h)).card := by
    rw [← Finset.card_map e.toEmbedding, Finset.map_union, hA, hB]
  simp only [patternLocalFactor, hCard]

/-- The local factor at `a` equals the zero-anchor factor with the second
gap negated. -/
theorem proportionalPair_at_a (a b : ZMod p) :
    patternLocalFactor (anchoredGapPattern a) (anchoredGapPattern b) a =
      patternLocalFactor (anchoredGapPattern a) (anchoredGapPattern (-b)) 0 := by
  rw [proportionalPair_reflection a b a, show a - b - a = -b by abel]
  have hTranslate : translatePattern (anchoredGapPattern b) (-b) =
      translatePattern (anchoredGapPattern (-b)) 0 := by
    rw [translateAnchoredGap_eq, translateAnchoredGap_eq, neg_add_cancel, zero_add,
      Finset.pair_comm]
  have hCard : (anchoredGapPattern b).card = (anchoredGapPattern (-b)).card := by
    by_cases hb : b = 0
    · simp [hb]
    · rw [card_anchoredGap_nonzero hb, card_anchoredGap_nonzero (neg_ne_zero.mpr hb)]
  simp only [patternLocalFactor, hTranslate, hCard]

/-- For a fixed nonzero first gap at an odd prime, precisely `p - 3`
second gaps are nonzero and match neither sign of the first. -/
theorem proportionalAnchor_other_count [Fact p.Prime] (hp : 2 < p)
    (a : ZMod p) (ha : a ≠ 0) :
    (Finset.univ.filter (fun b : ZMod p => b ≠ 0 ∧ b ≠ a ∧ b ≠ -a)).card = p - 3 := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hzero
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hzero))
  have hsign : a ≠ -a := by
    intro he
    apply ha
    refine (mul_eq_zero.mp ?_).resolve_left htwo
    calc
      (2 : ZMod p) * a = a + a := two_mul a
      _ = -a + a := congrArg (· + a) he
      _ = 0 := neg_add_cancel a
  let S : Finset (ZMod p) := {0, a, -a}
  have hcard : S.card = 3 := by
    unfold S
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm ha, ha]),
      Finset.card_insert_of_notMem (by simpa using hsign), Finset.card_singleton]
  have hset : (Finset.univ.filter (fun b : ZMod p => b ≠ 0 ∧ b ≠ a ∧ b ≠ -a)) =
      Finset.univ \ S := by
    ext b
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hcard]

end MS
