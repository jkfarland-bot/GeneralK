module

public import Model.AveragedGapLocal

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring.Basic

@[expose] public section

/-!
# The local mean for gaps with a fixed difference

Away from the two anchors, each moving collision contributes once to the
total overlap. If the moving collisions coincide, both occur at the same
gap and the intersection contains two distinct residues.
-/

namespace MS

variable {p : ℕ}

private theorem gapPattern_card (k : ZMod p) :
    (anchoredGapPattern k).card = if k = 0 then 1 else 2 := by
  by_cases hk : k = 0
  · simp [hk]
  · simp [anchoredGapPattern, hk, Ne.symm hk, Finset.card_insert_of_notMem]

private theorem add_gap_eq_zero_iff (k d : ZMod p) : k + d = 0 ↔ k = -d := by
  simpa only [zero_sub] using (eq_sub_iff_add_eq : k = 0 - d ↔ k + d = 0).symm

private theorem fixedDifference_overlap_formula (d h k : ZMod p) :
    patternOverlap (anchoredGapPattern (k + d)) (anchoredGapPattern k) h =
      (if h = 0 ∨ k = -h then 1 else 0) +
        (if k ≠ -d ∧ (k = h - d ∨ h = d) then 1 else 0) := by
  have hmove : k + d - h = 0 ↔ k = h - d := by
    rw [sub_eq_zero, eq_sub_iff_add_eq]
  have hanchor : k + d - h = k ↔ h = d := by
    rw [sub_eq_iff_eq_add, add_right_inj, eq_comm]
  have hzero : -h ∈ anchoredGapPattern k ↔ h = 0 ∨ k = -h := by
    simp [anchoredGapPattern, eq_comm]
  have hsecond : k + d - h ∈ anchoredGapPattern k ↔ k = h - d ∨ h = d := by
    simp only [anchoredGapPattern, Finset.mem_insert, Finset.mem_singleton, hmove, hanchor]
  rw [patternOverlap_eq_sum]
  by_cases hk : k = -d
  · have hk' : k + d = 0 := (add_gap_eq_zero_iff k d).mpr hk
    rw [hk', anchoredGapPattern_zero, Finset.sum_singleton, zero_sub]
    simp only [hzero]
    simp [hk]
  · have hk' : k + d ≠ 0 := fun he => hk ((add_gap_eq_zero_iff k d).mp he)
    have hmem : (0 : ZMod p) ∉ ({k + d} : Finset (ZMod p)) := by simpa using Ne.symm hk'
    rw [show anchoredGapPattern (k + d) = insert 0 {k + d} from rfl,
      Finset.sum_insert hmem, Finset.sum_singleton]
    simp [hzero, hsecond, hk]

/-- Each moving collision contributes one root away from the anchors. -/
theorem fixedDifference_overlap_off_anchor (d h k : ZMod p) (hh₀ : h ≠ 0) (hhd : h ≠ d) :
    patternOverlap (anchoredGapPattern (k + d)) (anchoredGapPattern k) h =
      (if k = -h then 1 else 0) + (if k = h - d then 1 else 0) := by
  rw [fixedDifference_overlap_formula]
  by_cases hk : k = h - d <;> simp [hh₀, hhd, hk]

/-- At either fixed anchor there is exactly one common root for every gap. -/
theorem fixedDifference_overlap_anchor (d h k : ZMod p) (hd : d ≠ 0) (hh : h = 0 ∨ h = d) :
    patternOverlap (anchoredGapPattern (k + d)) (anchoredGapPattern k) h = 1 := by
  rw [fixedDifference_overlap_formula]
  rcases hh with he | he
  · subst h
    by_cases hk : k = -d <;> simp [hd, Ne.symm hd, hk]
  · subst h
    by_cases hk : k = -d <;> simp [hd, hk]

/-- If the moving labels coincide, their intersection still has two roots. -/
theorem fixedDifference_overlap_midpoint (d h : ZMod p) (hd : d ≠ 0) (hm : h + h = d) :
    patternOverlap (anchoredGapPattern (-h + d)) (anchoredGapPattern (-h)) h = 2 := by
  have hh₀ : h ≠ 0 := fun he => hd (by simpa [he] using hm.symm)
  have hhd : h ≠ d := by
    intro he
    have he' : h + h = h + 0 := by simpa [← he] using hm
    exact hh₀ (add_left_cancel he')
  have he : -h = h - d := by
    rw [eq_sub_iff_add_eq, ← hm, ← add_assoc, neg_add_cancel, zero_add]
  rw [fixedDifference_overlap_off_anchor d h (-h) hh₀ hhd]
  simp [he]

variable [NeZero p]

private theorem fixedDifference_factor_by_sizes (d h k : ZMod p) (hd : d ≠ 0) :
    let m : ℝ := patternOverlap (anchoredGapPattern (k + d)) (anchoredGapPattern k) h
    patternLocalFactor (anchoredGapPattern (k + d)) (anchoredGapPattern k) h =
      if k ∈ anchoredGapPattern (-d) then
        (1 - (3 - m) / (p : ℝ)) / ((1 - 1 / (p : ℝ)) * (1 - 2 / (p : ℝ)))
      else (1 - (4 - m) / (p : ℝ)) / ((1 - 2 / (p : ℝ)) ^ 2) := by
  dsimp
  let A := anchoredGapPattern (k + d)
  let B := anchoredGapPattern k
  have hc : ((A ∪ translatePattern B h).card : ℝ) + (patternOverlap A B h : ℝ) = A.card + B.card := by
    exact_mod_cast card_patternUnion_add_overlap A B h
  change patternLocalFactor A B h = _
  rw [patternLocalFactor, ZMod.card, eq_sub_of_add_eq hc]
  simp only [A, B, gapPattern_card]
  by_cases hk : k = 0
  · subst k
    norm_num [hd, Ne.symm hd, anchoredGapPattern, mul_comm]
  · by_cases hkd : k = -d
    · norm_num [hk, hkd, hd, anchoredGapPattern, add_gap_eq_zero_iff, mul_comm]
    · norm_num [hk, hkd, anchoredGapPattern, add_gap_eq_zero_iff, pow_two]

private theorem sum_fixedDifference_exceptions (d : ZMod p) (hd : d ≠ 0) (a b : ℝ) :
    (∑ k : ZMod p, if k ∈ anchoredGapPattern (-d) then a else b) = 2 * a + ((p : ℝ) - 2) * b := by
  let E := anchoredGapPattern (-d)
  have hcard : E.card = 2 := by simp [E, gapPattern_card, hd]
  have hle : E.card ≤ p := by simpa only [ZMod.card] using Finset.card_le_univ E
  have hmem : Finset.univ.filter (fun x => x ∈ E) = E := by ext x; simp
  have hcompl : Finset.univ.filter (fun x => x ∉ E) = Finset.univ \ E := by ext x; simp
  have hterm (k : ZMod p) : (if k ∈ E then a else b) =
      (if k ∈ E then (1 : ℝ) else 0) * a + (if k ∉ E then (1 : ℝ) else 0) * b := by
    by_cases hk : k ∈ E <;> simp [hk]
  change (∑ k : ZMod p, if k ∈ E then a else b) = _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_boole,
    Finset.sum_boole, hmem, hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    ZMod.card, Nat.cast_sub hle, hcard, Nat.cast_ofNat]

/-- The complete mean over one gap, with the other gap offset by `d ≠ 0`. -/
theorem fixedDifference_localFactor_mean (hp : 2 < p) (d h : ZMod p) (hd : d ≠ 0) :
    (∑ k : ZMod p, patternLocalFactor (anchoredGapPattern (k + d)) (anchoredGapPattern k) h) / (p : ℝ) =
      if h = 0 ∨ h = d then 1 + ((p : ℝ) - 3) / (((p : ℝ) - 1) * ((p : ℝ) - 2))
      else 1 - 2 * ((p : ℝ) - 3) / (((p : ℝ) - 1) * ((p : ℝ) - 2) ^ 2) := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hp₁ : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr (one_lt_two.trans hpR)).ne'
  have hp₂ : (p : ℝ) - 2 ≠ 0 := (sub_pos.mpr hpR).ne'
  by_cases hh : h = 0 ∨ h = d
  · rw [ite_eq_left hh]
    simp_rw [fixedDifference_factor_by_sizes d h _ hd, fixedDifference_overlap_anchor d h _ hd hh]
    rw [sum_fixedDifference_exceptions d hd]
    norm_num
    field_simp [hp₀, hp₁, hp₂]
    ring1
  · rw [ite_eq_right hh]
    have hh₀ : h ≠ 0 := fun he => hh (Or.inl he)
    have hhd : h ≠ d := fun he => hh (Or.inr he)
    have hsum : (∑ k : ZMod p, (patternOverlap (anchoredGapPattern (k + d)) (anchoredGapPattern k) h : ℝ)) = 2 := by
      rw [← Nat.cast_sum]
      simp_rw [fixedDifference_overlap_off_anchor d h _ hh₀ hhd]
      simp [Finset.sum_add_distrib]
    have hterm (k : ZMod p) :
        patternLocalFactor (anchoredGapPattern (k + d)) (anchoredGapPattern k) h =
          (if k ∈ anchoredGapPattern (-d) then
            (1 - 3 / (p : ℝ)) / ((1 - 1 / (p : ℝ)) * (1 - 2 / (p : ℝ)))
            else (1 - 4 / (p : ℝ)) / ((1 - 2 / (p : ℝ)) ^ 2)) +
          (patternOverlap (anchoredGapPattern (k + d)) (anchoredGapPattern k) h : ℝ) /
            ((p : ℝ) * ((1 - 2 / (p : ℝ)) ^ 2)) := by
      rw [fixedDifference_factor_by_sizes d h k hd]
      by_cases hk : k ∈ anchoredGapPattern (-d)
      · simp only [hk, ite_true]
        have hk' : k = 0 ∨ k = -d := by simpa [anchoredGapPattern] using hk
        rw [fixedDifference_overlap_off_anchor d h k hh₀ hhd]
        rcases hk' with rfl | rfl
        · have ha : (0 : ZMod p) ≠ -h := fun he => hh₀ (neg_eq_zero.mp he.symm)
          have hb : (0 : ZMod p) ≠ h - d := fun he => hhd (sub_eq_zero.mp he.symm)
          simp [ha, hb]
        · have ha : -d ≠ -h := fun he => hhd (neg_inj.mp he).symm
          have hb : -d ≠ h - d := fun he => hh₀ (by simpa using (eq_sub_iff_add_eq.mp he).symm)
          simp [ha, hb]
      · simp only [hk, ite_false]
        rw [← div_div, ← add_div, sub_div]
        ring1
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, sum_fixedDifference_exceptions d hd, ← Finset.sum_div, hsum]
    field_simp [hp₀, hp₁, hp₂]
    ring1

end MS
