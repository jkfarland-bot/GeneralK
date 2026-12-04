module

public import Model.PatternLocal

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic

@[expose] public section

/-!
# The local mean over independent gap residues

For `p > 2`, independently averaging the two anchored gaps in the pair-pair
local factor gives the ordinary pair factor. Direct counting retains the
singleton support at a gap of zero.
-/

namespace MS

variable {p : ℕ}

/-- The distinct residues in an anchored two-point pattern. -/
def anchoredGapPattern (k : ZMod p) : Finset (ZMod p) := {0, k}

@[simp] theorem anchoredGapPattern_zero : anchoredGapPattern (0 : ZMod p) = {0} := by
  simp [anchoredGapPattern]

private theorem card_anchoredGapPattern (k : ZMod p) :
    (anchoredGapPattern k).card = if k = 0 then 1 else 2 := by
  by_cases hk : k = 0
  · simp [hk]
  · simp [anchoredGapPattern, hk, Ne.symm hk, Finset.card_insert_of_notMem]

/-- The density-normalized indicator of avoiding a finite residue pattern. -/
noncomputable def residueSurvival (A : Finset (ZMod p)) (x : ZMod p) : ℝ :=
  (if x ∉ A then 1 else 0) / (1 - (A.card : ℝ) / (p : ℝ))

/-- The function `L_p(x;k)` of the averaged far-gaps note. -/
noncomputable def anchoredGapSurvival (x k : ZMod p) : ℝ :=
  residueSurvival (anchoredGapPattern k) x

variable [NeZero p]

private theorem sum_avoidance (A : Finset (ZMod p)) :
    (∑ x : ZMod p, if x ∉ A then (1 : ℝ) else 0) = (p : ℝ) - A.card := by
  have hset : Finset.univ.filter (fun x => x ∉ A) = Finset.univ \ A := by
    ext x
    simp
  have hle : A.card ≤ p := by
    simpa only [ZMod.card] using Finset.card_le_univ A
  rw [Finset.sum_boole, hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    ZMod.card, Nat.cast_sub hle]

/-- A proper pattern has normalized survival of mean one. -/
theorem residueSurvival_mean (A : Finset (ZMod p)) (hA : A.card < p) :
    (∑ x : ZMod p, residueSurvival A x) / (p : ℝ) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hA' : (A.card : ℝ) < p := by exact_mod_cast hA
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hden : 1 - (A.card : ℝ) / (p : ℝ) ≠ 0 :=
    (sub_pos.mpr ((div_lt_one hp').mpr hA')).ne'
  unfold residueSurvival
  rw [← Finset.sum_div, sum_avoidance, div_right_comm, sub_div, div_self hp, div_self hden]

/-- The normalized union factor is the mean of the product of the two
survival functions in the shift orientation `x-h`. -/
theorem patternLocalFactor_eq_survival_mean (A B : Finset (ZMod p)) (h : ZMod p) :
    patternLocalFactor A B h =
      (∑ x : ZMod p, residueSurvival A x * residueSurvival B (x - h)) / (p : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hprod (x : ZMod p) : residueSurvival A x * residueSurvival B (x - h) =
      (if x ∉ A ∪ translatePattern B h then (1 : ℝ) else 0) /
        ((1 - (A.card : ℝ) / (p : ℝ)) * (1 - (B.card : ℝ) / (p : ℝ))) := by
    by_cases ha : x ∈ A
    · simp [residueSurvival, ha]
    by_cases hb : x - h ∈ B
    · simp [residueSurvival, ha, hb]
    · simp [residueSurvival, ha, hb, mul_comm]
  simp_rw [hprod]
  rw [← Finset.sum_div, sum_avoidance, div_right_comm, sub_div, div_self hp]
  simp only [patternLocalFactor, ZMod.card]

private theorem sum_anchoredGapSurvival (hp : 2 < p) (x : ZMod p) :
    (∑ k : ZMod p, anchoredGapSurvival x k) =
      (p : ℝ) * residueSurvival {0} x := by
  by_cases hx : x = 0
  · simp [hx, anchoredGapSurvival, residueSurvival, anchoredGapPattern]
  have hsummand (k : ZMod p) : anchoredGapSurvival x k =
      (if k = 0 then (1 : ℝ) else 0) / (1 - 1 / (p : ℝ)) +
        (if k ∉ anchoredGapPattern x then (1 : ℝ) else 0) / (1 - 2 / (p : ℝ)) := by
    by_cases hk : k = 0
    · simp [hk, hx, anchoredGapSurvival, residueSurvival, anchoredGapPattern]
    · rw [anchoredGapSurvival, residueSurvival, card_anchoredGapPattern, ite_eq_right hk]
      simp [anchoredGapPattern, hk, hx, eq_comm]
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hp₁ : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr (one_lt_two.trans hpR)).ne'
  have hp₂ : (p : ℝ) - 2 ≠ 0 := (sub_pos.mpr hpR).ne'
  have hsingle : (∑ k : ZMod p, if k = 0 then (1 : ℝ) else 0) = 1 := by simp
  simp_rw [hsummand]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hsingle, sum_avoidance,
    card_anchoredGapPattern, ite_eq_right hx]
  simp only [residueSurvival, Finset.mem_singleton, hx, not_false_eq_true, ite_true,
    Finset.card_singleton, Nat.cast_one, Nat.cast_ofNat]
  field_simp [hp₀, hp₁, hp₂]
  ring1

/-- Averaging gaps at a fixed `x` reduces the local survival to the
normalized singleton survival. -/
theorem anchoredGapSurvival_mean (hp : 2 < p) (x : ZMod p) :
    (∑ k : ZMod p, anchoredGapSurvival x k) / (p : ℝ) =
      (if x = 0 then 0 else (p : ℝ) / ((p : ℝ) - 1)) := by
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [sum_anchoredGapSurvival hp x, mul_div_cancel_left₀ _ hp₀]
  by_cases hx : x = 0
  · simp [hx, residueSurvival]
  · simp only [hx, ite_false, residueSurvival, Finset.mem_singleton, not_false_eq_true,
      ite_true, Finset.card_singleton, Nat.cast_one]
    have hden : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
      rw [sub_div, div_self hp₀]
    rw [hden, div_div_eq_mul_div, one_mul]

/-- The singleton-pattern correlation yields the usual local pair factor. -/
theorem singleton_patternLocalFactor_formula (h : ZMod p) :
    patternLocalFactor {0} {0} h =
      (1 - ((anchoredGapPattern h).card : ℝ) / (p : ℝ)) /
        ((1 - 1 / (p : ℝ)) ^ 2) := by
  have htranslate : translatePattern ({0} : Finset (ZMod p)) h = {h} := by
    ext x
    simp [sub_eq_zero]
  rw [patternLocalFactor, htranslate, ZMod.card, Finset.card_singleton, Nat.cast_one, pow_two]
  congr 3

/-- Independent complete residue means over the two gaps give the ordinary
pair factor. The denominator `p²` counts the ordered pairs of residues. -/
theorem independent_gap_localFactor_mean (hp : 2 < p) (h : ZMod p) :
    (∑ k₁ : ZMod p, ∑ k₂ : ZMod p,
      patternLocalFactor (anchoredGapPattern k₁) (anchoredGapPattern k₂) h) / (p : ℝ) ^ 2 =
      (1 - ((anchoredGapPattern h).card : ℝ) / (p : ℝ)) /
        ((1 - 1 / (p : ℝ)) ^ 2) := by
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [← singleton_patternLocalFactor_formula]
  apply (div_eq_iff (pow_ne_zero 2 hp₀)).2
  simp_rw [patternLocalFactor_eq_survival_mean, ← Finset.sum_div]
  change (∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ x : ZMod p,
      anchoredGapSurvival x k₁ * anchoredGapSurvival (x - h) k₂) / (p : ℝ) = _
  have hswap : (∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ x : ZMod p,
      anchoredGapSurvival x k₁ * anchoredGapSurvival (x - h) k₂) =
      ∑ x : ZMod p, (∑ k₁ : ZMod p, anchoredGapSurvival x k₁) *
        (∑ k₂ : ZMod p, anchoredGapSurvival (x - h) k₂) := by
    calc
      _ = ∑ k₁ : ZMod p, ∑ x : ZMod p, ∑ k₂ : ZMod p,
          anchoredGapSurvival x k₁ * anchoredGapSurvival (x - h) k₂ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hswap]
  simp_rw [sum_anchoredGapSurvival hp]
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  exact congrArg (fun z : ℝ => z / (p : ℝ)) (Finset.sum_congr rfl fun x _ => by ring1)

private theorem sum_sameGapSurvival_product (h x : ZMod p) :
    (∑ k : ZMod p, anchoredGapSurvival x k * anchoredGapSurvival (x - h) k) =
      if x ∉ anchoredGapPattern h then
        1 / ((1 - 1 / (p : ℝ)) ^ 2) +
          ((p : ℝ) - ((anchoredGapPattern h).card + 1)) / ((1 - 2 / (p : ℝ)) ^ 2)
      else 0 := by
  by_cases hx : x = 0
  · simp [hx, anchoredGapSurvival, residueSurvival, anchoredGapPattern]
  by_cases hxh : x = h
  · simp [hxh, anchoredGapSurvival, residueSurvival, anchoredGapPattern]
  have hsub : x - h ≠ 0 := fun he => hxh (sub_eq_zero.mp he)
  have hnot : x ∉ anchoredGapPattern h := by simp [anchoredGapPattern, hx, hxh]
  rw [ite_eq_left hnot]
  let T := insert x (anchoredGapPattern (x - h))
  have hTcard : T.card = (anchoredGapPattern h).card + 1 := by
    by_cases hh : h = 0
    · have he : T = anchoredGapPattern x := by
        ext y
        simp [T, hh, anchoredGapPattern, or_comm]
      simp [he, hh, card_anchoredGapPattern, hx]
    · have hxsub : x ≠ x - h := by
        intro he
        have he' : x + h = x + 0 := by simpa using congrArg (fun y : ZMod p => y + h) he
        exact hh (add_left_cancel he')
      have hmem : x ∉ anchoredGapPattern (x - h) := by simp [anchoredGapPattern, hx, hxsub]
      simp [T, Finset.card_insert_of_notMem hmem, card_anchoredGapPattern, hh, hsub]
  have hterm (k : ZMod p) : anchoredGapSurvival x k * anchoredGapSurvival (x - h) k =
      (if k = 0 then (1 : ℝ) else 0) / ((1 - 1 / (p : ℝ)) ^ 2) +
      (if k ∉ T then (1 : ℝ) else 0) / ((1 - 2 / (p : ℝ)) ^ 2) := by
    by_cases hk : k = 0
    · simp [hk, T, anchoredGapSurvival, residueSurvival, hx, hsub, anchoredGapPattern, pow_two]
    simp only [anchoredGapSurvival, residueSurvival, card_anchoredGapPattern, hk, ite_false, Nat.cast_ofNat]
    by_cases hkx : k = x
    · simp [hkx, T, anchoredGapPattern]
    by_cases hkxh : k = x - h
    · simp [hkxh, T, anchoredGapPattern]
    · simp [T, anchoredGapPattern, hk, hkx, hkxh, Ne.symm hkx, Ne.symm hkxh, hx, hsub, pow_two]
  have hsingle : (∑ k : ZMod p, if k = 0 then (1 : ℝ) else 0) = 1 := by simp
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hsingle, sum_avoidance,
    hTcard, Nat.cast_add, Nat.cast_one]

/-- With the same gap in both patterns, the complete residue mean depends
on whether the shift is zero modulo `p`. -/
theorem same_gap_localFactor_mean (hp : 2 < p) (h : ZMod p) :
    (∑ k : ZMod p, patternLocalFactor (anchoredGapPattern k) (anchoredGapPattern k) h) / (p : ℝ) =
      if h = 0 then 1 / ((p : ℝ) - 1) + ((p : ℝ) - 1) / ((p : ℝ) - 2)
      else ((p : ℝ) - 2) / (((p : ℝ) - 1) ^ 2) + ((p : ℝ) - 3) / ((p : ℝ) - 2) := by
  let c : ℝ := (anchoredGapPattern h).card
  let q : ℝ := 1 / ((1 - 1 / (p : ℝ)) ^ 2) +
    ((p : ℝ) - (c + 1)) / ((1 - 2 / (p : ℝ)) ^ 2)
  have haverage : (∑ k : ZMod p, patternLocalFactor (anchoredGapPattern k) (anchoredGapPattern k) h) /
      (p : ℝ) = ((p : ℝ) - c) * q / (p : ℝ) ^ 2 := by
    simp_rw [patternLocalFactor_eq_survival_mean, ← Finset.sum_div, div_div]
    rw [← pow_two, Finset.sum_comm]
    change (∑ x : ZMod p, ∑ k : ZMod p,
      anchoredGapSurvival x k * anchoredGapSurvival (x - h) k) / (p : ℝ) ^ 2 = _
    simp_rw [sum_sameGapSurvival_product]
    change (∑ x : ZMod p, if x ∉ anchoredGapPattern h then q else 0) / (p : ℝ) ^ 2 = _
    have hterm (x : ZMod p) : (if x ∉ anchoredGapPattern h then q else 0) =
        (if x ∉ anchoredGapPattern h then (1 : ℝ) else 0) * q := by
      split <;> simp
    simp_rw [hterm]
    rw [← Finset.sum_mul, sum_avoidance]
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hp₁ : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr (one_lt_two.trans hpR)).ne'
  have hp₂ : (p : ℝ) - 2 ≠ 0 := (sub_pos.mpr hpR).ne'
  rw [haverage]
  by_cases hh : h = 0 <;>
    simp only [q, c, card_anchoredGapPattern, hh, ite_true, ite_false, Nat.cast_one, Nat.cast_ofNat] <;>
    field_simp [hp₀, hp₁, hp₂] <;> ring1

/-- The nonzero-shift and zero-shift local means average to one. -/
theorem same_gap_localFactor_shift_balance {p : ℕ} (hp : 2 < p) :
    let a : ℝ := ((p : ℝ) - 2) / (((p : ℝ) - 1) ^ 2) + ((p : ℝ) - 3) / ((p : ℝ) - 2)
    let b : ℝ := 1 / ((p : ℝ) - 1) + ((p : ℝ) - 1) / ((p : ℝ) - 2)
    a + (b - a) / (p : ℝ) = 1 := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ((by decide : 0 < 2).trans hp))
  have hp₁ : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr (one_lt_two.trans hpR)).ne'
  have hp₂ : (p : ℝ) - 2 ≠ 0 := (sub_pos.mpr hpR).ne'
  dsimp
  field_simp [hp₀, hp₁, hp₂]
  ring1

/-- Even integer gaps have singleton supports at the prime two. -/
theorem even_gap_localFactor_mod_two (a b : ℤ) (ha : 2 ∣ a) (hb : 2 ∣ b) (h : ZMod 2) :
    patternLocalFactor (anchoredGapPattern (a : ZMod 2)) (anchoredGapPattern (b : ZMod 2)) h =
      (1 - ((anchoredGapPattern h).card : ℝ) / 2) / ((1 - 1 / 2) ^ 2) := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  have hzero : (2 : ZMod 2) = 0 := by decide
  simp only [Int.cast_mul, Int.cast_ofNat, hzero, zero_mul, anchoredGapPattern_zero]
  exact singleton_patternLocalFactor_formula h

end MS
