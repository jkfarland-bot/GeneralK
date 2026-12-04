module

public import Model.PatternLocal
public import Model.UnequalGapSectors

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local overlap weights for two prime pairs

For injective pair supports, all four labels contribute with their actual
multiplicities modulo the prime. When the labels are also distinct, the local
ratio reduces to a single collision indicator times the generic factor.
-/

open Finset
namespace MS

private theorem natIndicator_or {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q)) :
    (if P ∨ Q then (1 : ℕ) else 0) = (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hp : P
  · have hq : ¬ Q := fun hq => h ⟨hp, hq⟩
    simp [hp, hq]
  · simp [hp]

section PairOverlap

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Two injective supports give one overlap per matching ordered pair, even
when distinct integer labels become equal as residues. -/
theorem patternOverlap_pairs (k₁ k₂ h : G) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    patternOverlap ({0, k₁} : Finset G) {0, k₂} h =
      ∑ c : Fin 4, if h = pairCollisionLabels k₁ k₂ c then (1 : ℕ) else 0 := by
  have hzero : 0 ∉ ({k₁} : Finset G) := by simpa using hk₁.symm
  rw [patternOverlap_eq_sum, Finset.sum_insert hzero, Finset.sum_singleton]
  have h₁ : 0 - h ∈ ({0, k₂} : Finset G) ↔ h = 0 ∨ h = -k₂ := by
    simp only [zero_sub, mem_insert, mem_singleton, neg_eq_iff_eq_neg, neg_zero]
  have h₂ : k₁ - h ∈ ({0, k₂} : Finset G) ↔ h = k₁ ∨ h = k₁ - k₂ := by
    simp only [mem_insert, mem_singleton, sub_eq_zero]
    constructor
    · rintro (heq | heq)
      · exact Or.inl heq.symm
      · exact Or.inr (by rw [← heq]; abel)
    · rintro (heq | heq)
      · exact Or.inl heq.symm
      · exact Or.inr (by rw [heq]; abel)
  have h₁' : ¬ (h = 0 ∧ h = -k₂) := by
    rintro ⟨rfl, heq⟩
    exact hk₂ (neg_eq_zero.mp heq.symm)
  have h₂' : ¬ (h = k₁ ∧ h = k₁ - k₂) := by
    rintro ⟨hh, hh'⟩
    have heq := hh.symm.trans hh'
    apply hk₂
    calc k₂ = k₁ - (k₁ - k₂) := by abel
      _ = k₁ - k₁ := by rw [← heq]
      _ = 0 := sub_self _
  simp only [h₁, h₂, natIndicator_or h₁', natIndicator_or h₂', Fin.sum_univ_succ,
    pairCollisionLabels, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
  ac_rfl

/-- For four distinct labels, the overlap is the indicator of a collision. -/
theorem patternOverlap_pairs_indicator (k₁ k₂ h : G)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hsep : Function.Injective (pairCollisionLabels k₁ k₂)) :
    patternOverlap ({0, k₁} : Finset G) {0, k₂} h =
      if h ∈ Set.range (pairCollisionLabels k₁ k₂) then 1 else 0 := by
  classical
  rw [patternOverlap_pairs k₁ k₂ h hk₁ hk₂]
  by_cases hm : h ∈ Set.range (pairCollisionLabels k₁ k₂)
  · obtain ⟨j, hj⟩ := hm
    have hj' : h ∈ Set.range (pairCollisionLabels k₁ k₂) := ⟨j, hj⟩
    rw [ite_eq_left hj', Finset.sum_eq_single j]
    · rw [ite_eq_left hj.symm]
    · intro i _ hne
      exact ite_eq_right (fun hi => hne (hsep (hi.symm.trans hj.symm)))
    · simp
  · simp only [hm, ite_false]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    exact ite_eq_right (fun hi => hm ⟨i, hi.symm⟩)

end PairOverlap

/-- The generic local factor for the two pairs. -/
noncomputable def pairGenericFactor (p : ℕ) : ℝ :=
  (p : ℝ) * (p - 4) / (p - 2) ^ 2

/-- The normalized local factor at a prime with two injective supports and
four distinct collision classes. -/
theorem unequalGap_local_generic {p : ℕ} [NeZero p] (hp : 4 < p)
    (k₁ k₂ h : ZMod p) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hsep : Function.Injective (pairCollisionLabels k₁ k₂)) :
    patternLocalFactor ({0, k₁} : Finset (ZMod p)) {0, k₂} h =
      pairGenericFactor p * (1 +
        (if h ∈ Set.range (pairCollisionLabels k₁ k₂) then 1 else 0) / ((p : ℝ) - 4)) := by
  classical
  have hA : ({0, k₁} : Finset (ZMod p)).card = 2 := by simp [hk₁.symm]
  have hB : ({0, k₂} : Finset (ZMod p)).card = 2 := by simp [hk₂.symm]
  have hsupport : ({0, k₁} : Finset (ZMod p)).card +
      ({0, k₂} : Finset (ZMod p)).card < Fintype.card (ZMod p) := by
    simpa only [hA, hB, ZMod.card, show 2 + 2 = 4 by decide] using hp
  have hpR : (4 : ℝ) < p := by exact_mod_cast hp
  rw [patternLocalFactor_factorization _ _ h hsupport, ZMod.card, hA, hB,
    patternOverlap_pairs_indicator k₁ k₂ h hk₁ hk₂ hsep]
  push_cast
  have hbase : (1 - (2 + 2 : ℝ) / p) / ((1 - (2 : ℝ) / p) * (1 - (2 : ℝ) / p)) =
      pairGenericFactor p := by
    rw [pairGenericFactor]
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
    ring
  rw [hbase, show (p : ℝ) - 2 - 2 = (p : ℝ) - 4 by ring]

/-- The four integer collision roots remain distinct modulo a modulus that
does not divide the exceptional product. -/
theorem pairCollisionLabels_injective_of_avoids {p : ℕ}
    (k₁ k₂ : ℤ) (havoid : ¬ (p : ℤ) ∣ k₁ * k₂ * (k₁ - k₂) * (k₁ + k₂)) :
    Function.Injective (pairCollisionLabels (k₁ : ZMod p) (k₂ : ZMod p)) := by
  have hmap (i : Fin 4) :
      pairCollisionLabels (k₁ : ZMod p) (k₂ : ZMod p) i = (unequalGapRoots k₁ k₂ i : ZMod p) := by
    fin_cases i <;> simp [unequalGapRoots, pairCollisionLabels]
  intro i j hij
  by_contra hne
  rw [hmap, hmap] at hij
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (unequalGapRoots k₁ k₂ i)
    (unequalGapRoots k₁ k₂ j) p).mp hij
  exact havoid (hd.trans (unequalGapRootDifference_dvd k₁ k₂ (Ne.symm hne)))

/-- Avoiding the exceptional product of the integer gaps gives the generic
local factor directly at the corresponding residue classes. -/
theorem unequalGap_local_generic_of_avoids {p : ℕ} [NeZero p] (hp : 4 < p)
    (k₁ k₂ h : ℤ) (havoid : ¬ (p : ℤ) ∣ k₁ * k₂ * (k₁ - k₂) * (k₁ + k₂)) :
    patternLocalFactor ({0, (k₁ : ZMod p)} : Finset (ZMod p)) {0, (k₂ : ZMod p)} (h : ZMod p) =
      pairGenericFactor p * (1 +
        (if (h : ZMod p) ∈ Set.range (pairCollisionLabels (k₁ : ZMod p) (k₂ : ZMod p))
          then 1 else 0) / ((p : ℝ) - 4)) := by
  classical
  have hsep := pairCollisionLabels_injective_of_avoids k₁ k₂ havoid
  have hk₁ : (k₁ : ZMod p) ≠ 0 := by
    intro hzero
    exact (by decide : (2 : Fin 4) ≠ 0) (hsep (by simp [pairCollisionLabels, hzero]))
  have hk₂ : (k₂ : ZMod p) ≠ 0 := by
    intro hzero
    exact (by decide : (3 : Fin 4) ≠ 0) (hsep (by simp [pairCollisionLabels, hzero]))
  exact unequalGap_local_generic hp _ _ _ hk₁ hk₂ hsep

/-- The first-modulus-moment bound for two local supports of size at most two.
The baseline correction occurs only if at least one support has fewer than
two residues. The remaining term is proportional to the overlap multiplicity. -/
theorem pairLocalFactor_firstMoment_bound {p : ℕ} [NeZero p] (hp : 4 < p)
    (A B : Finset (ZMod p)) (hA : A.card ≤ 2) (hB : B.card ≤ 2) (h : ZMod p) :
    let defect := patternLocalFactor A B h / pairGenericFactor p - 1
    0 ≤ defect ∧ (p : ℝ) * defect ≤
      (if A.card = 2 ∧ B.card = 2 then 0 else 4 / ((p : ℝ) - 4)) +
        (p : ℝ) / ((p : ℝ) - 4) * (patternOverlap A B h : ℝ) := by
  dsimp only
  let a : ℝ := A.card
  let b : ℝ := B.card
  let P : ℝ := p
  let m : ℝ := patternOverlap A B h
  let d := (P - a) * (P - b)
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hm : 0 ≤ m := by positivity
  have ha : a ≤ 2 := by dsimp [a]; exact_mod_cast hA
  have hb : b ≤ 2 := by dsimp [b]; exact_mod_cast hB
  have hP : 4 < P := by dsimp [P]; exact_mod_cast hp
  have hP0 : 0 < P := by linarith
  have hP2 : 0 < P - 2 := by linarith
  have hd : 0 < d := mul_pos (by linarith) (by linarith)
  have hdle : (P - 2) ^ 2 ≤ d :=
    (pow_two _).trans_le (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  have hab : a * b ≤ 4 := by
    convert (mul_le_mul ha hb hb0 (by norm_num : (0 : ℝ) ≤ 2)) using 1; norm_num
  have hfrac : a * b / d ≤ 4 / (P - 2) ^ 2 :=
    (div_le_div_of_nonneg_right hab hd.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hdle)
  have hbasePos : 0 < pairGenericFactor p := by
    unfold pairGenericFactor
    change 0 < P * (P - 4) / (P - 2) ^ 2
    positivity
  have hbase : pairGenericFactor p = 1 - 4 / (P - 2) ^ 2 := by
    unfold pairGenericFactor
    change P * (P - 4) / (P - 2) ^ 2 = _
    field_simp
    ring
  have hunion : ((A ∪ translatePattern B h).card : ℝ) = a + b - m := by
    apply eq_sub_of_add_eq
    dsimp [a, b, m]
    exact_mod_cast card_patternUnion_add_overlap A B h
  have hlocal : patternLocalFactor A B h = 1 - a * b / d + P * m / d := by
    rw [patternLocalFactor, ZMod.card, hunion]
    change (1 - (a + b - m) / P) / ((1 - a / P) * (1 - b / P)) = _
    have h₁ : 1 - a / P = (P - a) / P := by field_simp
    have h₂ : 1 - b / P = (P - b) / P := by field_simp
    have hdEq : (P - a) * (P - b) = d := rfl
    rw [h₁, h₂, div_mul_div_comm, hdEq]
    field_simp [hP0.ne', hd.ne']; dsimp [d]; ring
  have hsplit : patternLocalFactor A B h / pairGenericFactor p - 1 =
      ((4 / (P - 2) ^ 2 - a * b / d) + P * m / d) / pairGenericFactor p := by
    apply (eq_div_iff hbasePos.ne').2
    calc _ = patternLocalFactor A B h - pairGenericFactor p := by field_simp
      _ = _ := by rw [hlocal, hbase]; ring
  refine ⟨by rw [hsplit]; positivity, ?_⟩
  have hfirst : P * (4 / (P - 2) ^ 2 - a * b / d) / pairGenericFactor p ≤
      if A.card = 2 ∧ B.card = 2 then 0 else 4 / (P - 4) := by
    split
    next hf =>
      have ha' : a = 2 := by dsimp [a]; exact_mod_cast hf.1
      have hb' : b = 2 := by dsimp [b]; exact_mod_cast hf.2
      rw [ha', hb']
      simp [d, ha', hb', pow_two, show (2 : ℝ) * 2 = 4 by norm_num]
    next =>
      calc
        _ ≤ P * (4 / (P - 2) ^ 2) / pairGenericFactor p := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hP0.le) hbasePos.le
          exact sub_le_self _ (by positivity)
        _ = _ := by
          rw [pairGenericFactor]
          change P * (4 / (P - 2) ^ 2) / (P * (P - 4) / (P - 2) ^ 2) = _
          field_simp
  have hsecond : P * (P * m / d) / pairGenericFactor p ≤ P / (P - 4) * m := by
    calc
      _ ≤ P * (P * m / (P - 2) ^ 2) / pairGenericFactor p := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hdle) hP0.le) hbasePos.le
      _ = _ := by
        rw [pairGenericFactor]
        change P * (P * m / (P - 2) ^ 2) / (P * (P - 4) / (P - 2) ^ 2) = _
        field_simp
  rw [hsplit]
  change P * ((4 / (P - 2) ^ 2 - a * b / d + P * m / d) / pairGenericFactor p) ≤ _
  calc
    _ = P * (4 / (P - 2) ^ 2 - a * b / d) / pairGenericFactor p +
        P * (P * m / d) / pairGenericFactor p := by ring
    _ ≤ _ := add_le_add hfirst hsecond

end MS
