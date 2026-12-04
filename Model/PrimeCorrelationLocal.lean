module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic

@[expose] public section

/-!
# Local counts for the averaged Goldbach representation correlation

Count the ordered nonzero residue pairs with a prescribed sum, then pair
two such fibers whose sums differ by the given shift.
-/

open Finset

namespace MS

variable {p : ℕ} [NeZero p]

/-- The ordered nonzero residue pairs having sum `s`. -/
def goldbachLocalPairs (s : ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 + x.2 = s

private def goldbachPairFromFirst (s : ZMod p) : ZMod p ↪ ZMod p × ZMod p where
  toFun a := (a, s - a)
  inj' := fun _ _ h => congrArg Prod.fst h

private theorem goldbachLocalPairs_eq_map (s : ZMod p) :
    goldbachLocalPairs s =
      (Finset.univ \ ({0, s} : Finset (ZMod p))).map (goldbachPairFromFirst s) := by
  ext z
  rcases z with ⟨a, b⟩
  simp only [goldbachLocalPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨ha, hb, hab⟩
    have he : s - a = b := by rw [← hab, add_comm a b, add_sub_cancel_right]
    refine ⟨a, ⟨ha, ?_⟩, ?_⟩
    · intro h
      exact hb (by simpa [h] using he.symm)
    · change (a, s - a) = (a, b)
      rw [he]
  · rintro ⟨x, ⟨hx, hxs⟩, hxy⟩
    change (x, s - x) = (a, b) at hxy
    have ha' := congrArg Prod.fst hxy
    have hb' := congrArg Prod.snd hxy
    change x = a at ha'
    change s - x = b at hb'
    rw [← ha', ← hb']
    exact ⟨hx, fun hz => hxs ((sub_eq_zero.mp hz).symm), by rw [add_comm, sub_add_cancel]⟩

/-- The pair-sum count removes one residue when `s = 0`, and two otherwise. -/
theorem card_goldbachLocalPairs (s : ZMod p) :
    (goldbachLocalPairs s).card = if s = 0 then p - 1 else p - 2 := by
  rw [goldbachLocalPairs_eq_map, Finset.card_map,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
  by_cases hs : s = 0
  · simp [hs]
  · rw [Finset.card_insert_of_notMem (by simp [Ne.symm hs]), Finset.card_singleton, ite_eq_right hs]

/-- Four nonzero residues in two ordered pairs with the second sum shifted
by `d` from the first sum. -/
def goldbachLocalQuadruples (d : ZMod p) : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
  Finset.univ.filter fun z => z.1.1 ≠ 0 ∧ z.1.2 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.2.2 ≠ 0 ∧
    (z.2.1 + z.2.2) - (z.1.1 + z.1.2) = d

/-- Partition the quadruples by the sum of their first pair. -/
theorem card_goldbachLocalQuadruples_eq_sum (d : ZMod p) :
    (goldbachLocalQuadruples d).card =
      ∑ s : ZMod p, (goldbachLocalPairs s).card * (goldbachLocalPairs (s + d)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z => z.1.1 + z.1.2) (t := Finset.univ)]
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    have hset : (goldbachLocalQuadruples d).filter (fun z => z.1.1 + z.1.2 = s) =
        goldbachLocalPairs s ×ˢ goldbachLocalPairs (s + d) := by
      ext z
      simp only [goldbachLocalQuadruples, goldbachLocalPairs, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · rintro ⟨⟨ha, hb, hc, he, hd⟩, hs⟩
        exact ⟨⟨ha, hb, hs⟩, ⟨hc, he, by
          rw [hs] at hd
          exact (sub_eq_iff_eq_add.mp hd).trans (add_comm d s)⟩⟩
      · rintro ⟨⟨ha, hb, hs⟩, ⟨hc, he, hsd⟩⟩
        exact ⟨⟨ha, hb, hc, he, by rw [hs, hsd, add_comm s d, add_sub_cancel_right]⟩, hs⟩
    rw [hset, Finset.card_product]
  · simp

private theorem card_goldbachLocalPairs_real (hp : 1 < p) (s : ZMod p) :
    ((goldbachLocalPairs s).card : ℝ) = (p : ℝ) - 2 + if s = 0 then 1 else 0 := by
  rw [card_goldbachLocalPairs]
  by_cases hs : s = 0
  · simp only [hs, ite_true, Nat.cast_sub hp.le, Nat.cast_one]
    ring1
  · simp [hs, Nat.cast_sub (show 2 ≤ p from hp)]

/-- The exact local quadruple count as a real polynomial in the modulus. -/
theorem card_goldbachLocalQuadruples_real (hp : 1 < p) (d : ZMod p) :
    ((goldbachLocalQuadruples d).card : ℝ) =
      (p : ℝ) * ((p : ℝ) - 2) ^ 2 + 2 * ((p : ℝ) - 2) + if d = 0 then 1 else 0 := by
  let A := (p : ℝ) - 2
  let I (s : ZMod p) : ℝ := if s = 0 then 1 else 0
  have hI : (∑ s : ZMod p, I s) = 1 := by simp [I]
  have hId : (∑ s : ZMod p, I (s + d)) = 1 := by
    rw [← hI]
    exact Equiv.sum_comp (Equiv.addRight d) I
  have hII : (∑ s : ZMod p, I s * I (s + d)) = I d := by
    simp only [I, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_add]
  rw [card_goldbachLocalQuadruples_eq_sum, Nat.cast_sum]
  simp only [Nat.cast_mul, card_goldbachLocalPairs_real hp]
  change (∑ s : ZMod p, (A + I s) * (A + I (s + d))) = (p : ℝ) * A ^ 2 + 2 * A + I d
  calc
    _ = (∑ s : ZMod p, (A ^ 2 + A * I s + A * I (s + d) + I s * I (s + d))) := by
      exact Finset.sum_congr rfl (fun s _ => by ring1)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, hI, ← Finset.mul_sum, hId, hII]
      ring1

/-- The normalized local factor for the first-order averaged Goldbach
representation correlation. -/
theorem goldbachLocalCorrelation_factor (hp : 1 < p) (d : ZMod p) :
    (p : ℝ) * (goldbachLocalQuadruples d).card / ((p : ℝ) - 1) ^ 4 =
      1 + ((p : ℝ) * (if d = 0 then 1 else 0) - 1) / ((p : ℝ) - 1) ^ 4 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  rw [card_goldbachLocalQuadruples_real hp d]
  field_simp [(sub_pos.mpr hp').ne']
  ring1

end MS
