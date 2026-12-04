module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Finite Euler expansions over collision classes

At a prime for which the collision classes are distinct, at most one class
receives the local weight. Expanding the finite Euler factors then gives a
separate divisor-subset sum for each class. A first modulus moment bounds
the large products of selected primes.
-/

open Finset
namespace MS

/-- Expand a finite Euler product, with each allowed prime assigned to its
unique collision class. The right side sums over subsets of its allowed primes. -/
theorem finiteEuler_collision_factorization {P C : Type*} [DecidableEq C] [Fintype C]
    (primes : Finset P) (v : P → ℝ) (belongs : P → C → Prop) [DecidableRel belongs]
    (hunique : ∀ p ∈ primes, ∀ c d, belongs p c → belongs p d → c = d) :
    (∏ p ∈ primes, (1 + ∑ c, if belongs p c then v p else 0)) =
      ∏ c, ∑ T ∈ (primes.filter (fun p => belongs p c)).powerset, ∏ p ∈ T, v p := by
  classical
  have hlocal (p : P) (hp : p ∈ primes) :
      (1 + ∑ c, if belongs p c then v p else 0) =
        ∏ c, (1 + if belongs p c then v p else 0) := by
    by_cases he : ∃ c, belongs p c
    · obtain ⟨c, hc⟩ := he
      have hnext (d : C) (hd : d ≠ c) : ¬ belongs p d := fun h => hd (hunique p hp d c h hc)
      have hs : (∑ d, if belongs p d then v p else 0) = v p := by
        rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c) (fun d _ hd => by simp [hnext d hd])]
        simp [hc]
      have ht : (∏ d, (1 + if belongs p d then v p else 0)) = 1 + v p := by
        rw [Finset.prod_eq_single_of_mem c (Finset.mem_univ c) (fun d _ hd => by simp [hnext d hd])]
        simp [hc]
      rw [hs, ht]
    · have hn (c : C) : ¬ belongs p c := fun h => he ⟨c, h⟩
      simp [hn]
  calc
    _ = ∏ p ∈ primes, ∏ c, (1 + if belongs p c then v p else 0) :=
      Finset.prod_congr rfl hlocal
    _ = ∏ c, ∏ p ∈ primes, (1 + if belongs p c then v p else 0) := Finset.prod_comm
    _ = _ := by
      refine Finset.prod_congr rfl (fun c _ => ?_)
      rw [← Finset.prod_one_add, Finset.prod_filter]
      exact Finset.prod_congr rfl (fun p _ => by split <;> simp_all)

/-- The first modulus moment bounds the terms whose selected prime product
exceeds the cutoff. -/
theorem finiteEuler_large_moduli_le (primes : Finset ℕ) (v : ℕ → ℝ)
    (hv : ∀ p ∈ primes, 0 ≤ v p) {Q : ℝ} (hQ : 0 < Q) :
    (∑ T ∈ primes.powerset.filter (fun T : Finset ℕ => Q < ∏ p ∈ T, (p : ℝ)), ∏ p ∈ T, v p) ≤
      (∏ p ∈ primes, (1 + (p : ℝ) * v p)) / Q := by
  classical
  let S := primes.powerset.filter (fun T : Finset ℕ => Q < ∏ p ∈ T, (p : ℝ))
  change (∑ T ∈ S, ∏ p ∈ T, v p) ≤ _
  have hterm (T : Finset ℕ) (hT : T ∈ S) :
      (∏ p ∈ T, v p) ≤ (∏ p ∈ T, (p : ℝ) * v p) / Q := by
    obtain ⟨hTsub, hcut⟩ := Finset.mem_filter.mp hT
    have hnonneg : 0 ≤ ∏ p ∈ T, v p :=
      Finset.prod_nonneg fun p hp => hv p (Finset.mem_powerset.mp hTsub hp)
    rw [Finset.prod_mul_distrib, le_div_iff₀ hQ, mul_comm (∏ p ∈ T, v p)]
    exact mul_le_mul_of_nonneg_right hcut.le hnonneg
  calc
    _ ≤ ∑ T ∈ S, (∏ p ∈ T, (p : ℝ) * v p) / Q :=
      Finset.sum_le_sum hterm
    _ = (∑ T ∈ S, ∏ p ∈ T, (p : ℝ) * v p) / Q := by rw [Finset.sum_div]
    _ ≤ (∑ T ∈ primes.powerset, ∏ p ∈ T, (p : ℝ) * v p) / Q := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun T hT _ => ?_)) hQ.le
      exact Finset.prod_nonneg fun p hp =>
        mul_nonneg (Nat.cast_nonneg _) (hv p (Finset.mem_powerset.mp hT hp))
    _ = _ := by rw [Finset.prod_one_add]


section WeightedReduction

variable {P C S : Type*} [DecidableEq P] [DecidableEq C] [Fintype C]

omit [DecidableEq P] in
private theorem collisionAssignments_filter (primes : Finset P) (active : P → C → Prop)
    [DecidableRel active] :
    (Fintype.piFinset (fun c : C => (primes.filter (fun p => active p c)).powerset)) =
      (Fintype.piFinset (fun _ : C => primes.powerset)).filter
        (fun A => ∀ c, ∀ p ∈ A c, active p c) := by
  ext A
  rw [Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun c => Finset.mem_powerset.mpr (fun p hp => ?_), fun c p hp => ?_⟩
    · exact (Finset.mem_filter.mp (Finset.mem_powerset.mp (h c) hp)).1
    · exact (Finset.mem_filter.mp (Finset.mem_powerset.mp (h c) hp)).2
  · rintro ⟨hsub, hm⟩ c
    exact Finset.mem_powerset.mpr fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp (hsub c) hp, hm c p hp⟩

omit [DecidableEq P] in
/-- After expanding and exchanging finite sums, a weighted Euler correlation
is a sum over prime assignments of the weights on each common residue set. -/
theorem finiteEuler_weighted_reduction (shifts : Finset S) (primes : Finset P)
    (w : S → ℝ) (v : P → ℝ) (active : S → P → C → Prop)
    [∀ h, DecidableRel (active h)]
    (hunique : ∀ h ∈ shifts, ∀ p ∈ primes, ∀ c d, active h p c → active h p d → c = d) :
    (∑ h ∈ shifts, w h * ∏ p ∈ primes, (1 + ∑ c, if active h p c then v p else 0)) =
      ∑ A ∈ Fintype.piFinset (fun _ : C => primes.powerset),
        (∏ c, ∏ p ∈ A c, v p) *
          ∑ h ∈ shifts.filter (fun h => ∀ c, ∀ p ∈ A c, active h p c), w h := by
  classical
  let assignments := Fintype.piFinset (fun _ : C => primes.powerset)
  let weight (A : C → Finset P) := ∏ c, ∏ p ∈ A c, v p
  let cond (A : C → Finset P) (h : S) := ∀ c, ∀ p ∈ A c, active h p c
  have hpointwise (h : S) (hh : h ∈ shifts) :
      w h * (∏ p ∈ primes, (1 + ∑ c, if active h p c then v p else 0)) =
        ∑ A ∈ assignments, weight A * if cond A h then w h else 0 := by
    rw [finiteEuler_collision_factorization primes v (active h) (hunique h hh),
      Finset.prod_univ_sum (fun c : C => (primes.filter (fun p => active h p c)).powerset)
        (fun _ T => ∏ p ∈ T, v p),
      collisionAssignments_filter primes (active h), Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    change w h * (if cond A h then weight A else 0) =
      weight A * (if cond A h then w h else 0)
    split <;> simp [mul_comm]
  rw [Finset.sum_congr rfl hpointwise, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_filter]

end WeightedReduction

end MS
