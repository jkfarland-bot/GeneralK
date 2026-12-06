module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace MS

open scoped ArithmeticFunction.vonMangoldt

/-- The product of the logarithms of two prime summands, with zero for other pairs. -/
noncomputable def goldbachPrimePairWeight (a b : ℕ) : ℝ :=
  if a.Prime ∧ b.Prime then Real.log a * Real.log b else 0

/-- The ordered Goldbach count with logarithmic weights on prime summands. -/
noncomputable def goldbachPrimeWeight (N : ℕ) : ℝ :=
  ∑ a ∈ Finset.Ioo 0 N, goldbachPrimePairWeight a (N - a)

/-- The ordered Goldbach count with von Mangoldt weights. -/
noncomputable def goldbachMangoldtWeight (N : ℕ) : ℝ :=
  ∑ a ∈ Finset.Ioo 0 N, Λ a * Λ (N - a)

/-- The proper prime powers in the positive summand range for target `N`. -/
noncomputable def properPrimePowersBelow (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioo 0 N).filter fun a => IsPrimePow a ∧ ¬a.Prime

@[simp] theorem mem_properPrimePowersBelow {N a : ℕ} :
    a ∈ properPrimePowersBelow N ↔ a ∈ Finset.Ioo 0 N ∧ IsPrimePow a ∧ ¬a.Prime := by
  classical
  simp [properPrimePowersBelow]

private theorem primePairWeight_nonneg (a b : ℕ) : 0 ≤ goldbachPrimePairWeight a b := by
  unfold goldbachPrimePairWeight
  split_ifs with hp
  · exact mul_nonneg
      (Real.log_pos (by exact_mod_cast hp.1.one_lt)).le
      (Real.log_pos (by exact_mod_cast hp.2.one_lt)).le
  · exact le_rfl

private theorem primePairWeight_le_mangoldt (a b : ℕ) :
    goldbachPrimePairWeight a b ≤ Λ a * Λ b := by
  unfold goldbachPrimePairWeight
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp.1,
      ArithmeticFunction.vonMangoldt_apply_prime hp.2]
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg

theorem goldbachPrimeWeight_nonneg (N : ℕ) : 0 ≤ goldbachPrimeWeight N :=
  Finset.sum_nonneg fun a _ => primePairWeight_nonneg a (N - a)

theorem goldbachPrimeWeight_le_mangoldtWeight (N : ℕ) :
    goldbachPrimeWeight N ≤ goldbachMangoldtWeight N :=
  Finset.sum_le_sum fun a _ => primePairWeight_le_mangoldt a (N - a)

theorem goldbachPrimeWeight_pos_iff (N : ℕ) :
    0 < goldbachPrimeWeight N ↔ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a + b = N := by
  constructor
  · intro hpos
    by_contra hn
    have hz : goldbachPrimeWeight N = 0 := by
      unfold goldbachPrimeWeight
      refine Finset.sum_eq_zero fun a ha => ?_
      have haN := (Finset.mem_Ioo.mp ha).2
      have hpair : ¬(a.Prime ∧ (N - a).Prime) :=
        fun hp => hn ⟨a, N - a, hp.1, hp.2, by omega⟩
      simp [goldbachPrimePairWeight, hpair]
    exact hpos.ne' hz
  · rintro ⟨a, b, ha, hb, hab⟩
    have haMem : a ∈ Finset.Ioo 0 N := by
      have ha' := ha.one_lt
      have hb' := hb.one_lt
      simp only [Finset.mem_Ioo]
      omega
    have hsub : N - a = b := by omega
    have haPos : 0 < goldbachPrimePairWeight a (N - a) := by
      rw [hsub, goldbachPrimePairWeight, ite_eq_left ⟨ha, hb⟩]
      exact mul_pos (Real.log_pos (by exact_mod_cast ha.one_lt))
        (Real.log_pos (by exact_mod_cast hb.one_lt))
    exact haPos.trans_le (Finset.single_le_sum
      (fun i _ => primePairWeight_nonneg i (N - i)) haMem)

theorem goldbachPrimeWeight_eq_zero_iff (N : ℕ) :
    goldbachPrimeWeight N = 0 ↔ ¬ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a + b = N := by
  constructor
  · intro hz h
    exact ((goldbachPrimeWeight_pos_iff N).2 h).ne' hz
  · intro hn
    exact le_antisymm (le_of_not_gt fun hp => hn ((goldbachPrimeWeight_pos_iff N).1 hp))
      (goldbachPrimeWeight_nonneg N)

private theorem complement_mem_goldbachRange {N a : ℕ} (ha : a ∈ Finset.Ioo 0 N) :
    N - a ∈ Finset.Ioo 0 N := by
  simp only [Finset.mem_Ioo] at ha ⊢
  omega

private theorem mangoldt_le_log_target {N a : ℕ} (ha : a ∈ Finset.Ioo 0 N) :
    Λ a ≤ Real.log N := by
  obtain ⟨haPos, haN⟩ := Finset.mem_Ioo.mp ha
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast haPos) (by exact_mod_cast haN.le))

/-- Only terms with a proper prime power in one of the two coordinates contribute to the
difference. The involution `a ↦ N - a` gives the same bound for either coordinate. -/
theorem goldbachMangoldtWeight_sub_primeWeight_le (N : ℕ) :
    goldbachMangoldtWeight N - goldbachPrimeWeight N ≤
      2 * (properPrimePowersBelow N).card * (Real.log N)^2 := by
  classical
  let bound : ℝ := (Real.log N)^2
  let cost : ℕ → ℝ := fun a => if a ∈ properPrimePowersBelow N then bound else 0
  have hbound : 0 ≤ bound := sq_nonneg _
  have hcost (a : ℕ) : 0 ≤ cost a := by
    dsimp [cost]
    split
    · exact hbound
    · exact le_rfl
  have hterm (a : ℕ) (ha : a ∈ Finset.Ioo 0 N) :
      Λ a * Λ (N - a) - goldbachPrimePairWeight a (N - a) ≤ cost a + cost (N - a) := by
    by_cases hpair : a.Prime ∧ (N - a).Prime
    · rw [goldbachPrimePairWeight, ite_eq_left hpair, ArithmeticFunction.vonMangoldt_apply_prime hpair.1,
        ArithmeticFunction.vonMangoldt_apply_prime hpair.2, sub_self]
      exact add_nonneg (hcost _) (hcost _)
    rw [goldbachPrimePairWeight, ite_eq_right hpair, sub_zero]
    by_cases hz : Λ a * Λ (N - a) = 0
    · rw [hz]
      exact add_nonneg (hcost _) (hcost _)
    have hb := complement_mem_goldbachRange ha
    have hprod : Λ a * Λ (N - a) ≤ bound := by
      rw [show bound = Real.log N * Real.log N from pow_two _]
      exact mul_le_mul (mangoldt_le_log_target ha) (mangoldt_le_log_target hb)
        ArithmeticFunction.vonMangoldt_nonneg
        (ArithmeticFunction.vonMangoldt_nonneg.trans (mangoldt_le_log_target ha))
    obtain ⟨haNZ, hbNZ⟩ := mul_ne_zero_iff.mp hz
    by_cases haPrime : a.Prime
    · have hbMem : N - a ∈ properPrimePowersBelow N :=
        mem_properPrimePowersBelow.mpr
          ⟨hb, ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hbNZ,
            fun hbPrime => hpair ⟨haPrime, hbPrime⟩⟩
      have hbcost : cost (N - a) = bound := ite_eq_left hbMem
      rw [hbcost]
      exact hprod.trans (le_add_of_nonneg_left (hcost a))
    · have haMem : a ∈ properPrimePowersBelow N :=
        mem_properPrimePowersBelow.mpr
          ⟨ha, ArithmeticFunction.vonMangoldt_ne_zero_iff.mp haNZ, haPrime⟩
      have hacost : cost a = bound := ite_eq_left haMem
      rw [hacost]
      exact hprod.trans (le_add_of_nonneg_right (hcost (N - a)))
  have hcount : (∑ a ∈ Finset.Ioo 0 N, cost a) = (properPrimePowersBelow N).card * bound := by
    dsimp [cost]
    rw [← Finset.sum_filter]
    have hfilter : (Finset.Ioo 0 N).filter (· ∈ properPrimePowersBelow N) =
        properPrimePowersBelow N := by
      ext a
      rw [Finset.mem_filter]
      exact and_iff_right_of_imp fun ha => (mem_properPrimePowersBelow.mp ha).1
    rw [hfilter, Finset.sum_const, nsmul_eq_mul]
  have hreindex : (∑ a ∈ Finset.Ioo 0 N, cost (N - a)) = ∑ a ∈ Finset.Ioo 0 N, cost a := by
    refine Finset.sum_bij' (fun a _ => N - a) (fun a _ => N - a)
      (fun _ ha => complement_mem_goldbachRange ha)
      (fun _ ha => complement_mem_goldbachRange ha) ?_ ?_ (fun _ _ => rfl)
    all_goals
      intro a ha
      have haN := (Finset.mem_Ioo.mp ha).2
      omega
  calc
    _ ≤ ∑ a ∈ Finset.Ioo 0 N, (cost a + cost (N - a)) := by
      rw [goldbachMangoldtWeight, goldbachPrimeWeight, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum hterm
    _ = _ := by
      rw [Finset.sum_add_distrib, hreindex, hcount, ← two_mul]
      simp only [bound, mul_assoc]

theorem goldbachMangoldtWeight_sub_primeWeight_nonneg (N : ℕ) :
    0 ≤ goldbachMangoldtWeight N - goldbachPrimeWeight N :=
  sub_nonneg.mpr (goldbachPrimeWeight_le_mangoldtWeight N)

/-- A von Mangoldt count above the proper-prime-power bound gives an actual Goldbach pair. -/
theorem exists_prime_pair_of_goldbachMangoldtWeight_gt (N : ℕ)
    (h : 2 * (properPrimePowersBelow N).card * (Real.log N)^2 < goldbachMangoldtWeight N) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a + b = N := by
  have hle := (sub_le_iff_le_add).mp (goldbachMangoldtWeight_sub_primeWeight_le N)
  have hpos : 0 < goldbachPrimeWeight N := by
    have hlt := h.trans_le hle
    exact (lt_add_iff_pos_right _).mp hlt
  exact (goldbachPrimeWeight_pos_iff N).mp hpos

/-- A proper prime power below `N` has base at most `√N` and exponent at most `log₂ N`. -/
theorem card_properPrimePowersBelow_le (N : ℕ) :
    (properPrimePowersBelow N).card ≤ Nat.sqrt N * (Nat.log 2 N + 1) := by
  let parameters := (Finset.Ioc 0 (Nat.sqrt N)) ×ˢ Finset.range (Nat.log 2 N + 1)
  have coverage :
      Set.SurjOn (fun z : ℕ × ℕ => z.1 ^ z.2) ↑parameters ↑(properPrimePowersBelow N) := by
    intro n hn
    obtain ⟨hnRange, hnPower, hnNotPrime⟩ := mem_properPrimePowersBelow.mp hn
    obtain ⟨p, k, hp, hk, hpow⟩ := (isPrimePow_nat_iff n).mp hnPower
    have hkTwo : 2 ≤ k := by
      by_contra! hsmall
      have hkOne : k = 1 := by omega
      apply hnNotPrime
      rw [← hpow, hkOne, pow_one]
      exact hp
    have hpowLe : p ^ k ≤ N := by
      rw [hpow]
      exact (Finset.mem_Ioo.mp hnRange).2.le
    have hpBound : p ≤ Nat.sqrt N :=
      Nat.le_sqrt'.2 ((pow_le_pow_right' hp.one_lt.le hkTwo).trans hpowLe)
    have hkBound : k ≤ Nat.log 2 N :=
      Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ))
        ((pow_le_pow_left' hp.two_le k).trans hpowLe)
    refine ⟨(p, k), ?_, hpow⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hp.pos, hpBound⟩, Finset.mem_range.mpr (Nat.lt_succ_of_le hkBound)⟩
  calc
    _ ≤ parameters.card := Finset.card_le_card_of_surjOn _ coverage
    _ = _ := by simp [parameters, Finset.card_product]

/-- A lower bound above the explicit prime-power correction certifies a prime pair. -/
theorem exists_prime_pair_of_goldbachMangoldtWeight_gt_explicit (N : ℕ)
    (h : 2 * ((Nat.sqrt N * (Nat.log 2 N + 1) : ℕ) : ℝ) * (Real.log N) ^ 2 <
      goldbachMangoldtWeight N) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a + b = N := by
  have hcard : ((properPrimePowersBelow N).card : ℝ) ≤
      ((Nat.sqrt N * (Nat.log 2 N + 1) : ℕ) : ℝ) := by
    exact_mod_cast card_properPrimePowersBelow_le N
  apply exists_prime_pair_of_goldbachMangoldtWeight_gt N
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcard (by norm_num)) (sq_nonneg _)) h

end MS
