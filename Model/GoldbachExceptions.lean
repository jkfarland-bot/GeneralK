module

public import GS.Euler
public import Model.GoldbachRepresentations

@[expose] public section

/-!
# Bounding Goldbach exceptions by a sum of squared errors

Each even zero of a representation statistic in `[X, 2X]` contributes at
least `(2 C₂ X)^2` to its squared error against the pair singular-series model.
-/
namespace MS

/-- The singular-series main term for representations of the target `N`. -/
noncomputable def goldbachMainTerm (N : ℕ) : ℝ :=
  (N : ℝ) * GS.pairSingularSeries (N : ℤ)

theorem goldbachMainTerm_lower_bound {X N : ℕ} (hX : 1 ≤ X) (hXN : X ≤ N)
    (hN : Even N) : 2 * GS.twinPrimeConstant * (X : ℝ) ≤ goldbachMainTerm N := by
  have hNzero : (N : ℤ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have hNeven : Even (N : ℤ) := by exact_mod_cast hN
  have hC : 0 ≤ 2 * GS.twinPrimeConstant :=
    mul_nonneg (by norm_num) GS.twinPrimeConstant_pos.le
  have hprod : 1 ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    calc
      1 = ∏ _p ∈ N.primeFactors.filter (2 < ·), (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun p hp => by
        have hp' : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
        rw [le_div_iff₀ (sub_pos.mpr hp'), one_mul]
        linarith)
  have hSeries : 2 * GS.twinPrimeConstant ≤ GS.pairSingularSeries (N : ℤ) := by
    rw [GS.pairSingularSeries, ite_eq_left ⟨hNzero, hNeven⟩, Int.natAbs_natCast]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod hC
  calc
    2 * GS.twinPrimeConstant * (X : ℝ) = (X : ℝ) * (2 * GS.twinPrimeConstant) := mul_comm ..
    _ ≤ (N : ℝ) * (2 * GS.twinPrimeConstant) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hXN) hC
    _ ≤ goldbachMainTerm N := mul_le_mul_of_nonneg_left hSeries (Nat.cast_nonneg N)

/-- The even targets in `[X, 2X]` where `G` vanishes. -/
noncomputable def goldbachExceptionalTargets (X : ℕ) (G : ℕ → ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc X (2 * X)).filter fun N => Even N ∧ G N = 0

theorem mem_goldbachExceptionalTargets {X N : ℕ} {G : ℕ → ℝ} :
    N ∈ goldbachExceptionalTargets X G ↔ X ≤ N ∧ N ≤ 2 * X ∧ Even N ∧ G N = 0 := by
  simp only [goldbachExceptionalTargets, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The squared error on the even targets pays a uniform cost for each zero. -/
theorem goldbachExceptionalTargets_card_mul_sq_le (X : ℕ) (G : ℕ → ℝ) (hX : 1 ≤ X) :
    ((goldbachExceptionalTargets X G).card : ℝ) * (2 * GS.twinPrimeConstant * (X : ℝ)) ^ 2 ≤
      ∑ N ∈ (Finset.Icc X (2 * X)).filter Even, (G N - goldbachMainTerm N) ^ 2 := by
  have hbase : 0 ≤ 2 * GS.twinPrimeConstant * (X : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) GS.twinPrimeConstant_pos.le) (Nat.cast_nonneg X)
  calc
    _ = ∑ _N ∈ goldbachExceptionalTargets X G, (2 * GS.twinPrimeConstant * (X : ℝ)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ N ∈ goldbachExceptionalTargets X G, (G N - goldbachMainTerm N) ^ 2 := by
      refine Finset.sum_le_sum fun N hN => ?_
      obtain ⟨hXN, _, hEven, hZero⟩ := mem_goldbachExceptionalTargets.mp hN
      rw [hZero, zero_sub, neg_sq]
      exact pow_le_pow_left₀ hbase (goldbachMainTerm_lower_bound hX hXN hEven) 2
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun N _ _ => sq_nonneg _)
      intro N hN
      obtain ⟨hXN, hNX, hEven, _⟩ := mem_goldbachExceptionalTargets.mp hN
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hXN, hNX⟩, hEven⟩

/-- The exception count is at most the even-target squared error divided by `(2 C₂ X)^2`. -/
theorem goldbachExceptionalTargets_card_le_squareError (X : ℕ) (G : ℕ → ℝ) (hX : 1 ≤ X) :
    ((goldbachExceptionalTargets X G).card : ℝ) ≤
      (∑ N ∈ (Finset.Icc X (2 * X)).filter Even, (G N - goldbachMainTerm N) ^ 2) /
        (2 * GS.twinPrimeConstant * (X : ℝ)) ^ 2 := by
  have hX' : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hden : 0 < (2 * GS.twinPrimeConstant * (X : ℝ)) ^ 2 :=
    pow_pos (mul_pos (mul_pos (by norm_num) GS.twinPrimeConstant_pos) hX') _
  exact (le_div_iff₀ hden).mpr (goldbachExceptionalTargets_card_mul_sq_le X G hX)

/-- Even targets in `[X, 2X]` that have no representation as a sum of two primes. -/
noncomputable def binaryGoldbachExceptions (X : ℕ) : Finset ℕ :=
  goldbachExceptionalTargets X goldbachPrimeWeight

theorem mem_binaryGoldbachExceptions {X N : ℕ} :
    N ∈ binaryGoldbachExceptions X ↔
      X ≤ N ∧ N ≤ 2 * X ∧ Even N ∧ ¬ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a + b = N := by
  rw [binaryGoldbachExceptions, mem_goldbachExceptionalTargets, goldbachPrimeWeight_eq_zero_iff]

theorem binaryGoldbachExceptions_card_mul_sq_le (X : ℕ) (hX : 1 ≤ X) :
    ((binaryGoldbachExceptions X).card : ℝ) * (2 * GS.twinPrimeConstant * (X : ℝ)) ^ 2 ≤
      ∑ N ∈ (Finset.Icc X (2 * X)).filter Even,
        (goldbachPrimeWeight N - goldbachMainTerm N) ^ 2 :=
  goldbachExceptionalTargets_card_mul_sq_le X goldbachPrimeWeight hX

theorem binaryGoldbachExceptions_card_le_squareError (X : ℕ) (hX : 1 ≤ X) :
    ((binaryGoldbachExceptions X).card : ℝ) ≤
      (∑ N ∈ (Finset.Icc X (2 * X)).filter Even,
        (goldbachPrimeWeight N - goldbachMainTerm N) ^ 2) /
        (2 * GS.twinPrimeConstant * (X : ℝ)) ^ 2 :=
  goldbachExceptionalTargets_card_le_squareError X goldbachPrimeWeight hX

end MS
