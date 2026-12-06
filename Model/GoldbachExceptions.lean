module

public import GS.Euler
public import Model.GoldbachRepresentations

@[expose] public section

/-!
# Bounding Goldbach exceptions by a sum of squared errors

Each even zero of a representation statistic in `[X, 2X]` contributes at
least `(2 C₂ X)^2` to its squared error against the pair singular-series model.
For von Mangoldt weights, the prime-power correction reduces this lower bound.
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

/-- The upper bound for the contribution of proper prime powers at a target. -/
noncomputable def goldbachPrimePowerCorrection (N : ℕ) : ℝ :=
  2 * (properPrimePowersBelow N).card * (Real.log N) ^ 2

theorem goldbachPrimePowerCorrection_le_of_le {N Y : ℕ} (hN : 1 ≤ N) (hNY : N ≤ Y) :
    goldbachPrimePowerCorrection N ≤ goldbachPrimePowerCorrection Y := by
  have hsubset : properPrimePowersBelow N ⊆ properPrimePowersBelow Y := by
    intro a ha
    obtain ⟨haRange, haPower, haNotPrime⟩ := mem_properPrimePowersBelow.mp ha
    obtain ⟨haPos, haN⟩ := Finset.mem_Ioo.mp haRange
    exact mem_properPrimePowersBelow.mpr
      ⟨Finset.mem_Ioo.mpr ⟨haPos, haN.trans_le hNY⟩, haPower, haNotPrime⟩
  have hcard : ((properPrimePowersBelow N).card : ℝ) ≤ (properPrimePowersBelow Y).card := by
    exact_mod_cast Finset.card_le_card hsubset
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : Real.log N ≤ Real.log Y :=
    Real.log_le_log (zero_lt_one.trans_le hN') (by exact_mod_cast hNY)
  unfold goldbachPrimePowerCorrection
  exact mul_le_mul (mul_le_mul_of_nonneg_left hcard (by norm_num))
    (pow_le_pow_left₀ (Real.log_nonneg hN') hlog 2) (sq_nonneg _) (by positivity)

/-- On each exception, the positive part of the main term minus the prime-power
correction contributes its square to the von Mangoldt squared error. -/
theorem binaryGoldbachExceptions_sum_margin_sq_le (X : ℕ) :
    (∑ N ∈ binaryGoldbachExceptions X,
      (max 0 (goldbachMainTerm N - goldbachPrimePowerCorrection N)) ^ 2) ≤
      ∑ N ∈ (Finset.Icc X (2 * X)).filter Even,
        (goldbachMangoldtWeight N - goldbachMainTerm N) ^ 2 := by
  calc
    _ ≤ ∑ N ∈ binaryGoldbachExceptions X,
        (goldbachMangoldtWeight N - goldbachMainTerm N) ^ 2 := by
      refine Finset.sum_le_sum fun N hN => ?_
      obtain ⟨_, _, _, hNoPair⟩ := mem_binaryGoldbachExceptions.mp hN
      have hZero := (goldbachPrimeWeight_eq_zero_iff N).mpr hNoPair
      have hMangoldt : goldbachMangoldtWeight N ≤ goldbachPrimePowerCorrection N := by
        simpa only [hZero, sub_zero, goldbachPrimePowerCorrection] using
          goldbachMangoldtWeight_sub_primeWeight_le N
      have hmargin : max 0 (goldbachMainTerm N - goldbachPrimePowerCorrection N) ≤
          |goldbachMangoldtWeight N - goldbachMainTerm N| := by
        refine max_le (abs_nonneg _) ?_
        calc
          _ ≤ goldbachMainTerm N - goldbachMangoldtWeight N := sub_le_sub_left hMangoldt _
          _ ≤ |goldbachMainTerm N - goldbachMangoldtWeight N| := le_abs_self _
          _ = _ := abs_sub_comm _ _
      simpa only [sq_abs] using pow_le_pow_left₀ (le_max_left _ _) hmargin 2
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro N hN
      obtain ⟨hXN, hNX, hEven, _⟩ := mem_binaryGoldbachExceptions.mp hN
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hXN, hNX⟩, hEven⟩

/-- Using the correction at `2X` gives a single margin for every exception in the window. -/
theorem binaryGoldbachExceptions_card_mul_mangoldtMargin_sq_le (X : ℕ) (hX : 1 ≤ X) :
    ((binaryGoldbachExceptions X).card : ℝ) *
        (max 0 (2 * GS.twinPrimeConstant * (X : ℝ) - goldbachPrimePowerCorrection (2 * X))) ^ 2 ≤
      ∑ N ∈ (Finset.Icc X (2 * X)).filter Even,
        (goldbachMangoldtWeight N - goldbachMainTerm N) ^ 2 := by
  calc
    _ = ∑ _N ∈ binaryGoldbachExceptions X,
        (max 0 (2 * GS.twinPrimeConstant * (X : ℝ) - goldbachPrimePowerCorrection (2 * X))) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ N ∈ binaryGoldbachExceptions X,
        (max 0 (goldbachMainTerm N - goldbachPrimePowerCorrection N)) ^ 2 := by
      refine Finset.sum_le_sum fun N hN => ?_
      obtain ⟨hXN, hNX, hEven, _⟩ := mem_binaryGoldbachExceptions.mp hN
      have hMain := goldbachMainTerm_lower_bound hX hXN hEven
      have hCorrection := goldbachPrimePowerCorrection_le_of_le (hX.trans hXN) hNX
      exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub hMain hCorrection)) 2
    _ ≤ _ := binaryGoldbachExceptions_sum_margin_sq_le X

/-- A positive uniform margin converts the von Mangoldt squared error to an exception count. -/
theorem binaryGoldbachExceptions_card_le_mangoldtSquareError (X : ℕ) (hX : 1 ≤ X)
    (hMargin : goldbachPrimePowerCorrection (2 * X) < 2 * GS.twinPrimeConstant * (X : ℝ)) :
    ((binaryGoldbachExceptions X).card : ℝ) ≤
      (∑ N ∈ (Finset.Icc X (2 * X)).filter Even,
        (goldbachMangoldtWeight N - goldbachMainTerm N) ^ 2) /
        (2 * GS.twinPrimeConstant * (X : ℝ) - goldbachPrimePowerCorrection (2 * X)) ^ 2 := by
  apply (le_div_iff₀ (pow_pos (sub_pos.mpr hMargin) 2)).mpr
  simpa only [max_eq_right (sub_nonneg.mpr hMargin.le)] using
    binaryGoldbachExceptions_card_mul_mangoldtMargin_sq_le X hX

end MS
