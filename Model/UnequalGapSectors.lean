module

public import Model.UnequalGapPhase
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Subsingleton

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.Basic

@[expose] public section

/-!
# Sector geometry for two unequal gaps

The sector for `c` is determined by the product of all factors off `c`.
For the residual phase, every prime off the fixed modulus retains its place
in the reduced denominator because the corresponding CRT residue differs from `c`.
-/

namespace MS

section Products

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of the factors other than the one indexed by `c`. -/
def sectorResidual (x : ι → ℕ) (c : ι) : ℕ := ∏ j ∈ Finset.univ.erase c, x j

theorem sectorResidual_mul (x : ι → ℕ) (c : ι) :
    sectorResidual x c * x c = ∏ j, x j :=
  Finset.prod_erase_mul _ _ (Finset.mem_univ _)

/-- The overlap product contains the full modulus once and all factors off both
selected indices a second time. -/
theorem sectorResidual_mul_residual (x : ι → ℕ) {c d : ι} (hcd : c ≠ d) :
    sectorResidual x c * sectorResidual x d =
      (∏ j, x j) * ∏ j ∈ (Finset.univ.erase c).erase d, x j := by
  let r := ∏ j ∈ (Finset.univ.erase c).erase d, x j
  have hd : r * x d = sectorResidual x c :=
    Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨Ne.symm hcd, Finset.mem_univ _⟩)
  have herase : ((Finset.univ : Finset ι).erase c).erase d = (Finset.univ.erase d).erase c := by
    ext j
    simp [and_comm]
  have hc : r * x c = sectorResidual x d := by
    unfold r
    rw [herase]
    exact Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hcd, Finset.mem_univ _⟩)
  change sectorResidual x c * sectorResidual x d = (∏ j, x j) * r
  calc
    _ = (r * x d) * (r * x c) := by rw [hd, hc]
    _ = (sectorResidual x c * x c) * r := by rw [← hd]; ac_rfl
    _ = _ := by rw [sectorResidual_mul]

/-- The sector cutoff power, measured against the total modulus band. -/
def sectorCutoff (power L Q : ℕ) (x : ι → ℕ) : Set ι :=
  {c | (L * sectorResidual x c) ^ power ≤ Q}

/-- For a reciprocal cutoff below the square root of the band, the sectors
are disjoint. The band uses the total modulus, including the fixed factor. -/
theorem sectorCutoff_subsingleton {power L Q : ℕ} {x : ι → ℕ}
    (hpower : 2 < power) (hL : 0 < L) (hQ : 1 < Q)
    (hx : ∀ j, 0 < x j) (hq : Q ≤ L * ∏ j, x j) : (sectorCutoff power L Q x).Subsingleton := by
  intro c hc d hd
  by_contra hcd
  let r := ∏ j ∈ (Finset.univ.erase c).erase d, x j
  have hrest : 1 ≤ L * r := Nat.succ_le_of_lt (Nat.mul_pos hL (Finset.prod_pos fun j _ => hx j))
  have hq' : Q ≤ (L * sectorResidual x c) * (L * sectorResidual x d) := calc
    Q ≤ L * ∏ j, x j := hq
    _ ≤ (L * ∏ j, x j) * (L * r) := by
      simpa only [mul_one] using Nat.mul_le_mul_left (L * ∏ j, x j) hrest
    _ = (L * L) * ((∏ j, x j) * r) := by ac_rfl
    _ = _ := by
      dsimp [r]
      rw [← sectorResidual_mul_residual x hcd]
      ac_rfl
  have hp : Q ^ power ≤ Q ^ 2 := calc
    Q ^ power ≤ ((L * sectorResidual x c) * (L * sectorResidual x d)) ^ power :=
      Nat.pow_le_pow_left hq' _
    _ = (L * sectorResidual x c) ^ power * (L * sectorResidual x d) ^ power := mul_pow ..
    _ ≤ Q * Q := Nat.mul_le_mul hc hd
    _ = Q ^ 2 := (pow_two _).symm
  exact (Nat.not_le_of_gt (Nat.pow_lt_pow_right hQ hpower)) hp

/-- The dominant factor in a sector has size at least the band scale to the
power one minus the reciprocal of the cutoff power. -/
theorem sectorCutoff_dominant {power L Q : ℕ} {x : ι → ℕ} {c : ι}
    (hpower : 0 < power) (hQ : 0 < Q) (hq : Q ≤ L * ∏ j, x j)
    (hc : c ∈ sectorCutoff power L Q x) : Q ^ (power - 1) ≤ x c ^ power := by
  have hprod : Q ≤ x c * (L * sectorResidual x c) := calc
    _ ≤ L * (∏ j, x j) := hq
    _ = _ := by rw [← sectorResidual_mul x c]; ac_rfl
  have hp := Nat.pow_le_pow_left hprod power
  rw [mul_pow] at hp
  apply Nat.le_of_mul_le_mul_right _ hQ
  calc
    _ = Q ^ power := by rw [← pow_succ, Nat.sub_add_cancel hpower]
    _ ≤ x c ^ power * (L * sectorResidual x c) ^ power := hp
    _ ≤ x c ^ power * Q := Nat.mul_le_mul_left _ hc

/-- The unequal-gap sector uses the fifth-power cutoff. -/
abbrev unequalGapSector (L Q : ℕ) (x : ι → ℕ) : Set ι := sectorCutoff 5 L Q x

/-- No two indices can meet the unequal-gap cutoff when the total modulus
is in the band. -/
theorem unequalGapSector_subsingleton_total {L Q : ℕ} {x : ι → ℕ}
    (hL : 0 < L) (hQ : 1 < Q) (hx : ∀ j, 0 < x j) (hq : Q ≤ L * ∏ j, x j) :
    (unequalGapSector L Q x).Subsingleton :=
  sectorCutoff_subsingleton (by decide) hL hQ hx hq

/-- No two indices can meet the cutoff, in the stronger case where the
generic product alone is at least the lower edge of the band. -/
theorem unequalGapSector_subsingleton {L Q : ℕ} {x : ι → ℕ} (hL : 0 < L) (hQ : 1 < Q)
    (hx : ∀ j, 0 < x j) (hq : Q ≤ ∏ j, x j) : (unequalGapSector L Q x).Subsingleton :=
  unequalGapSector_subsingleton_total hL hQ hx
    (hq.trans (by simpa using Nat.mul_le_mul_right (∏ j, x j) hL))

/-- In a sector the dominant factor satisfies `L^5 * Q^4 ≤ x_c^5`. -/
theorem unequalGapSector_dominant {L Q : ℕ} {x : ι → ℕ} {c : ι} (hQ : 0 < Q)
    (hq : Q ≤ ∏ j, x j) (hc : c ∈ unequalGapSector L Q x) : L ^ 5 * Q ^ 4 ≤ x c ^ 5 := by
  have hprod : L * Q ≤ x c * (L * sectorResidual x c) := calc
    _ ≤ L * (∏ j, x j) := Nat.mul_le_mul_left _ hq
    _ = _ := by rw [← sectorResidual_mul x c]; ac_rfl
  have hp := Nat.pow_le_pow_left hprod 5
  simp only [mul_pow] at hp
  apply Nat.le_of_mul_le_mul_right _ hQ
  calc
    (L ^ 5 * Q ^ 4) * Q = L ^ 5 * Q ^ 5 := by rw [mul_assoc, ← pow_succ]
    _ ≤ x c ^ 5 * (L ^ 5 * sectorResidual x c ^ 5) := hp
    _ = x c ^ 5 * (L * sectorResidual x c) ^ 5 := by rw [mul_pow]
    _ ≤ x c ^ 5 * Q := Nat.mul_le_mul_left _ hc

end Products

section Denominators

variable {ι : Type*}

/-- The residual root differs from the dominant root at every prime of `m`
if each such prime is assigned to a different class outside the bad modulus. -/
theorem residualCoprime_of_crt {L m : ℕ} {Rₘ : ℤ} {c : ι} (roots : ι → ℤ)
    (hLm : L.Coprime m)
    (hsep : ∀ p : ℕ, p.Prime → ¬p ∣ L → ∀ j : ι, j ≠ c →
      ¬ roots j ≡ roots c [ZMOD (p : ℤ)])
    (hassign : ∀ p : ℕ, p.Prime → p ∣ m → ∃ j : ι, j ≠ c ∧
      Rₘ ≡ roots j [ZMOD (p : ℤ)]) : m.Coprime (Rₘ - roots c).natAbs := by
  by_contra h
  obtain ⟨p, hp, hpm, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpL : ¬p ∣ L := fun hpL => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpL hpm hLm
  obtain ⟨j, hj, hjmod⟩ := hassign p hp hpm
  have hcmod : roots c ≡ Rₘ [ZMOD (p : ℤ)] :=
    Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr hpc)
  exact hsep p hp hpL j hj (hjmod.symm.trans hcmod.symm)

private lemma inverse_coprime_natAbs {b : ℕ} {x u : ℤ}
    (hinv : x * u ≡ 1 [ZMOD (b : ℤ)]) : u.natAbs.Coprime b := by
  apply Nat.coprime_of_dvd'
  intro p _ hp_u hp_b
  have hu : (p : ℤ) ∣ u := Int.natCast_dvd.mpr hp_u
  have hb : (p : ℤ) ∣ (b : ℤ) := Int.natCast_dvd.mpr (by simpa using hp_b)
  have hdiff : (p : ℤ) ∣ 1 - x * u := hb.trans hinv.dvd
  have hmul : (p : ℤ) ∣ x * u := dvd_mul_of_dvd_right hu _
  exact Int.natCast_dvd.mp (by simpa only [sub_add_cancel] using Int.dvd_add hdiff hmul)

/-- In the residual numerator `(Rₘ-c)u`, the inverse `u` cannot cancel a factor.
The factor `m` cannot cancel either when its CRT classes differ from `c`. -/
theorem residualPhaseGcd {L m : ℕ} {Rₘ l c x u : ℤ}
    (hRm : Rₘ ≡ l [ZMOD (L : ℤ)]) (hm : m.Coprime (Rₘ - c).natAbs)
    (hinv : x * u ≡ 1 [ZMOD ((L * m : ℕ) : ℤ)]) :
    (L * m).gcd ((Rₘ - c) * u).natAbs = L.gcd (l - c).natAbs := by
  have hu := inverse_coprime_natAbs hinv
  rw [Int.natAbs_mul, hu.gcd_mul_right_cancel_right, hm.gcd_mul_right_cancel L]
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp (hRm.sub_right c).symm
  change Int.gcd (L : ℤ) (Rₘ - c) = Int.gcd (L : ℤ) (l - c)
  rw [hk, Int.gcd_add_mul_left_right]

/-- The first term in the inverse phase has reduced denominator
`m * (L / gcd(L, l-c))`, so all factors of `m` survive. -/
theorem residualPhase_denominator {L m : ℕ} {Rₘ l c x u : ℤ}
    (hL : 0 < L) (hm : 0 < m) (hRm : Rₘ ≡ l [ZMOD (L : ℤ)])
    (hgood : m.Coprime (Rₘ - c).natAbs) (hinv : x * u ≡ 1 [ZMOD ((L * m : ℕ) : ℤ)]) :
    (mkRat ((Rₘ - c) * u) (L * m)).den = m * (L / L.gcd (l - c).natAbs) := by
  rw [Rat.den_mkRat, ite_eq_right (Nat.mul_ne_zero hL.ne' hm.ne'), residualPhaseGcd hRm hgood hinv,
    Nat.mul_comm L m, Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)]

/-- The phase has denominator one exactly when there is no residual factor
outside `L` and the residue modulo `L` is the dominant root. -/
theorem residualPhase_denominator_eq_one_iff {L m : ℕ} {Rₘ l c x u : ℤ}
    (hL : 0 < L) (hm : 0 < m) (hRm : Rₘ ≡ l [ZMOD (L : ℤ)])
    (hgood : m.Coprime (Rₘ - c).natAbs) (hinv : x * u ≡ 1 [ZMOD ((L * m : ℕ) : ℤ)]) :
    (mkRat ((Rₘ - c) * u) (L * m)).den = 1 ↔
      m = 1 ∧ l ≡ c [ZMOD (L : ℤ)] := by
  have hmul (a b : ℕ) : a * b = 1 ↔ a = 1 ∧ b = 1 :=
    ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩,
      fun h => by rw [h.1, h.2, Nat.one_mul]⟩
  rw [residualPhase_denominator hL hm hRm hgood hinv, hmul]
  refine and_congr_right fun _ => ?_
  have hg : L.gcd (l - c).natAbs ∣ L := Nat.gcd_dvd_left _ _
  have hdvd : L.gcd (l - c).natAbs = L ↔ L ∣ (l - c).natAbs := Nat.gcd_eq_left_iff_dvd
  constructor
  · intro h
    have he := Nat.div_mul_cancel hg
    rw [h, one_mul] at he
    exact (Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr (hdvd.mp he))).symm
  · intro h
    have he := hdvd.mpr (Int.natCast_dvd.mp h.symm.dvd)
    rw [he, Nat.div_self hL]

end Denominators

/-- The four labels for the overlap of the translated pair with the fixed pair. -/
def pairCollisionLabels {G : Type*} [AddCommGroup G] (k₁ k₂ : G) : Fin 4 → G :=
  ![0, k₁ - k₂, k₁, -k₂]

/-- The four integer collision roots for an ordered pair of gaps. -/
abbrev unequalGapRoots (k₁ k₂ : ℤ) : Fin 4 → ℤ := pairCollisionLabels k₁ k₂

/-- All nontrivial differences of collision roots divide the product used
to pick the exceptional primes in the fixed modulus. -/
theorem unequalGapRootDifference_dvd (k₁ k₂ : ℤ) {c j : Fin 4} (hj : j ≠ c) :
    unequalGapRoots k₁ k₂ j - unequalGapRoots k₁ k₂ c ∣ k₁ * k₂ * (k₁ - k₂) * (k₁ + k₂) := by
  let B := k₁ * k₂ * (k₁ - k₂) * (k₁ + k₂)
  have h₁ : k₁ ∣ B := ⟨k₂ * (k₁ - k₂) * (k₁ + k₂), by dsimp [B]; ring1⟩
  have h₂ : k₂ ∣ B := ⟨k₁ * (k₁ - k₂) * (k₁ + k₂), by dsimp [B]; ring1⟩
  have h₃ : k₁ - k₂ ∣ B := ⟨k₁ * k₂ * (k₁ + k₂), by dsimp [B]; ring1⟩
  have h₄ : k₁ + k₂ ∣ B := ⟨k₁ * k₂ * (k₁ - k₂), by dsimp [B]; ring1⟩
  have h₁' : -k₁ ∣ B := Int.neg_dvd.mpr h₁
  have h₂' : -k₂ ∣ B := Int.neg_dvd.mpr h₂
  have h₃' : -(k₁ - k₂) ∣ B := Int.neg_dvd.mpr h₃
  have h₄' : -(k₁ + k₂) ∣ B := Int.neg_dvd.mpr h₄
  change unequalGapRoots k₁ k₂ j - unequalGapRoots k₁ k₂ c ∣ B
  fin_cases j <;> fin_cases c <;> simp [unequalGapRoots, pairCollisionLabels] at hj ⊢
  all_goals
    first
    | assumption
    | convert h₁' using 1; ring1
    | convert h₃' using 1; ring1
    | convert h₄' using 1; ring1

/-- A prime outside `L` does not identify two distinct collision classes
when `L` contains every prime dividing the exceptional product. -/
theorem unequalGapRoots_separated {k₁ k₂ : ℤ} {L p : ℕ}
    (hbad : (p : ℤ) ∣ k₁ * k₂ * (k₁ - k₂) * (k₁ + k₂) → p ∣ L) (hpL : ¬p ∣ L)
    {c j : Fin 4} (hj : j ≠ c) :
    ¬ unequalGapRoots k₁ k₂ j ≡ unequalGapRoots k₁ k₂ c [ZMOD (p : ℤ)] := by
  intro h
  exact hpL (hbad (h.symm.dvd.trans (unequalGapRootDifference_dvd k₁ k₂ hj)))

/-- The CRT decomposition modulo one, with the exact reduced denominator of
its residual inverse phase. -/
theorem crtPhase_with_denominator {x L m : ℕ} {R Rₘ l c : ℤ}
    (hx : 0 < x) (hL : 0 < L) (hm : 0 < m) (hxb : x.Coprime (L * m))
    (hdiv : (x : ℤ) ∣ R - c) (hres : R ≡ Rₘ [ZMOD ((L * m : ℕ) : ℤ)])
    (hRm : Rₘ ≡ l [ZMOD (L : ℤ)]) (hgood : m.Coprime (Rₘ - c).natAbs) :
    ∃ u k : ℤ, ((x : ℤ) * u ≡ 1 [ZMOD ((L * m : ℕ) : ℤ)]) ∧
      (R : ℝ) / ((x : ℝ) * ((L * m : ℕ) : ℝ)) =
        ((Rₘ : ℝ) - (c : ℝ)) * (u : ℝ) / ((L * m : ℕ) : ℝ) +
          (c : ℝ) / ((x : ℝ) * ((L * m : ℕ) : ℝ)) + (k : ℝ) ∧
      (mkRat ((Rₘ - c) * u) (L * m)).den = m * (L / L.gcd (l - c).natAbs) := by
  obtain ⟨u, k, hu, hp⟩ := crtPhase_exists hx (Nat.mul_pos hL hm) hxb hdiv hres
  exact ⟨u, k, hu, hp, residualPhase_denominator hL hm hRm hgood hu⟩

end MS
