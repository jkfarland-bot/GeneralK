module

public import Model.FiniteEulerWeights
public import Model.UnequalGapLocal

@[expose] public section

/-!
# Finite residue expansion for unequal prime-pair gaps

Each generic factor contributes its constant Euler value and assigns an
optional prime to one of four collision labels. The resulting weighted sum
is a finite linear combination of sums on the simultaneous residue classes.
-/

open Finset
namespace MS

/-- The local normalized factor on a modulus larger than four. -/
noncomputable def pairLocalFactor (p : {n : ℕ // 4 < n}) (k₁ k₂ h : ℤ) : ℝ := by
  letI : NeZero p.1 := ⟨(zero_lt_four.trans p.2).ne'⟩
  exact patternLocalFactor ({0, (k₁ : ZMod p.1)} : Finset (ZMod p.1))
    {0, (k₂ : ZMod p.1)} (h : ZMod p.1)

/-- An integer shift meets a collision class modulo the chosen modulus. -/
def pairCollisionMod (k₁ k₂ h : ℤ) (p : {n : ℕ // 4 < n}) (c : Fin 4) : Prop :=
  (h : ZMod p.1) = pairCollisionLabels (k₁ : ZMod p.1) (k₂ : ZMod p.1) c

instance (k₁ k₂ h : ℤ) (p : {n : ℕ // 4 < n}) (c : Fin 4) :
    Decidable (pairCollisionMod k₁ k₂ h p c) := by
  unfold pairCollisionMod
  infer_instance

private theorem pairLocalFactor_eq_sum {p : {n : ℕ // 4 < n}} (k₁ k₂ h : ℤ)
    (havoid : ¬ (p.1 : ℤ) ∣ k₁ * k₂ * (k₁ - k₂) * (k₁ + k₂)) :
    pairLocalFactor p k₁ k₂ h = pairGenericFactor p.1 *
      (1 + ∑ c : Fin 4, if pairCollisionMod k₁ k₂ h p c then 1 / ((p.1 : ℝ) - 4) else 0) := by
  classical
  have : NeZero p.1 := ⟨(zero_lt_four.trans p.2).ne'⟩
  rw [pairLocalFactor, unequalGap_local_generic_of_avoids p.2 k₁ k₂ h havoid]
  let roots := pairCollisionLabels (k₁ : ZMod p.1) (k₂ : ZMod p.1)
  have hsep : Function.Injective roots := pairCollisionLabels_injective_of_avoids k₁ k₂ havoid
  by_cases hr : (h : ZMod p.1) ∈ Set.range roots
  · obtain ⟨c, hc⟩ := hr
    have hm : (h : ZMod p.1) ∈ Set.range roots := ⟨c, hc⟩
    rw [ite_eq_left hm, Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
    · rw [ite_eq_left (show pairCollisionMod k₁ k₂ h p c from hc.symm)]
    · intro d _ hd
      exact ite_eq_right (fun he => hd (hsep (he.symm.trans hc.symm)))
  · rw [ite_eq_right hr, zero_div, Finset.sum_eq_zero (fun c _ => ?_)]
    exact ite_eq_right (fun he => hr ⟨c, he.symm⟩)

/-- Exact finite residue expansion for the normalized generic factors of two
unequal gaps. The shift weight may include the exceptional local factors. -/
theorem unequalGap_finite_residue_reduction
    (primes : Finset {n : ℕ // 4 < n}) (shifts : Finset ℤ)
    (k₁ k₂ : ℤ) (w : ℤ → ℝ)
    (havoid : ∀ p ∈ primes, ¬ (p.1 : ℤ) ∣ k₁ * k₂ * (k₁ - k₂) * (k₁ + k₂)) :
    (∑ h ∈ shifts, w h * (∏ p ∈ primes, pairLocalFactor p k₁ k₂ h)) =
      (∏ p ∈ primes, pairGenericFactor p.1) *
        ∑ A ∈ Fintype.piFinset (fun _ : Fin 4 => primes.powerset),
          (∏ c, ∏ p ∈ A c, 1 / ((p.1 : ℝ) - 4)) *
            ∑ h ∈ shifts.filter (fun h => ∀ c, ∀ p ∈ A c, pairCollisionMod k₁ k₂ h p c), w h := by
  classical
  let v (p : {n : ℕ // 4 < n}) := 1 / ((p.1 : ℝ) - 4)
  let active (h : ℤ) (p : {n : ℕ // 4 < n}) (c : Fin 4) := pairCollisionMod k₁ k₂ h p c
  have hunique (h : ℤ) (_ : h ∈ shifts) (p : {n : ℕ // 4 < n}) (hp : p ∈ primes)
      (c d : Fin 4) (hc : active h p c) (hd : active h p d) : c = d :=
    pairCollisionLabels_injective_of_avoids k₁ k₂ (havoid p hp) (hc.symm.trans hd)
  have hone (h : ℤ) :
      (∏ p ∈ primes, pairLocalFactor p k₁ k₂ h) =
        (∏ p ∈ primes, pairGenericFactor p.1) *
          ∏ p ∈ primes, (1 + ∑ c, if active h p c then v p else 0) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => pairLocalFactor_eq_sum k₁ k₂ h (havoid p hp))
  simp_rw [hone]
  have hfactor :
      (∑ h ∈ shifts, w h * ((∏ p ∈ primes, pairGenericFactor p.1) *
          ∏ p ∈ primes, (1 + ∑ c, if active h p c then v p else 0))) =
        (∏ p ∈ primes, pairGenericFactor p.1) *
          ∑ h ∈ shifts, w h * (∏ p ∈ primes, (1 + ∑ c, if active h p c then v p else 0)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ac_rfl)
  rw [hfactor, finiteEuler_weighted_reduction shifts primes w v active hunique]
  simp only [v, active]

end MS
