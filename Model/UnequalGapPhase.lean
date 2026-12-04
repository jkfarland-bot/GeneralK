module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq

import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic

@[expose] public section

/-!
# The CRT phase for two unequal gaps

The congruences for the dominant modulus and the residual modulus determine the
phase up to an integer, even when the roots and their differences are negative.
-/

namespace MS

/-- Recover a CRT root from its dominant residue and a modular inverse. -/
theorem crtPhase_exact {x b R c Rm u : ℤ} (hdiv : x ∣ R - c)
    (hres : R ≡ Rm [ZMOD b]) (hinv : x * u ≡ 1 [ZMOD b]) :
    ∃ k : ℤ, R = c + x * ((Rm - c) * u + b * k) := by
  obtain ⟨q, hq⟩ := hdiv
  have hqmod : q ≡ (Rm - c) * u [ZMOD b] := calc
    q ≡ (x * u) * q [ZMOD b] := by simpa only [one_mul] using hinv.symm.mul_right q
    _ ≡ (R - c) * u [ZMOD b] := by
      rw [mul_right_comm x u q, ← hq]
    _ ≡ (Rm - c) * u [ZMOD b] := (hres.sub_right c).mul_right u
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp hqmod.symm
  exact ⟨k, by rw [← hk, ← hq, add_comm c, sub_add_cancel]⟩

/-- The exact CRT identity after division by the product of the moduli. The
integer summand exhibits equality of the two phase arguments modulo one. -/
theorem crtPhase_mod_one {x b R c Rm u : ℤ} (hx : x ≠ 0) (hb : b ≠ 0)
    (hdiv : x ∣ R - c) (hres : R ≡ Rm [ZMOD b]) (hinv : x * u ≡ 1 [ZMOD b]) :
    ∃ k : ℤ,
      (R : ℝ) / ((x : ℝ) * (b : ℝ)) =
        ((Rm : ℝ) - (c : ℝ)) * (u : ℝ) / (b : ℝ) +
          (c : ℝ) / ((x : ℝ) * (b : ℝ)) + (k : ℝ) := by
  obtain ⟨k, hk⟩ := crtPhase_exact hdiv hres hinv
  refine ⟨k, ?_⟩
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) hk
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul] at hcast
  have hxR : (x : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  rw [hcast]
  field_simp [hxR, hbR]
  ring1

/-- A modular inverse, and hence the phase decomposition, exists for any pair
of positive coprime natural moduli. -/
theorem crtPhase_exists {x b : ℕ} {R c Rm : ℤ} (hx : 0 < x) (hb : 0 < b)
    (hcop : x.Coprime b) (hdiv : (x : ℤ) ∣ R - c) (hres : R ≡ Rm [ZMOD (b : ℤ)]) :
    ∃ u k : ℤ, ((x : ℤ) * u ≡ 1 [ZMOD (b : ℤ)]) ∧
      (R : ℝ) / ((x : ℝ) * (b : ℝ)) =
        ((Rm : ℝ) - (c : ℝ)) * (u : ℝ) / (b : ℝ) +
          (c : ℝ) / ((x : ℝ) * (b : ℝ)) + (k : ℝ) := by
  obtain ⟨u, hu⟩ := Int.mod_coprime hcop
  obtain ⟨k, hk⟩ := crtPhase_mod_one (Int.ofNat_ne_zero.2 hx.ne') (Int.ofNat_ne_zero.2 hb.ne')
    hdiv hres hu
  exact ⟨u, k, hu, by simpa only [Int.cast_natCast] using hk⟩

end MS
