module

public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# The positive range of the four Goldbach forms

The two shifted pairs of summands give an open interval with integer
endpoints. Its cardinality accounts for both endpoint exclusion and empty
intervals.
-/

namespace MS

/-- The integer range of the four positive Goldbach forms at a fixed shift. -/
def goldbachPositiveInterval (N₁ N₂ h : ℤ) : Finset ℤ :=
  Finset.Ioo (max 0 (-h)) (min N₁ (N₂ - h))

theorem mem_goldbachPositiveInterval {N₁ N₂ h n : ℤ} :
    n ∈ goldbachPositiveInterval N₁ N₂ h ↔
      0 < n ∧ 0 < N₁ - n ∧ 0 < n + h ∧ 0 < N₂ - n - h := by
  simp only [goldbachPositiveInterval, Finset.mem_Ioo, max_lt_iff, lt_min_iff]
  omega

/-- The exact number of integers on which all four forms are positive. -/
theorem card_goldbachPositiveInterval (N₁ N₂ h : ℤ) :
    (goldbachPositiveInterval N₁ N₂ h).card =
      (min N₁ (N₂ - h) - max 0 (-h) - 1).toNat :=
  Int.card_Ioo (max 0 (-h)) (min N₁ (N₂ - h))

theorem goldbachPositiveInterval_nonempty_iff (N₁ N₂ h : ℤ) :
    (goldbachPositiveInterval N₁ N₂ h).Nonempty ↔ max 0 (-h) + 1 < min N₁ (N₂ - h) := by
  change (Finset.Ioo (max 0 (-h)) (min N₁ (N₂ - h))).Nonempty ↔ _
  constructor
  · rintro ⟨n, hn⟩
    have hn' := Finset.mem_Ioo.mp hn
    omega
  · intro hbounds
    exact ⟨max 0 (-h) + 1, Finset.mem_Ioo.mpr ⟨by omega, hbounds⟩⟩

theorem goldbachPositiveInterval_eq_empty_iff (N₁ N₂ h : ℤ) :
    goldbachPositiveInterval N₁ N₂ h = ∅ ↔ min N₁ (N₂ - h) ≤ max 0 (-h) + 1 := by
  rw [← Finset.not_nonempty_iff_eq_empty, goldbachPositiveInterval_nonempty_iff, not_lt]

end MS
