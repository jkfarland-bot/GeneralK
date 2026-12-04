module

public import Model.Lattice

@[expose] public section

/-!
# Finite lattice counts with translated windows

A real translation changes the phase of the lattice discrepancy by the center
divided by the modulus. Excluded shifts contribute exactly their tent weights
in the class, including when an excluded shift is on a window boundary.
-/

open Finset
namespace MS

/-- The tent of radius H centered at the real point y, on integer shifts. -/
noncomputable def shiftedTent (H y : ℝ) (h : ℤ) : ℝ :=
  max 0 (1 - |(h : ℝ) - y| / H)

/-- A finite interval containing the support of the translated tent. -/
noncomputable def shiftedTentSupport (H y : ℝ) : Finset ℤ := Icc ⌊y - H⌋ ⌈y + H⌉

private theorem shiftedTent_eq_zero {H y : ℝ} (hH : 0 < H) {h : ℤ}
    (hh : h ∉ shiftedTentSupport H y) : shiftedTent H y h = 0 := by
  unfold shiftedTent
  refine max_eq_left (sub_nonpos.mpr ((one_le_div hH).2 ?_))
  simp only [shiftedTentSupport, mem_Icc, not_and_or, not_le] at hh
  rcases hh with hleft | hright
  · have hl : (h : ℝ) ≤ y - H :=
      ((Int.cast_lt.mpr hleft : (h : ℝ) < (⌊y - H⌋ : ℝ)).le).trans (Int.floor_le _)
    rw [abs_of_nonpos (by linarith : (h : ℝ) - y ≤ 0)]
    linarith
  · have hr : y + H ≤ (h : ℝ) :=
      (Int.le_ceil _).trans ((Int.cast_lt.mpr hright : (⌈y + H⌉ : ℝ) < h).le)
    rw [abs_of_nonneg (by linarith : 0 ≤ (h : ℝ) - y)]
    linarith

/-- The lattice discrepancy at a translated real center. -/
theorem shiftedLattice_identity {H : ℝ} (hH : 0 < H) {m : ℕ} (hm : 0 < m)
    (R : ℤ) (y : ℝ) :
    (∑' h : {h : ℤ // h ≡ R [ZMOD m]}, shiftedTent H y h) - H / m =
      HypT.Dlat (m / H) (((R : ℝ) - y) / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [HypT.Dlat, one_div_div, ← (classEquiv m hm R).tsum_eq]
  congr 1
  refine tsum_congr (fun j => ?_)
  simp only [shiftedTent, classEquiv, Equiv.coe_fn_mk]
  congr 2
  push_cast
  rw [show (R : ℝ) + m * j - y = m * (j + (R - y) / m) by field_simp; ring,
    abs_mul, abs_of_pos hm']
  field_simp

/-- The finite translated tent sum over a residue class. -/
theorem shiftedLattice_classSum {H : ℝ} (hH : 0 < H) {m : ℕ} (hm : 0 < m)
    (R : ℤ) (y : ℝ) :
    ∑ h ∈ (shiftedTentSupport H y).filter (fun h => h ≡ R [ZMOD m]), shiftedTent H y h =
      H / m + HypT.Dlat (m / H) (((R : ℝ) - y) / m) := by
  have hs := shiftedLattice_identity hH hm R y
  change (∑' h : ({h : ℤ | h ≡ R [ZMOD m]} : Set ℤ), shiftedTent H y h) - H / m =
    HypT.Dlat (m / H) (((R : ℝ) - y) / m) at hs
  rw [_root_.tsum_subtype, tsum_eq_sum (s := shiftedTentSupport H y)] at hs
  · rw [Finset.sum_filter]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq] at hs
    linarith
  · intro h hh
    simp [Set.indicator_apply, shiftedTent_eq_zero hH hh]

/-- Deleting a finite set of shifts from the class subtracts their exact
translated tent weights. -/
theorem shiftedLattice_classSum_excluded {H : ℝ} (hH : 0 < H) {m : ℕ} (hm : 0 < m)
    (R : ℤ) (y : ℝ) (excluded : Finset ℤ) :
    ∑ h ∈ ((shiftedTentSupport H y) \ excluded).filter (fun h => h ≡ R [ZMOD m]),
      shiftedTent H y h =
      H / m + HypT.Dlat (m / H) (((R : ℝ) - y) / m) -
        ∑ h ∈ excluded.filter (fun h => h ≡ R [ZMOD m]), shiftedTent H y h := by
  let S := (shiftedTentSupport H y).filter (fun h => h ≡ R [ZMOD m])
  let E := excluded.filter (fun h => h ≡ R [ZMOD m])
  have hset : ((shiftedTentSupport H y) \ excluded).filter (fun h => h ≡ R [ZMOD m]) =
      S \ (S ∩ E) := by
    ext h
    simp only [S, E, mem_filter, mem_sdiff, mem_inter]
    tauto
  have hsum : ∑ h ∈ S ∩ E, shiftedTent H y h = ∑ h ∈ E, shiftedTent H y h := by
    refine Finset.sum_subset Finset.inter_subset_right (fun h hh hnot => ?_)
    apply shiftedTent_eq_zero hH
    intro hmem
    exact hnot (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hh).2⟩, hh⟩)
  have hs := shiftedLattice_classSum hH hm R y
  change (∑ h ∈ S, shiftedTent H y h) = _ at hs
  rw [hset, ← hs, ← hsum, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff Finset.inter_subset_left

end MS
