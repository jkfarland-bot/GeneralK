module

public import Mathlib

@[expose] public section

/-!
# Tier 1, part 3: the degenerate-family lattice identity (3 ∣ k)

Merdy's lattice discrepancy with tent weights, in the normalisation `t = q/H`, `s = r/q`:
`D(t,s) = Σ_{j ∈ ℤ} (1 - t|j + s|)_+ - 1/t`.
For the degenerate families (root `r = k/2`, `s = k/(2q)`) the weight of the excluded point is
`w(k/2) = 1 - t s = 1 - k/(2H)`. When `q > H + k` only `j = 0` survives and
`D(q/H, k/(2q)) - w(k/2) = -H/q` exactly (proof file, sec 2).
-/

namespace HypT

/-- Lattice discrepancy with tent weights. -/
noncomputable def Dlat (t s : ℝ) : ℝ := (∑' j : ℤ, max 0 (1 - t * |(j : ℝ) + s|)) - 1 / t

theorem degenerate_D (t s : ℝ) (ht : 0 < t) (hs : 0 ≤ s) (hts : t * s ≤ 1)
    (hfar : 1 ≤ t * (1 - s)) :
    Dlat t s - (1 - t * s) = -1 / t := by
  have hs1 : s < 1 := by
    by_contra h; push Not at h
    have : t * (1 - s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)
    linarith
  have hzero : ∀ j : ℤ, j ≠ 0 → max 0 (1 - t * |(j : ℝ) + s|) = 0 := by
    intro j hj
    apply max_eq_left
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have habs : |(j : ℝ) + s| = -((j : ℝ) + s) := abs_of_neg (by linarith)
      rw [habs]; nlinarith
    · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hpos
      have habs : |(j : ℝ) + s| = (j : ℝ) + s := abs_of_pos (by linarith)
      rw [habs]; nlinarith
  have hsum : (∑' j : ℤ, max 0 (1 - t * |(j : ℝ) + s|)) = max 0 (1 - t * |((0 : ℤ) : ℝ) + s|) :=
    tsum_eq_single 0 hzero
  unfold Dlat
  rw [hsum]
  simp only [Int.cast_zero, zero_add, abs_of_nonneg hs]
  rw [max_eq_right (by linarith)]
  ring

/-- The application: `t = q/H`, `s = k/(2q)` with `q ≥ H + k` and `k ≤ 2H`. -/
theorem degenerate_D_family (q H k : ℝ) (hH : 0 < H) (hk : 0 ≤ k) (hk2 : k ≤ 2 * H)
    (hq : H + k ≤ q) :
    Dlat (q / H) (k / (2 * q)) - (1 - k / (2 * H)) = -H / q := by
  have hq0 : 0 < q := by linarith
  have e1 : q / H * (k / (2 * q)) = k / (2 * H) := by field_simp
  have h := degenerate_D (q / H) (k / (2 * q)) (div_pos hq0 hH) (by positivity)
    (by rw [e1, div_le_one (by positivity)]; linarith)
    (by
      have : q / H * (1 - k / (2 * q)) = (q - k / 2) / H := by field_simp
      rw [this, le_div_iff₀ hH]; linarith)
  rw [e1] at h
  rw [h]; field_simp

end HypT
