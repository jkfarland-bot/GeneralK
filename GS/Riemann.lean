module

public import Mathlib

@[expose] public section

open Filter Topology Real MeasureTheory Set
namespace GS

/-- Integrability on subintervals of `[0,1]` for a bounded function continuous on `(0,1]`. -/
lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} {B : ℝ} (hf : ContinuousOn f (Ioc 0 1))
    (hB : ∀ u, |f u| ≤ B) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h1 : IntegrableOn f (Ioc 0 1) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    exact Integrable.of_bound (hf.aestronglyMeasurable measurableSet_Ioc) B
      (Eventually.of_forall (fun u => by simpa [Real.norm_eq_abs] using hB u))
  exact h1.mono_set (Ioc_subset_Ioc ha hb)


/-- One cell of the Riemann sum. -/
lemma cell_bound {f : ℝ → ℝ} {B : ℝ} (hf : ContinuousOn f (Ioc 0 1))
    (hB : ∀ u, |f u| ≤ B) {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hC : ∀ u ∈ Ioc a b, |f b - f u| ≤ C) :
    |(b - a) * f b - ∫ u in a..b, f u| ≤ C * (b - a) := by
  have hi := intervalIntegrable_of_bdd hf hB ha hab hb
  have e1 : (b - a) * f b - ∫ u in a..b, f u = ∫ u in a..b, (f b - f u) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
      smul_eq_mul]
  rw [e1]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun u => f b - f u) (C := C) (fun u hu => by
      rw [uIoc_of_le hab] at hu; simpa [Real.norm_eq_abs] using hC u hu)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] using this

/-- Splitting `∫_0^{n/Y}` into cells of length `1/Y`. -/
lemma integral_cells {f : ℝ → ℝ} {B : ℝ} (hf : ContinuousOn f (Ioc 0 1))
    (hB : ∀ u, |f u| ≤ B) {Y : ℝ} (hY : 0 < Y) {n : ℕ} (hn : (n : ℝ) ≤ Y) :
    ∫ u in (0:ℝ)..(n / Y), f u = ∑ k ∈ Finset.range n, ∫ u in (k / Y)..((k + 1) / Y), f u := by
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) / Y)
    (f := f) (μ := volume) (n := n) (fun k hk => by
      have hk' : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
      refine intervalIntegrable_of_bdd hf hB (by positivity) ?_ ?_
      · push_cast; exact div_le_div_of_nonneg_right (by linarith) hY.le
      · push_cast; rw [div_le_one hY]; linarith)
  simpa using this.symm

/-- **Riemann sums** for a bounded function continuous on `(0,1]`:
`(1/Y) ∑_{1 ≤ e < Y} f(e/Y) → ∫_0^1 f` as the real parameter `Y → ∞`. -/
theorem riemann_tendsto {f : ℝ → ℝ} {B : ℝ} (hf : ContinuousOn f (Ioc 0 1))
    (hB : ∀ u, |f u| ≤ B) :
    Tendsto (fun Y : ℝ => (∑ k ∈ Finset.range (⌈Y⌉₊ - 1), f ((k + 1) / Y)) / Y) atTop
      (𝓝 (∫ u in (0:ℝ)..1, f u)) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε / (8 * (B + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : δ ≤ ε / (8 * (B + 1)) := min_le_right _ _
  have huc : UniformContinuousOn f (Icc δ 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.mono (fun u hu => ⟨by linarith [hu.1], hu.2⟩))
  obtain ⟨η, hη, hηf⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 4) (by positivity)
  refine ⟨max (2 / η) (8 * (B + 1) / ε) + 1, fun Y hY => ?_⟩
  have hY1 : 2 / η < Y := by linarith [le_max_left (2 / η) (8 * (B + 1) / ε)]
  have hY2 : 8 * (B + 1) / ε < Y := by linarith [le_max_right (2 / η) (8 * (B + 1) / ε)]
  have hYpos : 0 < Y := lt_of_le_of_lt (by positivity) hY1
  have h1Y : 1 / Y < η := by
    rw [div_lt_iff₀ hYpos]; rw [div_lt_iff₀ hη] at hY1; linarith
  have hBY : (B + 1) / Y < ε / 8 := by
    rw [div_lt_iff₀ hYpos]; rw [div_lt_iff₀ hε] at hY2; linarith
  set n := ⌈Y⌉₊ - 1 with hn
  have hceil : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one hYpos.le
  have hceil1 : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp [hYpos])
  have hnY : (n : ℝ) < Y := by
    rw [hn, Nat.cast_sub hceil1]; push_cast; linarith
  have hnY' : Y ≤ (n : ℝ) + 1 := by
    rw [hn, Nat.cast_sub hceil1]; push_cast; linarith [Nat.le_ceil Y]
  -- split the integral
  have hsplit : ∫ u in (0:ℝ)..1, f u = (∫ u in (0:ℝ)..(n / Y), f u) + ∫ u in (n / Y)..1, f u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_bdd hf hB le_rfl (by positivity)
        ((div_le_one hYpos).2 hnY.le))
      (intervalIntegrable_of_bdd hf hB (by positivity) ((div_le_one hYpos).2 hnY.le) le_rfl)).symm
  have htail : |∫ u in (n / Y)..1, f u| ≤ B / Y := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := n / Y) (b := 1)
      (f := f) (C := B) (fun u _ => by simpa [Real.norm_eq_abs] using hB u)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [abs_of_nonneg (by rw [sub_nonneg, div_le_one hYpos]; exact hnY.le)]
    have : 1 - n / Y ≤ 1 / Y := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hYpos]; linarith
    calc B * (1 - n / Y) ≤ B * (1 / Y) := mul_le_mul_of_nonneg_left this hB0
      _ = B / Y := by ring
  rw [integral_cells hf hB hYpos hnY.le] at hsplit
  -- the sum as cells
  have hsum : (∑ k ∈ Finset.range n, f ((k + 1) / Y)) / Y
      = ∑ k ∈ Finset.range n, (((k:ℝ) + 1) / Y - k / Y) * f ((k + 1) / Y) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun k _ => ?_); field_simp; ring
  -- cell estimates
  have hcell : ∀ k ∈ Finset.range n,
      |(((k:ℝ) + 1) / Y - k / Y) * f ((k + 1) / Y) - ∫ u in (k / Y)..((k + 1) / Y), f u|
        ≤ (ε / 4 + (if (k : ℝ) / Y < δ then 2 * B else 0)) * (1 / Y) := by
    intro k hk
    have hk' : ((k : ℝ) + 1) ≤ n := by exact_mod_cast Finset.mem_range.1 hk
    have hlen : ((k:ℝ) + 1) / Y - k / Y = 1 / Y := by field_simp; ring
    have hb1 : ((k:ℝ) + 1) / Y ≤ 1 := by rw [div_le_one hYpos]; linarith
    have := cell_bound hf hB (a := k / Y) (b := (k + 1) / Y) (by positivity)
      (div_le_div_of_nonneg_right (by linarith) hYpos.le) hb1
      (C := ε / 4 + (if (k : ℝ) / Y < δ then 2 * B else 0)) (fun u hu => by
        split_ifs with hkδ
        · have h1 := hB ((k + 1) / Y); have h2 := hB u
          have : |f ((k + 1) / Y) - f u| ≤ |f ((k + 1) / Y)| + |f u| := abs_sub _ _
          linarith
        · rw [not_lt] at hkδ
          have hu1 : u ∈ Icc δ 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hb' : ((k:ℝ) + 1) / Y ∈ Icc δ 1 := ⟨by
            linarith [div_le_div_of_nonneg_right (show (k:ℝ) ≤ k + 1 by linarith) hYpos.le], hb1⟩
          have hd : dist (((k:ℝ) + 1) / Y) u < η := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.2])]
            have : ((k:ℝ) + 1) / Y - u < 1 / Y := by
              have := hu.1; rw [← hlen]; linarith
            linarith
          have := hηf _ hb' _ hu1 hd
          rw [Real.dist_eq] at this; linarith)
    rw [hlen] at this ⊢; exact this
  -- count of small cells
  have hcount : ∑ k ∈ Finset.range n, (if (k : ℝ) / Y < δ then 2 * B else 0)
      ≤ 2 * B * (δ * Y + 1) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : (Finset.range n).filter (fun k : ℕ => (k : ℝ) / Y < δ)
        ⊆ Finset.range (⌊δ * Y⌋₊ + 1) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      have := hk.2; rw [div_lt_iff₀ hYpos] at this; linarith
    calc (((Finset.range n).filter (fun k : ℕ => (k : ℝ) / Y < δ)).card : ℝ)
        ≤ ((Finset.range (⌊δ * Y⌋₊ + 1)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = ⌊δ * Y⌋₊ + 1 := by simp
      _ ≤ δ * Y + 1 := by linarith [Nat.floor_le (show 0 ≤ δ * Y by positivity)]
  rw [Real.dist_eq, hsplit, hsum]
  have hmain : |∑ k ∈ Finset.range n, ((((k:ℝ) + 1) / Y - k / Y) * f ((k + 1) / Y)
      - ∫ u in (k / Y)..((k + 1) / Y), f u)| ≤ ε / 4 * (n / Y) + 2 * B * (δ * Y + 1) / Y := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans ?_)
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcount (show (0:ℝ) ≤ 1 / Y by positivity)
    calc (n * (ε / 4) + ∑ k ∈ Finset.range n, (if (k : ℝ) / Y < δ then 2 * B else 0)) * (1 / Y)
        = ε / 4 * (n / Y) + (∑ k ∈ Finset.range n, (if (k : ℝ) / Y < δ then 2 * B else 0)) * (1 / Y) := by ring
      _ ≤ ε / 4 * (n / Y) + 2 * B * (δ * Y + 1) * (1 / Y) := by linarith
      _ = _ := by ring
  rw [Finset.sum_sub_distrib] at hmain
  have hnY1 : (n : ℝ) / Y ≤ 1 := (div_le_one hYpos).2 hnY.le
  have e2 : 2 * B * (δ * Y + 1) / Y = 2 * B * δ + 2 * B / Y := by field_simp
  have hBd : 2 * B * δ ≤ ε / 4 := by
    calc 2 * B * δ ≤ 2 * (B + 1) * (ε / (8 * (B + 1))) := by
          apply mul_le_mul (by linarith) hδε hδ0.le (by linarith)
      _ = ε / 4 := by field_simp; ring
  have hBY' : B / Y ≤ (B + 1) / Y := div_le_div_of_nonneg_right (by linarith) hYpos.le
  have : |∑ k ∈ Finset.range n, ((((k:ℝ) + 1) / Y - k / Y) * f ((k + 1) / Y))
      - (∑ k ∈ Finset.range n, ∫ u in (k / Y)..((k + 1) / Y), f u)
      - ∫ u in (n / Y)..1, f u| < ε := by
    refine (abs_sub _ _).trans_lt ?_
    have := mul_le_mul_of_nonneg_left hnY1 (show 0 ≤ ε / 4 by positivity)
    have h2BY : 2 * B / Y ≤ 2 * ((B + 1) / Y) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hBY' (by norm_num)
    linarith
  convert this using 2; ring

end GS
