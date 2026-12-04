module

public import Mathlib

@[expose] public section

open Filter Topology Real
namespace GS

lemma tele_lower (M : ℕ) (hM : 1 ≤ M) : ∀ N, M ≤ N →
    1 / (M:ℝ) - 1 / N ≤ ∑ e ∈ Finset.Ico M N, 1 / (e:ℝ) ^ 2 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [Finset.sum_Ico_succ_top hMN]
    have hN : (1:ℝ) ≤ N := by exact_mod_cast hM.trans hMN
    have : 1 / (N:ℝ) - 1 / ((N + 1 : ℕ) : ℝ) ≤ 1 / (N:ℝ) ^ 2 := by
      push_cast; rw [div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

lemma tele_upper (M : ℕ) (hM : 2 ≤ M) : ∀ N, M ≤ N →
    ∑ e ∈ Finset.Ico M N, 1 / (e:ℝ) ^ 2 ≤ 1 / ((M:ℝ) - 1) - 1 / ((N:ℝ) - 1) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [Finset.sum_Ico_succ_top hMN]
    have hN : (2:ℝ) ≤ N := by exact_mod_cast hM.trans hMN
    have : 1 / (N:ℝ) ^ 2 ≤ 1 / ((N:ℝ) - 1) - 1 / (((N + 1 : ℕ) : ℝ) - 1) := by
      push_cast; rw [add_sub_cancel_right, div_sub_div _ _ (by linarith) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by nlinarith)]; nlinarith
    linarith

/-- Tail of `ζ(2)`: `∑_{e ≥ M} 1/e²`. -/
noncomputable def zTail (M : ℕ) : ℝ := π ^ 2 / 6 - ∑ e ∈ Finset.range M, 1 / (e:ℝ) ^ 2

lemma tendsto_Ico (M : ℕ) :
    Tendsto (fun N => ∑ e ∈ Finset.Ico M N, 1 / (e:ℝ) ^ 2) atTop (𝓝 (zTail M)) := by
  have := (hasSum_zeta_two.tendsto_sum_nat).sub_const (∑ e ∈ Finset.range M, 1 / (e:ℝ) ^ 2)
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop M] with N hN
  rw [Finset.sum_Ico_eq_sub _ hN]

lemma zTail_lower (M : ℕ) (hM : 1 ≤ M) : 1 / (M:ℝ) ≤ zTail M := by
  have h1 : Tendsto (fun N : ℕ => 1 / (M:ℝ) - 1 / N) atTop (𝓝 (1 / M - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 1)
  rw [sub_zero] at h1
  exact le_of_tendsto_of_tendsto h1 (tendsto_Ico M)
    (by filter_upwards [eventually_ge_atTop M] with N hN; exact tele_lower M hM N hN)

lemma zTail_upper (M : ℕ) (hM : 2 ≤ M) : zTail M ≤ 1 / ((M:ℝ) - 1) := by
  have h0 : Tendsto (fun N : ℕ => (N:ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun N : ℕ => 1 / ((M:ℝ) - 1) - 1 / ((N:ℝ) - 1)) atTop
      (𝓝 (1 / ((M:ℝ) - 1) - 0)) :=
    tendsto_const_nhds.sub (h0.inv_tendsto_atTop.congr (fun N => by simp))
  rw [sub_zero] at h1
  exact le_of_tendsto_of_tendsto (tendsto_Ico M) h1
    (by filter_upwards [eventually_ge_atTop M] with N hN; exact tele_upper M hM N hN)

end GS
