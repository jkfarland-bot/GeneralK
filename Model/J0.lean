module

public import GS.Main

@[expose] public section

open Filter Topology Real
namespace MS

/-- Merdy's lattice discrepancy at `s = 0`, shifted: `J₀(t) = ∑_{j∈ℤ} (1 - t|j|)₊ - 1/t - 1`. -/
noncomputable def J0 (t : ℝ) : ℝ := (∑' j : ℤ, max 0 (1 - t * |(j : ℝ)|)) - 1 / t - 1

set_option maxHeartbeats 1000000 in
lemma hasSum_tent {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℤ => max 0 (1 - t * |(j : ℝ)|))
      (1 + 2 * ∑ j ∈ Finset.Icc 1 (⌈1 / t⌉₊ - 1), (1 - t * (j : ℝ))) := by
  set N := ⌈1 / t⌉₊ - 1 with hN
  have hkey : ∀ n : ℕ, (n : ℝ) ≤ N ↔ 0 < 1 - t * n := by
    intro n
    have h1 : ∀ n : ℕ, n ≤ N ↔ (n : ℝ) < 1 / t := by
      intro n; rw [hN]
      constructor
      · intro h
        have hc : 0 < ⌈1 / t⌉₊ := Nat.ceil_pos.2 (by positivity)
        have : n < ⌈1 / t⌉₊ := by omega
        exact (Nat.lt_ceil).1 this
      · intro h; have := (Nat.lt_ceil).2 h; omega
    rw [Nat.cast_le, h1, lt_div_iff₀ ht]; constructor <;> intro h <;> linarith
  have hpos : HasSum (fun n : ℕ => max 0 (1 - t * |((n : ℤ) : ℝ)|))
      (∑ n ∈ Finset.range (N + 1), (1 - t * (n : ℝ))) := by
    have : ∑ n ∈ Finset.range (N + 1), (1 - t * (n : ℝ))
        = ∑ n ∈ Finset.range (N + 1), max 0 (1 - t * |((n : ℤ) : ℝ)|) := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn' : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      push_cast; rw [abs_of_nonneg (by positivity)]
      exact (max_eq_right ((hkey n).1 hn').le).symm
    rw [this]
    refine hasSum_sum_of_ne_finset_zero (fun n hn => ?_)
    have : ¬ (n : ℝ) ≤ N := by
      intro h; exact hn (Finset.mem_range.2 (Nat.lt_succ_iff.2 (by exact_mod_cast h)))
    push_cast; rw [abs_of_nonneg (by positivity)]
    exact max_eq_left (not_lt.1 (fun h => this ((hkey n).2 h)))
  have hneg : HasSum (fun n : ℕ => max 0 (1 - t * |((-((n : ℤ) + 1) : ℤ) : ℝ)|))
      (∑ n ∈ Finset.range N, (1 - t * ((n : ℝ) + 1))) := by
    have habs : ∀ n : ℕ, |((-((n : ℤ) + 1) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
      intro n; push_cast; rw [abs_neg, abs_of_pos (by positivity)]
    have : ∑ n ∈ Finset.range N, (1 - t * ((n : ℝ) + 1))
        = ∑ n ∈ Finset.range N, max 0 (1 - t * |((-((n : ℤ) + 1) : ℤ) : ℝ)|) := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn' : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hn)
      rw [habs]
      have := (max_eq_right ((hkey (n+1)).1 hn').le).symm
      push_cast at this ⊢; exact this
    rw [this]
    refine hasSum_sum_of_ne_finset_zero (fun n hn => ?_)
    have : ¬ ((n + 1 : ℕ) : ℝ) ≤ N := by
      intro h; exact hn (Finset.mem_range.2 (by exact_mod_cast h))
    rw [habs]
    exact max_eq_left (not_lt.1 (fun h => this ((hkey (n+1)).2 h)))
  have := HasSum.of_nat_of_neg_add_one (f := fun j : ℤ => max 0 (1 - t * |(j : ℝ)|)) hpos hneg
  convert this using 1
  have h1 : ∑ n ∈ Finset.range (N + 1), (1 - t * (n : ℝ))
      = 1 + ∑ j ∈ Finset.Icc 1 N, (1 - t * (j : ℝ)) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    rfl
  have h2 : ∑ n ∈ Finset.range N, (1 - t * ((n : ℝ) + 1)) = ∑ j ∈ Finset.Icc 1 N, (1 - t * (j : ℝ)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr (by simp) (fun n _ => by push_cast; ring)
  rw [h1, h2]; ring

/-- Closed form: `J₀(t) = t ψ(1/t) - 1` for `t > 0`. -/
theorem J0_eq {t : ℝ} (ht : 0 < t) : J0 t = t * GS.psi (1 / t) - 1 := by
  rw [J0, (hasSum_tent ht).tsum_eq]
  set N := ⌈1 / t⌉₊ - 1 with hN
  have hlin : ∑ j ∈ Finset.Icc 1 N, (1 - t * (j : ℝ)) = N - t * (N * (N + 1)) / (2 * 1) := by
    have := GS.sum_Icc_lin t 1 N; simpa using this
  have hc : 0 < ⌈1 / t⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hN1 : ((N : ℕ) : ℝ) + 1 = ⌈1 / t⌉₊ := by rw [hN]; push_cast [Nat.cast_sub hc]; ring
  have hx1 : (N : ℝ) ≤ 1 / t := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 1 / t by positivity); linarith
  have hx2 : 1 / t ≤ (N : ℝ) + 1 := by rw [hN1]; exact Nat.le_ceil _
  have hpsi := GS.psi_eq_of_mem (n := (N : ℤ)) (x := 1 / t) (by exact_mod_cast hx1)
    (by exact_mod_cast hx2)
  push_cast at hpsi
  rw [hlin, hpsi]
  field_simp
  ring

lemma J0_of_one_le {t : ℝ} (ht : 1 ≤ t) : J0 t = -1 / t := by
  rw [J0_eq (by linarith)]
  have hpsi := GS.psi_eq_of_mem (n := 0) (x := 1 / t) (by push_cast; positivity)
    (by push_cast; rw [div_le_iff₀ (by linarith)]; linarith)
  rw [hpsi]; push_cast; field_simp; ring

lemma abs_J0_le {t : ℝ} (ht : 0 < t) : |J0 t| ≤ 1 := by
  rw [J0_eq ht, abs_le]
  have h0 := GS.psi_nonneg (1 / t)
  have h1 := GS.psi_le (1 / t)
  constructor
  · nlinarith
  · rcases le_or_gt t 4 with h | h
    · nlinarith
    · have hpsi := GS.psi_eq_of_mem (n := 0) (x := 1 / t) (by push_cast; positivity)
        (by push_cast; rw [div_le_iff₀ (by linarith)]; linarith)
      rw [hpsi]; push_cast
      have : t * ((1 / t - 0) * (0 + 1 - 1 / t)) = 1 - 1 / t := by field_simp; ring
      rw [this]; have : 0 < 1 / t := by positivity
      linarith

/-- `|J₀(t)| ≤ (X+1)/q` style bound: `|J₀(t)| ≤ 2 / t` for `t > 0`. -/
lemma abs_J0_le_div {t : ℝ} (ht : 0 < t) : |J0 t| ≤ 2 / t := by
  rcases le_or_gt 1 t with h | h
  · rw [J0_of_one_le h, abs_div, abs_neg, abs_one, abs_of_pos ht]
    exact div_le_div_of_nonneg_right (by norm_num) ht.le
  · refine (abs_J0_le ht).trans ?_
    rw [le_div_iff₀ ht]; linarith

end MS
