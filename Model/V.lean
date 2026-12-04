module

public import Model.J0

@[expose] public section

open Filter Topology Real
namespace MS

/-- `V(Y) = ∑_{m ≥ 1} J₀(m/Y)/m` (the `j = 1` model sum with `f(q) = 1/q`). -/
noncomputable def V (Y : ℝ) : ℝ := ∑' m : ℕ, 1 / (m : ℝ) * J0 (m / Y)

lemma term_head {Y : ℝ} (hY : 0 < Y) {m : ℕ} (hm : 1 ≤ m) :
    1 / (m : ℝ) * J0 (m / Y) = GS.psi (Y / m) / Y - 1 / m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [J0_eq (by positivity), one_div_div]; field_simp

lemma term_tail {Y : ℝ} (hY : 0 < Y) {m : ℕ} (hm : Y ≤ m) :
    1 / (m : ℝ) * J0 (m / Y) = -Y * (1 / (m : ℝ) ^ 2) := by
  have hm' : (0:ℝ) < m := lt_of_lt_of_le hY hm
  rw [J0_of_one_le ((one_le_div hY).2 hm)]; field_simp

lemma hasSum_tail {Y : ℝ} (hY : 0 < Y) :
    HasSum (fun k : ℕ => 1 / ((k + ⌈Y⌉₊ : ℕ) : ℝ) * J0 ((k + ⌈Y⌉₊ : ℕ) / Y))
      (-Y * GS.zTail ⌈Y⌉₊) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) ⌈Y⌉₊).2 hasSum_zeta_two
  have h2 := h.mul_left (-Y)
  convert h2 using 1
  · funext k
    exact term_tail hY (by push_cast; have := Nat.le_ceil Y; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  · rfl

lemma summable_V {Y : ℝ} (hY : 0 < Y) : Summable (fun m : ℕ => 1 / (m : ℝ) * J0 (m / Y)) :=
  (summable_nat_add_iff ⌈Y⌉₊).1 (hasSum_tail hY).summable

theorem V_eq {Y : ℝ} (hY : 0 < Y) : V Y = GS.U Y - π ^ 2 / 6 * Y := by
  rw [V, ← (summable_V hY).sum_add_tsum_nat_add ⌈Y⌉₊, (hasSum_tail hY).tsum_eq, GS.U]
  have hM : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp [hY])
  have hhead : ∑ m ∈ Finset.range ⌈Y⌉₊, 1 / (m : ℝ) * J0 (m / Y)
      = ∑ m ∈ Finset.Ico 1 ⌈Y⌉₊, (GS.psi (Y / m) / Y - 1 / m) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, div_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl (fun m hm => term_head hY (Finset.mem_Ico.1 hm).1)
  have hz : GS.zTail ⌈Y⌉₊ = π ^ 2 / 6 - ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, 1 / (e:ℝ) ^ 2 := by
    rw [GS.zTail, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]; simp
  rw [hhead, hz, mul_sub, Finset.mul_sum]
  have : ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, (Y / (e:ℝ) ^ 2 - 1 / (e:ℝ) + GS.psi (Y / e) / Y)
      = ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, (GS.psi (Y / e) / Y - 1 / e)
        + ∑ e ∈ Finset.Ico 1 ⌈Y⌉₊, Y * (1 / (e:ℝ) ^ 2) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [this]; simp only [neg_mul, Finset.sum_neg_distrib]; ring

lemma V_of_le_one {Y : ℝ} (hY : 0 < Y) (hY1 : Y ≤ 1) : V Y = -(π ^ 2 / 6) * Y := by
  rw [V_eq hY, GS.U_of_le_one hY1]; ring

end MS
