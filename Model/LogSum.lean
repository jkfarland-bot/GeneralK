module

public import Mathlib

@[expose] public section

open Filter Topology Real
namespace MS

/-- Defect of `log(i+1)/(i+1)` against the telescoping step of `½ log²`. -/
noncomputable def dl (i : ℕ) : ℝ :=
  Real.log ((i:ℝ) + 1) / ((i:ℝ) + 1) - (Real.log ((i:ℝ) + 1) ^ 2 - Real.log i ^ 2) / 2

lemma sum_log_div (M : ℕ) :
    ∑ i ∈ Finset.range M, Real.log ((i:ℝ) + 1) / ((i:ℝ) + 1)
      = Real.log M ^ 2 / 2 + ∑ i ∈ Finset.range M, dl i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, dl]; push_cast; ring

lemma abs_dl_le {i : ℕ} (hi : 1 ≤ i) :
    |dl i| ≤ (Real.log ((i:ℝ) + 1) + 1) / ((i:ℝ) * ((i:ℝ) + 1)) := by
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  set a := Real.log i
  set b := Real.log ((i:ℝ) + 1)
  have ha : 0 ≤ a := Real.log_nonneg hi'
  have hab : a ≤ b := Real.log_le_log (by linarith) (by linarith)
  have hdiff : b - a = Real.log (((i:ℝ) + 1) / i) := by
    rw [Real.log_div (by positivity) (by positivity)]
  have hup : b - a ≤ 1 / i := by
    rw [hdiff]; have := Real.log_le_sub_one_of_pos (show 0 < ((i:ℝ) + 1) / i by positivity)
    have : ((i:ℝ) + 1) / i - 1 = 1 / i := by field_simp; ring
    linarith
  have hlo : 1 / ((i:ℝ) + 1) ≤ b - a := by
    rw [hdiff]; have := Real.one_sub_inv_le_log_of_pos (show 0 < ((i:ℝ) + 1) / i by positivity)
    have : 1 - (((i:ℝ) + 1) / i)⁻¹ = 1 / ((i:ℝ) + 1) := by field_simp; ring
    linarith
  have hdl : dl i = b / ((i:ℝ) + 1) - (b - a) * (b + a) / 2 := by rw [dl]; ring
  rw [hdl, abs_le]
  have hpos : (0:ℝ) < (i:ℝ) * ((i:ℝ) + 1) := by positivity
  constructor
  · -- lower bound
    have h1 : (b - a) * (b + a) / 2 ≤ (1 / i) * (b + a) / 2 := by
      have : 0 ≤ b + a := by linarith
      gcongr
    have h2 : (1 / (i:ℝ)) * (b + a) / 2 ≤ b / i := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : (1 / (i:ℝ)) * i = 1 := by field_simp
      nlinarith
    have h3 : b / ((i:ℝ) + 1) - b / i = -(b / ((i:ℝ) * ((i:ℝ) + 1))) := by field_simp; ring
    have h4 : b / ((i:ℝ) * ((i:ℝ) + 1)) ≤ (b + 1) / ((i:ℝ) * ((i:ℝ) + 1)) := by
      gcongr; linarith
    have : -((b + 1) / ((i:ℝ) * ((i:ℝ) + 1))) ≤ b / ((i:ℝ) + 1) - (b - a) * (b + a) / 2 := by
      linarith
    exact this
  · have h1 : (1 / ((i:ℝ) + 1)) * (b + a) / 2 ≤ (b - a) * (b + a) / 2 := by
      have : 0 ≤ b + a := by linarith
      gcongr
    have h2 : b / ((i:ℝ) + 1) - (1 / ((i:ℝ) + 1)) * (b + a) / 2 = (b - a) / (2 * ((i:ℝ) + 1)) := by
      field_simp; ring
    have h3 : (b - a) / (2 * ((i:ℝ) + 1)) ≤ (b + 1) / ((i:ℝ) * ((i:ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) hpos]
      have : (b - a) * i ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hup (by positivity : (0:ℝ) ≤ i)
        rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
      nlinarith
    linarith

lemma abs_dl_le_rpow (i : ℕ) : |dl i| ≤ 3 * ((i:ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [dl]
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  refine (abs_dl_le hi).trans ?_
  have hs : Real.log ((i:ℝ) + 1) ≤ 2 * Real.sqrt ((i:ℝ) + 1) := by
    have := Real.log_le_rpow_div (x := (i:ℝ) + 1) (by positivity) (by norm_num : (0:ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at this; linarith
  have hsq1 : 1 ≤ Real.sqrt ((i:ℝ) + 1) := by
    rw [Real.one_le_sqrt]; linarith
  have hsqi : Real.sqrt ((i:ℝ) + 1) ≤ 2 * Real.sqrt i := by
    rw [show (2:ℝ) * Real.sqrt i = Real.sqrt (4 * i) by
      rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrp : (i:ℝ) ^ (3 / 2 : ℝ) = i * Real.sqrt i := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num)]; norm_num
  have hsqpos : 0 < Real.sqrt i := Real.sqrt_pos.2 (by linarith)
  rw [hrp, div_le_iff₀ (by positivity)]
  have h3 : Real.log ((i:ℝ) + 1) + 1 ≤ 3 * Real.sqrt ((i:ℝ) + 1) := by linarith
  have hsi : Real.sqrt i ≤ Real.sqrt ((i:ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hsq : Real.sqrt ((i:ℝ) + 1) * Real.sqrt ((i:ℝ) + 1) = (i:ℝ) + 1 := Real.mul_self_sqrt (by linarith)
  rw [show 3 * (i * Real.sqrt i)⁻¹ * (i * (i + 1)) = 3 * ((i:ℝ) + 1) / Real.sqrt i by
    field_simp]
  rw [le_div_iff₀ hsqpos]
  have hl0 : 0 ≤ Real.log ((i:ℝ) + 1) + 1 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ i + 1 by linarith); linarith
  calc (Real.log ((i:ℝ) + 1) + 1) * Real.sqrt i ≤ (3 * Real.sqrt ((i:ℝ) + 1)) * Real.sqrt ((i:ℝ) + 1) :=
        mul_le_mul h3 hsi hsqpos.le (by positivity)
    _ = 3 * ((i:ℝ) + 1) := by rw [mul_assoc, hsq]

lemma summable_dl : Summable (fun i => |dl i|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) abs_dl_le_rpow
    ((Real.summable_nat_rpow_inv.2 (by norm_num)).mul_left 3)

/-- `∑_{n < N} log n / n = ½ log² (N-1) + O(1)`, uniformly. -/
lemma abs_sum_log_sub_le (N : ℕ) :
    |∑ n ∈ Finset.range N, Real.log n / n - Real.log ((N:ℝ) - 1) ^ 2 / 2| ≤ ∑' i, |dl i| := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; positivity
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.cast_zero, Real.log_zero, zero_div, add_zero]
  have : ∑ i ∈ Finset.range M, Real.log ((i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)
      = ∑ i ∈ Finset.range M, Real.log ((i:ℝ) + 1) / ((i:ℝ) + 1) := by push_cast; rfl
  rw [this, sum_log_div]; push_cast
  rw [add_sub_cancel_right, add_sub_cancel_left]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (summable_dl.sum_le_tsum _ (fun _ _ => abs_nonneg _))

end MS
