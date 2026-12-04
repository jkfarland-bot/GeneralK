module

public import Mathlib

@[expose] public section

open Filter Topology Real
namespace GS

/-- Algebraic identity: the M1 expression equals `2 - log 2 - 2 log (stirlingSeq N)`. -/
lemma m1_eq (N : ℕ) (hN : 0 < N) :
    (2 * (N : ℝ) + 1) * Real.log N - 2 * Real.log (N.factorial) - 2 * ((N : ℝ) - 1)
      = 2 - Real.log 2 - 2 * Real.log (Stirling.stirlingSeq N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  unfold Stirling.stirlingSeq
  rw [Real.log_div hf.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_sqrt (by positivity), Real.log_pow, Real.log_div hNr.ne' (Real.exp_pos 1).ne',
    Real.log_exp, Real.log_mul (by norm_num) hNr.ne']
  ring

/-- **M1 (Stirling constant).** `(2N+1) log N - 2 log N! - 2(N-1) → 2 - log 2π`. -/
theorem m1_tendsto :
    Tendsto (fun N : ℕ => (2 * (N : ℝ) + 1) * Real.log N - 2 * Real.log (N.factorial)
      - 2 * ((N : ℝ) - 1)) atTop (𝓝 (2 - Real.log (2 * π))) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hl : Tendsto (fun N : ℕ => 2 - Real.log 2 - 2 * Real.log (Stirling.stirlingSeq N)) atTop
      (𝓝 (2 - Real.log 2 - 2 * Real.log (Real.sqrt π))) :=
    ((hs.log (by positivity)).const_mul 2).const_sub _
  have hv : 2 - Real.log 2 - 2 * Real.log (Real.sqrt π) = 2 - Real.log (2 * π) := by
    rw [Real.log_sqrt Real.pi_pos.le, Real.log_mul (by norm_num) Real.pi_pos.ne']; ring
  rw [hv] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (m1_eq N hN).symm

end GS
