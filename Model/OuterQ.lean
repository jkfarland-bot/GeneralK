module

public import Model.Outer

@[expose] public section

/-!
# Outer moduli (Merdy, Prop. 5.1), the small-`q` range, general `k`

If a nonnegative weight `g` has dyadic masses `Σ_{A<n≤B} g(n) ≤ K (1 + log B)^j` (`B ≤ 2A+1`), then
`Σ_{q ≤ Q} g(q) q ≤ 2 K Q (1 + log Q)^j`. With `|D(q/H, s)| ≤ q/(4H)` and the four-pole weight
`u * v * v = (1/n)^{*4} * e` (dyadic mass `O(J³)`), the moduli `q ≤ Q₀` contribute
`O(Q₀ (log Q₀)³ / H)`, which is `O(1/log H)` for Merdy's `Q₀ = H/log⁴ H`.
-/

open Finset ArithmeticFunction Real
namespace MS

theorem weighted_mass (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) {K : ℝ} (hK : 0 ≤ K) (j : ℕ)
    (hd : ∀ A B : ℕ, B ≤ 2 * A + 1 → ∑ n ∈ Ioc A B, g n ≤ K * (1 + Real.log B) ^ j) (Q : ℕ) :
    ∑ q ∈ Ioc 0 Q, g q * q ≤ 2 * K * Q * (1 + Real.log Q) ^ j := by
  induction Q using Nat.strong_induction_on with
  | _ Q ih =>
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · simp
    have hQ2 : Q / 2 < Q := Nat.div_lt_self hQ (by norm_num)
    rw [← sum_Ioc_consecutive _ (Nat.zero_le (Q / 2)) (Nat.div_le_self Q 2)]
    have h1 := ih (Q / 2) hQ2
    have h2 : ∑ q ∈ Ioc (Q / 2) Q, g q * q ≤ Q * (K * (1 + Real.log Q) ^ j) := by
      calc _ ≤ ∑ q ∈ Ioc (Q / 2) Q, g q * Q := sum_le_sum fun q hq => by
              gcongr; exact hg q; exact_mod_cast (mem_Ioc.1 hq).2
        _ = Q * ∑ q ∈ Ioc (Q / 2) Q, g q := by rw [← sum_mul, mul_comm]
        _ ≤ _ := by gcongr; exact hd _ _ (by omega)
    have hlog : (1 + Real.log (Q / 2 : ℕ)) ^ j ≤ (1 + Real.log Q) ^ j := by
      refine pow_le_pow_left₀ (one_add_log_nonneg _) ?_ j
      rcases Nat.eq_zero_or_pos (Q / 2) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]; linarith [Real.log_natCast_nonneg Q]
      · have := Real.log_le_log (by exact_mod_cast h0) (show ((Q / 2 : ℕ) : ℝ) ≤ Q by
          exact_mod_cast Nat.div_le_self Q 2)
        linarith
    have hhalf : ((Q / 2 : ℕ) : ℝ) ≤ Q / 2 := Nat.cast_div_le
    have hL : 0 ≤ (1 + Real.log Q) ^ j := pow_nonneg (one_add_log_nonneg Q) j
    calc _ ≤ 2 * K * ((Q / 2 : ℕ) : ℝ) * (1 + Real.log (Q / 2 : ℕ)) ^ j
          + Q * (K * (1 + Real.log Q) ^ j) := add_le_add h1 h2
      _ ≤ 2 * K * ((Q : ℝ) / 2) * (1 + Real.log Q) ^ j + Q * (K * (1 + Real.log Q) ^ j) := by
          gcongr
      _ = _ := by ring

/-- **Merdy, Prop. 5.1, small `q`.** For a nonnegative four-pole weight `f = (1/n)^{*4} * e`
(such as `u * v * v`) and any phases `s q`,
`Σ_{q ≤ Q₀} f(q) |D(q/H, s_q)| ≤ (Σ |e|)(1 + log 2) Q₀ (1 + log Q₀)³ / (2H)`. -/
theorem outer_small (e : ArithmeticFunction ℝ) (he : Summable fun d => |e d|)
    (hf : ∀ n, 0 ≤ (sζ ^ 4 * e) n) {H : ℝ} (hH : 0 < H) (s : ℕ → ℝ) (Q₀ : ℕ) :
    ∑ q ∈ Ioc 0 Q₀, (sζ ^ 4 * e) q * |HypT.Dlat (q / H) (s q)|
      ≤ (∑' d, |e d|) * (1 + Real.log 2) * Q₀ * (1 + Real.log Q₀) ^ 3 / (2 * H) := by
  set K := (∑' d, |e d|) * (1 + Real.log 2)
  have hK : 0 ≤ K := mul_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith)
  have hd : ∀ A B : ℕ, B ≤ 2 * A + 1 → ∑ n ∈ Ioc A B, (sζ ^ 4 * e) n ≤ K * (1 + Real.log B) ^ 3 := by
    intro A B hAB
    have := mass_dyadic e he 3 hAB
    rw [show 3 + 1 = 4 from rfl] at this
    calc _ ≤ |∑ n ∈ Ioc A B, (sζ ^ 4 * e) n| := le_abs_self _
      _ ≤ _ := this.trans_eq (by simp only [K]; ring)
  have hw := weighted_mass (fun q => (sζ ^ 4 * e) q) hf hK 3 hd Q₀
  calc _ ≤ ∑ q ∈ Ioc 0 Q₀, (sζ ^ 4 * e) q * ((q : ℝ) / H / 4) := by
        refine sum_le_sum fun q hq => ?_
        have hq : (0 : ℝ) < q := by exact_mod_cast (mem_Ioc.1 hq).1
        gcongr
        · exact hf q
        · exact Dlat_abs_le (by positivity) _
    _ = (∑ q ∈ Ioc 0 Q₀, (sζ ^ 4 * e) q * q) / (4 * H) := by
        rw [sum_div]; refine sum_congr rfl fun _ _ => by field_simp
    _ ≤ (2 * K * Q₀ * (1 + Real.log Q₀) ^ 3) / (4 * H) := by gcongr
    _ = _ := by simp only [K]; field_simp; ring

end MS
