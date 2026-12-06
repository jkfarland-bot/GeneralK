module

public import Model.Weights

@[expose] public section

/-!
# Weight masses (Merdy, Lemma 2.4), via the Euler decomposition

For `F = (1/n)^{*j} * e` with `Σ |e(d)| = S < ∞`:
`|Σ_{n ≤ B} F(n)| ≤ S (1 + log B)^j` and, on a dyadic block `(A, B]` with `B ≤ 2A + 1`,
`|Σ_{A < n ≤ B} F(n)| ≤ S (1 + log 2)(1 + log B)^{j-1}`.
-/

open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.zeta
namespace MS

/-- Swapping a Dirichlet convolution with a sum over an interval. -/
theorem sum_Ioc_mul (f g : ArithmeticFunction ℝ) (A B : ℕ) :
    ∑ n ∈ Ioc A B, (f * g) n = ∑ d ∈ Ioc 0 B, f d * ∑ m ∈ Ioc (A / d) (B / d), g m := by
  simp only [ArithmeticFunction.mul_apply]
  have hdisj : (↑(Ioc A B) : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro n _ n' _ hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    rw [← (Nat.mem_divisorsAntidiagonal.1 hx).1, (Nat.mem_divisorsAntidiagonal.1 hx').1]
  rw [← sum_biUnion hdisj]
  have hT : (Ioc A B).biUnion Nat.divisorsAntidiagonal
      = (Ioc 0 B ×ˢ Ioc 0 B).filter (fun x => A < x.1 * x.2 ∧ x.1 * x.2 ≤ B) := by
    ext ⟨d, m⟩
    simp only [mem_biUnion, mem_Ioc, Nat.mem_divisorsAntidiagonal, mem_filter, mem_product]
    constructor
    · rintro ⟨n, ⟨h1, h2⟩, h3, h4⟩
      subst h3
      have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul h4)
      have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul h4)
      refine ⟨⟨⟨hd, le_trans (Nat.le_mul_of_pos_right d hm) h2⟩,
        ⟨hm, le_trans (Nat.le_mul_of_pos_left m hd) h2⟩⟩, h1, h2⟩
    · rintro ⟨⟨⟨hd, -⟩, ⟨hm, -⟩⟩, h1, h2⟩
      exact ⟨d * m, ⟨h1, h2⟩, rfl, (Nat.mul_pos hd hm).ne'⟩
  rw [hT, sum_filter, sum_product]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Ioc.1 hd).1
  rw [mul_sum, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [mem_filter, mem_Ioc]
  rw [Nat.div_lt_iff_lt_mul hd0, Nat.le_div_iff_mul_le hd0, mul_comm m d]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at h1
      · exact h
    exact ⟨⟨hm, le_trans (Nat.le_mul_of_pos_left m hd0) h2⟩, h1, h2⟩

lemma sum_Ioc_inv_eq_harmonic (n : ℕ) : ∑ m ∈ Ioc 0 n, (m : ℝ)⁻¹ = harmonic n := by
  rw [harmonic_eq_sum_Icc]; push_cast; rfl

lemma harm_le (b : ℕ) : ∑ m ∈ Ioc 0 b, (m : ℝ)⁻¹ ≤ 1 + Real.log b := by
  rw [sum_Ioc_inv_eq_harmonic]; exact harmonic_le_one_add_log b

lemma harm_Ioc_le {a b : ℕ} (hab : b ≤ 2 * a + 1) : ∑ m ∈ Ioc a b, (m : ℝ)⁻¹ ≤ 1 + Real.log 2 := by
  rcases le_or_gt b a with h | h
  · rw [Ioc_eq_empty (by omega), sum_empty]; positivity
  have e := sum_Ioc_consecutive (fun m : ℕ => (m : ℝ)⁻¹) (Nat.zero_le a) h.le
  have h1 := harm_le b
  have h2 : Real.log (a + 1 : ℕ) ≤ ∑ m ∈ Ioc 0 a, (m : ℝ)⁻¹ := by
    rw [sum_Ioc_inv_eq_harmonic]; exact log_add_one_le_harmonic a
  have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h3 : Real.log b - Real.log (a + 1 : ℕ) ≤ Real.log 2 := by
    rw [← Real.log_div hb.ne' (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]; push_cast
    have : (b : ℝ) ≤ 2 * a + 1 := by exact_mod_cast hab
    linarith
  linarith

lemma div_le_two_div {a b d : ℕ} (hab : b ≤ 2 * a + 1) : b / d ≤ 2 * (a / d) + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have h1 : b / d ≤ (2 * a + 1) / d := Nat.div_le_div_right hab
  have h2 : (2 * a + 1) / d < 2 * (a / d) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    nlinarith [Nat.div_add_mod a d, Nat.mod_lt a hd]
  omega

lemma log_div_le (b d : ℕ) : Real.log ((b / d : ℕ) : ℝ) ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos (b / d) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self b d)

lemma one_add_log_nonneg (b : ℕ) : 0 ≤ 1 + Real.log b := by
  have := Real.log_natCast_nonneg b; linarith

lemma sζ_apply {n : ℕ} (hn : 0 < n) : sζ n = (n : ℝ)⁻¹ := by
  rw [sζ, scale_apply, natCoe_apply, zeta_apply, if_neg hn.ne']; simp

lemma sζ_nonneg (n : ℕ) : 0 ≤ sζ n := by
  rw [sζ, scale_apply, natCoe_apply]; positivity

lemma sζpow_nonneg (j n : ℕ) : 0 ≤ (sζ ^ j) n := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, ArithmeticFunction.one_apply]; split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ', ArithmeticFunction.mul_apply]
    exact sum_nonneg fun x _ => mul_nonneg (sζ_nonneg _) (ih _)

/-- Partial sums of `(1/n)^{*j}`: `Σ_{n ≤ b} ≤ (1 + log b)^j`. -/
theorem sζpow_partial (j b : ℕ) : ∑ n ∈ Ioc 0 b, (sζ ^ j) n ≤ (1 + Real.log b) ^ j := by
  induction j generalizing b with
  | zero =>
    rw [pow_zero, pow_zero]
    simp only [ArithmeticFunction.one_apply]
    rw [sum_ite_eq']; split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ', sum_Ioc_mul]
    calc ∑ d ∈ Ioc 0 b, sζ d * ∑ m ∈ Ioc (0 / d) (b / d), (sζ ^ j) m
        ≤ ∑ d ∈ Ioc 0 b, (d : ℝ)⁻¹ * (1 + Real.log b) ^ j := by
          refine sum_le_sum fun d hd => ?_
          rw [sζ_apply (mem_Ioc.1 hd).1, Nat.zero_div]
          gcongr
          calc _ ≤ (1 + Real.log (b / d : ℕ)) ^ j := ih _
            _ ≤ _ := pow_le_pow_left₀ (one_add_log_nonneg _) (by linarith [log_div_le b d]) j
      _ = (∑ d ∈ Ioc 0 b, (d : ℝ)⁻¹) * (1 + Real.log b) ^ j := by rw [sum_mul]
      _ ≤ (1 + Real.log b) * (1 + Real.log b) ^ j :=
          mul_le_mul_of_nonneg_right (harm_le b) (pow_nonneg (one_add_log_nonneg b) j)
      _ = (1 + Real.log b) ^ (j + 1) := by ring

/-- Dyadic sums of `(1/n)^{*j}`, `j ≥ 1`: `Σ_{a < n ≤ b} ≤ (1 + log 2)(1 + log b)^{j-1}` when `b ≤ 2a + 1`. -/
theorem sζpow_dyadic (j : ℕ) {a b : ℕ} (hab : b ≤ 2 * a + 1) :
    ∑ n ∈ Ioc a b, (sζ ^ (j + 1)) n ≤ (1 + Real.log 2) * (1 + Real.log b) ^ j := by
  induction j generalizing a b with
  | zero =>
    rw [pow_one, pow_zero, mul_one]
    calc ∑ n ∈ Ioc a b, sζ n = ∑ n ∈ Ioc a b, (n : ℝ)⁻¹ :=
          sum_congr rfl fun n hn => sζ_apply (by have := (mem_Ioc.1 hn).1; omega)
      _ ≤ _ := harm_Ioc_le hab
  | succ j ih =>
    rw [pow_succ', sum_Ioc_mul]
    calc ∑ d ∈ Ioc 0 b, sζ d * ∑ m ∈ Ioc (a / d) (b / d), (sζ ^ (j + 1)) m
        ≤ ∑ d ∈ Ioc 0 b, (d : ℝ)⁻¹ * ((1 + Real.log 2) * (1 + Real.log b) ^ j) := by
          refine sum_le_sum fun d hd => ?_
          rw [sζ_apply (mem_Ioc.1 hd).1]
          gcongr
          calc _ ≤ (1 + Real.log 2) * (1 + Real.log (b / d : ℕ)) ^ j := ih (div_le_two_div hab)
            _ ≤ _ := by
              have : 0 ≤ 1 + Real.log 2 := by
                have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_add_log_nonneg _)
                (by linarith [log_div_le b d]) j) this
      _ = (∑ d ∈ Ioc 0 b, (d : ℝ)⁻¹) * ((1 + Real.log 2) * (1 + Real.log b) ^ j) := by rw [sum_mul]
      _ ≤ (1 + Real.log b) * ((1 + Real.log 2) * (1 + Real.log b) ^ j) := by
          have : 0 ≤ 1 + Real.log 2 := by
            have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
          exact mul_le_mul_of_nonneg_right (harm_le b)
            (mul_nonneg this (pow_nonneg (one_add_log_nonneg b) j))
      _ = (1 + Real.log 2) * (1 + Real.log b) ^ (j + 1) := by ring

/-- **Weight masses, partial sums.** If `F = (1/n)^{*j} * e` with `Σ|e| = S`, then
`|Σ_{n ≤ B} F(n)| ≤ S (1 + log B)^j`. -/
theorem mass_partial (e : ArithmeticFunction ℝ) (he : Summable fun d => |e d|) (j B : ℕ) :
    |∑ n ∈ Ioc 0 B, (sζ ^ j * e) n| ≤ (∑' d, |e d|) * (1 + Real.log B) ^ j := by
  rw [mul_comm (sζ ^ j) e, sum_Ioc_mul]
  calc _ ≤ ∑ d ∈ Ioc 0 B, |e d * ∑ m ∈ Ioc (0 / d) (B / d), (sζ ^ j) m| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Ioc 0 B, |e d| * (1 + Real.log B) ^ j := by
        refine sum_le_sum fun d _ => ?_
        rw [abs_mul, abs_of_nonneg (sum_nonneg fun m _ => sζpow_nonneg j m), Nat.zero_div]
        gcongr
        calc _ ≤ (1 + Real.log (B / d : ℕ)) ^ j := sζpow_partial j _
          _ ≤ _ := pow_le_pow_left₀ (one_add_log_nonneg _) (by linarith [log_div_le B d]) j
    _ = (∑ d ∈ Ioc 0 B, |e d|) * (1 + Real.log B) ^ j := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (he.sum_le_tsum _ fun d _ => abs_nonneg _)
        (pow_nonneg (one_add_log_nonneg B) j)

/-- **Weight masses, dyadic blocks.** If `F = (1/n)^{*(j+1)} * e` with `Σ|e| = S` and `B ≤ 2A + 1`,
then `|Σ_{A < n ≤ B} F(n)| ≤ S (1 + log 2)(1 + log B)^j`. -/
theorem mass_dyadic (e : ArithmeticFunction ℝ) (he : Summable fun d => |e d|) (j : ℕ) {A B : ℕ}
    (hAB : B ≤ 2 * A + 1) :
    |∑ n ∈ Ioc A B, (sζ ^ (j + 1) * e) n|
      ≤ (∑' d, |e d|) * ((1 + Real.log 2) * (1 + Real.log B) ^ j) := by
  rw [mul_comm (sζ ^ (j + 1)) e, sum_Ioc_mul]
  have hl2 : 0 ≤ 1 + Real.log 2 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
  calc _ ≤ ∑ d ∈ Ioc 0 B, |e d * ∑ m ∈ Ioc (A / d) (B / d), (sζ ^ (j + 1)) m| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Ioc 0 B, |e d| * ((1 + Real.log 2) * (1 + Real.log B) ^ j) := by
        refine sum_le_sum fun d _ => ?_
        rw [abs_mul, abs_of_nonneg (sum_nonneg fun m _ => sζpow_nonneg _ m)]
        gcongr
        calc _ ≤ (1 + Real.log 2) * (1 + Real.log (B / d : ℕ)) ^ j := sζpow_dyadic j (div_le_two_div hAB)
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_add_log_nonneg _)
              (by linarith [log_div_le B d]) j) hl2
    _ = (∑ d ∈ Ioc 0 B, |e d|) * ((1 + Real.log 2) * (1 + Real.log B) ^ j) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (he.sum_le_tsum _ fun d _ => abs_nonneg _)
        (mul_nonneg hl2 (pow_nonneg (one_add_log_nonneg B) j))

/-! ## The general-`k` weights `v` and `u` -/

lemma summable_abs_e1_v {k : ℤ} (hk : k ≠ 0) :
    Summable fun n => |e1 (fun p => HypT.v p) (6 * k.natAbs) n| := by
  simpa using summable_e1_v hk le_rfl (by norm_num : (0 : ℝ) < 1 / 2)

lemma summable_abs_e2_u {k : ℤ} (hk : k ≠ 0) :
    Summable fun n => |e2 (fun p => HypT.u p) (6 * k.natAbs) n| := by
  simpa using summable_e2_u hk le_rfl (by norm_num : (0 : ℝ) < 1 / 2)

lemma gv_eq (k : ℤ) (n : ℕ) : gv k n = (sζ ^ 1 * e1 (fun p => HypT.v p) (6 * k.natAbs)) n := by
  rw [pow_one, W_eq_one_pole]; rfl

lemma ga_eq (k : ℤ) (n : ℕ) : ga k n = (sζ ^ 2 * e2 (fun p => HypT.u p) (6 * k.natAbs)) n := by
  rw [pow_two, W_eq_two_poles]; rfl

/-- **Merdy, Lemma 2.4 (general `k`).** `Σ_{n ≤ B} v(n) ≪ log B`, `Σ_{A<n≤B} v(n) = O(1)`,
`Σ_{n ≤ B} u(n) ≪ log² B`, `Σ_{A<n≤B} u(n) ≪ log B` (dyadic `B ≤ 2A + 1`), constants depending on `k`. -/
theorem mass_v_partial {k : ℤ} (hk : k ≠ 0) (B : ℕ) :
    |∑ n ∈ Ioc 0 B, gv k n| ≤ (∑' d, |e1 (fun p => HypT.v p) (6 * k.natAbs) d|) * (1 + Real.log B) := by
  simp only [gv_eq]; simpa using mass_partial _ (summable_abs_e1_v hk) 1 B

theorem mass_v_dyadic {k : ℤ} (hk : k ≠ 0) {A B : ℕ} (hAB : B ≤ 2 * A + 1) :
    |∑ n ∈ Ioc A B, gv k n| ≤ (∑' d, |e1 (fun p => HypT.v p) (6 * k.natAbs) d|) * (1 + Real.log 2) := by
  simp only [gv_eq]; simpa using mass_dyadic _ (summable_abs_e1_v hk) 0 hAB

theorem mass_u_partial {k : ℤ} (hk : k ≠ 0) (B : ℕ) :
    |∑ n ∈ Ioc 0 B, ga k n| ≤ (∑' d, |e2 (fun p => HypT.u p) (6 * k.natAbs) d|) * (1 + Real.log B) ^ 2 := by
  simp only [ga_eq]; exact mass_partial _ (summable_abs_e2_u hk) 2 B

theorem mass_u_dyadic {k : ℤ} (hk : k ≠ 0) {A B : ℕ} (hAB : B ≤ 2 * A + 1) :
    |∑ n ∈ Ioc A B, ga k n|
      ≤ (∑' d, |e2 (fun p => HypT.u p) (6 * k.natAbs) d|) * ((1 + Real.log 2) * (1 + Real.log B)) := by
  simp only [ga_eq]; simpa using mass_dyadic _ (summable_abs_e2_u hk) 1 hAB

end MS
