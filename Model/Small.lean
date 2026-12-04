module

public import Model.Equi

@[expose] public section

/-!
# Small moduli (Merdy, Prop. 4.2), general `k`

For a modulus `m`, phases `s c` attached to the reduced classes `c` mod `m`, and the scale
`τ = m / H`, the class model minus its unit average,
`Σ_a u(a) Σ_c ([a ≡ c] - [(a,m)=1]/φ(m)) D(a τ, s_c)`,
is bounded by `φ(m) · C_δ · Y^{-δ} · Σ |e(d)| d^δ + (Y τ / 2) Σ_{a ≤ Y} |u(a)|` for every split point `Y`.
Route: Prop. 4.1 on dyadic blocks, summation by parts in `a` (with `|D| ≤ 1` and `D` Lipschitz in `t`),
and the trivial bound `|D(t,s)| ≤ t/4` below `Y`. Merdy's choice `Y = (H/m)^{1/(1+δ)}` gives his
`H^{-δ/(1+δ)}` saving per modulus.
-/

open Finset ArithmeticFunction Real
namespace MS

/-- `|D(t,s)| ≤ 1` for every `t > 0`. -/
theorem Dlat_abs_le_one {t : ℝ} (ht : 0 < t) (s : ℝ) : |HypT.Dlat t s| ≤ 1 := by
  rw [Dlat_formula ht, show psiP (s - 1 / t) / 2 + psiP (s + 1 / t) / 2 - psiP s = Gs s (1 / t) from rfl,
    abs_mul, abs_of_pos ht]
  calc t * |Gs s (1 / t)| ≤ t * |1 / t| := mul_le_mul_of_nonneg_left (Gs_abs_le s _) ht.le
    _ = 1 := by rw [abs_of_pos (by positivity)]; field_simp

/-! ## Summation by parts on a block -/

lemma sbp_identity (a f : ℕ → ℝ) (A B : ℕ) (hAB : A ≤ B) :
    ∑ k ∈ Ioc A B, a k * f k = (∑ k ∈ Ioc A B, a k) * f B
      + ∑ k ∈ Ico (A + 1) B, (∑ j ∈ Ioc A k, a j) * (f k - f (k + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hB ih =>
    rw [sum_Ioc_succ_top (by omega), sum_Ioc_succ_top (by omega), ih]
    rcases Nat.eq_or_lt_of_le hB with rfl | hlt
    · simp
    · rw [sum_Ico_succ_top (by omega)]; ring

lemma sbp_bound (a f : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) {C : ℝ}
    (hS : ∀ n, A ≤ n → n ≤ B → |∑ k ∈ Ioc A n, a k| ≤ C) :
    |∑ k ∈ Ioc A B, a k * f k| ≤ C * (|f B| + ∑ k ∈ Ico (A + 1) B, |f k - f (k + 1)|) := by
  rw [sbp_identity a f A B hAB, mul_add, mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hS B hAB le_rfl) (abs_nonneg _)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    have hk' := mem_Ico.1 hk
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hS k (by omega) (by omega)) (abs_nonneg _)

/-- Total variation of `a ↦ D(a τ, s)` on a dyadic block. -/
lemma Dlat_var_block {τ : ℝ} (hτ : 0 < τ) (s : ℝ) {A B : ℕ} (hAB : B ≤ 2 * A + 1) :
    ∑ k ∈ Ico (A + 1) B, |HypT.Dlat (k * τ) s - HypT.Dlat ((k + 1 : ℕ) * τ) s| ≤ 2 := by
  have hk : ∀ k ∈ Ico (A + 1) B,
      |HypT.Dlat (k * τ) s - HypT.Dlat ((k + 1 : ℕ) * τ) s| ≤ 2 / (A + 1) := by
    intro k hk
    have hk1 : A + 1 ≤ k := (mem_Ico.1 hk).1
    have hkr : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    refine (Dlat_lip_t (by positivity) (by positivity) s).trans ?_
    rw [show (k : ℝ) * τ - ((k + 1 : ℕ) : ℝ) * τ = -τ by push_cast; ring, abs_neg, abs_of_pos hτ,
      show 2 * τ / (k * τ) = 2 / k by field_simp]
    gcongr; exact_mod_cast hk1
  calc _ ≤ ∑ k ∈ Ico (A + 1) B, 2 / ((A : ℝ) + 1) := sum_le_sum hk
    _ = (B - (A + 1) : ℕ) * (2 / ((A : ℝ) + 1)) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ ((A : ℝ) + 1) * (2 / ((A : ℝ) + 1)) := by
        gcongr; exact_mod_cast (show B - (A + 1) ≤ A + 1 by omega)
    _ = 2 := by field_simp

/-- **One dyadic block.** -/
theorem small_block (e : ArithmeticFunction ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (he : Summable fun d : ℕ => |e d| * (d : ℝ) ^ δ) {m c : ℕ} (hm : 0 < m) (hc : c.Coprime m)
    {τ : ℝ} (hτ : 0 < τ) (s : ℝ) {A B : ℕ} (hA : 1 ≤ A) (hAB : B ≤ 2 * A + 1) :
    |∑ a ∈ Ioc A B, wcls m c a * ((sζ * sζ) * e) a * HypT.Dlat (a * τ) s|
      ≤ 3 * (48 * (A : ℝ) ^ (-δ) * ∑' d, |e d| * (d : ℝ) ^ δ) := by
  rcases le_or_gt A B with hle | hlt
  swap
  · rw [Ioc_eq_empty (by omega), sum_empty, abs_zero]; positivity
  have h := sbp_bound (fun a => wcls m c a * ((sζ * sζ) * e) a)
    (fun a => HypT.Dlat (a * τ) s) hle
    (C := 48 * (A : ℝ) ^ (-δ) * ∑' d, |e d| * (d : ℝ) ^ δ)
    (fun n _ hn => class_conv_bound e hδ0 hδ he hm hc hA (by omega))
  refine h.trans ?_
  have hC : 0 ≤ 48 * (A : ℝ) ^ (-δ) * ∑' d, |e d| * (d : ℝ) ^ δ := by
    have : 0 ≤ ∑' d, |e d| * (d : ℝ) ^ δ := tsum_nonneg fun d => by positivity
    positivity
  rw [mul_comm 3]
  gcongr
  have h1 : |HypT.Dlat ((B : ℝ) * τ) s| ≤ 1 := by
    have hB : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    exact Dlat_abs_le_one (by positivity) s
  have h2 := Dlat_var_block hτ s hAB
  linarith

/-! ## Dyadic decomposition -/

lemma dyadic_sum (g : ℕ → ℝ) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hblock : ∀ A B : ℕ, 1 ≤ A → B ≤ 2 * A + 1 → |∑ a ∈ Ioc A B, g a| ≤ K * (A : ℝ) ^ (-δ))
    {Y : ℕ} (hY : 1 ≤ Y) (X : ℕ) :
    |∑ a ∈ Ioc Y X, g a| ≤ K * (Y : ℝ) ^ (-δ) / (1 - 2 ^ (-δ)) := by
  have hr0 : (0 : ℝ) < 2 ^ (-δ) := by positivity
  have hr1 : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  suffices H : ∀ n Y, 1 ≤ Y → X - Y ≤ n → |∑ a ∈ Ioc Y X, g a| ≤ K * (Y : ℝ) ^ (-δ) / (1 - 2 ^ (-δ)) from
    H _ Y hY le_rfl
  intro n
  induction n with
  | zero =>
    intro Y hY hXY
    rw [Ioc_eq_empty (by omega), sum_empty, abs_zero]
    have : (0 : ℝ) < 1 - 2 ^ (-δ) := by linarith
    positivity
  | succ n ih =>
    intro Y hY hXY
    have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
    have hKY : 0 ≤ K * (Y : ℝ) ^ (-δ) := by positivity
    rcases le_or_gt X (2 * Y + 1) with hX | hX
    · exact (hblock Y X hY hX).trans (le_div_self hKY (by linarith) (by linarith))
    · rw [← sum_Ioc_consecutive _ (show Y ≤ 2 * Y + 1 by omega) hX.le]
      have h1 := hblock Y (2 * Y + 1) hY le_rfl
      have h2 := ih (2 * Y + 1) (by omega) (by omega)
      have h3 : ((2 * Y + 1 : ℕ) : ℝ) ^ (-δ) ≤ 2 ^ (-δ) * (Y : ℝ) ^ (-δ) := by
        rw [← Real.mul_rpow (by norm_num) hYr.le]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith)
          (by linarith)
      calc _ ≤ |∑ a ∈ Ioc Y (2 * Y + 1), g a| + |∑ a ∈ Ioc (2 * Y + 1) X, g a| := abs_add_le _ _
        _ ≤ K * (Y : ℝ) ^ (-δ) + K * (2 ^ (-δ) * (Y : ℝ) ^ (-δ)) / (1 - 2 ^ (-δ)) := by
            exact add_le_add h1 (h2.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h3 hK) (by linarith)))
        _ = K * (Y : ℝ) ^ (-δ) / (1 - 2 ^ (-δ)) := by
            field_simp [show (1 : ℝ) - 2 ^ (-δ) ≠ 0 by linarith]; ring

/-! ## The class weights summed over reduced classes -/

lemma sum_abs_wcls_le {m : ℕ} (hm : 0 < m) (a : ℕ) :
    ∑ c ∈ unitsMod m, |wcls m c a| ≤ 2 := by
  have hφ : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.2 hm
  have h1 : ∑ c ∈ unitsMod m, (if a ≡ c [MOD m] then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_boole]
    have : #((unitsMod m).filter (fun c => a ≡ c [MOD m])) ≤ 1 := by
      refine card_le_one.2 fun x hx y hy => ?_
      simp only [unitsMod, mem_filter, mem_range] at hx hy
      have := hx.2.symm.trans hy.2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hx.1.1, Nat.mod_eq_of_lt hy.1.1] at this
    exact_mod_cast this
  have h2 : ∑ c ∈ unitsMod m, (if a.Coprime m then (1 : ℝ) else 0) / Nat.totient m ≤ 1 := by
    rw [sum_const, card_unitsMod, nsmul_eq_mul, mul_div_assoc', mul_comm, mul_div_assoc,
      div_self hφ.ne', mul_one]
    split_ifs <;> norm_num
  calc _ ≤ ∑ c ∈ unitsMod m, ((if a ≡ c [MOD m] then (1 : ℝ) else 0)
        + (if a.Coprime m then (1 : ℝ) else 0) / Nat.totient m) := by
        refine sum_le_sum fun c _ => ?_
        unfold wcls
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_of_nonneg (by split_ifs <;> norm_num), abs_of_nonneg (by split_ifs <;> positivity)]
    _ ≤ 2 := by rw [sum_add_distrib]; linarith

/-- **Merdy, Prop. 4.2 (one modulus, general `k`).** For a modulus `m`, phases `s c` on the
reduced classes, `τ > 0` and any split point `1 ≤ Y ≤ X`,
`|Σ_{a ≤ X} u(a) Σ_c wcls_{m,c}(a) D(aτ, s_c)|
  ≤ φ(m) · 144 E_δ Y^{-δ} / (1 - 2^{-δ}) + (Y τ / 2) Σ_{a ≤ Y} |u(a)|`,
for `u = (τ(n)/n) * e` and `E_δ = Σ |e(d)| d^δ`. -/
theorem small_modulus (e : ArithmeticFunction ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (he : Summable fun d : ℕ => |e d| * (d : ℝ) ^ δ) {m : ℕ} (hm : 0 < m) (s : ℕ → ℝ)
    {τ : ℝ} (hτ : 0 < τ) {Y X : ℕ} (hY : 1 ≤ Y) (hYX : Y ≤ X) :
    |∑ a ∈ Ioc 0 X, ∑ c ∈ unitsMod m, wcls m c a * ((sζ * sζ) * e) a * HypT.Dlat (a * τ) (s c)|
      ≤ Nat.totient m * (144 * (∑' d, |e d| * (d : ℝ) ^ δ) * (Y : ℝ) ^ (-δ) / (1 - 2 ^ (-δ)))
        + Y * τ / 2 * ∑ a ∈ Ioc 0 Y, |((sζ * sζ) * e) a| := by
  set E := ∑' d, |e d| * (d : ℝ) ^ δ
  have hE : 0 ≤ E := tsum_nonneg fun d => by positivity
  rw [← sum_Ioc_consecutive _ (Nat.zero_le Y) hYX]
  refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans (add_comm _ _).le)
  · -- small `a`: the trivial bound
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    have ha' := mem_Ioc.1 ha
    have har : (0 : ℝ) < a := by exact_mod_cast ha'.1
    rw [show (∑ c ∈ unitsMod m, wcls m c a * ((sζ * sζ) * e) a * HypT.Dlat (a * τ) (s c))
        = ((sζ * sζ) * e) a * ∑ c ∈ unitsMod m, wcls m c a * HypT.Dlat (a * τ) (s c) by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, abs_mul, mul_comm]
    gcongr
    calc _ ≤ ∑ c ∈ unitsMod m, |wcls m c a * HypT.Dlat (a * τ) (s c)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ unitsMod m, |wcls m c a| * (Y * τ / 4) := by
          refine sum_le_sum fun c _ => ?_
          rw [abs_mul]
          gcongr
          refine (Dlat_abs_le (by positivity) _).trans ?_
          gcongr; exact_mod_cast ha'.2
      _ ≤ 2 * (Y * τ / 4) := by rw [← sum_mul]; gcongr; exact sum_abs_wcls_le hm a
      _ = Y * τ / 2 := by ring
  · -- large `a`: Prop. 4.1 on dyadic blocks, class by class
    rw [sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← card_unitsMod, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun c hc => ?_
    have hc' : c.Coprime m := (mem_filter.1 hc).2
    have := dyadic_sum (fun a => wcls m c a * ((sζ * sζ) * e) a * HypT.Dlat (a * τ) (s c)) hδ0
      (K := 144 * E) (by positivity)
      (fun A B hA hAB => (small_block e hδ0.le hδ he hm hc' hτ (s c) hA hAB).trans_eq (by ring))
      hY X
    exact this.trans_eq (by ring)

end MS
