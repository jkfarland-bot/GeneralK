module

public import Model.W

@[expose] public section

open Filter Topology Real
open ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma
namespace MS

/-- `∑_{c ∣ q} ∑_{d ∣ c} g d = ∑_{d ∣ q} g d · τ(q/d)`. -/
lemma sum_divisors_divisors (g : ℕ → ℝ) (q : ℕ) :
    ∑ c ∈ q.divisors, ∑ d ∈ c.divisors, g d = ∑ d ∈ q.divisors, g d * ((q / d).divisors.card : ℝ) := by
  let gA : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else g n, by simp⟩
  have hzz : ((ζ : ArithmeticFunction ℕ) * ζ) = σ 0 := by
    rw [← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta]
  have h1 : ((gA * (ζ : ArithmeticFunction ℝ)) * (ζ : ArithmeticFunction ℝ)) q
      = ∑ c ∈ q.divisors, ∑ d ∈ c.divisors, g d := by
    rw [coe_mul_zeta_apply]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    rw [coe_mul_zeta_apply]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [gA, this]
  have h2 : (gA * ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ))) q
      = ∑ d ∈ q.divisors, g d * ((q / d).divisors.card : ℝ) := by
    rw [← natCoe_mul, hzz, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b => gA a * ((σ 0 : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) b)]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [gA, this, natCoe_apply, sigma_zero_apply]
  rw [← h1, mul_assoc, h2]

/-- `G = (g/n) ⋆ (1/n)`. -/
noncomputable def Gc (g : ℕ → ℝ) (c : ℕ) : ℝ :=
  ∑ x ∈ c.divisorsAntidiagonal, g x.1 / x.1 * (1 / (x.2 : ℝ))

lemma Gc_eq (g : ℕ → ℝ) (c : ℕ) : Gc g c = ∑ d ∈ c.divisors, g d / c :=
  (f_conv g (fun c => ∑ d ∈ c.divisors, g d / c) (fun _ => rfl) c).symm

lemma f2_conv (g f : ℕ → ℝ)
    (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d * ((q / d).divisors.card : ℝ) / q) (q : ℕ) :
    f q = ∑ x ∈ q.divisorsAntidiagonal, Gc g x.1 * (1 / (x.2 : ℝ)) := by
  rw [hf, Nat.sum_divisorsAntidiagonal (fun a b => Gc g a * (1 / (b : ℝ)))]
  simp_rw [Gc_eq]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have : ∀ c ∈ q.divisors, (∑ d ∈ c.divisors, g d / c) * (1 / ((q / c : ℕ) : ℝ))
      = (∑ d ∈ c.divisors, g d) / q := by
    intro c hc
    have hcq := Nat.dvd_of_mem_divisors hc
    have hc0 : (c:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hc).ne'
    rw [Nat.cast_div hcq hc0, ← Finset.sum_div]; field_simp
  rw [Finset.sum_congr rfl this, ← Finset.sum_div, ← Finset.sum_div, sum_divisors_divisors]

lemma abs_V_div_le {X : ℝ} (hX : 1 ≤ X) {c : ℕ} (hc : 1 ≤ c) :
    |V (X / c)| ≤ (Real.log X + 2 * |GS.c0| + 5) * X / c := by
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hX0 : 0 < X := by linarith
  have hl := Real.log_nonneg hX
  have hK : 0 ≤ Real.log X + 2 * |GS.c0| + 5 := by positivity
  rcases le_or_gt X c with h | h
  · rw [V_of_le_one (by positivity) ((div_le_one hc').2 h), abs_mul, abs_neg,
      abs_of_pos (by positivity : (0:ℝ) < π ^ 2 / 6), abs_of_pos (by positivity : (0:ℝ) < X / c)]
    have := GS.zeta_two_le
    rw [mul_div_assoc]
    have h5 : π ^ 2 / 6 ≤ Real.log X + 2 * |GS.c0| + 5 := by nlinarith [abs_nonneg GS.c0]
    exact mul_le_mul_of_nonneg_right h5 (by positivity)
  · have hY : 1 ≤ X / c := (one_le_div hc').2 h.le
    rw [V_eq_rU (by positivity)]
    have h1 := abs_rU_le_K hY
    have h2 : Real.log (X / c) ≤ Real.log X := Real.log_le_log (by positivity) (div_le_self hX0.le (by exact_mod_cast hc))
    have h3 := Real.log_nonneg hY
    have h4 : |-Real.log (X / c) + GS.c0 + GS.rU (X / c)| ≤ Real.log X + 2 * |GS.c0| + 3 := by
      have := abs_add_le (-Real.log (X / c) + GS.c0) (GS.rU (X / c))
      have := abs_add_le (-Real.log (X / c)) GS.c0
      rw [abs_neg, abs_of_nonneg h3] at this
      linarith
    calc _ ≤ Real.log X + 2 * |GS.c0| + 5 := by linarith
      _ ≤ (Real.log X + 2 * |GS.c0| + 5) * X / c := by
          rw [mul_div_assoc]; exact le_mul_of_one_le_right hK hY

/-- The `j = 2` model sum equals `∑_d g(d)/d · W(X/d)`. -/
lemma modelSum2_eq_W (g : ℕ → ℝ) (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d)
    (f : ℕ → ℝ) (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d * ((q / d).divisors.card : ℝ) / q)
    {X : ℝ} (hX : 1 ≤ X) :
    ∑' q : ℕ, f q * J0 (q / X) = ∑' d : ℕ, g d / d * W (X / d) := by
  have hX0 : 0 < X := by linarith
  have hsq : Summable (fun d : ℕ => |g d| / (d:ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (le_a_sq g) hg
  have hz : Summable (fun e : ℕ => 1 / (e:ℝ) ^ 2) := Real.summable_one_div_nat_pow.2 one_lt_two
  -- step 1: f = G ⋆ (1/n)
  simp_rw [f2_conv g f hf]
  have hGabs : Summable (fun c : ℕ => (∑ x ∈ c.divisorsAntidiagonal, |g x.1| / x.1 * (1 / (x.2 : ℝ)))
      * (1 / (c : ℝ))) := by
    refine summable_conv (fun d => |g d| / d) (fun e => 1 / (e:ℝ)) (fun c => 1 / (c:ℝ)) (by simp)
      (by simp) ?_
    refine (hsq.mul_of_nonneg hz (fun _ => by positivity) (fun _ => by positivity)).congr (fun ⟨d, e⟩ => ?_)
    simp only; push_cast; field_simp
  have hGle : ∀ c : ℕ, |Gc g c| ≤ ∑ x ∈ c.divisorsAntidiagonal, |g x.1| / x.1 * (1 / (x.2 : ℝ)) := by
    intro c
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
    rw [abs_mul, abs_div, Nat.abs_cast, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (x.2:ℝ))]
  have hs1 : Summable (fun p : ℕ × ℕ => Gc g p.1 * (1 / (p.2 : ℝ)) * J0 ((p.1 * p.2 : ℕ) / X)) := by
    have hb : Summable (fun p : ℕ × ℕ => (2 * X) * (((∑ x ∈ p.1.divisorsAntidiagonal,
        |g x.1| / x.1 * (1 / (x.2 : ℝ))) * (1 / (p.1 : ℝ))) * (1 / (p.2 : ℝ) ^ 2))) :=
      (hGabs.mul_of_nonneg hz (fun _ => by positivity) (fun _ => by positivity)).mul_left _
    refine Summable.of_norm_bounded hb (fun ⟨c, m⟩ => ?_)
    rw [Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp [Gc]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have hc' : (0:ℝ) < c := by exact_mod_cast hc
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hJ := abs_J0_le_div (t := ((c * m : ℕ) : ℝ) / X) (by positivity)
    rw [div_div_eq_mul_div] at hJ
    simp only
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / m)]
    have hG := hGle c
    calc |Gc g c| * (1 / m) * |J0 (((c * m : ℕ) : ℝ) / X)|
        ≤ (∑ x ∈ c.divisorsAntidiagonal, |g x.1| / x.1 * (1 / (x.2 : ℝ))) * (1 / m)
          * (2 * X / ((c * m : ℕ) : ℝ)) := by gcongr
      _ = _ := by push_cast; field_simp
  have hG0 : Gc g 0 = 0 := by simp [Gc]
  rw [tsum_conv (Gc g) (fun e => 1 / (e : ℝ)) (fun q => J0 (q / X)) hG0 (by simp) hs1]
  have hstep : ∀ c : ℕ, Gc g c * ∑' m : ℕ, 1 / (m:ℝ) * J0 ((c * m : ℕ) / X) = Gc g c * V (X / c) := by
    intro c
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp [hG0]
    have hc' : (0:ℝ) < c := by exact_mod_cast hc
    rw [V]; congr 1
    refine tsum_congr (fun e => ?_)
    congr 2; push_cast; field_simp
  rw [tsum_congr hstep]
  -- step 2: G = (g/n) ⋆ (1/n)
  have hs2 : Summable (fun p : ℕ × ℕ => g p.1 / p.1 * (1 / (p.2 : ℝ)) * V (X / ((p.1 * p.2 : ℕ) : ℝ))) := by
    set CV := Real.log X + 2 * |GS.c0| + 5
    have hCV : 0 ≤ CV := by have := Real.log_nonneg hX; positivity
    have hb : Summable (fun p : ℕ × ℕ => (CV * X) * ((|g p.1| / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2))) :=
      (hsq.mul_of_nonneg hz (fun _ => by positivity) (fun _ => by positivity)).mul_left _
    refine Summable.of_norm_bounded hb (fun ⟨d, n⟩ => ?_)
    rw [Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hV := abs_V_div_le hX (c := d * n) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hd.ne' hn.ne'))
    simp only
    rw [abs_mul, abs_mul, abs_div, Nat.abs_cast, abs_of_pos (by positivity : (0:ℝ) < 1 / n)]
    calc |g d| / d * (1 / n) * |V (X / ((d * n : ℕ) : ℝ))|
        ≤ |g d| / d * (1 / n) * (CV * X / ((d * n : ℕ) : ℝ)) := by gcongr
      _ = _ := by push_cast; field_simp
  have := tsum_conv (fun d => g d / d) (fun e => 1 / (e : ℝ)) (fun c => V (X / c)) (by simp) (by simp) hs2
  simp only [Gc]
  rw [this]
  refine tsum_congr (fun d => ?_)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [W]; congr 1
  refine tsum_congr (fun n => ?_)
  congr 2; push_cast; field_simp

lemma Cρ_nonneg : 0 ≤ Cρ := by
  have : 0 ≤ Dl := tsum_nonneg (fun _ => abs_nonneg _)
  rw [Cρ]; positivity

lemma abs_ρW_div_le {X : ℝ} (hX : Real.exp 1 ≤ X) {d : ℕ} (hd : 1 ≤ d) :
    |ρW (X / d) / Real.log X| ≤ (2 * Cρ + 5 + |aW|) * (1 + Real.log d) ^ 2 := by
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hX
  have hl : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hX
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hld := Real.log_nonneg hd'
  have hlpos : 0 < Real.log X := by linarith
  have hC := Cρ_nonneg
  have hsq : 1 ≤ (1 + Real.log d) ^ 2 := by nlinarith
  rw [abs_div, abs_of_pos hlpos, div_le_iff₀ hlpos]
  rcases le_or_gt 1 (X / d) with hY | hY
  · have h1 := abs_ρW_le hY
    have h2 : Real.log (X / d) ≤ Real.log X :=
      Real.log_le_log (by positivity) (div_le_self hX0.le hd')
    have : Cρ * (1 + Real.log (X / d)) ≤ 2 * Cρ * Real.log X := by nlinarith
    have : 2 * Cρ * Real.log X ≤ (2 * Cρ + 5 + |aW|) * (1 + Real.log d) ^ 2 * Real.log X := by
      have : 2 * Cρ ≤ (2 * Cρ + 5 + |aW|) * (1 + Real.log d) ^ 2 := by
        nlinarith [abs_nonneg aW]
      exact mul_le_mul_of_nonneg_right this hlpos.le
    linarith
  · have hY0 : 0 < X / d := by positivity
    have hW := W_of_le_one hY0 hY.le
    have hlog : Real.log (X / d) = Real.log X - Real.log d := Real.log_div hX0.ne' hd0.ne'
    have hlY : Real.log (X / d) < 0 := Real.log_neg hY0 hY
    have habsl : |Real.log (X / d)| ≤ Real.log d := by rw [abs_of_neg hlY]; linarith
    have hz := GS.zeta_two_le
    have hz0 : 0 < π ^ 2 / 6 := by positivity
    have hWb : |W (X / d)| ≤ 4 := by
      rw [hW, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos hY0]
      have : (π ^ 2 / 6) ^ 2 ≤ 4 := by nlinarith
      nlinarith
    have hsqY : Real.log (X / d) ^ 2 ≤ Real.log d ^ 2 := by
      have := abs_le.1 habsl; nlinarith
    have hρ : |ρW (X / d)| ≤ 4 + Real.log d ^ 2 / 2 + |aW| * Real.log d := by
      rw [ρW]
      have h1 := abs_add_le (W (X / d) + Real.log (X / d) ^ 2 / 2) (-(aW * Real.log (X / d)))
      have h2 := abs_add_le (W (X / d)) (Real.log (X / d) ^ 2 / 2)
      rw [abs_neg, abs_mul] at h1
      rw [abs_of_nonneg (by positivity : 0 ≤ Real.log (X / d) ^ 2 / 2)] at h2
      have h3 : |aW| * |Real.log (X / d)| ≤ |aW| * Real.log d := by gcongr
      rw [sub_eq_add_neg]
      linarith
    have : 4 + Real.log d ^ 2 / 2 + |aW| * Real.log d ≤ (2 * Cρ + 5 + |aW|) * (1 + Real.log d) ^ 2 := by
      nlinarith [abs_nonneg aW]
    have : (2 * Cρ + 5 + |aW|) * (1 + Real.log d) ^ 2 ≤ (2 * Cρ + 5 + |aW|) * (1 + Real.log d) ^ 2 * Real.log X :=
      le_mul_of_one_le_right (by positivity) hl
    linarith

/-- **Model sum, double pole**: Merdy's Prop. 3.4 for a general weight (he states it for `u`, `z`): if `f = (g/n) ⋆ (τ(n)/n)`, i.e.
`∑ f(q) q^{-s} = ζ(1+s)² E(s)` with `E(s) = ∑ g(d) d^{-1-s}`, and `∑ |g(d)| (1 + log d)²/d < ∞`, then
`∑_q f(q) J₀(q/X) = -½ E(0) log² X - (E(0)(2γ + log 2π - 1) + E'(0)) log X + o(log X)`,
where `E(0) = ∑ g(d)/d` and `-E'(0) = ∑ g(d) log d / d`. -/
theorem modelSum_two (g : ℕ → ℝ) (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) ^ 2 / d)
    (f : ℕ → ℝ) (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d * ((q / d).divisors.card : ℝ) / q) :
    Tendsto (fun X : ℝ => (∑' q : ℕ, f q * J0 (q / X) + (∑' d : ℕ, g d / d) / 2 * Real.log X ^ 2)
        / Real.log X) atTop
      (𝓝 (∑' d : ℕ, g d * Real.log d / d
        - (∑' d : ℕ, g d / d) * (2 * eulerMascheroniConstant + Real.log (2 * π) - 1))) := by
  have hle1 : ∀ d : ℕ, |g d| * (1 + Real.log d) / d ≤ |g d| * (1 + Real.log d) ^ 2 / d := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hl := Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
    gcongr
    nlinarith
  have hg1 : Summable fun d : ℕ => |g d| * (1 + Real.log d) / d :=
    Summable.of_nonneg_of_le (fun d => by positivity) hle1 hg
  set M := 2 * Cρ + 5 + |aW|
  have hsE : Summable (fun d : ℕ => g d / d) :=
    Summable.of_norm_bounded hg1 (fun d => by rw [Real.norm_eq_abs]; exact le_a g d)
  have hsL : Summable (fun d : ℕ => g d * Real.log d / d) :=
    Summable.of_norm_bounded hg1 (fun d => by rw [Real.norm_eq_abs]; exact le_a_log g d)
  have hsQ : Summable (fun d : ℕ => g d / d * (-(Real.log d ^ 2 / 2) - aW * Real.log d)) := by
    refine Summable.of_norm_bounded (hg.mul_left (1 + |aW|)) (fun d => ?_)
    rw [Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hl := Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
    rw [abs_mul, abs_div, abs_of_pos hd']
    have : |-(Real.log d ^ 2 / 2) - aW * Real.log d| ≤ (1 + |aW|) * (1 + Real.log d) ^ 2 := by
      have h1 := abs_sub (-(Real.log d ^ 2 / 2)) (aW * Real.log d)
      rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.log d ^ 2 / 2),
        abs_of_nonneg hl] at h1
      nlinarith [abs_nonneg aW]
    calc |g d| / d * |-(Real.log d ^ 2 / 2) - aW * Real.log d|
        ≤ |g d| / d * ((1 + |aW|) * (1 + Real.log d) ^ 2) := by gcongr
      _ = (1 + |aW|) * (|g d| * (1 + Real.log d) ^ 2 / d) := by ring
  have hbound : ∀ X : ℝ, Real.exp 1 ≤ X → ∀ d : ℕ,
      ‖g d / d * (ρW (X / d) / Real.log X)‖ ≤ M * (|g d| * (1 + Real.log d) ^ 2 / d) := by
    intro X hl d
    rw [Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    rw [abs_mul, abs_div, abs_of_pos hd']
    calc |g d| / d * |ρW (X / d) / Real.log X| ≤ |g d| / d * (M * (1 + Real.log d) ^ 2) := by
          gcongr; exact abs_ρW_div_le hl hd
      _ = M * (|g d| * (1 + Real.log d) ^ 2 / d) := by ring
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hR : Tendsto (fun X : ℝ => ∑' d : ℕ, g d / d * (ρW (X / d) / Real.log X)) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℝ))
      (f := fun (X : ℝ) (d : ℕ) => g d / d * (ρW (X / d) / Real.log X)) (g := fun _ => (0:ℝ))
      (hg.mul_left M) (fun d => ?_) ?_
    · simpa using this
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      have hd' : (0:ℝ) < d := by exact_mod_cast hd
      have h1 : Tendsto (fun X : ℝ => ρW (X / d) / Real.log (X / d)) atTop (𝓝 0) :=
        tendsto_ρW.comp (tendsto_id.atTop_div_const hd')
      have h2 : Tendsto (fun X : ℝ => 1 - Real.log d / Real.log X) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog)
      have := (h1.mul h2).const_mul (g d / d)
      rw [zero_mul, mul_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop (d : ℝ), hlog.eventually_gt_atTop 0] with X hX hl
      have hXd : 1 < X / d := (one_lt_div hd').2 hX
      have hl2 : Real.log (X / d) ≠ 0 := (Real.log_pos hXd).ne'
      rw [Real.log_div (by linarith) hd'.ne'] at hl2 ⊢
      field_simp
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hl d using hbound X hl d
  have hQ : Tendsto (fun X : ℝ => (∑' d : ℕ, g d / d * (-(Real.log d ^ 2 / 2) - aW * Real.log d))
      / Real.log X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  have hlim := (hQ.add hR).const_add (∑' d : ℕ, g d * Real.log d / d + aW * ∑' d : ℕ, g d / d)
  rw [add_zero, add_zero] at hlim
  have hconst : ∑' d : ℕ, g d * Real.log d / d + aW * ∑' d : ℕ, g d / d
      = ∑' d : ℕ, g d * Real.log d / d
        - (∑' d : ℕ, g d / d) * (2 * eulerMascheroniConstant + Real.log (2 * π) - 1) := by
    rw [aW, GS.c0]; ring
  rw [hconst] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hXe
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hXe
  have hl : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hXe
  have hlpos : 0 < Real.log X := by linarith
  have hX1 : 1 ≤ X := (Real.one_le_exp (by norm_num)).trans hXe
  rw [← hconst]
  have hsR : Summable (fun d : ℕ => g d / d * (ρW (X / d) / Real.log X)) :=
    Summable.of_norm_bounded (hg.mul_left M) (hbound X hXe)
  rw [modelSum2_eq_W g hg1 f hf hX1]
  have hsplit : ∀ d : ℕ, g d / d * W (X / d)
      = (-(Real.log X ^ 2 / 2)) * (g d / d)
        + Real.log X * (g d * Real.log d / d + aW * (g d / d))
        + g d / d * (-(Real.log d ^ 2 / 2) - aW * Real.log d)
        + Real.log X * (g d / d * (ρW (X / d) / Real.log X)) := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hW : W (X / d) = -(Real.log (X / d) ^ 2 / 2) + aW * Real.log (X / d) + ρW (X / d) := by
      rw [ρW]; ring
    rw [hW, Real.log_div (by linarith) hd'.ne']
    field_simp
    ring
  simp_rw [hsplit]
  rw [((((hsE.mul_left _).add ((hsL.add (hsE.mul_left aW)).mul_left _)).add hsQ).tsum_add
      (hsR.mul_left _)),
    (((hsE.mul_left _).add ((hsL.add (hsE.mul_left aW)).mul_left _)).tsum_add hsQ),
    ((hsE.mul_left _).tsum_add ((hsL.add (hsE.mul_left aW)).mul_left _)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, hsL.tsum_add (hsE.mul_left aW), tsum_mul_left]
  generalize (∑' d : ℕ, g d / d * (ρW (X / d) / Real.log X)) = R
  generalize (∑' d : ℕ, g d / d * (-(Real.log d ^ 2 / 2) - aW * Real.log d)) = Q
  field_simp
  ring

/-- Leading term: `∑_q f(q) J₀(q/X) ~ -½ E(0) log² X`. -/
theorem modelSum_two_leading (g : ℕ → ℝ) (hg : Summable fun d : ℕ => |g d| * (1 + Real.log d) ^ 2 / d)
    (f : ℕ → ℝ) (hf : ∀ q, f q = ∑ d ∈ q.divisors, g d * ((q / d).divisors.card : ℝ) / q) :
    Tendsto (fun X : ℝ => (∑' q : ℕ, f q * J0 (q / X)) / Real.log X ^ 2) atTop
      (𝓝 (-(∑' d : ℕ, g d / d) / 2)) := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have h := (modelSum_two g hg f hf).div_atTop hlog
  have := h.sub_const ((∑' d : ℕ, g d / d) / 2)
  rw [zero_sub] at this
  rw [neg_div]
  refine this.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with X hl
  field_simp
  ring

end MS
