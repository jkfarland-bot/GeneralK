module

public import Model.Small

@[expose] public section

/-!
# The unit average of `D` (Merdy, Prop. 4.3 input), general `k`

`Σ_{c mod n} D(t, c/n) = D(t/n, 0)` (distribution relation for `ψ(x) = {x}(1-{x})`), and by Möbius
inversion the unit average
`Σ_{(c,m)=1} D(t, c/m) = Σ_{d ∣ m} μ(d) D(t d/m, 0)`.
So the averaged model `Σ_a u(a) D̄_m(a m/H)` is a Möbius combination of model sums
`Σ_a u(a) D(a d/H, 0)` (B2, Merdy's Prop. 3.4) with `d ∣ m`: the large modulus `m` drops out.
-/

open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius
namespace MS

lemma sum_quad (x r : ℝ) (N : ℕ) :
    ∑ c ∈ range N, (x + c * r) * (1 - x - c * r)
      = N * x * (1 - x) + r * (1 - 2 * x) * (N * (N - 1) / 2)
        - r ^ 2 * ((N - 1) * N * (2 * N - 1) / 6) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Distribution relation for `ψ(x) = {x}(1-{x})`. -/
theorem psiP_dist {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∑ c ∈ range n, psiP (x + c / n) = psiP (n * x) / n + (n - 1 / n) / 6 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set F : ℝ → ℝ := fun x => ∑ c ∈ range n, psiP (x + c / n)
  set G : ℝ → ℝ := fun x => psiP (n * x) / n + (n - 1 / n) / 6
  have hF : Function.Periodic F (1 / n) := by
    intro y
    simp only [F]
    have h := sum_range_succ (fun c : ℕ => psiP (y + c / n)) n
    rw [sum_range_succ'] at h
    have hn1 : psiP (y + (n : ℝ) / n) = psiP (y + ((0 : ℕ) : ℝ) / n) := by
      rw [div_self hnr.ne', Nat.cast_zero, zero_div, add_zero,
        show y + 1 = y + ((1 : ℤ) : ℝ) by norm_num, psiP_add_int]
    rw [← sub_eq_zero]
    have : ∑ c ∈ range n, psiP (y + 1 / n + c / n) = ∑ c ∈ range n, psiP (y + ((c + 1 : ℕ) : ℝ) / n) :=
      sum_congr rfl fun c _ => by congr 1; push_cast; ring
    rw [this]; linarith
  have hG : Function.Periodic G (1 / n) := by
    intro y
    simp only [G]
    rw [show (n : ℝ) * (y + 1 / n) = n * y + ((1 : ℤ) : ℝ) by field_simp; push_cast; ring, psiP_add_int]
  -- base case on `[0, 1/n)`
  have hbase : ∀ x0 : ℝ, 0 ≤ x0 → x0 < 1 / n → F x0 = G x0 := by
    intro x0 h0 h1
    simp only [F, G]
    have hx : ∀ c ∈ range n, psiP (x0 + c / n) = (x0 + c * (1 / n)) * (1 - x0 - c * (1 / n)) := by
      intro c hc
      have hc' : (c : ℝ) + 1 ≤ n := by exact_mod_cast (mem_range.1 hc)
      rw [psiP_of_fract_eq (Int.fract_eq_self.2 ⟨by positivity, ?_⟩)]
      · ring
      · rw [lt_div_iff₀ hnr] at h1
        rw [show x0 + c / n = (x0 * n + c) / n by field_simp, div_lt_one hnr]; linarith
    rw [sum_congr rfl hx, sum_quad, psiP_of_fract_eq (Int.fract_eq_self.2 ⟨by positivity, ?_⟩)]
    · field_simp; ring
    · rw [lt_div_iff₀ hnr] at h1; linarith
  -- reduce a general `x` to the base interval
  set k : ℤ := ⌊n * x⌋
  set x0 : ℝ := Int.fract (n * x) / n
  have hx : x = x0 + (k : ℝ) * (1 / n) := by
    simp only [x0, k, Int.fract]; field_simp; ring
  have h0 : 0 ≤ x0 := by positivity
  have h1 : x0 < 1 / n := by
    simp only [x0]; exact div_lt_div_of_pos_right (Int.fract_lt_one _) hnr
  show F x = G x
  rw [hx, (hF.int_mul k) x0, (hG.int_mul k) x0]
  exact hbase x0 h0 h1

/-- **Distribution relation for `D`.** `Σ_{c mod n} D(t, c/n) = D(t/n, 0)`. -/
theorem Dlat_dist {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    ∑ c ∈ range n, HypT.Dlat t (c / n) = HypT.Dlat (t / n) 0 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Dlat_formula ht, Dlat_formula (div_pos ht hnr)]
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div]
  have e1 := psiP_dist hn (-(1 / t))
  have e2 := psiP_dist hn (1 / t)
  have e3 := psiP_dist hn 0
  simp only [neg_add_eq_sub, zero_add] at e1 e2 e3
  rw [show ∑ c ∈ range n, psiP ((c : ℝ) / n - 1 / t) = ∑ c ∈ range n, psiP (c / n - 1 / t) from rfl]
  rw [show ∑ c ∈ range n, psiP ((c : ℝ) / n + 1 / t) = ∑ c ∈ range n, psiP (1 / t + c / n) from
    sum_congr rfl fun _ _ => by rw [add_comm]]
  rw [e1, e2, e3, show (n : ℝ) * -(1 / t) = 0 - 1 / (t / n) by field_simp; ring,
    show (n : ℝ) * (1 / t) = 0 + 1 / (t / n) by field_simp; ring, mul_zero]
  field_simp
  ring

lemma sum_divisors_moebius {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (μ d : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [coe_mul_zeta_apply, intCoe_apply, one_apply] at h
  exact h

/-- Möbius inversion over the reduced residues. -/
lemma sum_units_moebius {m : ℕ} (hm : 0 < m) (g : ℕ → ℝ) :
    ∑ c ∈ unitsMod m, g c = ∑ d ∈ m.divisors, (μ d : ℝ) * ∑ c ∈ range (m / d), g (d * c) := by
  have step1 : ∑ c ∈ unitsMod m, g c
      = ∑ c ∈ range m, ∑ d ∈ (Nat.gcd c m).divisors, (μ d : ℝ) * g c := by
    rw [unitsMod, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_mul, sum_divisors_moebius (Nat.gcd_pos_of_pos_right c hm)]
    simp [Nat.Coprime]
  have step2 : ∀ c ∈ range m, ∑ d ∈ (Nat.gcd c m).divisors, (μ d : ℝ) * g c
      = ∑ d ∈ m.divisors, if d ∣ c then (μ d : ℝ) * g c else 0 := by
    intro c _
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hm.ne'⟩, h1⟩
    · rintro ⟨⟨h2, -⟩, h1⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_right c hm).ne'⟩
  rw [step1, sum_congr rfl step2, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd' := Nat.mem_divisors.1 hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 hm
  rw [← sum_filter, mul_sum]
  symm
  refine sum_nbij' (fun c => d * c) (fun c => c / d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c hc
    simp only [mem_filter, mem_range] at hc ⊢
    refine ⟨?_, dvd_mul_right d c⟩
    have := Nat.mul_lt_mul_of_pos_left hc hd0
    rwa [Nat.mul_div_cancel' hd'.1] at this
  · intro c hc
    simp only [mem_filter, mem_range] at hc ⊢
    exact Nat.div_lt_div_of_lt_of_dvd hd'.1 hc.1
  · intro c _; simp [Nat.mul_div_cancel_left c hd0]
  · intro c hc
    simp only [mem_filter, mem_range] at hc
    exact Nat.mul_div_cancel' hc.2

/-- **Unit average of `D`.** `Σ_{(c,m)=1} D(t, c/m) = Σ_{d ∣ m} μ(d) D(t d/m, 0)`. -/
theorem Dlat_units {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    ∑ c ∈ unitsMod m, HypT.Dlat t (c / m) = ∑ d ∈ m.divisors, (μ d : ℝ) * HypT.Dlat (t * d / m) 0 := by
  rw [sum_units_moebius hm]
  refine sum_congr rfl fun d hd => ?_
  have hd' := Nat.mem_divisors.1 hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 hm
  have hq : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd'.1) hd0
  have hmd : ((m / d : ℕ) : ℝ) = m / d := by rw [Nat.cast_div hd'.1 (by exact_mod_cast hd0.ne')]
  congr 1
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  rw [show t * d / m = t / ((m / d : ℕ) : ℝ) by rw [hmd]; field_simp, ← Dlat_dist ht hq]
  refine sum_congr rfl fun c _ => ?_
  congr 1
  rw [hmd]; push_cast; field_simp

/-- **The averaged model (Merdy, Prop. 4.3 reduction).** For a modulus `m` and `H > 0`,
`Σ_{a ≤ X} u(a) Σ_{(c,m)=1} D(a m/H, c/m) = Σ_{d ∣ m} μ(d) Σ_{a ≤ X} u(a) D(a d/H, 0)`:
the unit-averaged model at modulus `m` is a Möbius combination of model sums at the divisors of `m`. -/
theorem averaged_model {m : ℕ} (hm : 0 < m) {H : ℝ} (hH : 0 < H) (u : ℕ → ℝ) (X : ℕ) :
    ∑ a ∈ Ioc 0 X, u a * ∑ c ∈ unitsMod m, HypT.Dlat (a * m / H) (c / m)
      = ∑ d ∈ m.divisors, (μ d : ℝ) * ∑ a ∈ Ioc 0 X, u a * HypT.Dlat (a * d / H) 0 := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rw [show (∑ d ∈ m.divisors, (μ d : ℝ) * ∑ a ∈ Ioc 0 X, u a * HypT.Dlat (a * d / H) 0)
      = ∑ a ∈ Ioc 0 X, u a * ∑ d ∈ m.divisors, (μ d : ℝ) * HypT.Dlat (a * d / H) 0 by
    simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring]
  refine sum_congr rfl fun a ha => ?_
  have har : (0 : ℝ) < a := by exact_mod_cast (mem_Ioc.1 ha).1
  rw [Dlat_units hm (by positivity)]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  congr 2
  field_simp

/-- **Merdy, Prop. 4.3, one modulus.** For `m > 1` the unit-averaged model is bounded by
`2 τ(m) Σ_{a ≤ X} |u(a)|`: since `Σ_{d∣m} μ(d) = 0`, each model sum enters only through the
difference `D(ad/H, 0) - D(a/H, 0)`, and `|D| ≤ 1`. -/
theorem avg_term {m : ℕ} (hm : 1 < m) {H : ℝ} (hH : 0 < H) (u : ℕ → ℝ) (X : ℕ) :
    |∑ a ∈ Ioc 0 X, u a * ∑ c ∈ unitsMod m, HypT.Dlat (a * m / H) (c / m)|
      ≤ 2 * #m.divisors * ∑ a ∈ Ioc 0 X, |u a| := by
  have hm0 : 0 < m := by omega
  rw [averaged_model hm0 hH]
  set S : ℕ → ℝ := fun d => ∑ a ∈ Ioc 0 X, u a * HypT.Dlat (a * d / H) 0
  have h0 : ∑ d ∈ m.divisors, (μ d : ℝ) * S 1 = 0 := by
    rw [← sum_mul, sum_divisors_moebius hm0, if_neg hm.ne', zero_mul]
  rw [show (∑ d ∈ m.divisors, (μ d : ℝ) * S d)
      = ∑ d ∈ m.divisors, (μ d : ℝ) * (S d - S 1) by
    rw [← sub_zero (∑ d ∈ m.divisors, (μ d : ℝ) * S d), ← h0, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring]
  have hdiff : ∀ d ∈ m.divisors, |S d - S 1| ≤ 2 * ∑ a ∈ Ioc 0 X, |u a| := by
    intro d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    simp only [S, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
    have har : (0 : ℝ) < a := by exact_mod_cast (mem_Ioc.1 ha).1
    rw [← mul_sub, abs_mul, mul_comm 2]
    gcongr
    have h1 := Dlat_abs_le_one (show (0 : ℝ) < a * d / H by positivity) 0
    have h2 := Dlat_abs_le_one (show (0 : ℝ) < a * ((1 : ℕ) : ℝ) / H by positivity) 0
    calc _ ≤ |HypT.Dlat (a * d / H) 0| + |HypT.Dlat (a * ((1 : ℕ) : ℝ) / H) 0| := abs_sub _ _
      _ ≤ 2 := by linarith
  calc _ ≤ ∑ d ∈ m.divisors, |(μ d : ℝ) * (S d - S 1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ m.divisors, 2 * ∑ a ∈ Ioc 0 X, |u a| := by
        refine sum_le_sum fun d hd => ?_
        rw [abs_mul]
        have : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        calc _ ≤ 1 * |S d - S 1| := by gcongr
          _ ≤ _ := by rw [one_mul]; exact hdiff d hd
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

lemma ga_nonneg (k : ℤ) (n : ℕ) : 0 ≤ ga k n := by
  unfold ga gfun
  split_ifs with h
  · refine prod_nonneg fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have h5 : 5 ≤ p := by
      by_contra hlt
      have h2 := hpp.two_le
      have h6 : p ∣ 6 * k.natAbs := by
        interval_cases p
        · exact Dvd.dvd.mul_right (by norm_num) _
        · exact Dvd.dvd.mul_right (by norm_num) _
        · exact absurd hpp (by norm_num)
      exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h.2 hpn h6)
    unfold HypT.u
    have : (5 : ℝ) ≤ p := by exact_mod_cast h5
    apply div_nonneg <;> linarith
  · exact le_rfl

/-- **Merdy, Prop. 4.3 (tail over large moduli).** For nonnegative modulus weights `w` with
`Σ_m w(m) τ(m) m^δ / φ(m) < ∞`, the averaged model over moduli `m > M` is at most
`2 (Σ_{a ≤ X} |u(a)|) M^{-δ} Σ_m w(m) τ(m) m^δ / φ(m)`. -/
theorem avg_tail {H : ℝ} (hH : 0 < H) (u : ℕ → ℝ) (X : ℕ) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hs : Summable fun m : ℕ => w m * #m.divisors / Nat.totient m * (m : ℝ) ^ δ)
    {M : ℕ} (hM : 1 ≤ M) (S : Finset ℕ) (hS : ∀ m ∈ S, M < m) :
    |∑ m ∈ S, w m / Nat.totient m *
        ∑ a ∈ Ioc 0 X, u a * ∑ c ∈ unitsMod m, HypT.Dlat (a * m / H) (c / m)|
      ≤ 2 * (∑ a ∈ Ioc 0 X, |u a|) * (M : ℝ) ^ (-δ)
        * ∑' m, w m * #m.divisors / Nat.totient m * (m : ℝ) ^ δ := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hU : 0 ≤ ∑ a ∈ Ioc 0 X, |u a| := sum_nonneg fun _ _ => abs_nonneg _
  have hterm : ∀ m ∈ S, |w m / Nat.totient m *
      ∑ a ∈ Ioc 0 X, u a * ∑ c ∈ unitsMod m, HypT.Dlat (a * m / H) (c / m)|
      ≤ 2 * (∑ a ∈ Ioc 0 X, |u a|) * (M : ℝ) ^ (-δ)
        * (w m * #m.divisors / Nat.totient m * (m : ℝ) ^ δ) := by
    intro m hm
    have hmM := hS m hm
    have hmr : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hφ : (0 : ℝ) ≤ Nat.totient m := by positivity
    have hA : 0 ≤ w m / Nat.totient m := div_nonneg (hw m) hφ
    rw [abs_mul, abs_of_nonneg hA]
    have h1 := avg_term (show 1 < m by omega) hH u X
    have h2 : (1 : ℝ) ≤ (M : ℝ) ^ (-δ) * (m : ℝ) ^ δ := by
      rw [Real.rpow_neg hMr.le, ← div_eq_inv_mul, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hMr.le (by exact_mod_cast hmM.le) hδ
    calc w m / Nat.totient m * |∑ a ∈ Ioc 0 X, u a * ∑ c ∈ unitsMod m, HypT.Dlat (a * m / H) (c / m)|
        ≤ w m / Nat.totient m * (2 * #m.divisors * ∑ a ∈ Ioc 0 X, |u a|) := by gcongr
      _ = 2 * (∑ a ∈ Ioc 0 X, |u a|) * (w m * #m.divisors / Nat.totient m) * 1 := by ring
      _ ≤ 2 * (∑ a ∈ Ioc 0 X, |u a|) * (w m * #m.divisors / Nat.totient m)
            * ((M : ℝ) ^ (-δ) * (m : ℝ) ^ δ) := by
          gcongr
          have := hw m
          positivity
      _ = _ := by ring
  have hnn : ∀ m, 0 ≤ w m * #m.divisors / Nat.totient m * (m : ℝ) ^ δ := fun m => by
    have := hw m; positivity
  calc _ ≤ ∑ m ∈ S, |w m / Nat.totient m *
        ∑ a ∈ Ioc 0 X, u a * ∑ c ∈ unitsMod m, HypT.Dlat (a * m / H) (c / m)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ S, 2 * (∑ a ∈ Ioc 0 X, |u a|) * (M : ℝ) ^ (-δ)
          * (w m * #m.divisors / Nat.totient m * (m : ℝ) ^ δ) := sum_le_sum hterm
    _ = 2 * (∑ a ∈ Ioc 0 X, |u a|) * (M : ℝ) ^ (-δ)
          * ∑ m ∈ S, w m * #m.divisors / Nat.totient m * (m : ℝ) ^ δ := (mul_sum _ _ _).symm
    _ ≤ _ := by
        gcongr
        exact hs.sum_le_tsum _ (fun m _ => hnn m)

/-- Prop. 4.3 for the weight `u` of general `k`: `Σ_{a ≤ X} u(a) = O(log² X)` inserted into
`avg_tail`. -/
theorem prop43 {k : ℤ} (hk : k ≠ 0) {H : ℝ} (hH : 0 < H) (X : ℕ) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hs : Summable fun m : ℕ => w m * #m.divisors / Nat.totient m * (m : ℝ) ^ δ)
    {M : ℕ} (hM : 1 ≤ M) (S : Finset ℕ) (hS : ∀ m ∈ S, M < m) :
    |∑ m ∈ S, w m / Nat.totient m *
        ∑ a ∈ Ioc 0 X, ga k a * ∑ c ∈ unitsMod m, HypT.Dlat (a * m / H) (c / m)|
      ≤ 2 * ((∑' d, |e2 (fun p => HypT.u p) (6 * k.natAbs) d|) * (1 + Real.log X) ^ 2)
        * (M : ℝ) ^ (-δ) * ∑' m, w m * #m.divisors / Nat.totient m * (m : ℝ) ^ δ := by
  refine (avg_tail hH _ X w hw hδ hs hM S hS).trans ?_
  have hmass : ∑ a ∈ Ioc 0 X, |ga k a| ≤
      (∑' d, |e2 (fun p => HypT.u p) (6 * k.natAbs) d|) * (1 + Real.log X) ^ 2 := by
    rw [sum_congr rfl fun a _ => abs_of_nonneg (ga_nonneg k a),
      ← abs_of_nonneg (sum_nonneg fun a _ => ga_nonneg k a)]
    exact mass_u_partial hk X
  have hT : 0 ≤ ∑' m, w m * #m.divisors / Nat.totient m * (m : ℝ) ^ δ :=
    tsum_nonneg fun m => by have := hw m; positivity
  gcongr

end MS
