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

end MS
