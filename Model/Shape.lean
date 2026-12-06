module

public import Model.Reduction

@[expose] public section

/-!
# Shape of Merdy's lattice discrepancy `D(t, s)`

Exact closed form `D(t,s) = t (ψ(s - 1/t)/2 + ψ(s + 1/t)/2 - ψ(s))` with `ψ(x) = {x}(1 - {x})`
(Merdy, Lemma 2.2 (i), written with `ψ = 1/6 - B̃₂`), and its consequences: `|D(t,s)| ≤ t/4`,
`|D(t,s) - D(t,s')| ≤ 2t|s - s'|`, and `|D(t,s) - D(t',s)| ≤ 2|t - t'|/t`.
The method is K. L. Merdy's (Zenodo 24741964).
-/

open Real Finset
namespace MS

/-- `ψ(x) = {x}(1 - {x})`. -/
noncomputable def psiP (x : ℝ) : ℝ := Int.fract x * (1 - Int.fract x)

lemma psiP_nonneg (x : ℝ) : 0 ≤ psiP x :=
  mul_nonneg (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

lemma psiP_le (x : ℝ) : psiP x ≤ 1 / 4 := by
  unfold psiP; nlinarith [sq_nonneg (Int.fract x - 1 / 2)]

lemma psiP_add_int (x : ℝ) (z : ℤ) : psiP (x + z) = psiP x := by
  simp [psiP, Int.fract_add_intCast]

lemma psiP_neg (x : ℝ) : psiP (-x) = psiP x := by
  unfold psiP
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.2 h, h]
  · rw [Int.fract_neg h]; ring

lemma psiP_of_fract_eq {x θ : ℝ} (h : Int.fract x = θ) : psiP x = θ * (1 - θ) := by
  rw [psiP, h]

/-- `ψ` is 1-Lipschitz. -/
lemma psiP_lip (x y : ℝ) : |psiP x - psiP y| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this y x (le_of_not_ge hxy)
  have fx0 := Int.fract_nonneg x; have fx1 := Int.fract_lt_one x
  have fy0 := Int.fract_nonneg y; have fy1 := Int.fract_lt_one y
  rw [abs_sub_comm x y, abs_of_nonneg (show (0:ℝ) ≤ y - x by linarith)]
  by_cases hf : ⌊x⌋ = ⌊y⌋
  · have hd : y - x = Int.fract y - Int.fract x := by rw [Int.fract, Int.fract, hf]; ring
    unfold psiP
    rw [show Int.fract x * (1 - Int.fract x) - Int.fract y * (1 - Int.fract y)
      = (Int.fract y - Int.fract x) * (Int.fract y + Int.fract x - 1) by ring, abs_mul, hd]
    have : |Int.fract y + Int.fract x - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (Int.fract y - Int.fract x), abs_of_nonneg (show 0 ≤ Int.fract y - Int.fract x by linarith)]
  · have hlt : ⌊x⌋ < ⌊y⌋ := lt_of_le_of_ne (Int.floor_mono hxy) hf
    have h1 : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast hlt
    have key : (1 - Int.fract x) + Int.fract y ≤ y - x := by rw [Int.fract, Int.fract]; linarith
    have a1 : psiP x ≤ 1 - Int.fract x := by unfold psiP; nlinarith
    have a2 : psiP y ≤ Int.fract y := by unfold psiP; nlinarith
    rw [abs_le]; constructor <;> linarith [psiP_nonneg x, psiP_nonneg y]

lemma sum_lin (a b : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (a - b * i) = n * a - b * (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

set_option maxHeartbeats 1000000 in
lemma Dlat_formula_aux {t s : ℝ} (ht : 0 < t) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HypT.Dlat t s = t * (psiP (s - 1 / t) / 2 + psiP (s + 1 / t) / 2 - psiP s) := by
  set M := 1 / t with hM
  have hMt : t * M = 1 := by rw [hM]; field_simp
  have hMpos : 0 < M := by positivity
  set n := ⌈M - s⌉₊ with hn
  set m := ⌈M - 1 + s⌉₊ with hm
  have kp : ∀ i : ℕ, i < n ↔ 0 < 1 - t * ((i : ℝ) + s) := by
    intro i; rw [hn, Nat.lt_ceil]
    constructor
    · intro h; nlinarith
    · intro h; by_contra h'; push_neg at h'; nlinarith
  have kn : ∀ i : ℕ, i < m ↔ 0 < 1 - t * ((i : ℝ) + 1 - s) := by
    intro i; rw [hm, Nat.lt_ceil]
    constructor
    · intro h; nlinarith
    · intro h; by_contra h'; push_neg at h'; nlinarith
  have hpos : HasSum (fun i : ℕ => max 0 (1 - t * |(((i : ℤ) : ℝ)) + s|))
      (∑ i ∈ range n, (1 - t * ((i : ℝ) + s))) := by
    have eq : ∀ i : ℕ, max 0 (1 - t * |(((i : ℤ) : ℝ)) + s|) = max 0 (1 - t * ((i : ℝ) + s)) := by
      intro i; push_cast; rw [abs_of_nonneg (by positivity)]
    simp_rw [eq]
    rw [show ∑ i ∈ range n, (1 - t * ((i : ℝ) + s)) = ∑ i ∈ range n, max 0 (1 - t * ((i : ℝ) + s)) from
      sum_congr rfl fun i hi => (max_eq_right ((kp i).1 (mem_range.1 hi)).le).symm]
    exact hasSum_sum_of_ne_finset_zero fun i hi =>
      max_eq_left (not_lt.1 fun h => hi (mem_range.2 ((kp i).2 h)))
  have hneg : HasSum (fun i : ℕ => max 0 (1 - t * |(((-((i : ℤ) + 1) : ℤ)) : ℝ) + s|))
      (∑ i ∈ range m, (1 - t * ((i : ℝ) + 1 - s))) := by
    have eq : ∀ i : ℕ, max 0 (1 - t * |(((-((i : ℤ) + 1) : ℤ)) : ℝ) + s|)
        = max 0 (1 - t * ((i : ℝ) + 1 - s)) := by
      intro i; push_cast
      rw [show -((i : ℝ) + 1) + s = -((i : ℝ) + 1 - s) by ring, abs_neg,
        abs_of_nonneg (by have : (0 : ℝ) ≤ i := (by positivity); linarith)]
    simp_rw [eq]
    rw [show ∑ i ∈ range m, (1 - t * ((i : ℝ) + 1 - s))
        = ∑ i ∈ range m, max 0 (1 - t * ((i : ℝ) + 1 - s)) from
      sum_congr rfl fun i hi => (max_eq_right ((kn i).1 (mem_range.1 hi)).le).symm]
    exact hasSum_sum_of_ne_finset_zero fun i hi =>
      max_eq_left (not_lt.1 fun h => hi (mem_range.2 ((kn i).2 h)))
  have hall := HasSum.of_nat_of_neg_add_one
    (f := fun j : ℤ => max 0 (1 - t * |(j : ℝ) + s|)) hpos hneg
  unfold HypT.Dlat
  rw [show (fun j : ℤ => max 0 (1 - t * |(j : ℝ) + s|)) = fun j : ℤ => max 0 (1 - t * |(j : ℝ) + s|)
    from rfl] at hall
  have ht' : ∀ j : ℤ, max 0 (1 - t * |(j : ℝ) + s|) = max 0 (1 - t * |(j : ℝ) + s|) := fun _ => rfl
  rw [hall.tsum_eq]
  have e1 : ∑ i ∈ range n, (1 - t * ((i : ℝ) + s)) = n * (1 - t * s) - t * (n * (n - 1) / 2) := by
    rw [← sum_lin]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ range m, (1 - t * ((i : ℝ) + 1 - s))
      = m * (1 - t * (1 - s)) - t * (m * (m - 1) / 2) := by
    rw [← sum_lin]; exact sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  -- the fractional parts
  set θ := (n : ℝ) - (M - s) with hθ
  set θ' := (m : ℝ) - (M - 1 + s) with hθ'
  have θ0 : 0 ≤ θ := by rw [hθ]; linarith [Nat.le_ceil (M - s)]
  have θ1 : θ < 1 := by
    rw [hθ]; rcases le_or_gt 0 (M - s) with h | h
    · linarith [Nat.ceil_lt_add_one h]
    · rw [hn, Nat.ceil_eq_zero.2 h.le]; push_cast; linarith
  have θ'0 : 0 ≤ θ' := by rw [hθ']; linarith [Nat.le_ceil (M - 1 + s)]
  have θ'1 : θ' < 1 := by
    rw [hθ']; rcases le_or_gt 0 (M - 1 + s) with h | h
    · linarith [Nat.ceil_lt_add_one h]
    · rw [hm, Nat.ceil_eq_zero.2 h.le]; push_cast; linarith
  have f1 : Int.fract (s - M) = θ :=
    Int.fract_eq_iff.2 ⟨θ0, θ1, -(n : ℤ), by push_cast; rw [hθ]; ring⟩
  have f2 : Int.fract (-(s + M) + ((1 : ℤ) : ℝ)) = θ' :=
    Int.fract_eq_iff.2 ⟨θ'0, θ'1, -(m : ℤ), by push_cast; rw [hθ']; ring⟩
  have p1 : psiP (s - M) = θ * (1 - θ) := psiP_of_fract_eq f1
  have p2 : psiP (s + M) = θ' * (1 - θ') := by
    rw [← psiP_neg, ← psiP_add_int (-(s + M)) 1]; exact psiP_of_fract_eq f2
  have p3 : psiP s = s * (1 - s) := psiP_of_fract_eq (Int.fract_eq_self.2 ⟨hs0, hs1⟩)
  rw [p1, p2, p3]
  have hn' : (n : ℝ) = M - s + θ := by rw [hθ]; ring
  have hm' : (m : ℝ) = M - 1 + s + θ' := by rw [hθ']; ring
  rw [hn', hm']
  have : M = 1 / t := hM
  rw [this]; field_simp; ring

/-- `D(t, ·)` has period 1. -/
lemma Dlat_fract (t s : ℝ) : HypT.Dlat t s = HypT.Dlat t (Int.fract s) := by
  unfold HypT.Dlat
  congr 1
  conv_rhs => rw [← (Equiv.addRight ⌊s⌋).tsum_eq]
  refine tsum_congr fun j => ?_
  simp only [Equiv.coe_addRight, Int.cast_add]
  rw [show (j : ℝ) + ⌊s⌋ + Int.fract s = j + s by rw [add_assoc, Int.floor_add_fract]]

/-- **Merdy, Lemma 2.2 (i).** `D(t,s) = t (ψ(s - 1/t)/2 + ψ(s + 1/t)/2 - ψ(s))`. -/
theorem Dlat_formula {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HypT.Dlat t s = t * (psiP (s - 1 / t) / 2 + psiP (s + 1 / t) / 2 - psiP s) := by
  rw [Dlat_fract, Dlat_formula_aux ht (Int.fract_nonneg s) (Int.fract_lt_one s)]
  have e : ∀ c : ℝ, psiP (Int.fract s + c) = psiP (s + c) := by
    intro c
    rw [show s + c = Int.fract s + c + ((⌊s⌋ : ℤ) : ℝ) by
      rw [show Int.fract s + c + (⌊s⌋ : ℝ) = (⌊s⌋ + Int.fract s) + c by ring, Int.floor_add_fract],
      psiP_add_int]
  have e0 := e 0
  simp only [add_zero] at e0
  have em : psiP (Int.fract s - 1 / t) = psiP (s - 1 / t) := by
    rw [sub_eq_add_neg, sub_eq_add_neg s, e]
  rw [em, e, e0]

/-- **Merdy, Lemma 2.2 (ii)**, with an explicit constant: `|D(t,s)| ≤ t/4`. -/
theorem Dlat_abs_le {t : ℝ} (ht : 0 < t) (s : ℝ) : |HypT.Dlat t s| ≤ t / 4 := by
  rw [Dlat_formula ht, abs_mul, abs_of_pos ht]
  have a := psiP_nonneg (s - 1 / t); have b := psiP_nonneg (s + 1 / t); have c := psiP_nonneg s
  have a' := psiP_le (s - 1 / t); have b' := psiP_le (s + 1 / t); have c' := psiP_le s
  have : |psiP (s - 1 / t) / 2 + psiP (s + 1 / t) / 2 - psiP s| ≤ 1 / 4 := by
    rw [abs_le]; constructor <;> linarith
  nlinarith

/-- **Merdy, Lemma 2.2 (v).** `|D(t,s) - D(t,s')| ≤ 2t|s - s'|`. -/
theorem Dlat_lip_s {t : ℝ} (ht : 0 < t) (s s' : ℝ) :
    |HypT.Dlat t s - HypT.Dlat t s'| ≤ 2 * t * |s - s'| := by
  rw [Dlat_formula ht, Dlat_formula ht, ← mul_sub, abs_mul, abs_of_pos ht]
  have h1 := psiP_lip (s - 1 / t) (s' - 1 / t)
  have h2 := psiP_lip (s + 1 / t) (s' + 1 / t)
  have h3 := psiP_lip s s'
  rw [show s - 1 / t - (s' - 1 / t) = s - s' by ring] at h1
  rw [show s + 1 / t - (s' + 1 / t) = s - s' by ring] at h2
  have : |psiP (s - 1 / t) / 2 + psiP (s + 1 / t) / 2 - psiP s
      - (psiP (s' - 1 / t) / 2 + psiP (s' + 1 / t) / 2 - psiP s')| ≤ 2 * |s - s'| := by
    rw [show psiP (s - 1 / t) / 2 + psiP (s + 1 / t) / 2 - psiP s
      - (psiP (s' - 1 / t) / 2 + psiP (s' + 1 / t) / 2 - psiP s')
      = (psiP (s - 1 / t) - psiP (s' - 1 / t)) / 2 + (psiP (s + 1 / t) - psiP (s' + 1 / t)) / 2
        - (psiP s - psiP s') by ring]
    calc _ ≤ |(psiP (s - 1 / t) - psiP (s' - 1 / t)) / 2 + (psiP (s + 1 / t) - psiP (s' + 1 / t)) / 2|
          + |psiP s - psiP s'| := abs_sub _ _
      _ ≤ |psiP (s - 1 / t) - psiP (s' - 1 / t)| / 2 + |psiP (s + 1 / t) - psiP (s' + 1 / t)| / 2
          + |psiP s - psiP s'| := by
          gcongr
          calc _ ≤ |(psiP (s - 1 / t) - psiP (s' - 1 / t)) / 2| + |(psiP (s + 1 / t) - psiP (s' + 1 / t)) / 2| :=
                abs_add_le _ _
            _ = _ := by rw [abs_div, abs_div, abs_two]
      _ ≤ _ := by linarith
  nlinarith

/-- The second difference `G_s(M) = ψ(s - M)/2 + ψ(s + M)/2 - ψ(s)`, so `D(t,s) = t G_s(1/t)`. -/
noncomputable def Gs (s M : ℝ) : ℝ := psiP (s - M) / 2 + psiP (s + M) / 2 - psiP s

lemma Gs_abs_le (s M : ℝ) : |Gs s M| ≤ |M| := by
  unfold Gs
  have h1 := psiP_lip (s - M) s; have h2 := psiP_lip (s + M) s
  rw [show s - M - s = -M by ring, abs_neg] at h1
  rw [show s + M - s = M by ring] at h2
  rw [show psiP (s - M) / 2 + psiP (s + M) / 2 - psiP s
    = (psiP (s - M) - psiP s) / 2 + (psiP (s + M) - psiP s) / 2 by ring]
  calc _ ≤ |(psiP (s - M) - psiP s) / 2| + |(psiP (s + M) - psiP s) / 2| := abs_add_le _ _
    _ = |psiP (s - M) - psiP s| / 2 + |psiP (s + M) - psiP s| / 2 := by rw [abs_div, abs_div, abs_two]
    _ ≤ |M| := by linarith

lemma Gs_lip (s M M' : ℝ) : |Gs s M - Gs s M'| ≤ |M - M'| := by
  unfold Gs
  have h1 := psiP_lip (s - M) (s - M'); have h2 := psiP_lip (s + M) (s + M')
  rw [show s - M - (s - M') = -(M - M') by ring, abs_neg] at h1
  rw [show s + M - (s + M') = M - M' by ring] at h2
  rw [show psiP (s - M) / 2 + psiP (s + M) / 2 - psiP s - (psiP (s - M') / 2 + psiP (s + M') / 2 - psiP s)
    = (psiP (s - M) - psiP (s - M')) / 2 + (psiP (s + M) - psiP (s + M')) / 2 by ring]
  calc _ ≤ |(psiP (s - M) - psiP (s - M')) / 2| + |(psiP (s + M) - psiP (s + M')) / 2| := abs_add_le _ _
    _ = |psiP (s - M) - psiP (s - M')| / 2 + |psiP (s + M) - psiP (s + M')| / 2 := by
        rw [abs_div, abs_div, abs_two]
    _ ≤ |M - M'| := by linarith

/-- Variation in `t` (replaces Merdy's Lemma 2.2 (iv)): `|D(t,s) - D(t',s)| ≤ 2|t - t'|/t`. -/
theorem Dlat_lip_t {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (s : ℝ) :
    |HypT.Dlat t s - HypT.Dlat t' s| ≤ 2 * |t - t'| / t := by
  rw [Dlat_formula ht, Dlat_formula ht']
  change |t * Gs s (1 / t) - t' * Gs s (1 / t')| ≤ _
  rw [show t * Gs s (1 / t) - t' * Gs s (1 / t')
    = (t - t') * Gs s (1 / t) + t' * (Gs s (1 / t) - Gs s (1 / t')) by ring]
  have g1 := Gs_abs_le s (1 / t); have g2 := Gs_lip s (1 / t) (1 / t')
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / t)] at g1
  have e : t' * |1 / t - 1 / t'| = |t - t'| / t := by
    rw [show 1 / t - 1 / t' = (t' - t) / (t * t') by field_simp, abs_div,
      abs_of_pos (by positivity : 0 < t * t'), abs_sub_comm]
    field_simp
  calc _ ≤ |(t - t') * Gs s (1 / t)| + |t' * (Gs s (1 / t) - Gs s (1 / t'))| := abs_add_le _ _
    _ = |t - t'| * |Gs s (1 / t)| + t' * |Gs s (1 / t) - Gs s (1 / t')| := by
        rw [abs_mul, abs_mul, abs_of_pos ht']
    _ ≤ |t - t'| * (1 / t) + t' * |1 / t - 1 / t'| := by gcongr
    _ = 2 * |t - t'| / t := by rw [e]; ring

end MS
