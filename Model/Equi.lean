module

public import Model.Masses

@[expose] public section

/-!
# Uniform residue distribution (Merdy, Prop. 4.1), general `k`

For `m ≥ 1`, `c` coprime to `m`, a dyadic block `(A, B]` with `B ≤ 2A + 1` and `0 ≤ δ ≤ 1/2`:
`|Σ_{A<n≤B} ([n ≡ c (m)] - [(n,m) = 1]/φ(m)) u(n)| ≤ C · A^{-δ} · Σ |e₂(d)| d^δ`,
with an absolute constant `C`, uniformly in `m` and `c`. Route: class counts, Abel summation,
the hyperbola method for `τ(n)/n`, and `u = (τ(n)/n) * e₂`.
-/

open Finset ArithmeticFunction Real
namespace MS

/-! ## Class counts -/

lemma count_class_bound {m : ℕ} (hm : 0 < m) (b N : ℕ) :
    |(#{n ∈ Ioc 0 N | n ≡ b [MOD m]} : ℝ) - N / m| ≤ 1 := by
  have hc := Nat.Ioc_filter_modEq_card (a := 0) (b := N) hm b
  set x : ℚ := ((N : ℚ) - b) / m
  set y : ℚ := (((0 : ℕ) : ℚ) - (b : ℚ)) / m
  have hxy : x - y = N / m := by simp only [x, y]; push_cast; ring
  have h1 := Int.floor_le x; have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y; have h4 := Int.lt_floor_add_one y
  have hpos : 0 ≤ ⌊x⌋ - ⌊y⌋ := by
    have : (⌊y⌋ : ℚ) < ⌊x⌋ + 1 := by
      have : y ≤ x := by rw [← sub_nonneg, hxy]; positivity
      linarith
    have : ⌊y⌋ < ⌊x⌋ + 1 := by exact_mod_cast this
    omega
  rw [max_eq_left hpos] at hc
  have k1 : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℚ) ≤ N / m + 1 := by push_cast; linarith
  have k2 : (N : ℚ) / m - 1 ≤ ((⌊x⌋ - ⌊y⌋ : ℤ) : ℚ) := by push_cast; linarith
  have r1 : (((⌊x⌋ - ⌊y⌋ : ℤ) : ℚ) : ℝ) ≤ (((N : ℚ) / m + 1 : ℚ) : ℝ) := Rat.cast_le.2 k1
  have r2 : (((N : ℚ) / m - 1 : ℚ) : ℝ) ≤ (((⌊x⌋ - ⌊y⌋ : ℤ) : ℚ) : ℝ) := Rat.cast_le.2 k2
  push_cast at r1 r2
  have e : (#{n ∈ Ioc 0 N | n ≡ b [MOD m]} : ℝ) = ((⌊x⌋ : ℝ) - ⌊y⌋) := by
    rw [show ((⌊x⌋ : ℝ) - ⌊y⌋) = ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) by push_cast; ring, ← hc, Int.cast_natCast]
  rw [e, abs_le]; constructor <;> linarith

/-- The reduced residues mod `m`. -/
def unitsMod (m : ℕ) : Finset ℕ := (range m).filter (fun b => b.Coprime m)

lemma card_unitsMod (m : ℕ) : #(unitsMod m) = Nat.totient m := by
  rw [Nat.totient_eq_card_coprime, unitsMod]
  congr 1; ext b; simp [Nat.coprime_comm]

lemma coprime_mod_iff {n m : ℕ} : (n % m).Coprime m ↔ n.Coprime m := by
  unfold Nat.Coprime; rw [← Nat.gcd_rec, Nat.gcd_comm]

lemma coprime_count_eq {m : ℕ} (hm : 0 < m) (N : ℕ) :
    #{n ∈ Ioc 0 N | n.Coprime m} = ∑ b ∈ unitsMod m, #{n ∈ Ioc 0 N | n ≡ b [MOD m]} := by
  rw [card_eq_sum_card_fiberwise (f := fun n => n % m) (t := unitsMod m)]
  · refine sum_congr rfl fun b hb => ?_
    simp only [unitsMod, mem_filter, mem_range] at hb
    congr 1; ext n
    simp only [mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hb.1]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, coprime_mod_iff.1 (h2 ▸ hb.2)⟩, h2⟩
  · intro n hn
    show n % m ∈ unitsMod m
    rw [unitsMod, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt n hm, coprime_mod_iff.2 (Finset.mem_filter.1 hn).2⟩

/-- The class count minus the unit-averaged count is at most 2 in absolute value. -/
lemma class_minus_avg {m : ℕ} (hm : 0 < m) (b N : ℕ) :
    |(#{n ∈ Ioc 0 N | n ≡ b [MOD m]} : ℝ) - #{n ∈ Ioc 0 N | n.Coprime m} / Nat.totient m| ≤ 2 := by
  have hφ : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.2 hm
  have h1 := count_class_bound hm b N
  have h2 : |(#{n ∈ Ioc 0 N | n.Coprime m} : ℝ) / Nat.totient m - N / m| ≤ 1 := by
    rw [coprime_count_eq hm, ← card_unitsMod, Nat.cast_sum]
    have hU : (0 : ℝ) < #(unitsMod m) := by rw [card_unitsMod]; exact hφ
    rw [show (∑ x ∈ unitsMod m, (#{n ∈ Ioc 0 N | n ≡ x [MOD m]} : ℝ)) / #(unitsMod m) - N / m
      = (∑ x ∈ unitsMod m, ((#{n ∈ Ioc 0 N | n ≡ x [MOD m]} : ℝ) - N / m)) / #(unitsMod m) by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; field_simp]
    rw [abs_div, abs_of_pos hU, div_le_one hU]
    calc _ ≤ ∑ x ∈ unitsMod m, |(#{n ∈ Ioc 0 N | n ≡ x [MOD m]} : ℝ) - N / m| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ unitsMod m, (1 : ℝ) := sum_le_sum fun x _ => count_class_bound hm x N
      _ = _ := by simp
  calc _ = |((#{n ∈ Ioc 0 N | n ≡ b [MOD m]} : ℝ) - N / m)
          - ((#{n ∈ Ioc 0 N | n.Coprime m} : ℝ) / Nat.totient m - N / m)| := by ring_nf
    _ ≤ _ := by linarith [abs_sub _ _ |>.trans (add_le_add h1 h2)]

/-- **Abel summation bound.** If all partial sums of `a` are at most `C` and `f ≥ 0` decreases on
`n ≥ 1`, then `|Σ_{X₁<n≤X₂} a(n) f(n)| ≤ 2C f(X₁+1)`. -/
lemma abel_bound (a f : ℕ → ℝ) {C : ℝ} (hA : ∀ n, |∑ k ∈ Ioc 0 n, a k| ≤ C) (hf0 : ∀ n, 0 ≤ f n)
    (hf : ∀ n, 1 ≤ n → f (n + 1) ≤ f n) (X1 X2 : ℕ) :
    |∑ n ∈ Ioc X1 X2, a n * f n| ≤ 2 * C * f (X1 + 1) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hA 0)
  set A : ℕ → ℝ := fun n => ∑ k ∈ Ioc 0 n, a k with hAdef
  have hdiff : ∀ n, |A n - A X1| ≤ 2 * C := fun n => by
    have := abs_sub (A n) (A X1); have := hA n; have := hA X1; simp only [A] at *; linarith
  have hAs : ∀ n, A (n + 1) = A n + a (n + 1) := fun n => by
    simp only [A]; rw [sum_Ioc_succ_top (Nat.zero_le n)]
  have claim : ∀ N, 1 ≤ N → |∑ n ∈ Ioc X1 (X1 + N), a n * f n - (A (X1 + N) - A X1) * f (X1 + N)|
      ≤ 2 * C * (f (X1 + 1) - f (X1 + N)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      rw [show X1 + 1 = X1 + 1 from rfl, sum_Ioc_succ_top (le_refl X1), Ioc_self, sum_empty, hAs]
      simp
    | succ N hN ih =>
      rw [show X1 + (N + 1) = (X1 + N) + 1 by ring, sum_Ioc_succ_top (by omega), hAs]
      have hmono : f (X1 + N + 1) ≤ f (X1 + N) := hf _ (by omega)
      have key : ∑ n ∈ Ioc X1 (X1 + N), a n * f n + a (X1 + N + 1) * f (X1 + N + 1)
          - (A (X1 + N) + a (X1 + N + 1) - A X1) * f (X1 + N + 1)
          = (∑ n ∈ Ioc X1 (X1 + N), a n * f n - (A (X1 + N) - A X1) * f (X1 + N))
            + (A (X1 + N) - A X1) * (f (X1 + N) - f (X1 + N + 1)) := by ring
      rw [key]
      calc _ ≤ |∑ n ∈ Ioc X1 (X1 + N), a n * f n - (A (X1 + N) - A X1) * f (X1 + N)|
            + |(A (X1 + N) - A X1) * (f (X1 + N) - f (X1 + N + 1))| := abs_add_le _ _
        _ ≤ 2 * C * (f (X1 + 1) - f (X1 + N)) + 2 * C * (f (X1 + N) - f (X1 + N + 1)) := by
            gcongr
            rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ f (X1 + N) - f (X1 + N + 1))]
            exact mul_le_mul_of_nonneg_right (hdiff _) (by linarith)
        _ = _ := by ring
  rcases le_or_gt X2 X1 with h | h
  · rw [Ioc_eq_empty (by omega), sum_empty, abs_zero]
    exact mul_nonneg (by linarith) (hf0 _)
  obtain ⟨N, rfl⟩ : ∃ N, X2 = X1 + N := ⟨X2 - X1, by omega⟩
  have c := claim N (by omega)
  have d := hdiff (X1 + N)
  calc _ ≤ |∑ n ∈ Ioc X1 (X1 + N), a n * f n - (A (X1 + N) - A X1) * f (X1 + N)|
        + |(A (X1 + N) - A X1) * f (X1 + N)| := by
          have := abs_add_le (∑ n ∈ Ioc X1 (X1 + N), a n * f n - (A (X1 + N) - A X1) * f (X1 + N))
            ((A (X1 + N) - A X1) * f (X1 + N))
          simpa using this
    _ ≤ 2 * C * (f (X1 + 1) - f (X1 + N)) + 2 * C * f (X1 + N) := by
        gcongr
        rw [abs_mul, abs_of_nonneg (hf0 _)]
        exact mul_le_mul_of_nonneg_right d (hf0 _)
    _ = _ := by ring

/-- The class indicator minus the unit-averaged indicator. -/
noncomputable def wcls (m b : ℕ) (n : ℕ) : ℝ :=
  (if n ≡ b [MOD m] then 1 else 0) - (if n.Coprime m then 1 else 0) / Nat.totient m

lemma partial_wcls {m : ℕ} (hm : 0 < m) (b N : ℕ) : |∑ k ∈ Ioc 0 N, wcls m b k| ≤ 2 := by
  simp only [wcls, sum_sub_distrib, ← sum_div, sum_boole]
  exact class_minus_avg hm b N

/-- One class against the unit average, weighted by `1/e`: error at most `4/(X₁+1)`. -/
lemma class_harm_bound {m : ℕ} (hm : 0 < m) (b X1 X2 : ℕ) :
    |∑ e ∈ Ioc X1 X2, wcls m b e * (e : ℝ)⁻¹| ≤ 4 / (X1 + 1) := by
  have := abel_bound (wcls m b) (fun n => (n : ℝ)⁻¹) (partial_wcls hm b)
    (fun n => by positivity) (fun n hn => by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      push_cast; exact inv_anti₀ this (by linarith)) X1 X2
  calc _ ≤ 2 * 2 * ((X1 + 1 : ℕ) : ℝ)⁻¹ := this
    _ = 4 / (X1 + 1) := by push_cast; ring

/-! ## Multiplying the class by a unit -/

lemma exists_class_mul {m d c : ℕ} (hm : 0 < m) (hd : d.Coprime m) :
    ∃ b : ℕ, ∀ e : ℕ, d * e ≡ c [MOD m] ↔ e ≡ b [MOD m] := by
  haveI : NeZero m := ⟨hm.ne'⟩
  set u := ZMod.unitOfCoprime d hd
  refine ⟨(((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (c : ZMod m)).val, fun e => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
    Nat.cast_mul, show (d : ZMod m) = (u : ZMod m) from (ZMod.coe_unitOfCoprime d hd).symm,
    Units.eq_inv_mul_iff_mul_eq]

lemma wcls_mul_coprime {m c d : ℕ} (hm : 0 < m) (hd : d.Coprime m) :
    ∃ b : ℕ, ∀ e : ℕ, wcls m c (d * e) = wcls m b e := by
  obtain ⟨b, hb⟩ := exists_class_mul (c := c) hm hd
  refine ⟨b, fun e => ?_⟩
  have hcop : (d * e).Coprime m ↔ e.Coprime m :=
    ⟨fun h => Nat.Coprime.coprime_mul_left h, fun h => Nat.Coprime.mul_left hd h⟩
  simp only [wcls]
  rw [if_congr (hb e) rfl rfl, if_congr hcop rfl rfl]

lemma wcls_mul_not_coprime {m c d : ℕ} (hc : c.Coprime m) (hd : ¬ d.Coprime m) (e : ℕ) :
    wcls m c (d * e) = 0 := by
  have h1 : ¬ d * e ≡ c [MOD m] := by
    intro h
    have := h.gcd_eq
    exact hd (Nat.Coprime.coprime_mul_right (show Nat.Coprime (d * e) m from this.trans hc))
  have h2 : ¬ (d * e).Coprime m := fun h => hd (Nat.Coprime.coprime_mul_right h)
  simp [wcls, h1, h2]

lemma abs_wcls_le (m b n : ℕ) : |wcls m b n| ≤ 1 := by
  unfold wcls
  have hφ : (0 : ℝ) ≤ Nat.totient m := by positivity
  rcases Nat.eq_zero_or_pos (Nat.totient m) with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, div_zero, sub_zero]; split_ifs <;> norm_num
  have hφ1 : (1 : ℝ) ≤ Nat.totient m := by exact_mod_cast hpos
  have : (0 : ℝ) ≤ (if n.Coprime m then 1 else 0) / Nat.totient m := by split_ifs <;> positivity
  have : (if n.Coprime m then (1 : ℝ) else 0) / Nat.totient m ≤ 1 := by
    rw [div_le_one (by linarith)]; split_ifs <;> linarith
  rw [abs_le]; constructor <;> split_ifs at * <;> linarith

/-! ## The hyperbola method for `τ(n)/n` in a class -/

/-- The region `A < d e ≤ B`. -/
def Rg (A B : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc 0 B ×ˢ Ioc 0 B).filter (fun x => A < x.1 * x.2 ∧ x.1 * x.2 ≤ B)

lemma sum_Ioc_mul_region (w : ℕ → ℝ) (f g : ArithmeticFunction ℝ) (A B : ℕ) :
    ∑ n ∈ Ioc A B, w n * (f * g) n = ∑ x ∈ Rg A B, w (x.1 * x.2) * (f x.1 * g x.2) := by
  simp only [ArithmeticFunction.mul_apply, mul_sum]
  have hdisj : (↑(Ioc A B) : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro n _ n' _ hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    rw [← (Nat.mem_divisorsAntidiagonal.1 hx).1, (Nat.mem_divisorsAntidiagonal.1 hx').1]
  rw [show (∑ n ∈ Ioc A B, ∑ x ∈ n.divisorsAntidiagonal, w n * (f x.1 * g x.2))
      = ∑ n ∈ Ioc A B, ∑ x ∈ n.divisorsAntidiagonal, w (x.1 * x.2) * (f x.1 * g x.2) from
    sum_congr rfl fun n _ => sum_congr rfl fun x hx => by
      rw [(Nat.mem_divisorsAntidiagonal.1 hx).1]]
  rw [← sum_biUnion hdisj]
  congr 1
  ext ⟨d, m⟩
  simp only [Rg, mem_biUnion, mem_Ioc, Nat.mem_divisorsAntidiagonal, mem_filter, mem_product]
  constructor
  · rintro ⟨n, ⟨h1, h2⟩, h3, h4⟩
    subst h3
    have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul h4)
    have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul h4)
    exact ⟨⟨⟨hd, le_trans (Nat.le_mul_of_pos_right d hm) h2⟩,
      ⟨hm, le_trans (Nat.le_mul_of_pos_left m hd) h2⟩⟩, h1, h2⟩
  · rintro ⟨⟨⟨hd, -⟩, ⟨hm, -⟩⟩, h1, h2⟩
    exact ⟨d * m, ⟨h1, h2⟩, rfl, (Nat.mul_pos hd hm).ne'⟩

lemma sum_Rg_iter (F : ℕ × ℕ → ℝ) {A B S T : ℕ} (hS : S ≤ B) :
    ∑ x ∈ (Rg A B).filter (fun x => x.1 ≤ S ∧ x.2 ≤ T), F x
      = ∑ d ∈ Ioc 0 S, ∑ e ∈ Ioc (A / d) (min (B / d) T), F (d, e) := by
  rw [Rg, filter_filter, sum_filter, sum_product,
    ← sum_Ioc_consecutive _ (Nat.zero_le S) hS]
  rw [show ∑ d ∈ Ioc S B, ∑ e ∈ Ioc 0 B, (if (A < (d, e).1 * (d, e).2 ∧ (d, e).1 * (d, e).2 ≤ B) ∧
      (d, e).1 ≤ S ∧ (d, e).2 ≤ T then F (d, e) else 0) = 0 from
    sum_eq_zero fun d hd => sum_eq_zero fun e _ => if_neg (by
      have := (mem_Ioc.1 hd).1; simp only; omega), add_zero]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Ioc.1 hd).1
  have hdS : d ≤ S := (mem_Ioc.1 hd).2
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [mem_filter, mem_Ioc, le_min_iff]
  rw [Nat.div_lt_iff_lt_mul hd0, Nat.le_div_iff_mul_le hd0, mul_comm e d]
  constructor
  · rintro ⟨-, ⟨h1, h2⟩, -, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with rfl | h
      · simp at h1
      · exact h
    exact ⟨⟨he, le_trans (Nat.le_mul_of_pos_left e hd0) h2⟩, ⟨h1, h2⟩, hdS, h3⟩

/-- **Hyperbola identity** for a symmetric summand. -/
lemma hyperbola (F : ℕ × ℕ → ℝ) (hF : ∀ d e, F (d, e) = F (e, d)) (A B : ℕ) :
    ∑ x ∈ Rg A B, F x
      = 2 * ∑ x ∈ (Rg A B).filter (fun x => x.1 ≤ Nat.sqrt B ∧ x.2 ≤ B), F x
        - ∑ x ∈ (Rg A B).filter (fun x => x.1 ≤ Nat.sqrt B ∧ x.2 ≤ Nat.sqrt B), F x := by
  set S := Nat.sqrt B
  have hsq : B < (S + 1) * (S + 1) := Nat.lt_succ_sqrt B
  have e1 : (Rg A B).filter (fun x => x.1 ≤ S ∧ x.2 ≤ B) = (Rg A B).filter (fun x => x.1 ≤ S) := by
    ext x; simp only [Rg, mem_filter, mem_product, mem_Ioc]; constructor
    · rintro ⟨h, h1, -⟩; exact ⟨h, h1⟩
    · rintro ⟨h, h1⟩; exact ⟨h, h1, h.1.2.2⟩
  have hsymm : ∑ x ∈ (Rg A B).filter (fun x => x.2 ≤ S), F x
      = ∑ x ∈ (Rg A B).filter (fun x => x.1 ≤ S), F x := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro x hx
      simp only [Rg, mem_filter, mem_product, mem_Ioc, Prod.fst_swap,
        Prod.snd_swap] at hx ⊢
      exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, by rw [mul_comm]; exact hx.1.2.1, by rw [mul_comm]; exact hx.1.2.2⟩, hx.2⟩
    · intro x hx
      simp only [Rg, mem_filter, mem_product, mem_Ioc, Prod.fst_swap,
        Prod.snd_swap] at hx ⊢
      exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, by rw [mul_comm]; exact hx.1.2.1, by rw [mul_comm]; exact hx.1.2.2⟩, hx.2⟩
    · intro x _; exact hF x.2 x.1 ▸ rfl
  have hnot : (Rg A B).filter (fun x => ¬ x.1 ≤ S) = ((Rg A B).filter (fun x => x.2 ≤ S)).filter
      (fun x => ¬ x.1 ≤ S) := by
    ext x; simp only [Rg, mem_filter, mem_product, mem_Ioc]; constructor
    · rintro ⟨h, h1⟩
      refine ⟨⟨h, ?_⟩, h1⟩
      by_contra h2
      have : (S + 1) * (S + 1) ≤ x.1 * x.2 := Nat.mul_le_mul (by omega) (by omega)
      omega
    · rintro ⟨⟨h, -⟩, h1⟩; exact ⟨h, h1⟩
  have hsplit := sum_filter_add_sum_filter_not (Rg A B) (fun x => x.1 ≤ S) F
  have hsplit2 := sum_filter_add_sum_filter_not ((Rg A B).filter (fun x => x.2 ≤ S)) (fun x => x.1 ≤ S) F
  rw [hnot] at hsplit
  rw [filter_filter] at hsplit2
  rw [e1, show (Rg A B).filter (fun x => x.1 ≤ S ∧ x.2 ≤ S)
      = (Rg A B).filter (fun x => x.2 ≤ S ∧ x.1 ≤ S) by
    ext x; simp only [mem_filter]; tauto]
  linarith

/-- **Divisor function in a class.** For `c` coprime to `m` and `A ≥ 1`,
`|Σ_{A<n≤B} ([n ≡ c] - [(n,m)=1]/φ(m)) τ(n)/n| ≤ 12 √B / A`. -/
theorem tau_class_bound {m c : ℕ} (hm : 0 < m) (hc : c.Coprime m) {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    |∑ n ∈ Ioc A B, wcls m c n * (sζ * sζ) n| ≤ 12 * Nat.sqrt B / A := by
  rw [sum_Ioc_mul_region]
  set F : ℕ × ℕ → ℝ := fun x => wcls m c (x.1 * x.2) * (sζ x.1 * sζ x.2) with hFdef
  rw [show (∑ x ∈ Rg A B, wcls m c (x.1 * x.2) * (sζ x.1 * sζ x.2)) = ∑ x ∈ Rg A B, F x from rfl,
    hyperbola F (fun d e => by simp only [F]; rw [mul_comm d e, mul_comm (sζ d)]) A B]
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  -- one `d`
  have hd_bound : ∀ d ∈ Ioc 0 (Nat.sqrt B), ∀ X2 : ℕ,
      |∑ e ∈ Ioc (A / d) X2, F (d, e)| ≤ 4 / A := by
    intro d hd X2
    have hd0 : 0 < d := (mem_Ioc.1 hd).1
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
    by_cases hcop : d.Coprime m
    · obtain ⟨b, hb⟩ := wcls_mul_coprime (c := c) hm hcop
      have : ∑ e ∈ Ioc (A / d) X2, F (d, e) = (d : ℝ)⁻¹ * ∑ e ∈ Ioc (A / d) X2, wcls m b e * (e : ℝ)⁻¹ := by
        rw [mul_sum]
        refine sum_congr rfl fun e he => ?_
        simp only [F, hb, sζ_apply hd0, sζ_apply (Nat.lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.1 he).1)]
        ring
      rw [this, abs_mul, abs_of_pos (inv_pos.2 hdr)]
      have h1 := class_harm_bound hm b (A / d) X2
      have h2 : (A : ℝ) < ((A / d : ℕ) + 1) * d := by
        have := Nat.lt_div_mul_add (a := A) hd0
        exact_mod_cast (show A < (A / d + 1) * d by nlinarith)
      calc (d : ℝ)⁻¹ * |∑ e ∈ Ioc (A / d) X2, wcls m b e * (e : ℝ)⁻¹|
          ≤ (d : ℝ)⁻¹ * (4 / ((A / d : ℕ) + 1)) := by gcongr
        _ ≤ 4 / A := by
          rw [inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hAr]
          nlinarith
    · rw [sum_eq_zero fun e _ => by simp only [F, wcls_mul_not_coprime hc hcop, zero_mul], abs_zero]
      positivity
  have hiter : ∀ T : ℕ, |∑ x ∈ (Rg A B).filter (fun x => x.1 ≤ Nat.sqrt B ∧ x.2 ≤ T), F x|
      ≤ Nat.sqrt B * (4 / A) := by
    intro T
    rw [sum_Rg_iter F (Nat.sqrt_le_self B)]
    calc _ ≤ ∑ d ∈ Ioc 0 (Nat.sqrt B), |∑ e ∈ Ioc (A / d) (min (B / d) T), F (d, e)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Ioc 0 (Nat.sqrt B), 4 / (A : ℝ) := sum_le_sum fun d hd => hd_bound d hd _
      _ = _ := by simp
  have h1 := hiter B
  have h2 := hiter (Nat.sqrt B)
  calc _ ≤ 2 * |∑ x ∈ (Rg A B).filter (fun x => x.1 ≤ Nat.sqrt B ∧ x.2 ≤ B), F x|
        + |∑ x ∈ (Rg A B).filter (fun x => x.1 ≤ Nat.sqrt B ∧ x.2 ≤ Nat.sqrt B), F x| := by
          have := abs_sub (2 * ∑ x ∈ (Rg A B).filter (fun x => x.1 ≤ Nat.sqrt B ∧ x.2 ≤ B), F x)
            (∑ x ∈ (Rg A B).filter (fun x => x.1 ≤ Nat.sqrt B ∧ x.2 ≤ Nat.sqrt B), F x)
          rw [abs_mul, abs_two] at this; exact this
    _ ≤ 2 * (Nat.sqrt B * (4 / A)) + Nat.sqrt B * (4 / A) := by gcongr
    _ = 12 * Nat.sqrt B / A := by ring

lemma wcls_mul_coprime' {m c d : ℕ} (hm : 0 < m) (hc : c.Coprime m) (hd : d.Coprime m) :
    ∃ b : ℕ, b.Coprime m ∧ ∀ e : ℕ, wcls m c (d * e) = wcls m b e := by
  obtain ⟨b, hb⟩ := exists_class_mul (c := c) hm hd
  have hbc : b.Coprime m := by
    have h := ((hb b).2 rfl).gcd_eq
    exact Nat.Coprime.coprime_mul_left (show Nat.Coprime (d * b) m from h.trans hc)
  refine ⟨b, hbc, fun e => ?_⟩
  have hcop : (d * e).Coprime m ↔ e.Coprime m :=
    ⟨fun h => Nat.Coprime.coprime_mul_left h, fun h => Nat.Coprime.mul_left hd h⟩
  simp only [wcls]
  rw [if_congr (hb e) rfl rfl, if_congr hcop rfl rfl]

/-- One outer variable `d` of the convolution `(τ/n) * e`: the inner class sum is
`≤ 48 (d/A)^δ`. -/
lemma inner_class_bound {m c : ℕ} (hm : 0 < m) (hc : c.Coprime m) {A B : ℕ} (hA : 1 ≤ A)
    (hAB : B ≤ 2 * A + 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) {d : ℕ} (hd0 : 0 < d) :
    |∑ e ∈ Ioc (A / d) (B / d), wcls m c (d * e) * (sζ * sζ) e| ≤ 48 * ((d : ℝ) / A) ^ δ := by
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  by_cases hcop : d.Coprime m
  swap
  · rw [sum_eq_zero fun e _ => by rw [wcls_mul_not_coprime hc hcop, zero_mul], abs_zero]
    positivity
  obtain ⟨b, hb, hbe⟩ := wcls_mul_coprime' hm hc hcop
  simp only [hbe]
  rcases le_or_gt d A with hdA | hdA
  · -- `d ≤ A`: the hyperbola bound
    have ha1 : 1 ≤ A / d := (Nat.one_le_div_iff hd0).2 hdA
    have h := tau_class_bound hm hb ha1 (B / d)
    set a := A / d with ha
    set s := Nat.sqrt (B / d) with hs
    have har : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have h2ad : (A : ℝ) ≤ 2 * a * d := by
      have := Nat.lt_div_mul_add (a := A) hd0
      have : A ≤ 2 * a * d := by nlinarith
      exact_mod_cast this
    have hssd : (s : ℝ) * s * d ≤ 3 * A := by
      have h1 : s * s ≤ B / d := Nat.sqrt_le' (B / d) |>.trans' (by rw [pow_two])
      have h2 : B / d * d ≤ B := Nat.div_mul_le_self B d
      have : s * s * d ≤ 3 * A := by nlinarith
      exact_mod_cast this
    have hs0 : (0 : ℝ) ≤ s := by positivity
    have hq : (s : ℝ) * d / (2 * A) ≤ Real.sqrt (d / A) := by
      apply Real.le_sqrt_of_sq_le
      rw [div_pow, div_le_div_iff₀ (by positivity) hAr]
      calc ((s : ℝ) * d) ^ 2 * A = d * A * ((s : ℝ) * s * d) := by ring
        _ ≤ d * A * (3 * A) := by gcongr
        _ ≤ d * (2 * A) ^ 2 := by nlinarith
    have hstep : 12 * (s : ℝ) / a ≤ 48 * ((s : ℝ) * d / (2 * A)) := by
      rw [show 48 * ((s : ℝ) * d / (2 * A)) = 24 * s * d / A by field_simp; ring,
        div_le_div_iff₀ (by linarith) hAr]
      nlinarith [mul_le_mul_of_nonneg_left h2ad hs0]
    have hrp : Real.sqrt (d / A) ≤ ((d : ℝ) / A) ^ δ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
        ((div_le_one hAr).2 (by exact_mod_cast hdA)) hδ
    calc _ ≤ 12 * (s : ℝ) / a := h
      _ ≤ 48 * ((s : ℝ) * d / (2 * A)) := hstep
      _ ≤ 48 * ((d : ℝ) / A) ^ δ := by nlinarith
  · -- `d > A`: a trivial bound on at most two terms
    have hA0 : A / d = 0 := Nat.div_eq_of_lt hdA
    have hN : B / d ≤ 2 := by
      rw [Nat.div_le_iff_le_mul_add_pred hd0]; omega
    rw [hA0]
    have hT : ∑ e ∈ Ioc 0 (B / d), (sζ * sζ) e ≤ 3 := by
      have h1 := sζpow_partial 2 (B / d)
      rw [pow_two] at h1
      have hl : Real.log (B / d : ℕ) ≤ Real.log 2 := by
        interval_cases (B / d) <;> simp <;> exact Real.log_nonneg (by norm_num)
      have hl0 : 0 ≤ Real.log (B / d : ℕ) := Real.log_natCast_nonneg _
      have := Real.log_two_lt_d9
      nlinarith
    have hone : (1 : ℝ) ≤ ((d : ℝ) / A) ^ δ :=
      Real.one_le_rpow ((one_le_div hAr).2 (by exact_mod_cast hdA.le)) hδ0
    calc _ ≤ ∑ e ∈ Ioc 0 (B / d), |wcls m b e * (sζ * sζ) e| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ Ioc 0 (B / d), (sζ * sζ) e := by
          refine sum_le_sum fun e _ => ?_
          have h0 : 0 ≤ (sζ * sζ) e := by simpa [pow_two] using sζpow_nonneg 2 e
          rw [abs_mul, abs_of_nonneg h0]
          exact mul_le_of_le_one_left h0 (abs_wcls_le m b e)
      _ ≤ 3 := hT
      _ ≤ 48 * ((d : ℝ) / A) ^ δ := by linarith

/-- **Merdy, Prop. 4.1 (convolution form).** For any `e` with `Σ |e(d)| d^δ < ∞`,
`|Σ_{A<n≤B} wcls_{m,c}(n) ((τ/n) * e)(n)| ≤ 48 A^{-δ} Σ |e(d)| d^δ`, uniformly in `m` and `c`. -/
theorem class_conv_bound (e : ArithmeticFunction ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (he : Summable fun d : ℕ => |e d| * (d : ℝ) ^ δ) {m c : ℕ} (hm : 0 < m) (hc : c.Coprime m)
    {A B : ℕ} (hA : 1 ≤ A) (hAB : B ≤ 2 * A + 1) :
    |∑ n ∈ Ioc A B, wcls m c n * ((sζ * sζ) * e) n|
      ≤ 48 * (A : ℝ) ^ (-δ) * ∑' d, |e d| * (d : ℝ) ^ δ := by
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  rw [mul_comm (sζ * sζ) e, sum_Ioc_mul_region]
  have hfull : (Rg A B).filter (fun x => x.1 ≤ B ∧ x.2 ≤ B) = Rg A B :=
    filter_true_of_mem fun x hx => by
      simp only [Rg, mem_filter, mem_product, mem_Ioc] at hx; exact ⟨hx.1.1.2, hx.1.2.2⟩
  rw [← hfull, sum_Rg_iter (fun x => wcls m c (x.1 * x.2) * (e x.1 * (sζ * sζ) x.2)) le_rfl]
  have hterm : ∀ d ∈ Ioc 0 B, |∑ x ∈ Ioc (A / d) (min (B / d) B),
      wcls m c (d * x) * (e d * (sζ * sζ) x)| ≤ 48 * (A : ℝ) ^ (-δ) * (|e d| * (d : ℝ) ^ δ) := by
    intro d hd
    have hd0 : 0 < d := (mem_Ioc.1 hd).1
    rw [min_eq_left (Nat.div_le_self B d)]
    rw [show (∑ x ∈ Ioc (A / d) (B / d), wcls m c (d * x) * (e d * (sζ * sζ) x))
        = e d * ∑ x ∈ Ioc (A / d) (B / d), wcls m c (d * x) * (sζ * sζ) x by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, abs_mul]
    have h := inner_class_bound hm hc hA hAB hδ0 hδ hd0
    rw [Real.div_rpow (by positivity) hAr.le, div_eq_mul_inv, ← Real.rpow_neg hAr.le] at h
    calc |e d| * |∑ x ∈ Ioc (A / d) (B / d), wcls m c (d * x) * (sζ * sζ) x|
        ≤ |e d| * (48 * ((d : ℝ) ^ δ * (A : ℝ) ^ (-δ))) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ d ∈ Ioc 0 B, |∑ x ∈ Ioc (A / d) (min (B / d) B),
        wcls m c (d * x) * (e d * (sζ * sζ) x)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Ioc 0 B, 48 * (A : ℝ) ^ (-δ) * (|e d| * (d : ℝ) ^ δ) := sum_le_sum hterm
    _ = 48 * (A : ℝ) ^ (-δ) * ∑ d ∈ Ioc 0 B, |e d| * (d : ℝ) ^ δ := by rw [mul_sum]
    _ ≤ _ := by
      gcongr
      exact he.sum_le_tsum _ (fun i _ => by positivity)

/-- **Merdy, Prop. 4.1 (general `k`).** Uniform distribution of the weight `u` (here `ga k`) over
reduced classes mod `m`: for `c` coprime to `m`, a dyadic block `(A, B]` and `0 ≤ δ < 1/2`,
`|Σ_{A<n≤B} ([n ≡ c] - [(n,m)=1]/φ(m)) u(n)| ≤ 48 A^{-δ} Σ |e₂(d)| d^δ`. -/
theorem prop41 {k : ℤ} (hk : k ≠ 0) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) {m c : ℕ}
    (hm : 0 < m) (hc : c.Coprime m) {A B : ℕ} (hA : 1 ≤ A) (hAB : B ≤ 2 * A + 1) :
    |∑ n ∈ Ioc A B, wcls m c n * ga k n|
      ≤ 48 * (A : ℝ) ^ (-δ) * ∑' d, |e2 (fun p => HypT.u p) (6 * k.natAbs) d| * (d : ℝ) ^ δ := by
  simp only [ga_eq, pow_two]
  exact class_conv_bound _ hδ0 hδ.le (summable_e2_u hk hδ0 hδ) hm hc hA hAB

end MS
