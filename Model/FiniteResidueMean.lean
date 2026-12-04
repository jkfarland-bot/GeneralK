module

public import Model.Equi

@[expose] public section

/-!
# Finite interval sampling of residue means

An interval samples each residue with a discrepancy of at most one point.
For a nonnegative weight this bounds the error relative to the complete
residue mean, also for two independent intervals.
-/

open Finset

namespace MS

private lemma sum_Ioc_translate (f : ℕ → ℝ) (A N : ℕ) :
    (∑ n ∈ Ioc A (A + N), f n) = ∑ j ∈ Ioc 0 N, f (A + j) := by
  symm
  refine Finset.sum_bij (fun j _ => A + j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    simp only [mem_Ioc] at hj ⊢
    omega
  · intro i _ j _ hij
    omega
  · intro n hn
    simp only [mem_Ioc] at hn
    exact ⟨n - A, mem_Ioc.mpr (by omega), by omega⟩

variable {m : ℕ} [NeZero m]

/-- The mean over the complete set of residue classes modulo `m`. -/
noncomputable def residueMean (w : ZMod m → ℝ) : ℝ := (∑ r : ZMod m, w r) / m

/-- The residue mean sampled at the `N` integers in `(A, A + N]`. -/
noncomputable def intervalResidueMean (A N : ℕ) (w : ZMod m → ℝ) : ℝ :=
  (∑ n ∈ Ioc A (A + N), w (n : ZMod m)) / N

private lemma residueMean_nonneg (w : ZMod m → ℝ) (hw : ∀ r, 0 ≤ w r) :
    0 ≤ residueMean w :=
  div_nonneg (sum_nonneg fun r _ => hw r) (Nat.cast_nonneg _)

omit [NeZero m] in
private lemma intervalResidueMean_nonneg (A N : ℕ) (w : ZMod m → ℝ) (hw : ∀ r, 0 ≤ w r) :
    0 ≤ intervalResidueMean A N w :=
  div_nonneg (sum_nonneg fun n _ => hw n) (Nat.cast_nonneg _)

theorem residueMean_reindex (e : ZMod m ≃ ZMod m) (w : ZMod m → ℝ) :
    residueMean (fun r => w (e r)) = residueMean w := by
  unfold residueMean
  rw [e.sum_comp]

private def residueCount (N : ℕ) (r : ZMod m) : ℕ :=
  #((Ioc 0 N).filter fun (n : ℕ) => (n : ZMod m) = r)

private lemma residueCount_sub_le (N : ℕ) (r : ZMod m) :
    |(residueCount N r : ℝ) - N / m| ≤ 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hclass (n : ℕ) : (n : ZMod m) = r ↔ n ≡ r.val [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simpa only [residueCount, ← hclass] using count_class_bound hm r.val N

private lemma sum_by_residue (N : ℕ) (w : ZMod m → ℝ) :
    (∑ n ∈ Ioc 0 N, w (n : ZMod m)) = ∑ r : ZMod m, (residueCount N r : ℝ) * w r := by
  calc
    _ = ∑ r : ZMod m, ∑ n ∈ (Ioc 0 N).filter (fun (n : ℕ) => (n : ZMod m) = r), w (n : ZMod m) :=
      (Finset.sum_fiberwise _ _ _).symm
    _ = _ := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [show (∑ n ∈ (Ioc 0 N).filter (fun (n : ℕ) => (n : ZMod m) = r), w (n : ZMod m)) =
        ∑ _n ∈ (Ioc 0 N).filter (fun (n : ℕ) => (n : ZMod m) = r), w r from
          sum_congr rfl (fun n hn => congrArg w (mem_filter.mp hn).2)]
      rw [sum_const, nsmul_eq_mul]
      rfl

private lemma intervalResidueMean_zero_sub_le {N : ℕ} (hN : 0 < N)
    (w : ZMod m → ℝ) (hw : ∀ r, 0 ≤ w r) :
    |intervalResidueMean 0 N w - residueMean w| ≤ (m : ℝ) / N * residueMean w := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have herror : |(∑ n ∈ Ioc 0 N, w (n : ZMod m)) - (N / (m : ℝ)) * ∑ r, w r| ≤ ∑ r, w r := by
    have hsplit : (∑ n ∈ Ioc 0 N, w (n : ZMod m)) - (N / (m : ℝ)) * ∑ r, w r =
        ∑ r : ZMod m, ((residueCount N r : ℝ) - N / m) * w r := by
      simp only [sum_by_residue N w, mul_sum, sub_mul, sum_sub_distrib]
    rw [hsplit]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw r)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (residueCount_sub_le N r) (hw r)
  unfold intervalResidueMean residueMean
  rw [zero_add, show (∑ n ∈ Ioc 0 N, w (n : ZMod m)) / N - (∑ r, w r) / m =
    ((∑ n ∈ Ioc 0 N, w (n : ZMod m)) - (N / (m : ℝ)) * ∑ r, w r) / N by
      field_simp,
    abs_div, abs_of_pos hN']
  calc
    _ ≤ (∑ r : ZMod m, w r) / (N : ℝ) := div_le_div_of_nonneg_right herror hN'.le
    _ = _ := by field_simp

/-- The finite interval mean differs from the complete residue mean by at most
`m/N` times the complete mean. -/
theorem intervalResidueMean_sub_le (A : ℕ) {N : ℕ} (hN : 0 < N)
    (w : ZMod m → ℝ) (hw : ∀ r, 0 ≤ w r) :
    |intervalResidueMean A N w - residueMean w| ≤ (m : ℝ) / N * residueMean w := by
  let e : ZMod m ≃ ZMod m := Equiv.addLeft (A : ZMod m)
  have he (n : ℕ) : e (n : ZMod m) = (A + n : ℕ) := by
    simp [e, Nat.cast_add]
  have h := intervalResidueMean_zero_sub_le hN (fun r => w (e r)) (fun r => hw (e r))
  rw [residueMean_reindex e w] at h
  simpa only [intervalResidueMean, zero_add, he, sum_Ioc_translate] using h

/-- The iterated mean over two complete sets of residue classes modulo `m`. -/
noncomputable def residuePairMean (w : ZMod m → ZMod m → ℝ) : ℝ :=
  residueMean fun r => residueMean (w r)

/-- The mean sampled independently at the integers in the two intervals. -/
noncomputable def intervalResiduePairMean (A₁ N₁ A₂ N₂ : ℕ) (w : ZMod m → ZMod m → ℝ) : ℝ :=
  intervalResidueMean A₁ N₁ fun r => intervalResidueMean A₂ N₂ (w r)

private lemma residueMean_sub_le (u v w : ZMod m → ℝ) {c : ℝ}
    (h : ∀ r, |u r - v r| ≤ c * w r) :
    |residueMean u - residueMean v| ≤ c * residueMean w := by
  unfold residueMean
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
    ← mul_div_assoc, mul_sum]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => h r))
    (Nat.cast_nonneg _)

/-- Sampling two independent residue classes gives the sum of the two
one-variable relative errors and their product. -/
theorem intervalResiduePairMean_sub_le (A₁ A₂ : ℕ)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (w : ZMod m → ZMod m → ℝ) (hw : ∀ r s, 0 ≤ w r s) :
    |intervalResiduePairMean A₁ N₁ A₂ N₂ w - residuePairMean w| ≤
      ((m : ℝ) / N₁ + (m : ℝ) / N₂ + ((m : ℝ) / N₁) * ((m : ℝ) / N₂)) *
        residuePairMean w := by
  let u (r : ZMod m) := intervalResidueMean A₂ N₂ (w r)
  let v (r : ZMod m) := residueMean (w r)
  have houter := intervalResidueMean_sub_le A₁ hN₁ u
    (fun r => intervalResidueMean_nonneg A₂ N₂ (w r) (hw r))
  have hinner : |residueMean u - residueMean v| ≤ (m : ℝ) / N₂ * residueMean v :=
    residueMean_sub_le u v v fun r => intervalResidueMean_sub_le A₂ hN₂ (w r) (hw r)
  have hbound : residueMean u ≤ (1 + (m : ℝ) / N₂) * residueMean v := by
    linarith [(le_abs_self (residueMean u - residueMean v)).trans hinner]
  change |intervalResidueMean A₁ N₁ u - residueMean v| ≤ _
  rw [show intervalResidueMean A₁ N₁ u - residueMean v =
    (intervalResidueMean A₁ N₁ u - residueMean u) + (residueMean u - residueMean v) by ring]
  calc
    _ ≤ |intervalResidueMean A₁ N₁ u - residueMean u| + |residueMean u - residueMean v| :=
      abs_add_le _ _
    _ ≤ (m : ℝ) / N₁ * residueMean u + (m : ℝ) / N₂ * residueMean v :=
      add_le_add houter hinner
    _ ≤ (m : ℝ) / N₁ * ((1 + (m : ℝ) / N₂) * residueMean v) +
        (m : ℝ) / N₂ * residueMean v :=
      add_le_add (mul_le_mul_of_nonneg_left hbound (by positivity)) le_rfl
    _ = _ := by change _ = _ * residueMean v; ring

/-- Independent permutations of the residues preserve the complete pair mean. -/
theorem residuePairMean_reindex (e₁ e₂ : ZMod m ≃ ZMod m) (w : ZMod m → ZMod m → ℝ) :
    residuePairMean (fun r s => w (e₁ r) (e₂ s)) = residuePairMean w := by
  unfold residuePairMean
  simp_rw [residueMean_reindex e₂]
  exact residueMean_reindex e₁ (fun r => residueMean (w r))

/-- Even-gap sampling retains the same bound for each odd modulus. -/
theorem intervalEvenGapResiduePairMean_sub_le (hm : Odd m) (A₁ A₂ : ℕ)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (w : ZMod m → ZMod m → ℝ) (hw : ∀ r s, 0 ≤ w r s) :
    |intervalResiduePairMean A₁ N₁ A₂ N₂ (fun r s => w (2 * r) (2 * s)) - residuePairMean w| ≤
      ((m : ℝ) / N₁ + (m : ℝ) / N₂ + ((m : ℝ) / N₁) * ((m : ℝ) / N₂)) *
        residuePairMean w := by
  let e := (ZMod.unitOfCoprime 2 hm.coprime_two_left).mulLeft
  have he (r : ZMod m) : e r = 2 * r := by
    simp [e, Units.mulLeft, ZMod.coe_unitOfCoprime]
  have h := intervalResiduePairMean_sub_le A₁ A₂ hN₁ hN₂
    (fun r s => w (e r) (e s)) (fun r s => hw (e r) (e s))
  rw [residuePairMean_reindex e e w] at h
  simpa only [he] using h

end MS
