module

public import Model.FiniteResidueMean
import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

/-!
# Chinese remainder factorization of finite residue means

Products of local weights factor after taking complete residue means over
pairwise coprime moduli. A local weight may depend on two residues when the
two complete samples are independent.
-/

open Finset

namespace MS

/-- The complete mean of a product on two coprime moduli. -/
theorem residueMean_mul_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (f : ZMod m → ℝ) (g : ZMod n → ℝ) :
    residueMean (m := m * n) (fun x => f (ZMod.cast x) * g (ZMod.cast x)) =
      residueMean f * residueMean g := by
  have hsum : (∑ x : ZMod (m * n), f (ZMod.cast x) * g (ZMod.cast x)) =
      (∑ x : ZMod m, f x) * (∑ y : ZMod n, g y) := by
    calc
      _ = ∑ xy : ZMod m × ZMod n, f xy.1 * g xy.2 := by
        refine Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv _ _ (fun x => ?_)
        change f (ZMod.cast x) * g (ZMod.cast x) =
          f (ZMod.cast x : ZMod m × ZMod n).1 * g (ZMod.cast x : ZMod m × ZMod n).2
        rw [Prod.fst_zmod_cast, Prod.snd_zmod_cast]
      _ = _ := by rw [Fintype.sum_prod_type, sum_mul]; simp only [mul_sum]
  unfold residueMean
  rw [hsum, Nat.cast_mul, mul_div_mul_comm]

/-- The binary Chinese remainder identity for local weights of two residues. -/
theorem residuePairMean_mul_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (f : ZMod m → ZMod m → ℝ) (g : ZMod n → ZMod n → ℝ) :
    residuePairMean (m := m * n)
        (fun x y => f (ZMod.cast x) (ZMod.cast y) * g (ZMod.cast x) (ZMod.cast y)) =
      residuePairMean f * residuePairMean g := by
  unfold residuePairMean
  simp_rw [residueMean_mul_crt h]
  exact residueMean_mul_crt h (fun r => residueMean (f r)) (fun r => residueMean (g r))

private lemma residueMean_const {m : ℕ} [NeZero m] (c : ℝ) :
    residueMean (fun _ : ZMod m => c) = c := by
  rw [residueMean, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

private lemma residuePairMean_const_right {m : ℕ} [NeZero m] (f : ZMod m → ℝ) :
    residuePairMean (fun x _ => f x) = residueMean f := by
  unfold residuePairMean
  simp only [residueMean_const]

private lemma zmodCast_natCast {m n : ℕ} (h : n ∣ m) (a : ℕ) :
    (ZMod.cast (a : ZMod m) : ZMod n) = (a : ZMod n) := by
  rw [← ZMod.castHom_apply (h := h), map_natCast]

private lemma zmodCast_trans {m n k : ℕ} [NeZero m] (hmn : n ∣ m) (hnk : k ∣ n)
    (x : ZMod m) : (ZMod.cast (ZMod.cast x : ZMod n) : ZMod k) = (ZMod.cast x : ZMod k) := by
  rw [← ZMod.natCast_zmod_val x, zmodCast_natCast hmn, zmodCast_natCast hnk,
    zmodCast_natCast (hnk.trans hmn)]

private theorem residuePairMean_prod_crt_aux {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    [∀ i, NeZero (m i)] (M : ℕ) [NeZero M] (hM : M = ∏ i ∈ s, m i)
    (hcop : (s : Set ι).Pairwise fun i j => (m i).Coprime (m j))
    (f : ∀ i, ZMod (m i) → ZMod (m i) → ℝ) :
    residuePairMean (m := M) (fun x y => ∏ i ∈ s, f i (ZMod.cast x) (ZMod.cast y)) =
      ∏ i ∈ s, residuePairMean (f i) := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty =>
    simp only [prod_empty, residuePairMean, residueMean_const]
  | @insert a s ha ih =>
    let P := ∏ i ∈ s, m i
    have hMP : M = m a * P := by simpa only [prod_insert ha] using hM
    clear hM
    subst M
    have : NeZero P := ⟨ne_of_gt (Finset.prod_pos fun i _ => NeZero.pos (m i))⟩
    have haP : (m a).Coprime P := Nat.coprime_prod_right_iff.mpr fun i hi =>
      hcop (by simp) (by simp [hi]) (by rintro rfl; exact ha hi)
    have hs : (s : Set ι).Pairwise fun i j => (m i).Coprime (m j) := by
      intro i hi j hj hij
      exact hcop (by simp [hi]) (by simp [hj]) hij
    let g (x y : ZMod P) := ∏ i ∈ s, f i (ZMod.cast x) (ZMod.cast y)
    have hsplit (x y : ZMod (m a * P)) :
        (∏ i ∈ insert a s, f i (ZMod.cast x) (ZMod.cast y)) =
          f a (ZMod.cast x) (ZMod.cast y) * g (ZMod.cast x) (ZMod.cast y) := by
      rw [prod_insert ha]
      congr 1
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hiP : m i ∣ P := Finset.dvd_prod_of_mem m hi
      rw [zmodCast_trans (dvd_mul_left _ _) hiP, zmodCast_trans (dvd_mul_left _ _) hiP]
    simp_rw [hsplit]
    rw [residuePairMean_mul_crt haP, ih P rfl hs, prod_insert ha]

/-- The complete pair mean of a finite product factors over pairwise coprime
positive moduli. -/
theorem residuePairMean_prod_crt {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    [∀ i, NeZero (m i)] [NeZero (∏ i ∈ s, m i)]
    (hcop : (s : Set ι).Pairwise fun i j => (m i).Coprime (m j))
    (f : ∀ i, ZMod (m i) → ZMod (m i) → ℝ) :
    residuePairMean (m := ∏ i ∈ s, m i) (fun x y => ∏ i ∈ s, f i (ZMod.cast x) (ZMod.cast y)) =
      ∏ i ∈ s, residuePairMean (f i) :=
  residuePairMean_prod_crt_aux s m _ rfl hcop f

/-- The complete mean of a finite product factors over pairwise coprime
positive moduli. -/
theorem residueMean_prod_crt {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    [∀ i, NeZero (m i)] [NeZero (∏ i ∈ s, m i)]
    (hcop : (s : Set ι).Pairwise fun i j => (m i).Coprime (m j))
    (f : ∀ i, ZMod (m i) → ℝ) :
    residueMean (m := ∏ i ∈ s, m i) (fun x => ∏ i ∈ s, f i (ZMod.cast x)) =
      ∏ i ∈ s, residueMean (f i) := by
  simpa only [residuePairMean_const_right] using
    residuePairMean_prod_crt s m hcop (fun i x _ => f i x)

/-- The finite pair identity needs positive moduli only at indices in the
product. The right-hand product ranges over the members of `s`. -/
theorem residuePairMean_prod_crt_on {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i)
    (hcop : (s : Set ι).Pairwise fun i j => (m i).Coprime (m j))
    (f : ∀ i, ZMod (m i) → ZMod (m i) → ℝ) :
    letI : NeZero (∏ i ∈ s, m i) := ⟨(Finset.prod_pos hm).ne'⟩
    letI : ∀ i : s, NeZero (m i) := fun i => ⟨(hm i i.property).ne'⟩
    residuePairMean (m := ∏ i ∈ s, m i) (fun x y => ∏ i ∈ s, f i (ZMod.cast x) (ZMod.cast y)) =
      ∏ i : s, residuePairMean (f i) := by
  have : NeZero (∏ i ∈ s, m i) := ⟨(Finset.prod_pos hm).ne'⟩
  have : ∀ i : s, NeZero (m i) := fun i => ⟨(hm i i.property).ne'⟩
  have hM : (∏ i ∈ s, m i) = ∏ i : s, m i := (Finset.prod_coe_sort _ _).symm
  have hcop' : ((Finset.univ : Finset s) : Set s).Pairwise fun i j => (m i).Coprime (m j) := by
    intro i _ j _ hij
    exact hcop i.property j.property (fun heq => hij (Subtype.ext heq))
  calc
    _ = residuePairMean (m := ∏ i ∈ s, m i)
        (fun x y => ∏ i : s, f i (ZMod.cast x) (ZMod.cast y)) := by
      congr 1
      funext x y
      exact (Finset.prod_coe_sort s (fun i => f i (ZMod.cast x) (ZMod.cast y))).symm
    _ = _ :=
      residuePairMean_prod_crt_aux (Finset.univ : Finset s) (fun i => m i) _ hM hcop'
        (fun i => f i)

/-- The finite single-residue identity with positivity required only at the
indices of the product. -/
theorem residueMean_prod_crt_on {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i)
    (hcop : (s : Set ι).Pairwise fun i j => (m i).Coprime (m j))
    (f : ∀ i, ZMod (m i) → ℝ) :
    letI : NeZero (∏ i ∈ s, m i) := ⟨(Finset.prod_pos hm).ne'⟩
    letI : ∀ i : s, NeZero (m i) := fun i => ⟨(hm i i.property).ne'⟩
    residueMean (m := ∏ i ∈ s, m i) (fun x => ∏ i ∈ s, f i (ZMod.cast x)) =
      ∏ i : s, residueMean (f i) := by
  simpa only [residuePairMean_const_right] using
    residuePairMean_prod_crt_on s m hm hcop (fun i x _ => f i x)

end MS
