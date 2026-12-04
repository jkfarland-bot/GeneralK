module

public import Model.UnequalGapPhase
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units

import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The finite distribution of inverse CRT phases

For coprime `n` and `g`, units modulo `n * g` split into units modulo the two
factors. Reducing a unit modulo `n`, inverting it, and multiplying by a fixed
unit visits each unit modulo `n` exactly `φ(g)` times.
-/

namespace MS

/-- The reduced phase obtained by reducing a unit, inverting it, and multiplying
by the reduced numerator `a`. -/
def inverseUnitPhase {n b : ℕ} (hn : n ∣ b) (a : (ZMod n)ˣ) (x : (ZMod b)ˣ) : (ZMod n)ˣ :=
  a * (ZMod.unitsMap hn x)⁻¹

private def unitCRTEquiv {n g : ℕ} (h : n.Coprime g) :
    (ZMod (n * g))ˣ ≃* (ZMod n)ˣ × (ZMod g)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

private theorem unitCRTEquiv_fst {n g : ℕ} (h : n.Coprime g) (x : (ZMod (n * g))ˣ) :
    (unitCRTEquiv h x).1 = ZMod.unitsMap (dvd_mul_right n g) x := by
  apply Units.ext
  change ((ZMod.chineseRemainder h) (x : ZMod (n * g))).1 =
    (ZMod.unitsMap (dvd_mul_right n g) x : ZMod n)
  rw [ZMod.unitsMap_val]
  exact Prod.fst_zmod_cast _

/-- Summing a test function of the inverse phase gives the same sum over units
of `ZMod n`, with a multiplicity equal to the totient of `g`. -/
theorem sum_inverseUnitPhase {n g : ℕ} [NeZero n] [NeZero g] (h : n.Coprime g)
    (a : (ZMod n)ˣ) {A : Type*} [AddCommMonoid A] (f : (ZMod n)ˣ → A) :
    (∑ x : (ZMod (n * g))ˣ, f (inverseUnitPhase (dvd_mul_right n g) a x)) =
      g.totient • ∑ y : (ZMod n)ˣ, f y := by
  classical
  have hperm : (∑ y : (ZMod n)ˣ, f (a * y⁻¹)) = ∑ y : (ZMod n)ˣ, f y :=
    Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft a)) _ _ (fun _ => rfl)
  calc
    _ = ∑ p : (ZMod n)ˣ × (ZMod g)ˣ, f (a * p.1⁻¹) := by
      refine Fintype.sum_equiv (unitCRTEquiv h).toEquiv _ _ fun x => ?_
      rw [inverseUnitPhase, ← unitCRTEquiv_fst h x]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ]
      rw [Finset.sum_nsmul, hperm, ZMod.card_units_eq_totient]

/-- The individual fibers of inverse CRT phase reduction all have `φ(g)` elements. -/
theorem card_inverseUnitPhase_fiber {n g : ℕ} [NeZero n] [NeZero g] (h : n.Coprime g)
    (a y : (ZMod n)ˣ) :
    (Finset.univ.filter fun x : (ZMod (n * g))ˣ =>
      inverseUnitPhase (dvd_mul_right n g) a x = y).card = g.totient := by
  classical
  have hs := sum_inverseUnitPhase h a (fun z => if z = y then (1 : ℕ) else 0)
  have hunit : (∑ z : (ZMod n)ˣ, if z = y then (1 : ℕ) else 0) = 1 := by simp
  rw [hunit, Finset.sum_boole] at hs
  simpa [nsmul_eq_mul] using hs

/-- Coercing a unit to its least nonnegative residue identifies the unit group
with the reduced residues. -/
private def unitResidueEquiv (n : ℕ) [NeZero n] :
    (ZMod n)ˣ ≃ {a : ℕ // a ∈ (Finset.range n).filter (fun b => b.Coprime n)} where
  toFun u := ⟨u.val.val, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (ZMod.val_lt u.val), ZMod.val_coe_unit_coprime u⟩⟩
  invFun a := ZMod.unitOfCoprime a.val (Finset.mem_filter.mp a.property).2
  left_inv u := Units.ext (ZMod.natCast_zmod_val u.val)
  right_inv a := by
    apply Subtype.ext
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp a.property).1)

/-- The unit group sum written using the reduced nonnegative representatives. -/
theorem sum_ZMod_unitResidue {n : ℕ} [NeZero n] {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    (∑ u : (ZMod n)ˣ, f u.val.val) = ∑ a ∈ (Finset.range n).filter (fun b => b.Coprime n), f a := by
  classical
  calc
    _ = ∑ a : {i : ℕ // i ∈ (Finset.range n).filter (fun b => b.Coprime n)}, f a.val :=
      Fintype.sum_equiv (unitResidueEquiv n) _ _ (fun _ => rfl)
    _ = _ := (Finset.sum_subtype _ (fun _ => Iff.rfl) f).symm

private theorem unitsMap_val_eq_natCast {n b : ℕ} [NeZero b] (h : n ∣ b) (x : (ZMod b)ˣ) :
    (ZMod.unitsMap h x : ZMod n) = (x.val.val : ZMod n) := by
  change ZMod.castHom h (ZMod n) x.val = (x.val.val : ZMod n)
  conv_lhs => rw [← ZMod.natCast_zmod_val x.val]
  rw [map_natCast]

/-- The canonical integer inverse representative gives the same phase modulo
`n` as inversion after reducing the original unit. -/
theorem inverseUnitPhase_modEq {n b : ℕ} [NeZero n] [NeZero b] (h : n ∣ b)
    {a : ℤ} {A : (ZMod n)ˣ} (hA : (A : ZMod n) = (a : ZMod n)) (x : (ZMod b)ˣ) :
    a * ((x⁻¹).val.val : ℤ) ≡ ((inverseUnitPhase h A x).val.val : ℤ) [ZMOD (n : ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ n).mp
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [inverseUnitPhase, Units.val_mul, ← map_inv, hA, unitsMap_val_eq_natCast]

/-- The signed ratio `(g*a)*x⁻¹/(n*g)` differs from its canonical reduced
representative divided by `n` by an integer. -/
theorem inverseUnitPhase_realRatio {n g : ℕ} [NeZero n] [NeZero g]
    {δ a : ℤ} {A : (ZMod n)ˣ} (hδ : δ = (g : ℤ) * a)
    (hA : (A : ZMod n) = (a : ZMod n)) (x : (ZMod (n * g))ˣ) :
    ∃ k : ℤ, (δ : ℝ) * ((x⁻¹).val.val : ℝ) / ((n * g : ℕ) : ℝ) =
      ((inverseUnitPhase (dvd_mul_right n g) A x).val.val : ℝ) / (n : ℝ) + (k : ℝ) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp
    (inverseUnitPhase_modEq (dvd_mul_right n g) hA x).symm
  refine ⟨k, ?_⟩
  have hkR := congrArg (fun z : ℤ => (z : ℝ)) hk
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at hkR
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne g)
  calc
    _ = (a : ℝ) * ((x⁻¹).val.val : ℝ) / (n : ℝ) := by
      simp only [hδ, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      field_simp [hnR, hgR]
    _ = _ := by
      rw [hkR]
      field_simp [hnR]

/-- An arbitrary shift of a period-one test function has the same normalized
average over the inverse phases and the reduced residues. -/
theorem real_inverseUnitPhase_average {n g : ℕ} [NeZero n] [NeZero g] (h : n.Coprime g)
    {δ a : ℤ} (hδ : δ = (g : ℤ) * a) (ha : IsCoprime a (n : ℤ))
    (f : ℝ → ℝ) (hf : Function.Periodic f 1) (s : ℝ) :
    (∑ x : (ZMod (n * g))ˣ, f (s + (δ : ℝ) * ((x⁻¹).val.val : ℝ) / ((n * g : ℕ) : ℝ))) /
        ((n * g).totient : ℝ) =
      (∑ j ∈ (Finset.range n).filter (fun b => b.Coprime n), f (s + (j : ℝ) / (n : ℝ))) /
        (n.totient : ℝ) := by
  let A := ZMod.unitOfIsCoprime a ha
  have heq (x : (ZMod (n * g))ˣ) :
      f (s + (δ : ℝ) * ((x⁻¹).val.val : ℝ) / ((n * g : ℕ) : ℝ)) =
        f (s + ((inverseUnitPhase (dvd_mul_right n g) A x).val.val : ℝ) / (n : ℝ)) := by
    obtain ⟨k, hk⟩ := inverseUnitPhase_realRatio hδ (A := A) rfl x
    rw [hk, ← add_assoc]
    simpa only [mul_one] using (hf.int_mul k)
      (s + ((inverseUnitPhase (dvd_mul_right n g) A x).val.val : ℝ) / (n : ℝ))
  simp_rw [heq]
  rw [sum_inverseUnitPhase h A (fun y => f (s + (y.val.val : ℝ) / (n : ℝ))), nsmul_eq_mul,
    sum_ZMod_unitResidue (fun j => f (s + (j : ℝ) / (n : ℝ))), Nat.totient_mul h, Nat.cast_mul]
  have hn : (n.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.2 (NeZero.pos n)).ne'
  have hg : (g.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.2 (NeZero.pos g)).ne'
  field_simp [hn, hg]

private theorem real_inverseUnitPhase_average_of_factorization {b n g : ℕ}
    [NeZero b] [NeZero n] [NeZero g] (hb : b = n * g) (h : n.Coprime g)
    {δ a : ℤ} (hδ : δ = (g : ℤ) * a) (ha : IsCoprime a (n : ℤ))
    (f : ℝ → ℝ) (hf : Function.Periodic f 1) (s : ℝ) :
    (∑ x : (ZMod b)ˣ, f (s + (δ : ℝ) * ((x⁻¹).val.val : ℝ) / (b : ℝ))) / (b.totient : ℝ) =
      (∑ j ∈ (Finset.range n).filter (fun t => t.Coprime n), f (s + (j : ℝ) / (n : ℝ))) /
        (n.totient : ℝ) := by
  subst b
  exact real_inverseUnitPhase_average h hδ ha f hf s

/-- For a squarefree modulus `b`, average the actual phase `δ*x⁻¹/b` over all
units of `b` by averaging uniformly over the reduced denominator `b/gcd(b,δ)`.
The shift `s` may be any real number, including a moving lattice phase. -/
theorem real_inverseUnitPhase_average_squarefree {b : ℕ} [NeZero b] (hb : Squarefree b)
    (δ : ℤ) (f : ℝ → ℝ) (hf : Function.Periodic f 1) (s : ℝ) :
    let n := b / b.gcd δ.natAbs
    (∑ x : (ZMod b)ˣ, f (s + (δ : ℝ) * ((x⁻¹).val.val : ℝ) / (b : ℝ))) / (b.totient : ℝ) =
      (∑ j ∈ (Finset.range n).filter (fun t => t.Coprime n), f (s + (j : ℝ) / (n : ℝ))) /
        (n.totient : ℝ) := by
  let g := b.gcd δ.natAbs
  let n := b / g
  let a := δ / (g : ℤ)
  have hbpos : 0 < b := NeZero.pos b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hbpos
  have hgb : g ∣ b := Nat.gcd_dvd_left _ _
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd hbpos hgb) hg
  have : NeZero g := ⟨hg.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hprod : n * g = b := Nat.div_mul_cancel hgb
  have hcop : n.Coprime g := Nat.coprime_of_squarefree_mul (by rwa [hprod])
  have hgδ : (g : ℤ) ∣ δ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hδ : δ = (g : ℤ) * a := by rw [mul_comm, Int.ediv_mul_cancel hgδ]
  have ha : IsCoprime a (n : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs,
      Int.natAbs_natCast, Int.natAbs_ediv_of_dvd hgδ]
    exact (Nat.coprime_div_gcd_div_gcd hg).symm.gcd_eq_one
  exact real_inverseUnitPhase_average_of_factorization hprod.symm hcop hδ ha f hf s

/-- The same exact average with both sums written over the reduced nonnegative
residue representatives. -/
theorem real_inverseResidue_average_squarefree {b : ℕ} [NeZero b] (hb : Squarefree b)
    (δ : ℤ) (f : ℝ → ℝ) (hf : Function.Periodic f 1) (s : ℝ) :
    let n := b / b.gcd δ.natAbs
    (∑ x ∈ (Finset.range b).filter (fun t => t.Coprime b),
      f (s + (δ : ℝ) * (ZMod.val ((x : ZMod b)⁻¹) : ℝ) / (b : ℝ))) / (b.totient : ℝ) =
      (∑ j ∈ (Finset.range n).filter (fun t => t.Coprime n), f (s + (j : ℝ) / (n : ℝ))) /
        (n.totient : ℝ) := by
  dsimp only
  rw [← sum_ZMod_unitResidue (n := b) (fun x =>
    f (s + (δ : ℝ) * (ZMod.val ((x : ZMod b)⁻¹) : ℝ) / (b : ℝ)))]
  simpa only [ZMod.natCast_zmod_val, ZMod.inv_coe_unit] using
    real_inverseUnitPhase_average_squarefree hb δ f hf s

end MS
