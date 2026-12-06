module

public import Model.Merdy
public import Model.Lattice

@[expose] public section

/-!
# Merdy's exact reduction (Lemma 2.3), general `k`

`Σ_{0<|h|<H, h≠±k} (1-|h|/H) ρ_k(h)` becomes a finite sum over squarefree `d, a, b, c` and a class
`r mod 6`, each weighted by `u'(d) u(a) v(b) v(c)` times a lattice sum over one residue class.
The method is K. L. Merdy's (Zenodo 24741964).
-/

open Finset
namespace MS

/-- The factor from the primes 2 and 3 (when `3 ∤ k`). -/
noncomputable def F23 (k h : ℤ) : ℝ := rloc k h 2 * (if (3 : ℤ) ∣ k then 1 else rloc k h 3)

theorem rho_merdy {k h : ℤ} (hk : k ≠ 0) (h0 : h ≠ 0) (h1 : h ≠ k) (h2 : h ≠ -k) :
    rho k h = (∏' p : Nat.Primes, gk k p) * F23 k h
      * sqfSum (fun p => HypT.u' p) (Nat.gcd h.natAbs k.natAbs) 2
      * sqfSum (fun p => HypT.u p) h.natAbs (6 * k.natAbs)
      * sqfSum (fun p => HypT.v p) (h - k).natAbs (6 * k.natAbs)
      * sqfSum (fun p => HypT.v p) (h + k).natAbs (6 * k.natAbs) := by
  rw [rho_eq_mul hk h0 h1 h2, tprod_ek_merdy h0 h1 h2, F23]; ring

lemma rloc_periodic {k h h' : ℤ} {p : ℕ} (hd : (p : ℤ) ∣ h - h') : rloc k h p = rloc k h' p := by
  have e : ((h : ℤ) : ZMod p) = (h' : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by simpa using hd.neg_right)
  simp only [rloc, nu, Finset.image_insert, Finset.image_singleton, Int.cast_add, e]

lemma F23_periodic {k h h' : ℤ} (hd : (6 : ℤ) ∣ h - h') : F23 k h = F23 k h' := by
  unfold F23
  rw [rloc_periodic (p := 2) (dvd_trans (by norm_num) hd),
    rloc_periodic (p := 3) (dvd_trans (by norm_num) hd)]

lemma F23_eq_sum (k h : ℤ) :
    F23 k h = ∑ r ∈ range 6, if (6 : ℤ) ∣ h - r then F23 k r else 0 := by
  rw [sum_eq_single (h % 6).toNat]
  · rw [if_pos (by omega)]; exact F23_periodic (by omega)
  · intro r hr hne; rw [if_neg]; simp only [mem_range] at hr; omega
  · intro hn; simp only [mem_range] at hn; omega

/-- Weight of a squarefree `d` coprime to `M`: `∏_{p ∣ d} φ(p)`, and `0` otherwise. -/
noncomputable def gfun (φ : ℕ → ℝ) (M d : ℕ) : ℝ :=
  if Squarefree d ∧ d.Coprime M then ∏ p ∈ d.primeFactors, φ p else 0

lemma sqfSum_eq_range (φ : ℕ → ℝ) {n M B : ℕ} (hn : n ≠ 0) (hB : n < B) :
    sqfSum φ n M = ∑ d ∈ range B, if d ∣ n then gfun φ M d else 0 := by
  unfold sqfSum gfun
  rw [sum_filter]; conv_rhs => rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext d; simp only [Nat.mem_divisors, mem_filter, mem_range]
  constructor
  · rintro ⟨hd, -⟩; exact ⟨lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hB, hd⟩
  · rintro ⟨-, hd⟩; exact ⟨hd, hn⟩

/-- The tent weight `w_H(h) = (1 - |h|/H)₊`. -/
noncomputable def tent (H : ℝ) (h : ℤ) : ℝ := max 0 (1 - |(h : ℝ)| / H)

/-- The summation range `0 < |h| < H`, `h ≠ ±k`. -/
def Sset (k : ℤ) (H : ℕ) : Finset ℤ :=
  (Ioo (-(H : ℤ)) H).filter (fun h => h ≠ 0 ∧ h ≠ k ∧ h ≠ -k)

/-- The class conditions `d ∣ h`, `a ∣ h`, `b ∣ h - k`, `c ∣ h + k`, `h ≡ r (mod 6)`. -/
def cond (k : ℤ) (d a b c r : ℕ) (h : ℤ) : Prop :=
  (d : ℤ) ∣ h ∧ (a : ℤ) ∣ h ∧ (b : ℤ) ∣ h - k ∧ (c : ℤ) ∣ h + k ∧ (6 : ℤ) ∣ h - r

instance (k : ℤ) (d a b c r : ℕ) (h : ℤ) : Decidable (cond k d a b c r h) := by
  unfold cond; infer_instance

/-- Weight of `d` (an odd squarefree divisor of `k`): `u'(d)`. -/
noncomputable def gd (k : ℤ) (d : ℕ) : ℝ :=
  if d ∣ k.natAbs then gfun (fun p => HypT.u' p) 2 d else 0
/-- Weight of `a` (squarefree, coprime to `6k`): `u(a)`. -/
noncomputable def ga (k : ℤ) (a : ℕ) : ℝ := gfun (fun p => HypT.u p) (6 * k.natAbs) a
/-- Weight of `b` or `c` (squarefree, coprime to `6k`): `v(b)`. -/
noncomputable def gv (k : ℤ) (b : ℕ) : ℝ := gfun (fun p => HypT.v p) (6 * k.natAbs) b

lemma pointwise {k : ℤ} (hk : k ≠ 0) {H : ℕ} {h : ℤ} (hh : h ∈ Sset k H) :
    tent H h * rho k h = (∏' p : Nat.Primes, gk k p) *
      ∑ d ∈ range (H + k.natAbs), ∑ a ∈ range (H + k.natAbs), ∑ b ∈ range (H + k.natAbs),
        ∑ c ∈ range (H + k.natAbs), ∑ r ∈ range 6,
          gd k d * ga k a * gv k b * gv k c * F23 k r * (if cond k d a b c r h then tent H h else 0) := by
  simp only [Sset, mem_filter, mem_Ioo] at hh
  obtain ⟨⟨hl, hu⟩, h0, h1, h2⟩ := hh
  have ha : h.natAbs ≠ 0 := Int.natAbs_ne_zero.2 h0
  have hb : (h - k).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (sub_ne_zero.2 h1)
  have hc : (h + k).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (fun e => h2 (eq_neg_of_add_eq_zero_left e))
  have hg : Nat.gcd h.natAbs k.natAbs ≠ 0 := Nat.gcd_ne_zero_left ha
  have ba : h.natAbs < H + k.natAbs := by omega
  have bb : (h - k).natAbs < H + k.natAbs := by omega
  have bc : (h + k).natAbs < H + k.natAbs := by omega
  have bg : Nat.gcd h.natAbs k.natAbs < H + k.natAbs :=
    lt_of_le_of_lt (Nat.gcd_le_left _ (Nat.pos_of_ne_zero ha)) ba
  rw [rho_merdy hk h0 h1 h2, sqfSum_eq_range _ hg bg, sqfSum_eq_range _ ha ba,
    sqfSum_eq_range _ hb bb, sqfSum_eq_range _ hc bc, F23_eq_sum k h]
  set G := ∏' p : Nat.Primes, gk k p
  generalize hT : tent H h = T
  rw [show ∀ (A B C D E : ℝ), T * (G * A * B * C * D * E) = G * (A * (E * (D * (C * (B * T)))))
    from fun _ _ _ _ _ => by ring]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun d _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun r _ => ?_
  simp only [cond, gd, ga, gv, Nat.dvd_gcd_iff, ← Int.ofNat_dvd_left]
  by_cases p1 : (d : ℤ) ∣ h <;> by_cases p2 : (a : ℤ) ∣ h <;> by_cases p3 : (b : ℤ) ∣ h - k <;>
    by_cases p4 : (c : ℤ) ∣ h + k <;> by_cases p5 : (6 : ℤ) ∣ h - r <;> by_cases p6 : (d : ℤ) ∣ k <;>
    simp only [p1, p2, p3, p4, p5, p6, and_self, and_true, true_and, and_false, false_and,
      if_true, if_false, ite_true, ite_false, mul_zero, zero_mul] <;> ring

/-- **Exact reduction (Merdy, Lemma 2.3, general `k`).** The weighted sum of `ρ_k` over
`0 < |h| < H`, `h ≠ ±k`, is a finite sum over squarefree `d ∣ k`, `a, b, c` coprime to `6k` and a
class `r mod 6`, each term a tent sum over one class of `h`. -/
theorem exact_reduction {k : ℤ} (hk : k ≠ 0) (H : ℕ) :
    ∑ h ∈ Sset k H, tent H h * rho k h = (∏' p : Nat.Primes, gk k p) *
      ∑ d ∈ range (H + k.natAbs), ∑ a ∈ range (H + k.natAbs), ∑ b ∈ range (H + k.natAbs),
        ∑ c ∈ range (H + k.natAbs), ∑ r ∈ range 6,
          gd k d * ga k a * gv k b * gv k c * F23 k r
            * ∑ h ∈ (Sset k H).filter (cond k d a b c r), tent H h := by
  rw [sum_congr rfl (fun h hh => pointwise hk hh), ← mul_sum]
  congr 1
  rw [sum_comm]; refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun r _ => ?_
  rw [← mul_sum, sum_filter]

/-! ## Each class is one residue class: the lattice identity -/

/-- The modulus of a class: `lcm(d, a, b, c, 6)`. -/
def Mof (d a b c : ℕ) : ℕ := Nat.lcm d (Nat.lcm a (Nat.lcm b (Nat.lcm c 6)))

lemma shift_dvd {n h h0 s : ℤ} (e : n ∣ h0 - s) : n ∣ h - s ↔ n ∣ h - h0 :=
  ⟨fun x => by have := dvd_sub x e; rwa [show h - s - (h0 - s) = h - h0 by ring] at this,
   fun x => by have := dvd_add x e; rwa [show h - h0 + (h0 - s) = h - s by ring] at this⟩

/-- Given one solution `h0`, the class conditions say exactly `h ≡ h0 (mod lcm(d, a, b, c, 6))`. -/
lemma cond_iff {k h0 : ℤ} {d a b c r : ℕ} (hw : cond k d a b c r h0) (h : ℤ) :
    cond k d a b c r h ↔ ((Mof d a b c : ℕ) : ℤ) ∣ h - h0 := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := hw
  have l : ∀ x y : ℕ, ∀ z : ℤ, ((Nat.lcm x y : ℕ) : ℤ) ∣ z ↔ (x : ℤ) ∣ z ∧ (y : ℤ) ∣ z :=
    fun x y z => by simp only [Int.ofNat_dvd_left, Nat.lcm_dvd_iff]
  have i1 : (d : ℤ) ∣ h ↔ (d : ℤ) ∣ h - h0 := ⟨fun x => dvd_sub x e1, fun x => by simpa using dvd_add x e1⟩
  have i2 : (a : ℤ) ∣ h ↔ (a : ℤ) ∣ h - h0 := ⟨fun x => dvd_sub x e2, fun x => by simpa using dvd_add x e2⟩
  have i3 : (b : ℤ) ∣ h - k ↔ (b : ℤ) ∣ h - h0 := shift_dvd e3
  have i4 : (c : ℤ) ∣ h + k ↔ (c : ℤ) ∣ h - h0 := by
    have := shift_dvd (n := (c : ℤ)) (h := h) (h0 := h0) (s := -k) (by rwa [sub_neg_eq_add])
    rwa [sub_neg_eq_add] at this
  have i5 : (6 : ℤ) ∣ h - r ↔ (6 : ℤ) ∣ h - h0 := shift_dvd e5
  unfold cond Mof
  rw [l, l, l, l, i1, i2, i3, i4, i5]
  simp only [Nat.cast_ofNat]

lemma Mof_pos {d a b c : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < Mof d a b c :=
  Nat.lcm_pos hd (Nat.lcm_pos ha (Nat.lcm_pos hb (Nat.lcm_pos hc (by norm_num))))

lemma tent_eq_zero {H : ℕ} (hH : 0 < H) {h : ℤ} (hh : h ∉ Ioo (-(H : ℤ)) H) : tent H h = 0 := by
  unfold tent
  simp only [mem_Ioo, not_and_or, not_lt] at hh
  have hz : (H : ℤ) ≤ |h| := le_abs.2 (by omega)
  have hr : (H : ℝ) ≤ |(h : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hz
  have : 1 ≤ |(h : ℝ)| / H := (one_le_div (by exact_mod_cast hH)).2 hr
  exact max_eq_left (by linarith)

/-- **One class, via the lattice identity.** If the class of `(d, a, b, c, r)` contains `h0`, its
tent sum over `|h| < H` is `H/M + D(M/H, h0/M)` with `M = lcm(d, a, b, c, 6)`. -/
theorem class_sum {H : ℕ} (hH : 0 < H) {k h0 : ℤ} {d a b c r : ℕ} (hd : 0 < d) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hw : cond k d a b c r h0) :
    ∑ h ∈ (Ioo (-(H : ℤ)) H).filter (cond k d a b c r), tent H h
      = H / (Mof d a b c : ℝ) + HypT.Dlat ((Mof d a b c : ℝ) / H) (h0 / (Mof d a b c : ℝ)) := by
  have hM := Mof_pos hd ha hb hc
  rw [← lattice_identity (H := (H : ℝ)) (by exact_mod_cast hH) hM h0]
  have e : (∑' x : {h : ℤ // h ≡ h0 [ZMOD (Mof d a b c)]}, max 0 (1 - |((x : ℤ) : ℝ)| / H))
      = ∑ h ∈ (Ioo (-(H : ℤ)) H).filter (cond k d a b c r), tent H h := by
    rw [← Equiv.tsum_eq (Equiv.subtypeEquivRight (p := fun h => cond k d a b c r h) (fun h => by
      rw [cond_iff hw, Int.modEq_iff_dvd, dvd_sub_comm]))]
    rw [show (∑' x : {h : ℤ // cond k d a b c r h}, max 0 (1 - |(((Equiv.subtypeEquivRight _ x :
        {h : ℤ // h ≡ h0 [ZMOD (Mof d a b c)]}) : ℤ) : ℝ)| / H))
        = ∑' x : ({h | cond k d a b c r h} : Set ℤ), tent H x from rfl]
    rw [_root_.tsum_subtype, tsum_eq_sum (s := Ioo (-(H : ℤ)) H), sum_filter]
    · exact sum_congr rfl fun h _ => by simp [Set.indicator_apply]
    · intro h hh; simp [Set.indicator_apply, tent_eq_zero hH hh]
  rw [e]; ring

/-- Removing the excluded points `0, ±k` from a class sum. -/
lemma sum_Sset_filter (k : ℤ) {H : ℕ} (hH : 0 < H) (P : ℤ → Prop) [DecidablePred P] :
    ∑ h ∈ (Sset k H).filter P, tent H h
      = ∑ h ∈ (Ioo (-(H : ℤ)) H).filter P, tent H h
        - ∑ e ∈ ({0, k, -k} : Finset ℤ), if P e then tent H e else 0 := by
  rw [eq_sub_iff_add_eq, sum_filter, sum_filter]
  set E : Finset ℤ := {0, k, -k}
  have hdisj : Disjoint (Sset k H) E := by
    rw [disjoint_left]; intro x hx hE
    simp only [Sset, mem_filter] at hx
    simp only [E, mem_insert, mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> tauto
  rw [← sum_union hdisj]
  symm
  apply sum_subset
  · intro x hx; by_cases hE : x ∈ E
    · exact mem_union_right _ hE
    · apply mem_union_left; simp only [Sset, mem_filter]
      simp only [E, mem_insert, mem_singleton, not_or] at hE; exact ⟨hx, hE⟩
  · intro x hx hn
    have : x ∉ Ioo (-(H : ℤ)) H := hn
    simp [tent_eq_zero hH this]

end MS
