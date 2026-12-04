module

public import Model.J0
public import HypT

@[expose] public section

open Filter Topology Real
namespace MS

/-- The residue class `R mod m` is parametrised by `j ↦ R + m j`. -/
def classEquiv (m : ℕ) (hm : 0 < m) (R : ℤ) : ℤ ≃ {h : ℤ // h ≡ R [ZMOD m]} where
  toFun j := ⟨R + m * j, by
    show (R + m * j) % (m:ℤ) = R % m
    simp [Int.add_mul_emod_self_left]⟩
  invFun h := (h.1 - R) / m
  left_inv j := by
    have : (m:ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only; rw [add_sub_cancel_left, Int.mul_ediv_cancel_left _ this]
  right_inv h := by
    obtain ⟨h, hh⟩ := h
    have hd : (m:ℤ) ∣ h - R := (Int.ModEq.dvd hh.symm)
    ext; simp only; rw [Int.mul_ediv_cancel' hd]; ring

/-- **Lattice identity** (Merdy): the tent-weighted count of a residue class,
`∑_{h ≡ R (m)} (1 - |h|/H)₊ - H/m = D(m/H, R/m)`. -/
theorem lattice_identity {H : ℝ} (hH : 0 < H) {m : ℕ} (hm : 0 < m) (R : ℤ) :
    (∑' h : {h : ℤ // h ≡ R [ZMOD m]}, max 0 (1 - |((h : ℤ) : ℝ)| / H)) - H / m
      = HypT.Dlat (m / H) (R / m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [HypT.Dlat, one_div_div, ← (classEquiv m hm R).tsum_eq]
  congr 1
  refine tsum_congr (fun j => ?_)
  simp only [classEquiv, Equiv.coe_fn_mk]
  congr 2
  push_cast
  rw [show (R:ℝ) + m * j = m * (j + R / m) by field_simp; ring, abs_mul, abs_of_pos hm']
  field_simp

end MS
