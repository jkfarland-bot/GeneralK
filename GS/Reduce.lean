module

public import GS.Phi
public import GS.U

@[expose] public section

open Filter Topology Real
namespace GS

/-- `T(x) = x - 1 + ψ(x)/x`. -/
noncomputable def Tf (x : ℝ) : ℝ := x - 1 + psi x / x

lemma Tf_eq_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : Tf x = 0 := by
  have := psi_eq_of_mem (n := 0) (x := x) (by simp; linarith) (by simp; linarith)
  rw [Tf, this]; push_cast; field_simp; ring

lemma sum_Icc_lin (r H : ℝ) (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (1 - r * j / H) = J - r * (J * (J + 1)) / (2 * H) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

/-- One-sided Fejér sum over multiples of `r`. -/
lemma T1_eq {r H : ℕ} (hr : 0 < r) (hH : 0 < H) :
    ∑ k ∈ (Finset.Ico 1 H).filter (r ∣ ·), (1 - (k:ℝ) / H) = Tf ((H:ℝ) / r) / 2 := by
  set J := (H - 1) / r with hJ
  have himg : (Finset.Ico 1 H).filter (r ∣ ·) = (Finset.Icc 1 J).image (r * ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj; · simp at h1
        exact hj
      · rw [hJ, Nat.le_div_iff_mul_le hr]; rw [mul_comm]; omega
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      rw [hJ, Nat.le_div_iff_mul_le hr] at h2
      refine ⟨⟨?_, ?_⟩, dvd_mul_right r j⟩
      · nlinarith
      · rw [mul_comm]; omega
  rw [himg, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hr hab)]
  have hfun : ∀ j ∈ Finset.Icc 1 J, (1 - (((r * j : ℕ)) : ℝ) / H) = 1 - (r:ℝ) * j / H := by
    intro j _; push_cast; ring
  rw [Finset.sum_congr rfl hfun, sum_Icc_lin]
  -- now compare with `Tf`
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have hJ1 : (J:ℝ) * r ≤ H - 1 := by
    have : J * r ≤ H - 1 := Nat.div_mul_le_self _ _
    have h1 : ((H - 1 : ℕ) : ℝ) = H - 1 := by rw [Nat.cast_sub hH]; simp
    rw [← h1]; exact_mod_cast this
  have hJ2 : (H:ℝ) ≤ (J + 1) * r := by
    have h1 : H - 1 < r * ((H - 1) / r + 1) := Nat.lt_mul_div_succ _ hr
    have h2 : H ≤ (J + 1) * r := by rw [hJ, mul_comm]; omega
    exact_mod_cast h2
  have hx1 : (J:ℝ) ≤ (H:ℝ) / r := by rw [le_div_iff₀ hr']; linarith
  have hx2 : (H:ℝ) / r ≤ J + 1 := by rw [div_le_iff₀ hr']; linarith
  have hpsi := psi_eq_of_mem (n := (J:ℤ)) (x := (H:ℝ) / r) (by exact_mod_cast hx1)
    (by exact_mod_cast hx2)
  push_cast at hpsi
  rw [Tf, hpsi]
  field_simp
  ring

lemma divisors_eq_filter {m H : ℕ} (hm : 0 < m) (hmH : m < H) :
    m.divisors = (Finset.range H).filter (· ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hd, -⟩; exact ⟨lt_of_le_of_lt (Nat.le_of_dvd hm hd) hmH, hd⟩
  · rintro ⟨-, hd⟩; exact ⟨hd, hm.ne'⟩

/-- `Φ(m) = ∑_{d, e < H, de ∣ m} h(d)/e` for `0 < m < H`. -/
lemma PhiA_eq_double {m H : ℕ} (hm : 0 < m) (hmH : m < H) :
    PhiA m = ∑ d ∈ Finset.range H, ∑ e ∈ Finset.range H,
      if d * e ∣ m then hfun d / e else 0 := by
  rw [PhiA, gA, mul_assoc, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => hA a * (iA * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b),
    divisors_eq_filter hm hmH, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  split_ifs with hdm
  · have hq : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdm) (Nat.pos_of_dvd_of_pos hdm hm)
    have hqH : m / d < H := lt_of_le_of_lt (Nat.div_le_self _ _) hmH
    rw [ArithmeticFunction.coe_mul_zeta_apply, divisors_eq_filter hq hqH, Finset.sum_filter,
      hA_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [iA_apply]
    by_cases he : d * e ∣ m
    · rw [if_pos ((Nat.dvd_div_iff_mul_dvd hdm).2 he), if_pos he, div_eq_mul_inv]
    · rw [if_neg (fun h => he ((Nat.dvd_div_iff_mul_dvd hdm).1 h)), if_neg he, mul_zero]
  · refine (Finset.sum_eq_zero (fun e _ => ?_)).symm
    rw [if_neg]
    exact fun h => hdm (dvd_trans (dvd_mul_right d e) h)

lemma sum_Tf_eq_U {Y : ℝ} (hY : 0 < Y) {H : ℕ} (hYH : Y ≤ H) :
    ∑ e ∈ Finset.range H, 1 / (e:ℝ) * Tf (Y / e) = U Y := by
  have hsub : Finset.Ico 1 ⌈Y⌉₊ ⊆ Finset.range H := by
    intro e he
    simp only [Finset.mem_Ico, Finset.mem_range] at he ⊢
    exact lt_of_lt_of_le he.2 (Nat.ceil_le.2 hYH)
  rw [U, ← Finset.sum_subset hsub (fun e _ he => ?_)]
  · refine Finset.sum_congr rfl (fun e he => ?_)
    have he1 : (1:ℝ) ≤ e := by exact_mod_cast (Finset.mem_Ico.1 he).1
    rw [Tf]; field_simp
  · simp only [Finset.mem_Ico, not_and, not_lt] at he
    rcases Nat.eq_zero_or_pos e with rfl | he0
    · simp
    · have hYe : Y ≤ e := (Nat.ceil_le.1 (he he0))
      have he' : (0:ℝ) < e := by exact_mod_cast he0
      rw [Tf_eq_zero (div_pos hY he') ((div_le_one he').2 hYe), mul_zero]

lemma inner_d {d H : ℕ} (hd : 0 < d) (hH : 0 < H) :
    ∑ e ∈ Finset.range H, hfun d / e * (Tf ((H:ℝ) / ((2 * d * e : ℕ) : ℝ)) / 2)
      = hfun d * U ((H:ℝ) / (2 * d)) / 2 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hY : (0:ℝ) < (H:ℝ) / (2 * d) := by positivity
  have hYH : (H:ℝ) / (2 * d) ≤ H := by
    have h0 : (0:ℝ) ≤ H := by positivity
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [← sum_Tf_eq_U hY hYH, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  push_cast
  rw [show (H:ℝ) / (2 * d * e) = (H:ℝ) / (2 * d) / e by rw [div_div]]
  ring

lemma term_k {H k : ℕ} (hk1 : 1 ≤ k) (hkH : k < H) :
    (1 - (k:ℝ) / H) * pairSingularSeries k
      = 2 * twinPrimeConstant * ∑ d ∈ Finset.range H, ∑ e ∈ Finset.range H,
          if 2 * d * e ∣ k then (1 - (k:ℝ) / H) * (hfun d / e) else 0 := by
  by_cases he : Even k
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by obtain ⟨j, hj⟩ := he; omega⟩
    have hm : 0 < m := by omega
    have hmH : m < H := by omega
    rw [pairSingularSeries_eq (by exact_mod_cast (by omega : 2 * m ≠ 0))
      (by exact_mod_cast (even_two_mul m : Even (2 * m))), Int.natAbs_natCast,
      Nat.mul_div_cancel_left _ (by norm_num), PhiA_eq_double hm hmH]
    rw [mul_comm, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [mul_assoc]
    simp only [Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)]
    split_ifs <;> ring
  · have hS : pairSingularSeries (k : ℤ) = 0 := by
      rw [pairSingularSeries, if_neg]
      rintro ⟨-, hk⟩; exact he (by exact_mod_cast hk)
    rw [hS, mul_zero]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun d _ => Finset.sum_eq_zero (fun e _ => ?_)))
    rw [if_neg]
    rintro ⟨c, hc⟩
    exact he ⟨d * e * c, by rw [hc]; ring⟩

lemma sum_wS {H : ℕ} (hH : 0 < H) :
    ∑ k ∈ Finset.Ico 1 H, (1 - (k:ℝ) / H) * pairSingularSeries k
      = twinPrimeConstant * ∑ d ∈ Finset.range H, hfun d * U ((H:ℝ) / (2 * d)) := by
  rw [Finset.sum_congr rfl (fun k hk => term_k (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2),
    ← Finset.mul_sum, Finset.sum_comm]
  have hd : ∀ d ∈ Finset.range H, ∑ k ∈ Finset.Ico 1 H, ∑ e ∈ Finset.range H,
      (if 2 * d * e ∣ k then (1 - (k:ℝ) / H) * (hfun d / e) else 0)
      = hfun d * U ((H:ℝ) / (2 * d)) / 2 := by
    intro d _
    rw [Finset.sum_comm]
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp
    rw [← inner_d hd0 hH]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rcases Nat.eq_zero_or_pos e with rfl | he0
    · simp
    rw [← Finset.sum_filter, ← Finset.sum_mul, T1_eq (by positivity) hH]
    ring
  rw [Finset.sum_congr rfl hd, ← Finset.sum_div]
  ring

lemma pairSingularSeries_neg (h : ℤ) : pairSingularSeries (-h) = pairSingularSeries h := by
  simp [pairSingularSeries, even_neg]

lemma fejerSum_eq_two_mul (H : ℕ) :
    fejerSum H = 2 * ∑ k ∈ Finset.Ico 1 H, (1 - (k:ℝ) / H) * (pairSingularSeries k - 1) := by
  have hset : (Finset.Ioo (-(H:ℤ)) H).filter (· ≠ 0)
      = (Finset.Ico 1 H).image (fun k : ℕ => (k:ℤ))
        ∪ (Finset.Ico 1 H).image (fun k : ℕ => -(k:ℤ)) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_union, Finset.mem_image,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h0⟩
      rcases lt_or_gt_of_ne h0 with hn | hp
      · right; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · left; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint ((Finset.Ico 1 H).image (fun k : ℕ => (k:ℤ)))
      ((Finset.Ico 1 H).image (fun k : ℕ => -(k:ℤ))) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_Ico]
    rintro _ ⟨a, ⟨ha, -⟩, rfl⟩ ⟨b, ⟨hb, -⟩, hab⟩
    omega
  rw [fejerSum, hset, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
    Finset.sum_image (fun a _ b _ h => by simpa using h), two_mul]
  congr 1
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [pairSingularSeries_neg, Int.cast_neg, Int.cast_natCast,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]

lemma sum_w {H : ℕ} (hH : 0 < H) : ∑ k ∈ Finset.Ico 1 H, (1 - (k:ℝ) / H) = ((H:ℝ) - 1) / 2 := by
  have := T1_eq (r := 1) Nat.one_pos hH
  simp only [isUnit_one, IsUnit.dvd, Finset.filter_true_of_mem, Nat.cast_one, div_one,
    implies_true] at this
  rw [this, Tf]
  have : psi (H:ℝ) = 0 := by
    have := psi_eq_of_mem (n := (H:ℤ)) (x := H) (by simp) (by simp)
    simpa using this
  rw [this]; ring

/-- **M4 (exact reduction).** -/
theorem fejerSum_eq {H : ℕ} (hH : 0 < H) :
    fejerSum H = 2 * twinPrimeConstant * ∑ d ∈ Finset.range H, hfun d * U ((H:ℝ) / (2 * d))
      - ((H:ℝ) - 1) := by
  have : ∑ k ∈ Finset.Ico 1 H, (1 - (k:ℝ) / H) * (pairSingularSeries k - 1)
      = ∑ k ∈ Finset.Ico 1 H, (1 - (k:ℝ) / H) * pairSingularSeries k
        - ∑ k ∈ Finset.Ico 1 H, (1 - (k:ℝ) / H) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [fejerSum_eq_two_mul, this, sum_wS hH, sum_w hH]
  ring

end GS
