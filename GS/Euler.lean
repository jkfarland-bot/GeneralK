module

public import GS.Defs
public import GS.Summ

@[expose] public section

open Filter Topology Real
namespace GS

/-- Odd prime local factor of `C₂`. -/
noncomputable def cfac (n : ℕ) : ℝ := if n.Prime ∧ 2 < n then 1 - 1 / ((n:ℝ) - 1) ^ 2 else 1

lemma cfac_pos (n : ℕ) : 0 < cfac n := by
  unfold cfac; split_ifs with h
  · have : (3:ℝ) ≤ n := by exact_mod_cast h.2
    have : 1 / ((n:ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
    linarith
  · norm_num

lemma cfac_le_one (n : ℕ) : cfac n ≤ 1 := by
  unfold cfac; split_ifs with h
  · have : 0 ≤ 1 / ((n:ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_refl _

/-- If an Euler product over primes has local factor `κ` at `2` and `cfac p⁻¹` at odd `p`,
its value is `κ / C₂`. -/
lemma twin_eq_and_le {L : Nat.Primes → ℝ} {A κ : ℝ} (hL : HasProd L A) (hκ : 0 < κ)
    (h2 : L ⟨2, Nat.prime_two⟩ = κ) (hodd : ∀ p : Nat.Primes, (p:ℕ) ≠ 2 → L p = (cfac p)⁻¹) :
    twinPrimeConstant = κ / A ∧ κ ≤ A := by
  set two : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hL1 : ∀ p : Nat.Primes, p ≠ two → 1 ≤ L p := by
    intro p hp
    have hp' : (p:ℕ) ≠ 2 := fun h => hp (Subtype.ext h)
    rw [hodd p hp']
    exact (one_le_inv₀ (cfac_pos _)).2 (cfac_le_one _)
  have hA : κ ≤ A := by
    refine ge_of_tendsto (show Tendsto (fun s : Finset Nat.Primes => ∏ b ∈ s, L b) atTop (𝓝 A)
      from hL) ?_
    filter_upwards [Filter.eventually_ge_atTop {two}] with s hs
    rw [← Finset.mul_prod_erase s L (hs (Finset.mem_singleton_self _)), h2]
    have : (1:ℝ) ≤ ∏ p ∈ s.erase two, L p := by
      calc (1:ℝ) = ∏ p ∈ s.erase two, (1:ℝ) := by simp
        _ ≤ ∏ p ∈ s.erase two, L p :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
            (fun p hp => hL1 p (Finset.ne_of_mem_erase hp))
    nlinarith
  have hA0 : A ≠ 0 := by linarith
  have h1 := (hL.mul (hasProd_ite_eq two κ⁻¹)).inv₀ (mul_ne_zero hA0 (inv_ne_zero hκ.ne'))
  have h1' : HasProd (fun p : Nat.Primes => cfac p) (κ / A) := by
    convert h1 using 1
    · funext p
      by_cases hp : p = two
      · rw [hp, h2, if_pos rfl, mul_inv_cancel₀ hκ.ne', inv_one]; simp [cfac, two]
      · have hp' : (p:ℕ) ≠ 2 := fun h => hp (Subtype.ext h)
        simp [hp, hodd p hp']
    · field_simp
  -- transfer to `ℕ`
  have hN : HasProd cfac (κ / A) := by
    have := (hasProd_subtype_iff_mulIndicator (s := {n : ℕ | n.Prime}) (f := cfac)).1 h1'
    rwa [Set.mulIndicator_eq_self.2] at this
    intro n hn
    by_contra hnp
    exact hn (by simp [cfac, show ¬ n.Prime from hnp])
  have hT : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} => 1 - 1 / ((p:ℝ) - 1) ^ 2) (κ / A) := by
    have := (hasProd_subtype_iff_mulIndicator (s := {n : ℕ | n.Prime ∧ 2 < n}) (f := cfac)).2 (by
      rwa [Set.mulIndicator_eq_self.2]
      intro n hn
      by_contra hnp
      exact hn (by simp [cfac, show ¬ (n.Prime ∧ 2 < n) from hnp]))
    convert this using 1
    funext p
    simp [cfac, p.2]
  exact ⟨hT.tprod_eq, hA⟩

lemma eq_div_twin {L : Nat.Primes → ℝ} {A κ : ℝ} (hL : HasProd L A) (hκ : 0 < κ)
    (h2 : L ⟨2, Nat.prime_two⟩ = κ) (hodd : ∀ p : Nat.Primes, (p:ℕ) ≠ 2 → L p = (cfac p)⁻¹) :
    A = κ / twinPrimeConstant := by
  obtain ⟨hC, hA⟩ := twin_eq_and_le hL hκ h2 hodd
  have : A ≠ 0 := by linarith
  rw [hC]; field_simp

lemma cfac_inv_odd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (cfac p)⁻¹ = 1 + 1 / ((p:ℝ) * (p - 2)) ∧ (3:ℝ) ≤ p := by
  have hp3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp3
  refine ⟨?_, h3⟩
  rw [cfac, if_pos ⟨hp, hp3⟩]
  have h1 : (p:ℝ) - 1 ≠ 0 := by linarith
  have h2' : (p:ℝ) - 2 ≠ 0 := by linarith
  have h0 : (p:ℝ) ≠ 0 := by linarith
  have : 1 - 1 / ((p:ℝ) - 1) ^ 2 = (p * (p - 2)) / ((p:ℝ) - 1) ^ 2 := by field_simp; ring
  rw [this, inv_div]; field_simp; ring

lemma hfun_hasProd :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ, hfun ((p:ℕ) ^ e)) (∑' d, hfun d) :=
  EulerProduct.eulerProduct_hasProd hfun_one (fun hmn => hfun_mul hmn)
    (by simpa [Real.norm_eq_abs] using summable_abs_hfun) hfun_zero

lemma tsum_local {f : ℕ → ℝ} (h3 : ∀ k, 3 ≤ k → f k = 0) :
    ∑' e : ℕ, f e = f 0 + f 1 + f 2 := by
  rw [tsum_eq_sum (s := Finset.range 3) (fun e he => h3 e (by simpa using he))]
  simp [Finset.sum_range_succ]

/-- **A0.** `∑ h(d) = 1 / (2 C₂)`. -/
lemma hfun_local_facts :
    (fun p : Nat.Primes => ∑' e : ℕ, hfun ((p:ℕ) ^ e)) ⟨2, Nat.prime_two⟩ = 1 / 2 ∧
    ∀ p : Nat.Primes, (p:ℕ) ≠ 2 →
      (fun p : Nat.Primes => ∑' e : ℕ, hfun ((p:ℕ) ^ e)) p = (cfac p)⁻¹ := by
  refine ⟨?_, ?_⟩
  · show ∑' e : ℕ, hfun (2 ^ e) = 1 / 2
    rw [tsum_local (fun k hk => by rw [hfun_prime_pow Nat.prime_two, hloc_eq_zero hk])]
    simp only [hfun_prime_pow Nat.prime_two]
    simp [hloc]; norm_num
  · intro p hp2
    obtain ⟨hc, h3⟩ := cfac_inv_odd p.2 hp2
    show ∑' e : ℕ, hfun ((p:ℕ) ^ e) = (cfac p)⁻¹
    rw [hc, tsum_local (fun k hk => by rw [hfun_prime_pow p.2, hloc_eq_zero hk])]
    simp only [hfun_prime_pow p.2]
    simp [hloc, hp2]
    have : (p:ℝ) - 2 ≠ 0 := by linarith
    field_simp; ring

theorem tsum_hfun : ∑' d, hfun d = (1 / 2) / twinPrimeConstant :=
  eq_div_twin hfun_hasProd (by norm_num) hfun_local_facts.1 hfun_local_facts.2

theorem twinPrimeConstant_pos : 0 < twinPrimeConstant := by
  obtain ⟨hC, hA⟩ := twin_eq_and_le hfun_hasProd (by norm_num) hfun_local_facts.1
    hfun_local_facts.2
  rw [hC]; exact div_pos (by norm_num) (by linarith)

/-- `n ↦ 1/n²` as a completely multiplicative map. -/
noncomputable def invSq : ℕ →*₀ ℝ where
  toFun n := ((n:ℝ) ^ 2)⁻¹
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by push_cast; rw [mul_pow, mul_inv]

lemma tsum_invSq : ∑' n, invSq n = π ^ 2 / 6 := by
  have := hasSum_zeta_two
  simp only [one_div] at this
  exact this.tsum_eq

/-- **A1.** `ζ(2) ∑ h(d)/d = 1 / C₂`. -/
theorem tsum_hfun_div : (∑' d, hfun d / d) * (π ^ 2 / 6) = 1 / twinPrimeConstant := by
  have hs : Summable (fun d : ℕ => ‖hfun d / d‖) := by
    refine summable_abs_hfun.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_)
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact div_le_self (abs_nonneg _) (by exact_mod_cast hd)
  have hE1 := EulerProduct.eulerProduct_hasProd (f := fun d : ℕ => hfun d / d) (by simp)
    (fun {m n} hmn => by rw [hfun_mul hmn, Nat.cast_mul]; ring) hs (by simp)
  have hsz : Summable (fun n => ‖invSq n‖) := by
    have := hasSum_zeta_two.summable
    refine this.congr (fun n => ?_)
    simp [invSq, Real.norm_eq_abs]
  have hE2 := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsz
  rw [tsum_invSq] at hE2
  have hE := hE1.mul hE2
  refine eq_div_twin hE (by norm_num) ?_ ?_
  · show (∑' e : ℕ, hfun (2 ^ e) / ((2 ^ e : ℕ) : ℝ)) * (1 - invSq 2)⁻¹ = 1
    rw [tsum_local (f := fun e => hfun (2 ^ e) / ((2 ^ e : ℕ) : ℝ))
      (fun k hk => by rw [hfun_prime_pow Nat.prime_two, hloc_eq_zero hk, zero_div])]
    simp only [hfun_prime_pow Nat.prime_two]
    simp [hloc, invSq]; norm_num
  · intro p hp2
    obtain ⟨hc, h3⟩ := cfac_inv_odd p.2 hp2
    show (∑' e : ℕ, hfun ((p:ℕ) ^ e) / (((p:ℕ) ^ e : ℕ) : ℝ)) * (1 - invSq p)⁻¹ = (cfac p)⁻¹
    rw [hc, tsum_local (f := fun e => hfun ((p:ℕ) ^ e) / (((p:ℕ) ^ e : ℕ) : ℝ))
      (fun k hk => by rw [hfun_prime_pow p.2, hloc_eq_zero hk, zero_div])]
    simp only [hfun_prime_pow p.2]
    simp [hloc, hp2, invSq]
    have : (p:ℝ) - 2 ≠ 0 := by linarith
    have : (p:ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have : (p:ℝ) ≠ 0 := by linarith
    have : 1 - ((p:ℝ) ^ 2)⁻¹ = ((p:ℝ) ^ 2 - 1) / (p:ℝ) ^ 2 := by field_simp
    rw [this, inv_div]
    field_simp; ring

end GS
