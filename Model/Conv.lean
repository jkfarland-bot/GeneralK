module

public import Mathlib

@[expose] public section

open Filter Topology Real
namespace MS

/-- The pair map from the divisor-pair sigma type to `ℕ × ℕ`. -/
def pairMap : (Σ q : ℕ, (q.divisorsAntidiagonal : Set (ℕ × ℕ))) → ℕ × ℕ := fun x => x.2.1

lemma pairMap_injective : Function.Injective pairMap := by
  rintro ⟨q, x, hx⟩ ⟨q', x', hx'⟩ h
  simp only [pairMap] at h
  subst h
  have h1 := (Nat.mem_divisorsAntidiagonal.1 hx).1
  have h2 := (Nat.mem_divisorsAntidiagonal.1 hx').1
  have : q = q' := h1.symm.trans h2
  subst this; rfl

/-- Interchange for Dirichlet convolutions: `∑_q (A ⋆ B)(q) Φ(q) = ∑_d A(d) ∑_e B(e) Φ(de)`. -/
theorem tsum_conv (A B Φ : ℕ → ℝ) (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hs : Summable (fun p : ℕ × ℕ => A p.1 * B p.2 * Φ (p.1 * p.2))) :
    ∑' q, (∑ x ∈ q.divisorsAntidiagonal, A x.1 * B x.2) * Φ q
      = ∑' d, A d * ∑' e, B e * Φ (d * e) := by
  set F := fun p : ℕ × ℕ => A p.1 * B p.2 * Φ (p.1 * p.2) with hF
  have hrange : ∀ p, p ∉ Set.range pairMap → F p = 0 := by
    rintro ⟨a, b⟩ hp
    by_cases ha : a = 0
    · simp [hF, ha, hA0]
    by_cases hb : b = 0
    · simp [hF, hb, hB0]
    exact absurd ⟨⟨a * b, (a, b), Nat.mem_divisorsAntidiagonal.2 ⟨rfl, Nat.mul_ne_zero ha hb⟩⟩, rfl⟩ hp
  have hsig : HasSum (F ∘ pairMap) (∑' p, F p) :=
    (pairMap_injective.hasSum_iff hrange).2 hs.hasSum
  have hfib : ∀ q : ℕ, HasSum (fun c : (q.divisorsAntidiagonal : Set (ℕ × ℕ)) => (F ∘ pairMap) ⟨q, c⟩)
      ((∑ x ∈ q.divisorsAntidiagonal, A x.1 * B x.2) * Φ q) := by
    intro q
    have := Finset.hasSum q.divisorsAntidiagonal F
    convert this using 1
    · rfl
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [hF]; simp only; rw [(Nat.mem_divisorsAntidiagonal.1 hx).1]
  have hL := (hsig.sigma hfib).tsum_eq
  rw [hL, hs.tsum_prod' (fun b => hs.prod_factor b)]
  refine tsum_congr (fun d => ?_)
  rw [← tsum_mul_left]
  exact tsum_congr (fun e => by rw [hF]; ring)

/-- Summability of the convolution side. -/
theorem summable_conv (A B Φ : ℕ → ℝ) (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hs : Summable (fun p : ℕ × ℕ => A p.1 * B p.2 * Φ (p.1 * p.2))) :
    Summable (fun q => (∑ x ∈ q.divisorsAntidiagonal, A x.1 * B x.2) * Φ q) := by
  set F := fun p : ℕ × ℕ => A p.1 * B p.2 * Φ (p.1 * p.2) with hF
  have hrange : ∀ p, p ∉ Set.range pairMap → F p = 0 := by
    rintro ⟨a, b⟩ hp
    by_cases ha : a = 0
    · simp [hF, ha, hA0]
    by_cases hb : b = 0
    · simp [hF, hb, hB0]
    exact absurd ⟨⟨a * b, (a, b), Nat.mem_divisorsAntidiagonal.2 ⟨rfl, Nat.mul_ne_zero ha hb⟩⟩, rfl⟩ hp
  have hsig : HasSum (F ∘ pairMap) (∑' p, F p) :=
    (pairMap_injective.hasSum_iff hrange).2 hs.hasSum
  have hfib : ∀ q : ℕ, HasSum (fun c : (q.divisorsAntidiagonal : Set (ℕ × ℕ)) => (F ∘ pairMap) ⟨q, c⟩)
      ((∑ x ∈ q.divisorsAntidiagonal, A x.1 * B x.2) * Φ q) := by
    intro q
    have := Finset.hasSum q.divisorsAntidiagonal F
    convert this using 1
    · rfl
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [hF]; simp only; rw [(Nat.mem_divisorsAntidiagonal.1 hx).1]
  exact (hsig.sigma hfib).summable

end MS
