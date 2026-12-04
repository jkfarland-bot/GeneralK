# GeneralK

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24777454.svg)](https://doi.org/10.5281/zenodo.24777454)

Cite as: Joseph S. Farland, *GeneralK*, Zenodo, doi:10.5281/zenodo.24777454 (all versions); v1.0: doi:10.5281/zenodo.24777455.

Theorem T*: the secondary (log H) term in the mean of the pair-correlation sum for prime pairs (p, p+k), for every even k.
The proof adapts Merdy's method (Zenodo 24741964, k = 2) to general k. The written proof is in `docs/proof_outline.md`.

## Lean (tier 1: the exact algebra)

`HypT/` has 409 lines with no `sorry`. Every theorem depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`); `Axioms.lean` prints them.

- `HypT/Local.lean` covers the prime-by-prime facts:
  - Merdy's weights, with z(p) = 2/(p-3).
  - The new weight 1/(p-2) at primes dividing k.
  - The mean-one normalisations and the local singular-series factors.
  - The log-derivative coefficients: 0 at generic primes and 1/(p-1) at primes dividing k. This is the source of A*(k).
  - The local form of the T_k identity.
- `HypT/Phase.lean` covers the reciprocity law, the general-k CRT phase formula, the unit-average bijection and the exact shape of J_0.
- `HypT/Lattice.lean` proves the degenerate-family identity D(q/H, k/(2q)) - w(k/2) = -H/q for q >= H + k (the 3 | k case).
- `HypT/Beta.lean` holds the local identities behind the closed form of β_k: the second log-derivative coefficients, the sector weight 3/(p-3), and the vanishing of the averaged degenerate family.

The analytic estimates (model-sum asymptotics, the Weil bound, the Dartyge-Martin Lemma 8) are not formalized.

Build: `lake exe cache get && lake build`, then `lake env lean Axioms.lean`.

## Lean: second-order pair singular-series average (Palomar entry)

`GS/` is a complete Lean 4 / Mathlib proof, with no `sorry` and only the standard axioms, of

$$\sum_{0<|h|<H}\Bigl(1-\frac{|h|}{H}\Bigr)\bigl(\mathfrak S(h)-1\bigr) = -\log H + 2 - \gamma - \log 2\pi + o(1),$$

where $\mathfrak S(h)$ is the Hardy–Littlewood singular series of $\{0,h\}$. This is the $k=2$ case of Montgomery–Soundararajan (2004) and matches Goldston (1992) at the main-term level.

- `Challenge.lean`: the statement and its three definitions (twin prime constant, pair singular series, Fejér sum), plus the two model-sum statements below and `J₀`, Mathlib only.
- `Solution.lean`: the same statement, proved by `GS.fejerSum_add_log_tendsto`.
- `comparator.json`, `formalization.yaml`, `scripts/`: Palomar packaging, adapted from the PalomarTemplate; `scripts/verify-comparator.sh` runs `lake comparator` (needs `bubblewrap`, so CI runs it).

Proof route (files in `GS/`): exact reduction `F(H) = 2C₂ Σ_d h(d) U(H/2d) − (H−1)` (`Reduce`, `Phi`); `U(Y) = ζ(2)Y − log Y + 1 − γ − log 2π + o(1)` via a Riemann sum for `∫₀¹ ψ(1/u) du = 2 − log 2π` and Stirling (`Riemann`, `Psi`, `M1`, `Tail`, `U`); Euler products for `Σh`, `Σh/d`, `Σh·log d` (`H`, `Summ`, `Euler`, `Log`); Tannery's theorem (`Main`).

Submission to Palomar is at https://submit.palomar-registry.org/ with the full commit SHA, after CI passes.

## Lean: Merdy's model sums for one and two zeta poles

`Model/` proves, with no `sorry` and only the standard axioms, the engine behind every main term in Merdy's method and in Theorem A (T*). With `J₀(t) = Σ_{j∈ℤ}(1 − t|j|)₊ − 1/t − 1` (Merdy's lattice discrepancy at `s = 0`, minus 1) and `E(s) = Σ_d g(d) d^{−1−s}`:

- one pole, `f = g ⋆ (1/n)`: `Σ_q f(q) J₀(q/X) = −E(0)(log X + γ + log 2π − 1) − E′(0) + o(1)` (`MS.modelSum_one`, Merdy's Prop. 3.4 with `j = 1`);
- two poles, `f = g ⋆ (τ(n)/n)`: `Σ_q f(q) J₀(q/X) = −½E(0) log²X − (E(0)(2γ + log 2π − 1) + E′(0)) log X + o(log X)` (`MS.modelSum_two`; leading term `MS.modelSum_two_leading`).

Hypotheses: `Σ|g(d)|(1 + log d)^j/d < ∞`. Both statements are part of the Palomar entry: `Challenge.lean` states them (as `MS.model_sum_one_pole`, `MS.model_sum_two_poles`) next to the pair-sum theorem, and `comparator.json` checks all three. Route: `J₀(t) = tψ(1/t) − 1` (`J0`), Dirichlet-convolution interchange (`Conv`), `V(Y) = Σ_m J₀(m/Y)/m = U(Y) − ζ(2)Y` reusing the GS asymptotic (`V`, `One`), `W(Y) = Σ_n V(Y/n)/n = −½log²Y + (1 − 2γ − log 2π) log Y + o(log Y)` via `Σ_{n<N} log n/n = ½log²N + O(1)` and a Cesàro step (`LogSum`, `W`), Tannery (`Two`). The large-moduli estimates that turn these model sums into T* itself (Merdy's sectors and transition range, which use the Weil bound) are not formalised.
