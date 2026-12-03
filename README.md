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
