# GeneralK

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24777454.svg)](https://doi.org/10.5281/zenodo.24777454)

Cite as: Joseph S. Farland, *GeneralK*, Zenodo, doi:10.5281/zenodo.24777454 (all versions); v1.0: doi:10.5281/zenodo.24777455.

Preprint: Joseph S. Farland, *Second-order asymptotics for sums of singular series over translates of a prime pair: every even gap, moving windows, and two different gaps*, Zenodo, all versions doi:10.5281/zenodo.24810501 (v1.2: doi:10.5281/zenodo.24886202; v1.0: doi:10.5281/zenodo.24810502). Source in `paper/`; it may be ahead of the latest Zenodo version.

Palomar: the pair-sum and model-sum statements are registered as PALOMAR-2026-12-05-000001, version 2.

**Status and credit.** The method is K. L. Merdy's (Zenodo 10.5281/zenodo.24741964), which this project extends to general gaps. The Lean files have no `sorry` (apart from the Palomar statement stubs in `Challenge.lean`) and use only the standard axioms, but they cover the exact algebra, local identities and model sums, not the global analytic estimates. Those are proved or sketched in the paper and in `docs/`, at the level of rigour of Merdy's preprint, which is itself not yet refereed. None of the proofs has been refereed, and no external human reviewer has checked the mathematics or the Lean statements. The extensions, computations, Lean code and manuscript were developed with the AI assistants Claude (Anthropic) and Codex (OpenAI) under the direction of Joseph S. Farland, who is responsible for the content. The second readings of the paper were done by AI models.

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

The Lean implementation of the scalar model sums and progression bounds is documented below.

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

## Lean: model sums for one and two zeta poles

`Model/` proves, with no `sorry` and only the standard axioms, the engine behind every main term in Merdy's method and in Theorem A (T*). With `J₀(t) = Σ_{j∈ℤ}(1 − t|j|)₊ − 1/t − 1` (Merdy's lattice discrepancy at `s = 0`, minus 1) and `E(s) = Σ_d g(d) d^{−1−s}`:

- one pole, `f = (g/n) ⋆ (1/n)`, i.e. `f(q) = q⁻¹ Σ_{d∣q} g(d)`: `Σ_q f(q) J₀(q/X) = −E(0)(log X + γ + log 2π − 1) − E′(0) + o(1)` (`MS.modelSum_one`; the one-pole analogue of Merdy's Prop. 3.4, which he does not state);
- two poles, `f = (g/n) ⋆ (τ(n)/n)`, i.e. `f(q) = q⁻¹ Σ_{d∣q} g(d) τ(q/d)`: `Σ_q f(q) J₀(q/X) = −½E(0) log²X − (E(0)(2γ + log 2π − 1) + E′(0)) log X + o(log X)` (`MS.modelSum_two`; leading term `MS.modelSum_two_leading`). Merdy's Prop. 3.4 states this for his two weights `u`, `z` with a power-saving error; here the weight is general and the error is `o(log X)`.

Hypotheses: `Σ|g(d)|(1 + log d)^j/d < ∞`. Both statements are part of the Palomar entry: `Challenge.lean` states them (as `MS.model_sum_one_pole`, `MS.model_sum_two_poles`) next to the pair-sum theorem, and `comparator.json` checks all three. Route: `J₀(t) = tψ(1/t) − 1` (`J0`), Dirichlet-convolution interchange (`Conv`), `V(Y) = Σ_m J₀(m/Y)/m = U(Y) − ζ(2)Y` reusing the GS asymptotic (`V`, `One`), `W(Y) = Σ_n V(Y/n)/n = −½log²Y + (1 − 2γ − log 2π) log Y + o(log Y)` via `Σ_{n<N} log n/n = ½log²N + O(1)` and a Cesàro step (`LogSum`, `W`), Tannery (`Two`). The large-moduli estimates that turn these model sums into T* itself (Merdy's sectors and transition range, which use the Weil bound) are not formalised.

## Lean: Merdy's exact reduction for general k (B1)

`Model/Lattice`, `Rho`, `Fact`, `Merdy`, `Reduction` prove, with no `sorry` and only the standard axioms, the exact (non-asymptotic) first step of Merdy's method for every `k ≠ 0`. Here `ρ_k(h) = 𝔖({0,k,h,h+k})/𝔖({0,k})²` is defined as the Euler product of its local ratios `(1 − ν_p({0,k,h,h+k})/p)/(1 − ν_p({0,k})/p)²`.

- Lattice identity: the tent sum over a residue class `h ≡ R (mod m)` is `H/m + D(m/H, R/m)` (`MS.lattice_identity`).
- Euler product split: `ρ_k(h) = G_k · ∏_p e_k(h, p)` for `h ≠ 0, ±k` (`MS.rho_eq_mul`). `G_k` is the constant product of `p(p−4)/(p−2)²` and `p(p−2)/(p−1)²`.
- Merdy's factorisation (`MS.tprod_ek_merdy`, `MS.rho_merdy`): `∏_p e_k(h, p) = F₂₃(h) · Σ_{d ∣ (h,k)} u′(d) · Σ_{a ∣ h} u(a) · Σ_{b ∣ h−k} v(b) · Σ_{c ∣ h+k} v(c)`.
  - `d` is odd and squarefree.
  - `a`, `b`, `c` are squarefree and coprime to `6k`.
  - `u = 2/(p−4)`, `v = 1/(p−4)`, `u′ = 1/(p−2)`.
  - `F₂₃` is the local factor at 2, and at 3 when `3 ∤ k`.
- Exact reduction (Merdy's Lemma 2.3, general `k`; `MS.exact_reduction`): `Σ_{0<|h|<H, h≠±k} (1−|h|/H) ρ_k(h)` equals `G_k Σ_{d,a,b,c,r mod 6} u′(d)u(a)v(b)v(c) F₂₃(r)` times a tent sum over one class of `h`.
- Each class is a single residue class modulo `M = lcm(d,a,b,c,6)`, or it is empty (`MS.cond_iff`). Its tent sum is `H/M + D(M/H, h₀/M)` minus the excluded points `0, ±k` (`MS.class_sum`, `MS.sum_Sset_filter`).

The method is K. L. Merdy's (Zenodo 24741964). These theorems are not part of the Palomar entry.

## Lean: the unequal-gap phase and lattice integral

`Model/UnequalGapPhase.lean` proves the phase decomposition in Section 7 of the manuscript.
`MS.crtPhase_exact` gives the integer factorization, `MS.crtPhase_mod_one` gives the real phase
identity with an explicit integer summand, and `MS.crtPhase_exists` supplies the inverse for positive
coprime moduli. These declarations are included in `Axioms.lean`.

`MS.Dlat_unitAverage_integral` in `Model/LatticeIntegral.lean` gives the integral of the
reduced-residue average against `dt/t` as `-Λ(n)/φ(n)` for every `n > 1`.
It combines the absolutely integrable dilation difference in `Model/DlatDilation.lean`
with the existing reduced-residue Möbius formula.

`MS.Dlat_logAbsSine` in `Model/LogSineCutoff.lean` gives the individual integral
`-log |2 sin (π s)|` for every nonintegral phase `s`. The finite-cutoff identity reduces
the case `0 < s < 1` to Stirling's limit and Euler's sine product.

For a collision at position `θ` relative to the window, `MS.movingDlat_eq` expresses
`D(t, θ/t)` as a linear combination of rescaled zero-phase discrepancies.
`MS.Dlat_moving_unitAverage_integral` integrates the translated reduced-residue average
against `dt/t`, giving `-max(0, 1 - |θ|) Λ(n)/φ(n)`.

The four one-variable sectors are disjoint and have an explicit residual denominator
(`Model/UnequalGapSectors.lean`). `Model/UnequalGapEqui.lean` proves a one-pole
progression estimate on every interval `(A,B]` with error at most
`4 (A+1)^(−δ) Σ |e(d)| d^δ` per unit class. `Model/UnitPhaseAverage.lean`
proves that the inverse phase is uniformly distributed over the units of its
reduced denominator. `MS.inverseResidueDlatAverage_integral` combines that
finite average with the moving integral.

`Model/MovingModel.lean` proves the absolutely convergent moving one-pole model
and its asymptotic at each fixed collision position. The logarithmic coefficient
is multiplied by the tent weight, and `MS.movingModel_one_tendsto_outside` gives
the finite limit at or beyond the window edge.

The quantitative moving model estimate `MS.movingModel_one_error_bound` is uniform
in the collision position. `Model/WConstant.lean` derives the finite term of the
two-pole model through the square-root estimate for the one-pole remainder and
an improper Riemann-sum limit. `Model/FiniteCorrelation.lean` proves the finite
Goldbach autocorrelation and window identities, and the Cauchy–Schwarz comparison
(`MS.finiteAutocorrelation_error_le`) that passes squared-error control to a shifted correlation.

`Model/GoldbachRepresentations.lean` defines the ordered prime-only and von Mangoldt
Goldbach counts, proves that they agree with the inclusive convolutions over `Finset.range (N + 1)`,
and bounds the prime-power correction: `0 ≤ R_Λ(N) − R_p(N) ≤ 2Q(N)(log N)²`, where `Q(N)` counts
proper prime powers below `N` (`MS.goldbachMangoldtWeight_sub_primeWeight_le`), and in explicit form `≤ (4/log 2)√N (log N)³` for the inclusive convolutions (`MS.goldbachRange_primePowerCorrection`). `Model/GoldbachExceptions.lean`
turns this into exception bounds. Every even target in `[X, 2X]` with no prime-pair representation
contributes at least `(N𝔖(N) − 2Q(N)(log N)²)₊²` to the von Mangoldt squared error, so the number of
exceptions is at most that squared error divided by `(2C₂X − 2Q(2X)(log 2X)²)²` when the margin is positive
(`MS.binaryGoldbachExceptions_card_le_mangoldtSquareError`). The squared-error estimate itself is
analytic and is not formalised.

`Model/AveragedGapLocal.lean` checks the complete local means for independent
gaps and a shared gap. `Model/FixedDifferenceLocal.lean` checks the local means
for gaps with a prescribed difference. `Model/UnequalGapEuler.lean` splits
the infinite product into a generic baseline and a finite correction and
proves the mean-one identity for each finite truncation. The exact weighted
residue expansion is in `Model/UnequalGapReduction.lean`, with its CRT classes
and shifted tent sums in `Model/UnequalGapSelectedLattice.lean`.
`Model/UnequalGapWindow.lean` gives the exact lattice formula for
the full Euler correlation on each exceptional residue class.
`Model/FiniteResidueMean.lean` bounds residue sampling errors, and
`Model/TentWidth.lean` gives the exact identity for rectangular-width averages.

## Growing gaps, test weights, and Goldbach averages

- [Moving unequal gaps](docs/gaps2/proportional.md) gives the uniform expansion for distinct positive even gaps up to $H\exp(J^{1/4}/(\log J)^B)$ with $J=\log(2H)$ and fixed $B>5/4$. It includes a reproducible sieve check.
- [Moving single gaps](docs/phase3/logarithmic-range.md) gives the corresponding expansion at a common gap with fixed $B>3/4$.
- [Averages over distant gaps](docs/gaps2/averaged-far-gaps.md) gives the averaged asymptotic for independently sampled gaps and the quadratic logarithmic polynomial for a shared gap.
- [Distant gaps in a fixed ratio](docs/gaps2/averaged-scaled-gaps.md) gives the one-pole expansion for gaps $ak,bk$ sampled through a common even $k$.
- [Distant gaps with a common affine parameter](docs/gaps2/averaged-affine-gaps.md) extends the one-pole expansion to $ak+u,bk+v$, including vanishing logarithmic coefficients.
- [A limit law at proportional gaps](docs/gaps2/proportional-gap-limit-law.md) gives the distribution and moments of the logarithmic coefficient for two independently sampled proportional gaps.
- [Distant gaps with a prescribed difference](docs/gaps2/averaged-fixed-difference.md) gives a power-saving expansion in every fixed polynomial range and a stretched-exponential error bound for the complete model up to $|d|\le H^{(\log\log(2H))/20}$.
- [Primorial differences](docs/gaps2/primorial-difference-obstruction.md) give a limit on uniformity through a hybrid Euler product and the Dickman distribution.
- [Rectangular-window averages](docs/gaps2/rectangular-average.md) gives shrinking-width formulas and the endpoint profile, including power-shrinking widths for distant gaps with a prescribed difference.
- [Larger fixed patterns](docs/gaps2/higher-patterns.md) evaluates the extracted coefficients and identifies several unconditional cases beyond prime pairs.
- [General test weights](docs/gaps2/smooth-weights.md) extends the moving-gap and prescribed-difference formulas to translated tents and compactly supported weights whose weak derivative has bounded variation.
- [Goldbach representation counts](docs/gaps2/prime-correlation.md) gives the finite correlation identities, a first-order averaged prime-counting theorem, and diagonal terms at secondary scale.
- [Short intervals of targets](docs/gaps2/short-target-correlation.md) outlines the first-order Goldbach target correlation on intervals of length at least $X/(\log X)^B$, from the classical cutoff mean-square estimate.

## Lean: Merdy's small moduli and averaged model for general k (B3)

`Model/Shape`, `Mult`, `Weights`, `Masses`, `Equi`, `Small`, `Outer` prove, with no `sorry` and only the standard axioms, the analytic inputs of Merdy's Sections 2–4 for every `k ≠ 0`. Constants are explicit.

- Shape of `D` (Merdy's Lemma 2.2): the closed form `D(t,s) = t(ψ(s−1/t)/2 + ψ(s+1/t)/2 − ψ(s))` with `ψ(x) = {x}(1−{x})` (`MS.Dlat_formula`). Also `|D| ≤ t/4`, `|D| ≤ 1`, Lipschitz in `s` and in `t` (`MS.Dlat_abs_le`, `MS.Dlat_abs_le_one`, `MS.Dlat_lip_s`, `MS.Dlat_lip_t`).
- Euler normalisations (Lemma 3.2, stated by Merdy for `u` and `z`; the one-pole `v` case is the analogue): `v = (1/n) * e₁` and `u = (1/n) * (1/n) * e₂` with `Σ |e(d)| d^δ < ∞` for `0 ≤ δ < 1/2` (`MS.summable_e1_v`, `MS.summable_e2_u`).
- Weight masses (Lemma 2.4): `Σ_{A<n≤B} v(n) = O(1)` and `Σ_{A<n≤B} u(n) = O(log B)` on dyadic blocks (`MS.mass_v_dyadic`, `MS.mass_u_dyadic`).
- Prop. 4.1, uniform residue distribution: for `c` coprime to `m` and `B ≤ 2A+1`, `|Σ_{A<n≤B} ([n ≡ c] − [(n,m)=1]/φ(m)) u(n)| ≤ 48 A^{−δ} Σ |e₂(d)| d^δ`, uniformly in `m` and `c` (`MS.prop41`). The proof uses the hyperbola method for `τ(n)/n` in a class (`MS.tau_class_bound`).
- Prop. 4.2, small moduli, for one modulus `m` and any split point `Y` (`MS.small_modulus`): the class model minus its unit average is at most `φ(m) · 144 E_δ Y^{−δ}/(1−2^{−δ}) + (Yτ/2) Σ_{a≤Y} |u(a)|`, where `τ = m/H`. Merdy's choice of `Y` gives his `H^{−δ/(1+δ)}` saving.
- Prop. 4.3 reduction: `Σ_{c mod n} D(t, c/n) = D(t/n, 0)` and `Σ_{(c,m)=1} D(t, c/m) = Σ_{d∣m} μ(d) D(td/m, 0)` (`MS.Dlat_dist`, `MS.Dlat_units`). So the averaged model at modulus `m` is a Möbius combination of model sums (`MS.averaged_model`).
- Prop. 4.3, averaged model over large moduli: for `m > 1` the unit-averaged model is at most `2τ(m) Σ_{a≤X} |u(a)|` (`MS.avg_term`), and the moduli `m > M` together give `O(M^{−δ} log² X)` for weights with `Σ w(m)τ(m)m^δ/φ(m) < ∞` (`MS.avg_tail`, `MS.prop43`). This is Merdy's bound with `log² X` in place of `log H`; it is still `o(1)`.
- Prop. 5.1, small `q`: for a nonnegative four-pole weight `(1/n)^{*4} * e` (such as `u * v * v`), the moduli `q ≤ Q₀` contribute at most `(Σ|e|)(1+log 2) Q₀ (1+log Q₀)³/(2H)` (`MS.outer_small`, via `MS.weighted_mass`). For `Q₀ = H/log⁴ H` this is `O(1/log H)`.
- Prop. 5.1, large `q`: the inputs of Merdy's majorant argument. The divisor moment `Σ_{n≤Y} τ_j(n) ≤ Y(1+log Y)^j` (`MS.tauj_moment`). The pointwise bound `F(n)³ ≤ τ_1331(n)` for the divisor sums `F(n) = Σ_{a∣n} w(a)a` of the weights (`MS.Fdiv_cube_le`). The triple moment `Σ_{0<|h|<H, h≠±k} F_u(|h|)F_v(|h−k|)F_v(|h+k|) ≤ 2(H+|k|)(1+log(H+|k|))^1331`, using AM–GM where Merdy uses Hölder (`MS.triple_moment`). The mean-part tail `Σ_{Q<q≤X} g(q)/q ≤ 2K(1+log X)^j/Q` (`MS.weighted_tail`). With `q/Q₀` as the majorant, the moduli `q > Q₀` contribute `O_k(H(log H)^1331/Q₀)`. This is Merdy's argument with a larger, fixed power of `log H`: the cut-off becomes `Q₀ = H(log H)^1338` in place of `H(log 2H)^70`.

The method is K. L. Merdy's (Zenodo 24741964). These theorems are not part of the Palomar entry.
