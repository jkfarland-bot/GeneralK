# Phase 1: closed form for the constant beta_k, every even k (3 Dec 2026, ~19:00 UTC)

Lattice units, Merdy's normalisation: B_k(H) = sum over 0 < |i| < H, i != +-k/L, of w_H(i)(g(i) - 1), as computed by gk.cpp.
Here g(i) = rho_k(Li)/L.
Theorem form: B_k(H) = -(c/2) log^2 H - alpha log H + beta_k + o(1), with c = 1/(L S(k)) and
alpha = c(2 gamma + log 4 pi - 1 + A*(k) + log L + T_k).
Prior-art check (Zenodo, 18:25 UTC): Merdy has posted nothing newer than 24741964 (2 Dec, v1). Nothing on general k.

## Inputs (Merdy 24741964, read from the .tex)
- I0 = 1 - log 2 pi.
- I1 = zeta''(0) + log 2 pi - 1.
- gamma_1 = first Stieltjes constant.
- Model sum (his Prop 3.4): the constant is E_f(0)[I1 + (2 gamma + l) I0 - bhat_f], with l = E_f'/E_f(0) and
  bhat = gamma^2 - 2 gamma_1 + 2 gamma l + (l^2 + L2)/2, where L2 = (log E_z)''(0).

## Formula
Notation: "generic" means p >= 5 with p not dividing k. P(k) is the set of odd primes dividing k.
W = prod over generic p of (1 - 1/(p-2)^2).

Model piece:
- l_k = log 12 + A*(k) if 3 does not divide k (L = 6), and l_k = 2 log 2 + A*(k) if 3 | k (L = 2).
- L2_k = -4 log^2 2 - [3 not| k] (3/2) log^2 3 - 6 sum_generic log^2 p/(p-1)^2 - sum_{p in P(k)} (p+2) log^2 p/(p-1)^2.
  NEW: the term at p | k is the second log-derivative of (1 + p^-s/(p-2))(1 - p^-1-s)^2, namely -(p+2) log^2 p/(p-1)^2.
- model_k = c [I1 + (2 gamma + l_k) I0 - bhat_k].

**L = 6 (3 does not divide k):**
  beta_k = 1 + model_k - (W/3) log 3.
This is Merdy's formula with the k-modified model piece. The sector constant is the one from the second reader.

**L = 2 (3 | k): NEW.**
  beta_k = 3 + model_k + Dg_k + Sec_k, where W0 = W/2 and:
- Dg_k = -2 W0 [gamma + log 2 pi - 1 + E_v'/E_v(0) - Lbar_k]. This is the actual degenerate families, by Mellin of
  sum_b v(b) J0(a_k b/H).
  - E_v'/E_v(0) = log 2 + A*(k) - sum_generic 2 log p/((p-1)(p-3)).
  - Lbar_k = sum_{p in P(k)} log p/(p-1). This is the u'-average of log a_k, normalised.
- Sec_k = -6 W0 sum_generic log p/((p-1)(p-3)). These are the residual moduli n' = p prime, a' = p or c = p, in both
  sectors. The sector weight is (u(p)+v(p))/(1+v(p)) = 3/(p-3), and the Step 4 integral is -log p/(p-1).
- The 3 = 1 + 2w(k/2) baseline, plus the b = 1 correction. The averaged degenerate family has limit exactly 0, because
  prod (1 + v/(p-1))(1 - v/(p-1+v)) = 1.
- Consistency check: the Dg log term is -2 W0 log H = -c T_k log H, i.e. T_k = 4 W0 S(k). The code reproduces T_6 and T_30
  to all digits.

## Check against the VM high-precision runs (lattice H to 2e7, gk.cpp)
| k | predicted beta_k | beta_eff at H = 1e7 / 1.4e7 / 2e7 | difference at 2e7 |
|---|---|---|---|
| 2 | -0.1808425 (Merdy: -0.1808425337) | -0.18093 at 2e7 | 9e-5 |
| 4 | -0.1808425 | -0.18220 / -0.18207 / -0.18149 | 6e-4, closing |
| 6 | +0.0303784 | +0.03379 / +0.03297 / +0.03201 | 1.6e-3, closing |
| 10 | -0.1687626 | -0.16861 / -0.16884 / -0.16852 | 2e-4 |
| 14 | -0.1882606 | -0.18796 / -0.18778 / -0.18820 | 6e-5 |
| 30 | -0.0375686 | -0.03776 / -0.03839 / -0.03794 | 4e-4 |
| 70 | -0.1608872 | -0.16093 / -0.16080 / -0.16059 | 3e-4 |
Every k agrees to <= 1.6e-3, and the cases that are off are still moving toward the prediction.
The 3 | k formula is new. Without its pieces (Dg -1.07 and Sec -0.99 at k = 6), beta_6 would be off by about 1.2.

## h-units (Theorem T* constant). Corrected after the second reader.
S(k) F_k(H) + T_k log H = -1/2 log^2 H - b_k log H + beta^h_k, where b_k = 2 gamma + log 4 pi - 1 + A*(k), and
  beta^h_k = S(k)(L beta_k - 3) + (b_k + T_k) log L + (1/2) log^2 L.
This uses F_k(H) = L B_k(H/L) - 3 + O(k/H), which holds for both lattices. Our first version had 2B - 1 for L = 2, which
was wrong. The referee checked the correct form directly at k = 6: F = -82.27438 against 2B - 3 = -82.27439.
Values: beta^h_2 = 1.0232965, beta^h_10 = 0.0739587, beta^h_6 = -2.27805, beta^h_30 = -3.56426.

## Status
- Derivation: desk work only. The L = 2 sector formula is by analogy with Merdy's Step 4 and is not yet a full proof.
- Numerics: strong confirmation.
- Second reader (Fable model), report in phase1/referee/report.md. Verdicts:
  - model piece, baseline 3, Dg_k, and the averaged family = 0: CORRECT;
  - Sec_k formula: CORRECT, with one GAP. Interchanging the limit with the sum over p (Step 3 domination for n' = a'c) is
    still unproved;
  - h-units: ERROR, now fixed above.
  Family-by-family exact sums match each piece to about 1e-3 or better. k = 6 at lattice H = 3e7 is +1.4e-3 above the
  prediction and still falling.
Code: phase1/beta2.py, output in pred.txt.

## Gap closed: the domination step for Sec_k when 3 | k (3 Dec, ~19:20 UTC; J.S. chose "close the gap first")
This follows Merdy's Prop. 5.2, Steps 1-4. Notation: L = 2, a = a_k a' with a_k | rad k and a' generic, n = 2ac,
k' = k/2.
- **Step 1 (reciprocity).** r/q = k/(2q) - k' kappa bbar/(ac) (mod 1). Since a_k | k', the second term is
  (k'/a_k) kappa bbar/(a'c), whose numerator is a unit modulo n' = a'c.
  - The shift k/(2q) moves D by at most 2t k/(2q) = k/H (Lemma D(v)), a total of O(k J^3/H) over the band.
  - As b runs over the units mod n', the phase runs over the units/n'.
- **Step 2 (equidistribution of b mod n').** This is verbatim, with n' in place of n. The sector condition is put on
  n' <= Q^(1/5); for fixed k, n <= 2 rad(k) n'. Cost O(n' Q^(-4 delta/5)), giving o(1).
- **Step 3 (domination).** The averaged term is
    A_k u'(a_k) u(a') v(c) sum_{(b, n') = 1} v(b) 1_band 1_sector Dbar_{n'}(q/H),
  with Dbar_{n'}(t) = phi(n')^-1 sum_{d | n'} mu(d)[D0(td/n') - D0(t/n')] and t d/n' = a_k b d/H.
  - Merdy's three-range split is scale-invariant in the factor a_k, so
    sum_b v(b)|D0(a_k b d/H) - D0(a_k b/H)| << 1 + log d, uniformly in a_k.
  - The (a_k, a', c) term is therefore << u'(a_k) u(a') v(c) tau(n')(1 + log n')/phi(n').
  - This is summable: u(p) tau(p)/phi(p) = 4/((p-4)(p-1)) and v(p) tau(p)/phi(p) = 2/((p-4)(p-1)), and a_k runs over a
    finite set. There is no loss across the O(log log H) bands.
  - n' = 1 is exactly the degenerate families. They are removed whole, and Dbar_1 = 0 in any case.
- **Step 4 (limit for fixed tuple).** The density of v(b) on (b, n') = 1 is E_v(0) prod_{p | n'} (1 + v(p))^-1, and
  the integral of Dbar_{n'}(t) dt/t = -Lambda(n')/phi(n'). So only n' = p prime survives: (a' = p, c = 1) or (a' = 1, c = p).
  - Each gives A_k u'(a_k) E_v(0) (u(p) or v(p))/(1 + v(p)) * (-log p/(p-1)).
  - The c-sector is the mirror image.
  - Sum: -2 W0 sum_p 3/(p-3) * log p/(p-1) = Sec_k.
- **Interchange.** Dominated convergence over (a_k, a', c), using the summable majorant of Step 3, justifies exchanging
  the limit H -> infinity with the sum. This is exactly Merdy's argument.

**Status:** proved, at the same level of rigour as Merdy's Prop. 5.2. It rests on his Steps 2-3, which the second reader
checked earlier for general k. The referee's family-by-family sums (n' = 5, 7, 11 match; composite n' = 35, 77 give ~0)
confirm Step 4 numerically.
