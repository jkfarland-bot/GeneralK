# Referee report: closed form for beta_k (phase1/BETA_K.md, beta2.py)

Date: 3 Dec 2026. Independent pass; everything below was re-derived by hand and recomputed with my own code
(scripts in this folder: mypred.py, ak.py, bk.py, brute.py, fam.py; outputs out_*.txt).

## Summary

| Item | Verdict |
|---|---|
| 1. p \| k term of L2_k, and l_k | CORRECT |
| 2. L = 2: baseline 3 | CORRECT |
| 2. L = 2: Dg_k (residue, E_v'/E_v(0), Lbar_k) | CORRECT (re-derived; confirmed numerically family by family) |
| 2. L = 2: unit-averaged degenerate family has limit exactly 0 | CORRECT (proved below) |
| 2. L = 2: Sec_k | Formula CORRECT per family (confirmed numerically); summing the family limits over p is a GAP (not proved) |
| 2. Other constant contributions | None found |
| 3. Lattice -> h-units conversion | **ERROR for L = 2**: F_k(H) = L B_k(H/L) - 3 + o(1) for both lattices. BETA_K.md gives 2B - 1 when 3 \| k; correct is 2B - 3 |
| 3. beta^h_k | Wrong by +2 S(k) for 3 \| k; correct for 3 not\| k. Fixed formula below |
| 4. Numerics | Predictions reproduced to 1e-9; VM beta_eff values reproduced to all printed digits; k = 6 extended to lattice H = 3e7 |

The lattice-unit closed form beta_k is right as far as I can test it. The only error is in the h-unit conversion for 3 | k.

## Item 1: model piece (CORRECT)

E_z(s) = prod_{p=2,3 (3 only if L=6)} (1 - p^{-1-s})^2 * prod_{p >= 5 or p | k} (1 + z(p) p^{-s})(1 - p^{-1-s})^2.

- Per prime, (log)' at 0 is -log p * z/(1+z) + 2 log p/(p-1), and (log)'' at 0 is log^2 p * [z/(1+z)^2 - 2p/(p-1)^2].
- p = 2: 2 log 2 and -4 log^2 2. p = 3 with L = 6: log 3 and -(3/2) log^2 3.
- Generic, z = 2/(p-3): 0 and -6 log^2 p/(p-1)^2.
- p | k, z = 1/(p-2): log p/(p-1) and (p-2-2p)/(p-1)^2 log^2 p = **-(p+2) log^2 p/(p-1)^2**. As claimed. For p = 3 (L = 2) this is -(5/4) log^2 3, and the code includes it.
- l_k = log 12 + A*(k) (L = 6), 2 log 2 + A*(k) (L = 2). As claimed.
- I re-expanded the residue of Z(s) H^s 2 zeta(s)/(s(s+1)) at 0. With 2 zeta(s)/(s+1) = -1 + I0 s + I1 s^2 + ..., the constant is E(0)[I1 + (2 gamma + l) I0 - bhat], bhat as in BETA_K.md. The log H coefficient is -E(0)(2 gamma + l + log 2 pi - 1), which gives alpha as stated.
- c = A_k L_w E_z(0) = 1/(L S(k)): rechecked prime by prime (A_k factor p(p-4)/(p-2)^2 generic, p(p-2)/(p-1)^2 at p | k, 1 at p = 2).

## Item 2: 3 | k (L = 2)

Starting point (G1 reduction): B = 1 + 2w(k/2) + A sum u v v [D - 1_{0 in class} - w(k/2)(1_{k/2} + 1_{-k/2})], model = 1 + A sum u v v (unit average).

**Baseline 3: CORRECT.**
- The family b = c = 1, a' = 1 lies in both Dg+ and Dg-. Its actual term is J0(a_k/H) - 2w(k/2) and its average (already in the model) is J0(a_k/H), so actual minus average is -2w(k/2).
- For b > 1: D - w(k/2) = J0(a_k b/H) + O(k/H). The O(k/H) terms sum to O(k log H/H).
- So B = model + 2w(k/2) + A sum_{a_k} u'(a_k) [-2w(k/2) + 2 sum_{b>1} v(b) J0(a_k b/H)] - (averaged Dg, b > 1) + C^nd + o(1).
- Since sum_{b>1} v(b) J0(a_k b/H) = sum_{b>=1} v(b) J0(a_k b/H) + 1 + o(1), the non-Mellin constants are
  1 (model) + 2w(k/2) - 2w(k/2) A sum u' + 2 A sum u' -> 3. This is the code's "diag = 2" plus the model's 1.
- The family test below confirms the "+1" directly.

**Dg_k: CORRECT.**
- Residue at s = 0 of zeta(s+1) E_v(s) (H/a)^s 2 zeta(s)/(s(s+1)) is -E_v(0)[log(H/a) + gamma + log 2 pi - 1 + E_v'/E_v(0)].
- E_v'/E_v(0) = log 2 + A*(k) - 2 sum_generic log p/((p-1)(p-3)): correct (p = 2 and p | k give log p/(p-1); generic gives log p (1/(p-1) - 1/(p-3))).
- u'-average of log a_k = sum_{p in P(k)} log p * u'/(1+u') = sum log p/(p-1). Correct. Remark: this equals A*(k), so it cancels the A*(k) in E_v'/E_v(0).
- 2 A E_v(0) sum u' = 2 W0, W0 = W/2: rechecked prime by prime. T_k = 4 W0 S(k) is consistent.
- Simplification (same numbers): Dg_k + Sec_k = -2 W0 (gamma + log 4 pi - 1) - 2 W0 sum_generic log p/((p-1)(p-3)).

**Averaged degenerate family -> 0: CORRECT, and this is a proof.**
- sum_{b>1} v(b) Dbar_b(a b/H) = sum_d f(d) J0(a d/H), with sum_d f(d) d^{-s} = prod(1 + v/(p-1)) prod(1 - v p^{-s}/(p-1+v)) - 1.
- This series converges absolutely at s = 0, J0 is bounded, and J0(0+) = -1. Dominated convergence gives the limit -(1 - 1) = 0.

**Sec_k: formula CORRECT; one GAP.**
- Phase modulus n' = a'c (a_k always cancels against k, also for k = 12, 30). Unit average over theta: Dbar_{n'}(t) = (1/phi(n')) sum_{d | n'} mu(d) J0(t d/n').
- Its integral dt/t is -Lambda(n')/phi(n'): -log p/(p-1) for n' = p, and 0 for composite n'.
- Density of b coprime to p: E_v(0)/(1+v(p)). Weights u(p) (a' = p) and v(p) (c = p), two mirror sectors, times A sum u'.
- Total: -2 W0 sum_p (3/(p-4))((p-4)/(p-3)) log p/(p-1) = -6 W0 sum_generic log p/((p-1)(p-3)). As claimed.
- GAP: each family limit is verified numerically below, but exchanging the limit H -> infinity with the sum over p (and over a') needs Merdy's Step 3 domination for n' = a'c. BETA_K.md already flags this as "by analogy".

**Anything else?** None found.
- p | k never appears in n' (it is absorbed into a_k and cancels against k), so there is no "n' = p with p | k" term.
- Composite n' gives 0 (checked numerically for n' = 35, 77).
- The points +-k/2 lie in a class only for Dg+-; 0 lies in a class only for b = c = 1, where actual = average.
- The O(k/H) corrections and the averaged model inside the sectors vanish in the limit.

**Family-by-family numerical test (fam.py).** Exact sum over generic squarefree b <= 2e6 (plus the exact -H/q tail) for fixed (a_k, a', c):

k = 6, H = 1e5 (lattice):

| family | numeric | predicted |
|---|---|---|
| degenerate a_k = 1 | -8.204297 | -8.204474 |
| degenerate a_k = 3 | -7.447984 | -7.448037 |
| a' = 5 (n' = 5) | -0.138599 | -0.138520 |
| c = 5 | -0.138504 | -0.138520 |
| a_k = 3, c = 5 | -0.138160 | -0.138520 |
| c = 7 | -0.168202 | -0.167479 |
| a' = 7 | -0.166913 | -0.167479 |
| c = 11 | -0.144919 | -0.144466 |
| a' = 5, c = 7 (n' = 35) | +0.001012 | 0 |
| c = 35 | +0.000154 | 0 |

k = 30, H = 1e5: degenerate a_k = 1, 3, 5: -3.879144 / -3.500930 / -3.325016 against -3.879277 / -3.501059 / -3.325197. Sectors n' = 7: -0.08366, -0.08382, -0.08362 against -0.08374. n' = 11: -0.072233 against -0.072233. n' = 77: +0.0004 against 0.

The degenerate prediction is 1 - E_v(0)[log(H/a_k) + gamma + log 2 pi - 1 + E_v'/E_v(0)]; this confirms the residue, E_v'/E_v(0), the log a_k shift and the "+1" (b = 1) bookkeeping to about 2e-4.

## Item 3: h-units (ERROR for L = 2)

F_k(H) - L B_k(H/L) = (L-1) * (lattice weight sum) - (off-lattice weight sum), both with the excluded points removed.
- L = 6: lattice excludes i = 0; off-lattice excludes h = +-k. Result 5(H/6 - 1) - (5H/6 - 2) = -3.
- L = 2: lattice excludes i = 0 and +-k/2; nothing off-lattice is excluded. Result (H/2 - 3) - H/2 = -3.

So **F_k(H) = L B_k(H/L) - 3 + O(k/H) in both cases.** BETA_K.md's "L B - (L-1) + 2[L=6]" equals LB - 3 for L = 6 but gives 2B - 1 for L = 2. It forgets that h = +-k is on the lattice when 3 | k, and B already drops those two points from its "-1" baseline.

Corrected constant:

  beta^h_k = S(k)(L beta_k - 3) + (b_k + T_k) log L + (1/2) log^2 L.

The log L terms in BETA_K.md are correct (rechecked using L S(k) c = 1 and alpha/c = b_k + log L + T_k).

Direct check from the definition of F (bk.py):

| k | h-unit H | F from definition | L B - 3 | BETA_K.md's formula |
|---|---|---|---|---|
| 6 | 2e6 | -82.2743828 | -82.2743888 | -80.2743888 |
| 30 | 2e6 | -72.6531438 | -72.6531738 | -70.6531738 |
| 10 | 6e6 | -96.5282891 | -96.5282858 | -96.5282858 |

The residual differences are 2k/H, as expected.

| k | beta^h_k corrected | beta^h_k per BETA_K.md | S F + T log H + (1/2) log^2 H + b_k log H at H = 2e6 |
|---|---|---|---|
| 2 | 1.0232965 | 1.0232965 | |
| 6 | -2.2780496 | 3.0032449 | -2.2581 |
| 10 | 0.0739587 | 0.0739587 | |
| 30 | -3.5642564 | 3.4774696 | -3.5560 |

## Item 4: independent numbers

**Predictions (mypred.py: own derivation, float64 primes to 2e7 with tails).** They agree with pred.txt to 1e-9:

| k | beta_k | model | Dg | Sec |
|---|---|---|---|---|
| 2, 4 | -0.180842534 | -0.88062752 | | -0.30021501 |
| 6, 12 | +0.030378361 | -0.91240044 | -1.07057832 | -0.98664288 |
| 10 | -0.168762563 | -0.83102067 | | -0.33774189 |
| 14 | -0.188260637 | -0.87553666 | | -0.31272397 |
| 30 | -0.037568647 | -0.90873840 | -1.57548780 | -0.55334245 |
| 42 | -0.018444020 | -0.94474407 | -1.25366334 | -0.82003661 |
| 70 | -0.160887180 | -0.80907271 | | -0.35181447 |

**Direct B_k(H) (bk.py).** numpy sieve with exact local factors; the factorisation was checked against the singular-series definition to 1e-13 (brute.py). beta_eff = B + (c/2) log^2 H + alpha log H, minus the prediction; the last column is the mean over 2000 points in [H/2, H]:

| lattice H | k = 6 point | k = 6 mean | k = 10 point | k = 10 mean | k = 30 point | k = 30 mean |
|---|---|---|---|---|---|---|
| 1e6 | +0.00378 | +0.00193 | -0.00186 | -0.00073 | +0.00115 | +0.00244 |
| 3e6 | +0.00557 | +0.00506 | -0.00029 | -0.00008 | +0.00144 | +0.00151 |
| 5e6 | +0.00585 | +0.00551 | -0.00030 | -0.00018 | +0.00059 | +0.00104 |
| 1e7 | +0.00341 | +0.00236 | +0.00015 | -0.00027 | -0.00020 | -0.00048 |
| 1.4e7 | +0.00259 | +0.00252 | -0.00008 | +0.00002 | -0.00082 | -0.00055 |
| 2e7 | +0.00164 | +0.00236 | +0.00024 | +0.00007 | -0.00037 | -0.00058 |
| 3e7 | +0.00137 | +0.00156 | (not run) | | -0.00033 | -0.00036 |

- My beta_eff values equal the VM values to the printed digits: k = 6: 0.03379 / 0.03297 / 0.03201 at 1e7 / 1.4e7 / 2e7; k = 10: -0.16861 / -0.16884 / -0.16852; k = 30 at 2e7: -0.03794.
- New point: k = 6 at 3e7 gives beta_eff = 0.03175, so the difference is +1.4e-3, down from +1.6e-3 at 2e7.
- k = 10 and k = 30 agree to a few 1e-4, at the noise level.
- k = 6 has been above the prediction since H = 1e6 and is falling slowly (smoothed +0.0055 at 5e6, +0.0016 at 3e7). This is the sign expected if the sector sum over p is not yet complete at finite H (the tail beyond P is about +6 W0/P; +1.5e-3 corresponds to P of order 1e3). I cannot exclude a missing constant of size below about 1e-3 from the totals alone; the family tests above are the sharper evidence.
- Without Dg and Sec the k = 6 value would be off by about 2; a wrong baseline (1 or 2 instead of 3) or a wrong Sec weight would be visible at the 0.1 level.

**Numerical hazard, for anyone repeating this:** A_k must be known to relative accuracy far below 1e-3/H. A truncated Euler product (primes <= 6e7 plus a 4/(N log N) tail) is wrong by 2e-10 relative, which moves B(3e7) by 0.006. ak.py computes A_k from prime-zeta values to 30 digits. My first run had this defect; it is fixed in the numbers above.

## Corrections to make in BETA_K.md
1. h-units: F_k(H) = L B_k(H/L) - 3 + o(1) for every even k, and beta^h_k = S(k)(L beta_k - 3) + (b_k + T_k) log L + (1/2) log^2 L.
2. State that Sec_k rests on interchanging the limit with the sum over n' = p (Step 3 domination for n' = a'c); every individual family limit is now confirmed numerically.
3. Optional: Lbar_k = A*(k), so Dg_k = -2 W0 [gamma + log 4 pi - 1 - 2 sum_generic log p/((p-1)(p-3))].

Not checked here: gk.cpp itself (not on this mount), and Merdy's Step 3 domination for the L = 2 sectors.
