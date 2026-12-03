# Broadening T*: Goldbach pairs and uniformity in k (3 Dec 2026, ~09:30-10:00 UTC)

J.S. 09:27 UTC: "Yes, 1 and 2" (1 = Goldbach-pair version, 2 = uniformity in k).

## Prior art (quick check, 2 web searches + 2 pages read)
NOT FOUND: no paper sums the 4-point singular series S({0,N,h,N+h}) over shifts h with a tent weight, and none gives a log H term
uniform in k or N. Pages checked:
- de Melo, Zenodo 10.5281/zenodo.24593785 (27 Nov 2026): Goldbach short-interval mean square under GRH. Only the landing page
  and abstract were read.
- Bhowmik-Grimmelt, arXiv 2607.27282: survey of the exceptional set.
- Montgomery-Soundararajan and Kuperberg 2210.09775 / 2301.06095: these sum 2-point and k-tuple series over sets, not
  translates of a fixed pair.

## 1. Goldbach pairs: exact identity
Correlate Goldbach representations of one N at shift h: count n with n, N-n, n+h, N-n-h all prime. The linear forms are
n, N-n, n+h, N-h-n. Their roots mod p are {0, N, -h, N-h}. The twin set {0,k,h,h+k} has roots {0,-k,-h,-h-k}, and these
match the Goldbach roots when k = -N. Every form has leading coefficient +-1, so each local factor depends only on the number
of roots. The same holds for the pair normaliser (n, N-n), with roots {0, N}. Hence, exactly,
  rho^Gold_N(h) = rho_N(h)   and   F^Gold_N(H) = F_N(H)   for every h and H.
So T* is literally a statement about Goldbach-pair correlations with k = N.

The catch is the regime. T* is proved as H -> infinity with k fixed. Goldbach needs H <= N = k, which is the opposite end.

## 2. Numerics in the Goldbach regime (k >> H)
Code: broad/fk_bigk.py (exact rho via local factors, generic product to 2e6 with tail factor), broad/fit.py.
Method: fit [S(k) F_k(H) - T*-prediction] against log H over H in [300, 1e5]. In this regime there is no T_k term, because
h = +-k is out of range.

Calibration at small k (T* proved), residual slope: k=2 -0.038, 10 -0.044, 14 +0.005, 70 -0.010.
The law with A* = 0 is off by -0.45, -0.32, -0.74 at k = 10, 14, 70.

Large k (k = N >> H), residual slope vs T* (vs the A* = 0 law in brackets):
| k | factorisation | vs T* | vs A* = 0 |
|---|---|---|---|
| 510510 | 2*3*5*7*11*13*17 | -0.22 | -2.12 |
| 1000002 | 2*3*166667 | -0.05 | -0.60 |
| 1999998 | 2*3^3*7*11*13*37 | -0.15 | -1.58 |
| 30030000 | 2^4*3*5^4*7*11*13 | +0.09 | -1.65 |

k = 2p, for 8 primes p near 1e6 (A* ~ 0): +0.18, +0.21, +0.00, +0.07, -0.13, +0.40, -0.11, -0.02. Mean +0.07, spread 0.17.

Reading: the A*(k) law holds in the Goldbach regime too, up to per-N fluctuation of about 0.2 in the fitted slope at
H <= 1e5. A plausible source of that fluctuation is primes in (H, k) dividing h +- k. This is NUMERICAL, not proved.

## 3. Uniformity in k: where the proof depends on k
From hypT_proof_general_k.md v2, k enters in five places:
- 2^omega(k) choices of a_k.
- Bad primes with delta <= 6|h| rad(k).
- O(k/H) terms in the degenerate identity and the J_0 comparison.
- The cutoffs q > H + k.
- Divisor bounds on Li +- k, which are k^eps-uniform.
Expected outcome of the bookkeeping: T* uniform for k <= H^(1-eps), with errors O(k^eps (k/H + o(1))). Not yet done line by line.
The Goldbach regime k >= H is NOT reached by the present proof, because its O(k/H) terms blow up there. It needs a different
treatment: for h << k, h - k and h + k act as large independent numbers.

## 4. Uniformity in k: result of the bookkeeping (3 Dec ~10:20 UTC; desk sketch, not line-by-line)
Merdy's tex re-read (via J.S.'s browser) for the ranges involved:
- The transition band is H/log^4 H < q <= H (log H)^70, so Q ~ H.
- J = log 2Q ~ log H.
- The transition total is O((log J)^6 / J) = O((log log H)^6 / log H).

**Point 1: the target is weaker than o(1).** For the log H coefficient alone (the A*(k) law), we need C_k(H) = o(log H),
not o(1) (Merdy's Remark). That leaves a slack of about (log H)^2 over his transition saving, so any loss polynomial in
tau(k), 2^omega(k) or log k is harmless.

**Point 2: what limits the range of k.** The limit is the sector step R3. When q0 < Q^(1/20) and x = b, the modulus is
n = L a_k a' c <= 6 rad(k) |h| Q^(3/20). This must fall inside the b-sector, n <= Q^(1/5), so as written we need
rad(k) <= Q^(1/20)/(6K). If the sectors are defined on n/a_k instead (a_k is a fixed fifth variable), the unit-average step
costs O(rad(k) Q^(1/5 - 4 delta/5)), which allows rad(k) up to Q^(1/5 - eps).

The other places k enters are mild for k <= H^c:
- O(k/H) in the degenerate identity.
- bad primes delta <= 6|h| rad(k).
- the gcd averages over (hk, n).
- the divisor bounds on Li +- k, which hold by Shiu's theorem for k <= H^A.
- beta_k = O((log log k)^2).

**Expected statement (sketch):**
S(k)F_k(H) + T_k log H = -1/2 log^2 H - (2 gamma + log 4 pi - 1 + A*(k)) log H + o(log H),
uniformly for k <= H^(1/20) (as written), or k <= H^(1/5 - eps) with the sector redefinition.

My earlier guess of H^(1-eps) was too optimistic.

## 5. Why N >= H (the Goldbach regime) needs new input
The general-k phase is r/q = k/(Lq) - k kappa bbar/n (mod 1). For k << H the first term is a small perturbation, about
k/(LQ), and Merdy's sector and transition arguments treat it that way. For k >= Q ~ H, the term k/(Lq) is an arbitrary
phase mod 1 that varies with q. So the sectors no longer produce a clean constant, and the transition sums carry an extra
twist e(hk/(Lq)).

Proving the law for N >= H therefore needs equidistribution of e(hN/(Lq)) against the weights u v v over q ~ H, uniformly
in N. This is a sum of type-I/II shape over the moduli. The numerics (sec 2) say the law survives, so the twist does
average out, but this is new work, not bookkeeping.

## 6. Numerics at N ~ 1e12 (N/H up to 1e8), ~10:40 UTC
Code: broad/fk_huge.py (factors h, h +- N with sympy). Fit over H in [300, 5e4]. Residual slope vs T* (vs the A* = 0 law):
| N | vs T* | vs A* = 0 |
|---|---|---|
| 2*(next prime after 1e12) | +0.13 | (A* ~ 0) |
| 2*(next prime after 3e12) | -0.19 | (A* ~ 0) |
| 7420738134810 = primorial(37)/3 | +0.06 | -2.49 |
| 2*3*5*7*(next prime after 1e10) | -0.04 | -1.32 |
| 10^12 | +0.10 | -0.31 |
The A*(N) law holds far into the Goldbach regime, with the same scatter of about 0.2 as at N ~ 1e6.

## 7. Proof route for N >= H: desk assessment
- **DM Lemma 8 is not the obstacle.** Its constant is absolute and uniform in the numerator alpha, and here alpha = hN.
- **The obstacle is the real phase e(hN/(Lq)).** In the sum over b it varies by about hN/Q over a dyadic range. Partial
  summation therefore loses a factor (1 + hN/Q). Regular boxes have power savings and absorb a loss up to N <= H^(1+eta).
  Exceptional boxes save only O((log J)^4/J) = O((log log H)^4/log H).
- **What that budget gives.** The log H coefficient needs only o(log H), so the budget allows
  N <= H (log H)^(2-eps), i.e. H >= N/(log N)^(2-eps).
- **The full range H <= N.** This needs a power saving in Merdy's exceptional boxes. That is a genuine research problem,
  as hard as strengthening his transition estimate.
- **Cheaper alternative.** Averaging over N in [X, 2X] removes the twist. That would prove the law for all H <= X on average
  over N, or for almost all N. It is the almost-all genre, which the project has deprioritised before (Theorem G).

## 8. Correction to sec 7 (3 Dec ~10:55 UTC, after J.S. chose "N up to H log^2 H")
Re-reading Merdy's parameters shows the sec 7 estimate was wrong. The facts:
- The transition band starts at Q = H/log^4 H.
- The Fourier frequencies run up to K = (log H)^80.
- The twist loss is therefore (1 + K N/Q), up to N (log H)^84 / H.
- The exceptional-box saving is only (log J)^4 / J.

Even with the o(log H) target, this machinery reaches only N <= H/(log H)^C, with C about 80 as written. Tightening K and
the band cutoffs for the weaker target might bring C down to roughly 5-10. Either way it stops SHORT of N = H, and the
Goldbach regime is not reached.

R3 (rad k) is fixable by truncating a_k, since the weights u'(a_k) of large divisors of rad N are tiny (tail << tau(N)/Y).
So the honest uniform statement within reach is k <= H/(log H)^C, not H log^2 H.
