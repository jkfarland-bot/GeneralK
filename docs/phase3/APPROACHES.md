# Phase 3: approaches (3 Dec 2026, ~20:30 UTC)

Roadmap target: Theorem T* uniformly for k <= H/(log H)^C, with C as small as possible.
Phase 2 (v1.2) gives k <= H^(1/5-eps). Its k-costs are the reciprocity discard O(k (log H)^83/H) and, when 3 | k, the degenerate families O(k log H/H).

## 1. Prior art (literature search, 3 Dec)
- **Merdy, Zenodo 24649562 (29 Nov), "Root-summed Fourier proof ... translated prime patterns".** Treats general fixed admissible patterns A, B and gets the LEADING term C (log H)^r. The remainder is a power of log H. It gives no log H coefficient and no uniformity in the pattern. Our pair {0,k} is a fixed pattern there, so the -1/2 log^2 H term for general k is covered by it; the log H coefficient (T*) is not. Credit this in the next note.
- **Merdy, Zenodo 24663574 (30 Nov), cumulants for {0,2,6i,6i+2}:** k = 2 only.
- **Merdy, Zenodo 24573765 (27 Nov, v2):** the earlier k = 2 asymptotic with a log H (log log H)^4 error.
- **Pascadi, arXiv 2611.34917 (26 Nov):** spectral bounds for bilinear and trilinear forms with Kloosterman fractions; power savings. This is a Phase 4 tool (k >> H).
- **Dong-Robles-Zeindler, arXiv 2601.00292 (v3, 23 Nov):** bilinear forms with Kloosterman fractions, sum of alpha_m beta_n e(a mbar/n), saving X^(1/16), with a up to X^(1/10). Also a Phase 4 tool.
- Nothing found on uniform-in-k asymptotics, or on k comparable to H.
- Abstracts only; full texts are not read yet.

## 2. A correction to our own earlier obstacle analysis (BROADEN sec 8)
BROADEN said the twist e(hk/(Lq)) costs a factor (1 + K k/Q) against Merdy's exceptional-box saving (log J)^4/J, so the method stops at k <= H/(log H)^C.
On re-reading Merdy's App. A, that pairing looks wrong:
- The log-only saving comes from the term B_b B_c with two bad factors. That term is bounded ABSOLUTELY (mass of bad factors squared), so it never sees a phase, twisted or not.
- Every term that uses an exponential sum (regular boxes via Dartyge-Martin, prime extraction via the one-step lemma, the G_{a1} term) saves a power of Lambda = exp(40 log^2 J), after Phase 2.
- The twist appears only when summing over b or c (after reciprocity), and as b runs over an interval its variation is at most K k/Q <= k (log H)^84/H. Partial summation costs a factor 1 + k (log H)^84/H, which a Lambda-power saving absorbs for k <= H Lambda^c = H^(1+o(1)).
So the transition range should survive up to k about H^(1+o(1)), not just H/(log H)^C. This needs checking, but if it holds, the error terms are no longer what limits the range.

## 3. What actually changes when k is comparable to H: the main term
With theta = k/H, the k/H terms become main terms. They are no longer errors.
(a) **Sector shift.** After reciprocity the phase is kappa bbar/n' + k/(Lq), with shift s = theta/(L t), where t = q/H. Over short b-ranges the shift is nearly constant, and bbar is equidistributed mod n'. So the sector limit becomes an explicit integral of the unit-averaged D(t, u/n' + theta/(Lt)). This gives a sector constant Sec(theta) with Sec(0) = the Phase 1 value.
(b) **Degenerate families (3 | k).** The combination D(q/H, k/(2q)) - w(k/2) is explicit. Keeping it exactly, instead of using J_0 + O(k/H), gives an explicit function of theta.
(c) **Model terms.** These are independent of the phase. The averaged model and the small and outer moduli carry no theta dependence beyond the local factors, but this should be checked for k up to H^(1+o(1)): a_k | rad k is truncated at Lambda (Rankin, sigma = 1/log J), and Li +- k <= 2H + k.

Conjecture T*(theta): for k = theta H with theta <= Theta fixed (and plausibly k <= H^(1+o(1))),
  S(k)F_k(H) + T_k log H = -1/2 log^2 H - (2gamma + log 4pi - 1 + A*(k)) log H + beta_k(theta) + o(1),
with beta_k(theta) explicit and beta_k(0) = beta_k. The log H coefficient does not change.

Evidence: the Phase 2 numerics already show it. At k = 20014 the residual against beta_k(0) moves smoothly with k/H: -0.07 (k/H = 0.1), -0.04 (0.2), -0.18 (0.4), -0.47 (0.8), -0.54 (1.6). That is a theta-dependent constant, not growing noise. The earlier N ~ 10^12 fits (N/H up to 10^8) measured only the log H slope, which agrees with T*.

## 4. Approaches, ranked
A. **Push Merdy's method to k ~ H (recommended).** Partial summation for the twist, Lambda thresholds, and the main-term changes 3(a)-(c) computed exactly. Deliverables:
   - beta_k(theta) in closed form or as a one-dimensional integral;
   - a numerical check of beta_k(theta) against residuals at theta = 0.1-2 (VM, H up to 10^7);
   - a write-up.
   Risk: a hidden place where k/H enters as an error. The check in sec 2 must be done line by line first (1 day).
   Bearing: k = N is exactly the Goldbach-pair correlation, so this would reach the arithmetically relevant range N ~ H, which the roadmap had put in Phase 4.
B. **Roadmap Phase 3 as written:** k <= H/(log H)^C with the smallest C, using a smaller K and smooth weights (Kuperberg). This is safe but superseded if A works. Its tools (smooth weights) still help reduce log-powers.
C. **Merdy's root-summed Fourier method (24649562)** as an alternative engine. It sums roots prime by prime before absolute values (Parseval). It is simpler and pattern-general, but it gives only the leading term, so it cannot reach the log H coefficient. Use it only as a cross-check of the leading term for k ~ H.
D. **Phase 4 tools (Pascadi; Dong-Robles-Zeindler)** for k >> H, where the twist oscillates and partial summation fails. Their sum shape (bilinear in m, n with e(a mbar/n)) matches our b, c-sums after reciprocity, with a = h k kappa. Check whether the a-range a << X^(1/10) covers h k with k up to H^(1+delta). Park until A is done.

## 5. Next steps if A is chosen
1. Line-by-line check of sec 2 in App. A with the twist kept (the risk item).
2. Derive Sec(theta) and the degenerate term for 3 | k.
3. VM numerics: residuals at k = theta H for several theta and both lattices.
4. Second reader; note v1.3.
