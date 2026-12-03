# Phase 2: uniformity of Theorem T* in k  (draft, 3 Dec 2026)

Goal: Theorem T* with an error term that is explicit in k, valid for all even k <= H^(1/5 - eps).
Method: Merdy (Zenodo 24741964) with k tracked through every step. Credit for the method is Merdy's.

## Target statement
For even k with 1 <= k <= H^(1/5-eps):
  S(k)F_k(H) + T_k log H = -1/2 log^2 H - (2gamma + log 4pi - 1 + A*(k)) log H + beta^h_k + E_k(H),
  E_k(H): see 'Corrected target statement' below (supersedes this line).
eta depends only on eps. The beta^h_k is the Phase 1 closed form (v1.1).

## Prior art (checked 3 Dec)
Nothing found that gives uniform-in-k asymptotics for this shifted-lattice object.
Freiberg (arXiv 2609.33692) and Myung (Zenodo 24746542) study different objects.

## Step-by-step k-tracking

| Step | Where k enters | Cost | Admissible k |
|---|---|---|---|
| Model / master identity | weights u'(p)=1/(p-2) at p|k; fifth variable a_k | exact | all k |
| Degenerate families (3|k) | removed whole | O(k log H / H) | k <= H^(1-eps) |
| Small moduli (Props 4.1-4.3) | via sum |e_k(d)| d^delta << k^{o(1)}, sum u'(a_k) << log log k | factor (log log k)^C | k <= H^(o(1)) loss only |
| Outer moduli | tau_64 sums over L_i +- k | divisor bound in k | k <= H |
| Sectors, Step 1 shift | shift by k | O(k J^3 / H) | k <= H^(1-eps) |
| Sectors, Step 2-3 | phase modulus n' = n/gcd(k,n) | define sectors on n'; the bad part has no primes of k, so n' <= 6|h|Q^(3/20) and R3 is uniform | all k |
| Sectors, Step 4 | needs a rate, not just convergence | partial sums of v at scale H/a_k have power-saving error; band/sector tails O(1/log H) | a_k <= H^(1-eps) |
| Transition (App. A) | coprimality to k | thresholds exp(C log^2 J) | resolved (T1) |

### Transition range: T1 resolved (3 Dec, ~20:05 UTC)
Checked against Merdy's source (sec. 6 and App. A, read in the original LaTeX). Three facts settle it.

1. The a_k factor needs no truncation. The box variables are (a1, a2, b, c) with a1 a2 b c ~ Q/(L a_k) >= Q^(4/5)/L for k <= H^(1/5), so M >> Q^(1/5) instead of Q^(1/4).
   Every place M is used is scale-free (prime extraction: p <= M/J^20000, r <= 4M^2/J^20000, N >> M/J^2161) or only needs M >= Q^c for some fixed c > 0 (q1^(-1/8) <= Q^(-1/160); Rankin in the bad-factor lemma).
   The two cases with q0 < Q^(1/20) use only m = bc > H^(1/4) and the sector bound on n', not M. So the earlier Rankin truncation of a_k is unnecessary.
2. The phase modulus is n' = n/gcd(k, n), which contains no prime of k: a' and b, c are generic (v and u vanish at p | k). So the bad-prime modulus stays delta <= 6|h|, as in Merdy, not 6|h| rad(k).
3. The real k-cost is coprimality: the summed variable must be coprime to k. Merdy's expansions (x v(x) = sum f_1(d); Moebius for the sibling) now carry the primes of k, with f_1(p) = -1 at p | k. Truncating at J^40 is no longer enough, because the tail sum over d | rad k, d > D of 1/d does not decay in J when k has many small primes (Dickman-type, u = 40 fixed).
   Fix: Rankin with sigma = 1/log J. Since omega(k) << J and p^sigma <= e^2 for p <= J^2, prod over p | k of (1 + p^(sigma-1)) << (log J)^4, so the tail is << D^(-1/log J) (log J)^4. Take D = Lambda = exp(40 log^2 J); the tail is then << J^(-40).
   The cost is that interval lengths shrink by Lambda^3, which is larger than any power of J. So Merdy's thresholds J^2000, J^4000, J^20000 are replaced by Lambda^10, Lambda^20, Lambda^100. Every ratio in Lemmas DM / one-step then saves a power of Lambda, and Lambda = H^(o(1)) leaves the Q^c conditions intact.
   Recount: bad-factor mass O(log Lambda / J) = O(log^2 J / J); exceptional boxes O(J (log Lambda)^2) = O(J log^4 J); exceptional total O(log^8 J / J); times log J for the frequencies and log J for the bands: O((log J)^10 / J).

So the transition range costs O((log log H)^10 / log H) uniformly in k <= H^(1/5). Merdy's k = 2 rate was (log log H)^6 / log H; the extra (log log H)^4 is the price of the k-coprimality.

### Step 4 with an explicit rate (sectors)
For fixed (a', c) with n' = 3a'c (L = 6) or a'c (L = 2), n' <= Q^(1/5), the averaged sector term is a Stieltjes integral of Dbar_{n'}(t) against the b-measure, t = a_k a' b c / H.
- Density: sum over b <= x, (b, n'k) = 1 of v(b) = dens * log x + c_{n'} + O(x^(-delta) exp(O((log k)^delta))) (harmonic convolution; the k-coprimality factor is k^(o(1))). The constant c_{n'} drops out of the Stieltjes integral. Dbar_{n'} is of bounded variation on the band (not near 0, where the lower-edge bound is used instead), so the error is O((H/(a_k a' c))^(-delta) k^(o(1))). Summing over a_k with weight u'(a_k) gives sum u'(a_k) a_k^delta <= exp(O((log k)^delta)) = k^(o(1)): still a power saving for k <= H^(1/5).
- Lower band edge (t < log^-4 H): D_0(s) = O(s) gives |Dbar_{n'}(t)| << t tau(n')/phi(n'), so this costs O(log^-4 H) per unit weight.
- Upper band edge (t > T = log^70 H): for t > n', Dbar_{n'}(t) = -1/t exactly (since sum mu(d)/d = phi(n')/n'), so the tail is exactly -1/T. For n' > T, bound the term by tau(n') log n'/phi(n'); the weighted sum over n' > T is << T^(-1+eps).
- Sector cutoff n' <= Q^(1/5): only n' prime survives in the limit, with weight << 1/p^2, so the tail is O(Q^(-1/5)).
- Step 1 shift by k/(Lq): O(k J^3 / H). Step 2 class averaging: O(Q^(1/5 - 4delta/5)) with delta > 1/4.
- The a_k sum carries sum over a_k | rad k of u'(a_k) << log log 3k.
Total sector error: O(log log 3k / log^4 H + k (log H)^3 / H + H^(-eta)). This is smaller than the transition error.

## Corrected target statement
E_k(H) << (log log 3k)^C (log log H)^10 / log H + k (log H)^83 / H + k^(o(1)) H^(-eta)  (C <= 2 on the referee's count, to verify), uniformly for even k <= H^(1/5-eps).
The k/H-type term comes from the reciprocity discard e(hk/(Lq)) in the transition range (O(|h| k J^3/Q) with |h| <= J^80) and, when 3 | k, from the degenerate families. It is the term seen in the numerics at k = 60060.

## Where 1/5 comes from
It does not bind anywhere we checked. With a_k <= k, M >> (Q/k)^(1/4) is still a fixed power of Q for any k <= H^(1-eps), and the other k-costs are k/H-type.
So the method plausibly gives k <= H^(1-eps) with a weaker eta. That is flagged as Phase 2b (side question); it is not claimed here.

## Verdict on Merdy's method (per J.S.: stop following it if it is too limited)
Not too limited: T1 is resolved within his framework (thresholds J^A replaced by exp(C log^2 J)). Earlier note: Every k-dependence is a k^(o(1)) or log log k factor except one, the a_k box scale, and truncation at exp(C sqrt(log H)) handles it, pending T1.
Switch trigger: if T1 fails (the margins cannot absorb an H^(o(1)) loss in M), the fallback is a Bombieri-Vinogradov-type averaging over the a_k-part instead of fixing it. That route was not tried yet.

## Numerics
See big_k.txt (k up to 6*10^4 at H = 2*10^5, i.e. k well past H^(1/5)). Small-k reference: residuals stay within about 0.3 for k = 2, 10 up to H = 2*10^5.

## Open items
1. T1: DONE (see above). Remaining: write Step 4 (sector rate) in full.
2. Step 4 rate: DONE (above).
3. Second reader (different model).
4. Note v1.2.

## Numerics result (H = 2*10^5, h-units residual = LHS - RHS of T*)
- k = 2, 10, 2002, 2018, 20014 (3 does not divide k): residual stays within about 0.5, and shrinks as k/H shrinks (k = 20014: -0.54 at k/H = 1.6, -0.07 at k/H = 0.1).
- k = 60060 (3 | k, large T_k = 10.0): residual about 115 * k/H (34.5 at k/H = 0.30, 67.5 at 0.60). This is the expected O(k log H / H)-type term from the degenerate families, with a large constant when T_k is large. It is negligible for k <= H^(1/5).
- Odd k is outside the theorem (the script divides by zero there, as expected).

## Second reader (Fable, 3 Dec ~20:20 UTC): fixable gaps, no fatal error
Report: referee_report.md. Confirmed T1, n' free of k-primes, the Lambda recount, Step 4 edges (Dbar_n(t) = -1/t for t > n > 1).
Fixed above: product (log log 3k)^C x (log log H)^10 instead of a sum; a_k weighting in sector Step 2 (k^(o(1))); density constant k^(o(1)); reciprocity discard k J^83/H; stale lines.
Open: Rankin product exponent (reason given yields e^2; primorial argument gives (log J)^e, so the bound (log J)^4 stands, but the write-up must use the primorial argument). Note: the error bound is below 1 only for astronomically large H, so numerics cannot test the rate, only the main terms.
