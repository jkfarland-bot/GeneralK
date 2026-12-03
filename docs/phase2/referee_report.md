# Referee report: UNIFORM_K.md (uniformity of Theorem T* in k)

3 Dec 2026. Independent referee (Fable model). Sources read: UNIFORM_K.md, hypT_proof_general_k.md, and Merdy's LaTeX source
(secs 2-6 and App. A.1-A.6, read from the original, not from the outline). Script: three quick checks, described in finding 2, 3, 7.

## Verdict: fixable gaps, no fatal error

T1 (transition range) is correct in substance, and the rate O((log J)^10 / J) is what the recount gives. The Step 4 rate is
correct. Nothing I found breaks uniformity for even k <= H^(1/5-eps). But several stated justifications are wrong or
incomplete as written (findings 3, 4, 5, 6, 8), one factor in k is missing from the transition bound (finding 4), and the
draft contradicts itself in places (finding 9). None of this was checked beyond a proof sketch: I verified exponents and
algebra, not a full write-up.

## Findings

**1. T1 fact 1 (a_k needs no truncation). Correct.**
Location: "Transition range", item 1.
In i-units q = a_k a' b c, so the box product is Q/a_k (the "L" in "Q/(L a_k)" is a slip, harmless). M >= (Q/a_k)^(1/4)/2 >= Q^(1/5)/2.
Every use of M in Merdy's App. A is of one of two kinds. Relative: regular/exceptional threshold, q', q'' <= 2M/J^2000,
N_1 >> M/J^2161, p <= 2M/J^20000, r <= 4M^2/J^20000. Power of Q: R1 has q_1^(-1/8) <= Q^(-1/160) (uses q_0 >= Q^(1/20), not M)
and (sqrt(q_1)/N_1)^(1/4) << (J^161/sqrt M)^(1/4), which is Q^(-1/40+o(1)) instead of Q^(-1/33). The bad-factor lemma needs
only log Y >> J. R2 and R3 do not use M. Confirmed.

**2. T1 fact 2 (phase modulus n' has no prime of k). Correct.**
Location: item 2.
Checked exactly on 3000 random configurations (k with and without 3 | k, a_k = 1 or a prime of k):
r/q = k/(Lq) - (k/g) kappa bbar / n' (mod 1), g = gcd(k, n), n' = 3a'c (L = 6) or a'c (L = 2). The numerator (k/g) kappa is a unit
mod n', so the bad-prime modulus is delta <= 6|h|. This is also what makes fact 3 work: the expansion divisors d | rad k are
invertible mod n'. Note that it contradicts hypT_proof_general_k.md sec 4.4 (A.3: "delta <= 6|h| rad(k)"); update the outline.

**3. T1 fact 3 (Rankin for k-coprimality). Bound true, stated reason does not prove it.**
Location: item 3, "p^sigma <= e^2 for p <= J^2 ... << (log J)^4".
Problem: with p^sigma <= e^2 the product is only << (log J)^(e^2), exponent 7.39, not 4.
Fix: p^(sigma-1) decreases in p, so the worst k is a primorial; its primes are <= (1+o(1)) log k <= J, where p^sigma <= e.
This gives prod << (log J)^e, so the exponent 4 is safe (numerically 35.6 at J = 10^6 against (log J)^e = 1258).
The tail must also be convolved with the generic part of f_1 (split d = d_k d_gen, one factor > sqrt D): the result is
J^(-20) (log J)^4, still enough.

**4. Missing factor in k on the transition bound.**
Location: "So the transition range costs O((log log H)^10 / log H) uniformly in k" and the corrected target.
Problem: the bound on S_h is per value of a_k. Summing over a_k | rad k with weight u'(a_k) gives prod (p-1)/(p-2), and the
normalisation S(k) c_k gives prod p/(p-1); each is of size log log 3k. So the transition term (and the outer-moduli term
O(1/log H)) is (log log 3k)^C (log log H)^10 / log H, a product. The corrected target has the two as separate summands.
Fix: state the product; I get C <= 2 on a quick count (verify). Since log log 3k <= log log H this does not threaten the theorem.

**5. Recount with Lambda. Correct; parameters recomputed.**
With D = Lambda, delta <= J^80: N_1 >> X/Lambda^3. Thresholds Lambda^10 (near-maximal), Lambda^20 (factor scale), Lambda^100 (prime window).
- R1: (q'/N_1)^(1/4) << Lambda^(-7/4); 3^omega moment J^6. Fine.
- E1: N_1 >= M/Lambda^13 >= 2p; (p/N_1)^(1/2) << Lambda^(-43); r >> Lambda^100/J^80; sqrt(r) log(2r)/N_1 << Lambda^(-37) J. Fine.
- E2: (q_3/N_1)^(1/2) << Lambda^(-7/2) (the weakest saving; still beats J^4 log^3 J); q_2 term Lambda^(-87/4); q_1^(-1/8) << Lambda^(-12).
- Bad-factor lemma, first class, eta = 1/(10 log Lambda): the product is (log J)^(O(1)) (with a large constant, about 2e^10), and
  Y^(-eta) = exp(-log Y/(400 log^2 J)) with log Y >> J, so the class is smaller than any power of 1/J. Second class O(log Lambda / J). Fine.
- Exceptional boxes O(J log^4 J); E3 total O(log^8 J / J); times log J twice: O(log^10 J / J). Confirmed.
- Case II ("a1, a2, b near-maximal") still holds: C < B/Lambda^10 <= M/Lambda^10.
Two details to write down: the kept divisor weights now cost up to log log k (from prod (1 + 1/p) over p | k) times log E; they
multiply only terms with a power-of-Lambda saving, never E3. The sibling truncation E can stay at J^40, since (x, a_k) = 1 is
already inside (x, k) = 1.

**6. Sector Step 2 exponent ignores a_k.**
Location: "Step 2 class averaging: O(Q^(1/5 - 4delta/5)) with delta > 1/4".
Problem: in the b-sector b >> Q^(4/5)/a_k, not Q^(4/5) (the density line of the same section uses 3/5). Pointwise at
a_k = H^(1/5) the cost is Q^(1/5 - 3delta/5), which needs delta > 1/3. That is available (delta < 1/2), so no failure.
Fix (better): sum over a_k with its weight. Sum of u'(a_k) a_k^delta = prod (1 + p^delta/(p-2)) <= exp(O((log k)^delta)) = k^(o(1)),
so the cost is k^(o(1)) Q^(1/5 - 4delta/5) with no constraint on k. The same remark applies to Prop 4.2 (small moduli), where a'
lives at scale x/a_k.

**7. Step 4 rate. Correct, two misstatements.**
- Dbar_n(t) = -1/t exactly for t > n and n > 1: verified by algebra (sum mu(d)(1 - 1/d) = -phi(n)/n) and numerically. For n' = 1
  it is 0, and n' = 1 is the removed degenerate family. Lower edge, upper edge, n' > T tail and prime tail: all correct.
- "Dbar_{n'} has bounded variation" is false on (0, infinity): D_0(t) = t{1/t}(1 - {1/t}) has total variation of order log(1/t)
  near 0 (Merdy claims O(1) only per dyadic interval). On the band the variation is << (tau(n')/phi(n')) (log n' + log log H).
  The power saving absorbs it.
- The density error is not "x^(-delta) (log J)^4". At exponent 1 - delta the k-factor is prod over p | k of (1 + p^(delta-1)),
  which is exp(O((log k)^delta)), not a power of log J. It is still k^(o(1)), so harmless. The table entry
  "factor (log log k)^C" for small moduli has the same defect.
Sector error O((log log 3k)^C / log^4 H) plus k/H-type and power-saving terms: agreed.

**8. Other k-entries (question 3). Nothing missed that breaks; three things to state.**
- Outer moduli: tau_64 over Li +- k needs only k <= H; the factor prod (1 + u'(p) 1_{p | i}) is absorbed by 2^omega(i). Fine.
- Reciprocity discard in the transition range costs O(|h| k J^3 / Q) with |h| <= J^80, i.e. k J^83/H, not k (log H)^3/H.
  It is covered by k^(O(1)) H^(-eta), but the corrected target's third term understates it.
- 3 | k: the averaged degenerate term sum v(b) Dbar_b(a_k b/H) is O((a_k/H)^(1-eps)); it tends to 0. The outline calls it
  "a constant that enters beta_k". Check that the Phase 1 closed form does not carry a nonzero contribution from it.
  The actual degenerate sum needs the model sum at scale H/a_k: error (H/a_k)^(-delta/2), weighted sum k^(o(1)) H^(-delta/2).

**9. Internal inconsistencies in the draft.**
The first "Target statement" still has (log log H)^6 (superseded by 10). The table row "Transition: open: needs T1" and the
"truncation at exp(C sqrt(log H))" note are stale. "n' <= 6|h| Q^(3/20)" should be 18|h| Q^(3/20).

**10. The range (question 4). 1/5 binds nowhere.**
I agree with the draft. The smallest margin I found is finding 6 (pointwise delta > 1/3), and weighting removes it.
A simpler route to uniformity: terms with a_k > Lambda have total u'-weight << J^(-40) (log J)^4 by the same Rankin bound, against
mass O(J^3) and |D| = O(1), so they can be discarded outright in the band; then a_k <= H^(o(1)) everywhere. I did not check
this in full. The real constraints are the k/H-type terms and k <= H in the divisor sums. Do not claim H^(1-eps) before the
Q^c margins (R1-R3, sector disjointness, b > H^(1/4) in the sector) are redone with a_k up to H^(1-eps).

**11. Numerics cannot test the claim.**
(log log H)^10 / log H is below 1 only for log H > about 3.6 * 10^15. At H = 2 * 10^5 it is about 800. The numerics test the
main terms and the k/H term, not the uniform error bound; the note should say so.
