# Referee report: two different gaps, F = -alpha log H + beta + o(1)

Date: 3 Dec 2026. Files read: GAPS2.md, PROOF_GAPS2.md, beta12.py, kappa.py, g2.cpp. Merdy's LaTeX source was read from `window._mt` in the open tab (not navigated).

## Verdict: fixable gaps

I found no error in the formulas for alpha or beta. Every algebraic step I could check independently is correct, and my own sieve to H = 1.5e8 agrees with the predicted beta to 1e-3 .. 6e-3, with the gaps shrinking.

The statement is not yet a theorem. The o(1) bound for configurations with two or more large variables does **not** follow from Merdy "verbatim" (finding 1). Until that is repaired the result is a conjecture with a correct heuristic derivation and strong numerical support.

## Findings

### 1. PROOF sec 3 and 3b, "transition range ... Merdy's arguments verbatim" — real gap

- **Problem.** Merdy's Lemma A.2(i) sums over x = a1 with sibling a2 and gets the inverse phase e(C xbar / m) with modulus m = bc only. The sibling drops out because a1 and a2 both have root 0. With roots 0 and d != 0 the sibling stays: summing any one variable gives modulus (bounded factor) x (product of the other three).
- **Where it bites.** Boxes with all four variables near-maximal (scale M ~ Q^(1/4)). In Merdy these are Case I: sum an a-factor, modulus bc ~ M^2, length N >= M/J^2161, and Lemma 6.2 (one-step) works because sqrt(r)/N is small. Here the modulus is ~ M^3:
  - Lemma 6.2 fails, since sqrt(r)/N ~ M^(1/2).
  - Dartyge-Martin Lemma 6.1 needs divisors q2, q3 <= N/J^big with q2 q3 >= M J^big. Merdy's "good" property (one prime factor in [J^20000, Y/J^20000]) does not supply these.
- **No trivial bound.** There are O((log J)^3) such boxes per band, each of mass O(1), so they cannot be discarded.
- **Fix.** A new exceptional-box argument: a stronger "good" notion giving a divisor of prescribed size in two fixed variables, with a mass bound for the complement; or the k-factor Dartyge-Martin/Irving bound that Merdy says he does not need. The counts in Lemma A.1 and the case split must also be redone for four symmetric variables. Boxes with at most three near-maximal variables look like Merdy's Case II (modulus ~ M^2 C) and should go through.
- **Also changed.** The phase numerators become h(c_i - c_j) times units, so the "bad prime" set is the primes dividing 6h k1 k2 d (k1+k2), not 6h. This is harmless but must be said.

### 2. PROOF sec 1, four-variable factorisation — misstated at special primes (code is right)

- **Problem.** "Four pairwise coprime variables a | h, a' | h-d, b | h-k1, c | h+k2" is wrong at p | k1 k2 d (k1+k2). If c = c' (mod p), the local factor would come out as 1 + v_c(p) + v_c'(p) in place of 1 + v_c(p).
- **Fix.** Index the variables by distinct collision residues mod p, as beta12.py does (`col` is a set). Also say that for q | (c - c') the same progression contains two subtracted points.
- **Check done.** I verified that summing the two single-class series for c and c' reproduces the true bracket D - w(c) - w(c') up to one extra D(6q/H, .) on finitely many q, which tends to 0. There is no double count in the limit. The on-lattice / off-lattice merge (c = c' mod p, different mod 6) is also consistent.
- **Minor.** PROOF writes C = prod over all p; GAPS2 writes p >= 5. It is p >= 5. "Merdy's Lemma 2.4" is the weight-mass lemma; the exact reduction is Lemma 2.3.

### 3. PROOF sec 1 and 3b, the identity for F — correct, but state it as below

For h not in E the divisor expansion is finite, so
F = sum over (q, R) of C K V_q(R) [ sum over h = R (mod 6q), h not in E, of w(h) - H/(6q) ] + sum over c in E of w(c).
This is the stated identity. Do not write it through rho(c), which diverges at on-lattice degenerate points. The q = 1 terms are C K(l) D(6/H, l/6) = O(1/H). The term +|E| is correct for all four points, on or off the lattice.

### 4. alpha and the Mellin constant — correct

- kappa_c = C K(c) E_c(0) holds prime by prime: the factor 1/3 = (1/2)(2/3) pairs with K, and r_gen (1 + v_c)(1 - 1/p) = r_p(c)(1 - 1/p).
- Mellin transform 2 zeta(s)/(s(s+1)) = -1/s + (1 - log 2pi) + ... near 0. With F(s) = zeta(1+s) E_c(s) the residue is -E_c(0)[log X + gamma + log 2pi - 1 + E_c'/E_c(0)], X = H/6. This matches sec 2 and the code.
- E_c'/E_c(0) as coded is right, including log 2 + (1/2) log 3.

### 5. beta, sec 3b — derivation correct at heuristic level

- **Integral.** int_0^inf c_h(1/T) dT/T = 1/(2|h|), hence int D(T,s) dT/T = -log|2 sin pi s|. I confirmed this by quadrature of the closed form of D (Merdy Lemma 2.2(i)) at s = 1/3, 1/4, 1/2, 1/5, 1/6, 2/7; agreement 1e-4 (quadrature tail).
- **Unit average.** -Lambda(n')/phi(n') is correct and agrees with Merdy's (1/phi(n)) sum mu(d) log d.
- **Which n' survive.** n' = p_1...p_r x 6/gcd(l - c, 6), since x_p != c (mod p) forces p | n'. So only (m = 1, n' in {2,3}) and (m = p, l = c mod 6) survive. Nothing is missing and nothing is counted twice. For n' in {2,3,6} no equidistribution is needed because |sin| is even.
- **Density.** Dividing by (1 + v_c(p)) only is right; this is Merdy's Step 4.
- **Cross-check.** The m = p term, -kappa_c sum V_c(p) log p / ((p-1)(1 + v_c(p))), equals exactly the shift of the logarithmic derivative that Merdy's master identity produces (z = (u - w)/(1 + w), w = V/(p-1)). So the term is the single-pole analogue of an exact identity.
- **Still to write.** A v-weighted version of Merdy's Prop 4.1 uniform in the modulus 6m; the small-moduli proposition for each of the four classes; disjointness of the four sectors.

### 6. Numerics — support the formula; (10,14) is a convergence effect

Independent sieve (own code, long double sums, F on a grid of 40 points per decade, N = 1.5e8). It reproduces g2.cpp at 1e6. A float reimplementation of the beta formula reproduces all beta12.py values to 1e-5 (this checks coding, not the formula).

Mean of F + alpha log H - beta_pred over H windows:

| pair | 1e6-1e7 | 1e7-5e7 | 5e7-1.5e8 | at 1.5e8 |
|---|---|---|---|---|
| 2,4 | +0.0097 | +0.0024 | +0.0026 | +0.0012 |
| 2,8 | +0.0045 | +0.0068 | +0.0047 | +0.0063 |
| 4,10 | +0.0108 | +0.0065 | +0.0041 | +0.0042 |
| 10,14 | +0.0095 | +0.0069 | +0.0040 | +0.0021 |
| 12,30 | +0.0095 | +0.0055 | +0.0045 | +0.0041 |
| 30,42 | +0.0077 | +0.0046 | +0.0037 | +0.0030 |
| 10,20 (new) | -0.0029 | -0.0006 | -0.0005 | -0.0008 |
| 2,12 (new) | -0.0028 | +0.0006 | -0.0007 | -0.0020 |
| 70,140 (new) | +0.0003 | -0.0013 | -0.0014 | -0.0008 |

- The (10,14) residual falls from 0.0095 to 0.002 between 1e7 and 1.5e8. That is convergence.
- (10,14), (30,42) and (70,140) have the same predicted beta = -1.89491 and residuals of both signs. A missing term in the formula would shift them together.
- Any omitted configuration class would be of size about 0.05 or more (density about 1 times log p/(p-1) times v_p). Nothing of that size is absent.
- **Caveats.** The residuals are mostly positive and decay slowly (roughly a factor 0.6 per decade); (2,8) and (12,30) are flat at +0.004..0.006 over the last decade. The data cannot exclude an offset below about 5e-3 for those pairs. "Within 3e-3 for 8 of 12" at 1e7 is partly luck in the fluctuations (window standard deviation 2e-3 to 8e-3 there). Do not claim a rate for the o(1).

### 7. Citations

GAPS2 cites Zenodo 24649562 for the general-pattern paper; the brief names 24741964 for the k = 2 paper; the tab I read is record 24656865. Fix the record numbers and quote Merdy's results by label (Lemma 2.3, Prop 3.4, Prop 5.2, Prop 6.4, Lemma A.2).

## Summary of required changes

1. Replace "verbatim" in sec 3 by a real argument for four near-maximal variables with distinct roots, or downgrade the theorem to a conjecture (finding 1).
2. Restate the factorisation by residue classes at special primes (finding 2).
3. State the exact identity as in finding 3.
4. Report numerics as window averages with the 1.5e8 data, without a convergence-rate claim (finding 6).

---

# Round 2: section 3c (transition range with distinct roots)

## Verdict: finding 1 is repaired in substance; two bullets must be rewritten

The four-near-maximal case is correct. The three-near-maximal case is wrong as written (R2.2), but Merdy's Type E2 covers it unchanged, so the repair is a deletion. The phase lemma is still asserted, not proved.

## Findings

### R2.1 Four near-maximal variables — Dartyge-Martin parameters hold

With B = 20000, near-maximal meaning scale >= M/J^2000, and N >> M/J^2161:
- q3 = y3/p3 <= 2M/J^B and q2 = y2/p2 <= 2M/J^B, so (q3/N)^(1/2) << J^-8919 and (q2/N)^(1/4) << J^-4459.
- q1 = y1 p2 p3 <= 2M^2/J^(2B), so (sqrt(q1)/N)^(1/4) (log q1)^(1/4) << J^-4459.
- q1^(-1/8): the stated reason "q1 >= y1" is not valid after the bad primes are removed from y1. Use q1 >= p2 p3 >= J^(2B), which gives J^-5000.
- Squarefree and pairwise coprime: yes. p2, p3 > J^B exceed every bad prime for large H, so they survive in the good part.
- Bad-prime classes: delta << J^80 as in Merdy; N_1 is unchanged.
- **Missing sentence.** The factor 3^omega(q1) <= 9 * 3^omega(y1) must be averaged against v(y1) (Merdy Lemma 2.4, k = 3, cost O(J^2)). The saving absorbs it.
- **Fix the definition.** "Lambda = J^A or exp(C log^2 J)" must be Lambda = J^2000. With exp(C log^2 J) no fixed B works.

### R2.2 Three near-maximal variables — wrong as written, and unnecessary

- **Problem 1.** With p restricted to [Z J^B, M^(1/2)/J^B], the complement does not have mass O(log J/J). It is about log(Z J^B)/log(M^(1/2)): order 1 once Z >= M^epsilon. The two-bad-factor bound then fails.
- **Problem 2.** q3 = z <= 2Z < 2M/J^2000 gives q3/N small only if N >> M/J^161, that is, only if x is the largest variable. A merely near-maximal x allows q3/N up to J^161.
- **Fix.** Delete both bullets ("When DM applies", "Large Z") and use Merdy's Type E2 verbatim. Sum the largest variable x. With y1, y2 near-maximal and z small, take q2 = p from a good y1 in Merdy's sense (p in [J^20000, Y/J^20000]), q3 = good part of z, q1 = rest of y1 y2 <= 4M^2/J^20000. His inequalities hold unchanged; the lower bound Z J^B on p is not needed. The partition 1 = G_{y1} + G_{y2} - G_{y1} G_{y2} + B_{y1} B_{y2} and his Lemma 6.3 then give O((log J/J)^2) per box.

### R2.3 Bad mass for "not strongly good" — bound correct, proof incomplete

The bound O(B log J/J) is right, but "as in Merdy (Rankin plus Chebyshev)" does not cover it. Write y = s m with s the J^B-smooth part and every prime of m above z2 = M^(1/2)/J^B. Three classes:
- m = 1: Rankin, O(J^-100).
- m = p: here s can be as large as M^(1/2) J^B, not <= 2J^B as in Merdy. The smooth sum of v(s) is << B log J and the prime sum is O(1/J): total O(B log J/J).
- m = p p' (new class, both primes near M^(1/2)): sum of 1/p over z2 <= p <= 2Y/(s z2) is O(B log J/J), giving O((B log J)^2/J^2).
State these three classes.

### R2.4 Partition and counts — correct

- Eight terms; each has at least two G or at least two B. Complete.
- Four-near-maximal boxes per band number O((log J)^3), not O(J (log J)^3): a safe overcount.
- Assembly: S_h << (log J)^5/J, times log J for frequencies, times log J for bands, gives O((log J)^7/J), not (log J)^6/J. Still o(1).

### R2.5 Regular boxes — unchanged, with one addition

Merdy's Case R1 already takes three fixed factors (q1 = q0 <= 2M, q2, q3 <= 2M/J^2000), so the larger modulus is harmless. Cases R2 and R3 (q0 < Q^(1/20)) need an excluded sector for each of the four classes: summed variable dominant, product of the rest (with the factor 6 and bad part) below Q^(1/5). Sec 3b must treat those four sectors with Merdy's Prop 5.2, Steps 2-3 (v-weighted equidistribution and domination). 3b says "bounded rest", a different range.

### R2.6 Phase lemma — plausible, must be written

By CRT and reciprocity each root term carries xbar, the j = x term up to a factor e(h c_x/(6q)) = 1 + O(|h|/Q), and at a prime of y_j the numerator is h(c_j - c_x) times a unit. It needs a statement and proof like Merdy's Lemma A.2, and an exact-arithmetic test.

### R2.7 Text not updated

In the file I read, sec 1 still says "four pairwise coprime variables" and "Lemma 2.4"; sec 3 still says "Merdy's arguments verbatim"; sec 3b still says "o(1), by Merdy". The announced sec 1 correction is not on disk. Point these at 3c and apply round-1 findings 2 and 3.
