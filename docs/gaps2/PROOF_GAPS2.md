# Two different gaps: proof sketch for the log H law (3 Dec 2026)

Theorem (target). For fixed even k1 != k2, with d = k1 - k2 and E = {0, d, k1, -k2}:
  F_{k1,k2}(H) = -alpha log H + beta_{k1,k2} + o(1),   alpha = sum over c in E of kappa_c,   kappa_c = prod_p (1 - 1/p) r_p(c).
The constant beta_{k1,k2} is given in closed form in GAPS2.md (sec 'Closed form for beta'); derivation in sec 3b below.

## 1. Exact reduction
Write r_p(x) for the local factor of rho at h = x mod p. Its mean over x is 1 (Gallagher), so r_p = 1 + e_p with sum over x of e_p(x) = 0. Then rho(h) = sum over squarefree q of E_q(h), with E_q(x) = prod over p | q of e_p(x mod p).
For p >= 5 outside the special set (p does not divide k1 k2 d (k1+k2)), the four classes 0, d, k1, -k2 are distinct mod p and e_p is supported on them, up to the constant part r_p^gen - 1 = O(1/p^2). At the finitely many special primes two or more classes coincide mod p; there r_p takes fewer, larger values, and we keep those primes as explicit finite factors (folded into the bounded part of the modulus, like Merdy's bad primes), not as v-variables. Follow Merdy's normalisation: pull out C = prod_p r_p^gen and the mod-6 lattice weight K(h mod 6). Then
  rho(h) = C K(h) * sum over four pairwise coprime variables of v_0(a) v_d(a') v_1(b) v_2(c),
with a | h, a' | h - d, b | h - k1, c | h + k2, and v_*(p) = r_p(class)/r_p^gen - 1. This is 1/(p-4) for generic p, and an explicit value at the finitely many special primes.
Since the sum of w(h) over all h is exactly H,
  F = C sum over K, a, a', b, c of v v v v [ D(6q/H, R/(6q)) - sum over e in E with e = R (mod 6q) of w(e) ],   plus a finite term from q = 1,
where q = a a' b c and R is the CRT root. This is Merdy's Lemma 2.4 with four distinct roots.

## 2. Single-class terms give the log
If only one variable is nontrivial (class c, so q = q_c), the root is R = c exactly, and the subtraction w(c) = 1 + O(1/H) occurs precisely when c lies on the lattice (K(c) != 0). The term is
  C K(c) sum over q of v_c(q) [D(6q/H, c/(6q)) - w(c)] = C K(c) sum over q of v_c(q) J_0(6q/H) + O(|c| log H / H).
v_c has a single zeta pole: sum over q of v_c(q) q^-s = zeta(1+s) E_c(s), with E_c holomorphic near 0. Merdy's model-sum argument (his Prop 3.4 with f = v, as used for our degenerate families in Phase 1) gives
  sum over q of v_c(q) J_0(q/X) = -E_c(0) [log X + gamma + log 2pi - 1 + E_c'/E_c(0)] + O(X^-delta).
The coefficient is C K(c) E_c(0) = prod_p (1 - 1/p) r_p(c) = kappa_c: the p = 2, 3 factors come from K, and the rest from C E_c(0), prime by prime.

## 3. Multi-class terms are O(1) and converge
These are Merdy's four-variable sums (a1, a2, b, c), with a1, a2 now carrying distinct roots 0 and d. No two-class combination produces a log:
- **Averaged model.** The unit average of D over any non-c part has no zeta pole beyond the single one. Merdy's master identity gives an effective weight z_c(p) = O(1/p^2) correction, so the sum converges to a constant.
- **Small moduli, outer moduli.** Merdy's arguments carry over: they use only sizes and the weights v, not the roots.
- **Transition range.** NOT verbatim. With four distinct roots, summing one variable leaves the other three in the phase modulus. See sec 3c for the modified argument.
- **Sectors.** Four sectors (one per class), each with residual modulus n' <= Q^(1/5); see sec 3b and the phase lemma.
- **Bad primes.** The phase numerators are h(c_i - c_j) times units, so the primes that can fail to be units divide 6 h k1 k2 d (k1+k2). They are split off as in Merdy; the bad modulus is << |h| for fixed k1, k2.
- **Range.** Uniformity in k1, k2 should follow as in Phases 2-3, but it is not claimed here.

## 3b. The constant
F = sum over q, R of C K V_q(R) [D(6q/H, R/(6q)) - sum over c in E with c = R (mod 6q) of w(c)] + sum over c in E of w(c). The last sum tends to |E|.
- **Dominant variable.** As H -> infinity, the mass sits where q ~ H. Configurations with two or more large variables are the transition range: o(1), by Merdy. What survives are the configurations with one large class variable q_c and a bounded rest (m, the lattice residue l, and residues x_p != c mod p for p | m).
- **Root fraction.** By CRT, R/(6q) = t/(6m) + c/(6q) with t = (R_m - c) qbar_c (mod 6m). As q_c varies, qbar_c is equidistributed over units mod 6m. The v-weighted Dirichlet characters have no pole, so there is no constant-term bias.
- **Pure on-lattice classes** (m = 1, l = c mod 6) give s -> 0: the Mellin argument of sec 2 gives the constant -kappa_c [-log 6 + gamma + log 2pi - 1 + E_c'/E_c(0)].
- **Other configurations** have s = (R_m - c)u/(6m). With n' = 6m/gcd(R_m - c, 6m), s runs over units mod n'. They contribute density times the unit average of int_0^inf D(T,s) dT/T.
- **The integral.** From D = sum over h != 0 of c_h(1/T) e(hs) and int_0^inf c_h(1/T) dT/T = 1/(2|h|), we get int D(T,s) dT/T = sum over h >= 1 of cos(2 pi h s)/h = -log|2 sin pi s|. Averaging over units mod n' gives -log Phi_{n'}(1)/phi(n') = -Lambda(n')/phi(n').
- **Which n' survive.** Since 6m is squarefree, only n' prime survives. Either m = 1 and n' = 6/gcd(l - c, 6) is in {2, 3}, or m = p and l = c (mod 6), giving n' = p.
- **Density.** C K(l) E_c(0) (times prod over p | m of v_p(x_p)/(1 + v_c(p))). Removing p from q_c divides the Euler product by (1 + v_c(p)) only; the zeta pole stays.
- **Four sectors.** Merdy has two sectors (a-large, c-large). Here each class c in E gives a sector "q_c large, rest m bounded", with the sector condition n' <= Q^(1/5). Steps 2-3 of Merdy's Prop 5.2 apply per sector: Step 2 (equidistribution of qbar_c mod n', cost O(n' Q^(-4 delta/5))) uses only that q_c carries weight v_c with one zeta pole; Step 3 (domination) uses sum over b of v(b)|D0(bd/H) - D0(b/H)| << 1 + log d, which is root-independent. The m-part is a product of three v-weights at distinct classes, so the majorant is prod over p | m of 3 v(p) tau(p)(1 + log p)/phi(p), still summable.
- **Interchange.** Justified by Merdy's Step 3 domination with the bound tau(n')(1 + log n')/phi(n').

**Phase lemma (used in 3b and 3c).** Let q = x y_1 ... y_r with pairwise coprime squarefree factors, and let R mod q be the CRT root with R = c_x (mod x) and R = c_j (mod y_j). Put m = q/x, xbar = x^(-1) mod m, M_j = m/y_j. Then
  R/q = C xbar/m + c_x/q (mod 1),   C = sum over j of (c_j - c_x) M_j (M_j^(-1) mod y_j)  (mod m).
Proof: R - c_x vanishes mod x, so R - c_x = x T with T = (c_j - c_x) xbar mod each y_j; by CRT T = C xbar mod m, and R/q = c_x/q + T/m. In particular, as x varies over a residue-coprime range, the phase is C xbar/m with C a unit modulo every y_j where c_j != c_x (mod p) for all p | y_j, i.e. off the bad primes.
Exact check: phase_test.py (3000 random 4-factor configurations, primes 5-300, roots in [-50, 50]): 0 mismatches, in exact rational arithmetic.
This reproduces Merdy's k = 2 sector constant: n' = 3 gives -(1/2) log 3 per sector.

## 3c. Transition range with distinct roots (fix for referee finding 1; revised after round 2, 3 Dec)
With roots 0 and d, summing one variable x gives the inverse phase e(C xbar/m) (phase lemma), where m is the product of the OTHER THREE variables (times the lattice modulus and bad-prime classes). In Merdy only two variables appear, because a1 and a2 share a root. Fix Lambda = J^2000 throughout (the option exp(C log^2 J) breaks the counts below).

**Boxes with four near-maximal variables** (all within Lambda^O(1) of M):
- **Sum.** Sum x = a, with y1, y2, y3 fixed, so m ~ M^3 and N >> M/J^2161.
- **Strongly good.** A fixed variable y is STRONGLY GOOD if it has a prime factor p_y in [J^B, M^(1/2)/J^B].
- **Dartyge-Martin.** If y2, y3 are strongly good, apply DM Lemma 8 with q3 = y3/p_{y3}, q2 = y2/p_{y2}, q1 = y1 p_{y2} p_{y3}. Then q2/N, q3/N << J^(2161-B) and sqrt(q1)/N << J^(2161-B). For the q1^(-1/8) factor: q1 >= p_{y2} p_{y3} >= J^(2B), so q1^(-1/8) <= J^(-B/4). The divisor factor 3^omega(q1) is averaged over y1 with the weight v (sum of v(y) 3^omega(y) over a dyadic range is << (log M)^2 times the v-mass), which costs only a power of log J inside the box. With B = 20000 every term saves J^(-100).
- **Complement mass.** "Not strongly good" = no prime factor in [J^B, M^(1/2)/J^B]. Its v-mass in a dyadic range is O(B log J/J). The proof splits by the part m of y with primes in the excluded window: m = 1 (Rankin + Chebyshev, as in Merdy's bad-factor lemma), m = p a single prime just outside the window, and m = p p' two such primes; each class is O(B log J/J).
- **Partition.** 1 = sum over subsets of products of G and B on the three fixed variables. Every term has either two strongly good fixed variables (exponential sum, J^(-100)) or two bad ones (absolute bound O((B log J/J)^2)).
- **Count.** O(J (log J)^3) boxes per band; over all bands the total is O((log J)^7/J) = o(1).

**Boxes with exactly three near-maximal variables.** Use Merdy's Type E2 argument unchanged (one small variable bounded absolutely against the sum over a near-maximal one). The earlier bullets (prime in [Z J^B, M^(1/2)/J^B]) were wrong: that window has bad mass of order 1 once Z >= M^epsilon, and q3/N is small only when x is the largest variable. They are deleted.

**Boxes with at most two near-maximal variables** are regular boxes. Merdy's regular-box argument uses only the largest variable and the sizes of the others, so it is unchanged.

Status: referee round 2 (Fable) accepted the four-near-maximal fix with the three corrections above (q1 >= p2 p3, 3^omega averaging, Lambda = J^2000) and the deletion of the three-near-maximal bullets. Same level of rigour as Merdy's own sketch; not a full proof.

## 4. Numerical confirmation
Twelve pairs, H up to 1e7 (3e7 for three): F + alpha log H is flat, and equals the predicted beta to about 1e-2 (3e-3 for 8 of 12).

## 5. Bearing on Goldbach
With k1 = N1 and k2 = N2, F measures the correlation of the Goldbach representation counts of N1 and N2 at shift h in the singular-series model.
- The leading correlation strength alpha is a sum of four local densities. Each is attached to a point where the 4-point pattern degenerates: h = 0, N1 - N2, N1, -N2.
- In the Goldbach regime (N1, N2 >> H) only h = 0 and h = d = N1 - N2 can lie in range. The structure then reduces to two classes, and Phase 3 gives a theta-dependence through the points N1, -N2.
