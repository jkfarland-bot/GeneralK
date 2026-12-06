# Theorem T* for every even k: proof via Merdy's method (3 Dec 2026)

Status: complete proof outline, adapting Merdy (Zenodo 24741964, v24.4, 2 Dec 2026) from k = 2 to every even k.
Every step of his transition-range proof (appendix A.1-A.6) and of sections 2-5 was read and checked here, and the
external input (Dartyge-Martin, Discrete Analysis 2019:15, Lemma 8, arXiv 1802.09090) was read in the original. Credit:
the method is Merdy's; the general-k parts (sections 2, 3, 6 below) are ours. Not refereed by anyone; written for an outside reader.

## Theorem
For every even k >= 2, with F_k(H) = sum over 0 < |h| < H, h != +-k of (1 - |h|/H)(rho_k(h) - 1),
rho_k(h) = S({0,k,h,h+k})/S(k)^2, and T_k = 2 S({0,k,2k})/S(k) (zero unless 3 | k):

  S(k) F_k(H) + T_k log H = -1/2 log^2 H - (2 gamma + log 4 pi - 1 + A*(k)) log H + beta_k + o(1),
  A*(k) = sum over primes p > 2 dividing k of (log p)/(p - 1).

The constant beta_k exists (its closed form is not computed here; Merdy computes beta_2). No hypothesis on primes is used.
The O_k(1) and o(1) terms are NOT uniform in k. F_k(H) is defined for every integer H; for H not a multiple of L, Merdy's
interpolation remark applies (the weighted sum is affine in 1/H between consecutive multiples of L, the baseline H - 1 differs
from its affine interpolant by O(1/H)), so it suffices to take H = L H'.
(v2, 3 Dec ~09:20 UTC: gaps G1-G3 of the second reader fixed in secs 2, 3, 4.3, 4.4, 5.)

## 1. Factorisation and lattice (general k)
Lattice L = 6 if 3 does not divide k, L = 2 if 3 | k; rho_k vanishes off L*Z (local factors at 2, and at 3 when 3 does not divide k).
On h = L i (h != 0, +-k):
  rho_k(Li) = c_k * prod_{p | k, p >= 3 (p >= 5 if L = 6)} (1 + u'(p) 1_{p | i}) * sum_{a | i} u(a) sum_{b | Li - k} v(b) sum_{c | Li + k} v(c),
generic primes (p >= 5, p not dividing k): u(p) = 2/(p-4), v(p) = 1/(p-4) exactly as Merdy; primes p | k: u'(p) = 1/(p-2) and no b/c part
(p | Li - k  <=>  p | i). The finitely many p | k are pulled out as a fixed factor a_k | rad(k).

## 2. Exact reduction and averaged model (Merdy secs 2-3, general k) -- PROVED
Exact reduction. For L = 6 (3 not| k) his Lemma 2.4 holds verbatim with A_k, u, v, z as above. For L = 2 (3 | k) the excluded
points i = +-k/2 change it (G1): with w = w_H and the class indicators taken mod q = a_k a b c,
  B_k(H) = 1 + 2 w(k/2) + A_k sum u v v [ D(q/H, r/q) - 1_{0 in class} - w(k/2)(1_{k/2 in class} + 1_{-k/2 in class}) ].
The points +-k/2 lie in the class exactly for the DEGENERATE families Dg+ = {a' = 1, a_k | rad k, b any, c = 1} and its mirror Dg-
(a = a_k a', a' generic). For these, D and -w(k/2) each diverge when summed over b; only the combination
  D(q/H, k/(2q)) - w(k/2) = -H/q  (q > H + k),   = J_0(q/H) + O(k/H)  (q <= 2H)
is summable. So Dg+- are REMOVED WHOLE, for every b, before anything else (sec 3); every statement below about C_k refers to the
non-degenerate part C_k^nd. Their unit-averaged version stays in the model: it is
  sum_{a_k | rad k} u'(a_k) sum_{b > 1} v(b) Dbar_b(a_k b/H),
absolutely convergent to a constant (Merdy's Prop 4.3 bound), and enters beta_k only.
Roots: r = 0 (a), L r = k (b), L r = -k (c); since k is a unit modulo every generic
modulus m = bc, his unit-average bijection holds. Master identity with z(p) = 2/(p-3) at generic p and z(p) = 1/(p-2) at p | k.
Euler factor of E_z at p | k: (1 + p^{-s}/(p-2))(1 - p^{-1-s})^2, log-derivative at 0 = log p/(p-1); generic primes 0 (Merdy).
E_z'/E_z(0) = log 12 + A*(k) (L = 6) or 2 log 2 + A*(k) (L = 2). His Prop 3.4 (model sum) then gives, after H_h = L H_i,
the log H coefficient 2 gamma + log 4 pi - 1 + A*(k) in both cases.

## 3. Degenerate roots (3 | k only) -- PROVED
The families Dg+- of sec 2 contain i = +-k/2 for every b: their root is r = k/2, so the phase does not equidistribute.
Removed whole (sec 2), their actual sum is sum_b v(b)[J_0(a_k b/H) + O(k/H)] (b <= 2H/a_k) plus -H/q terms (q > H + k); by
the one-pole analogue of Merdy's Prop 3.4 (he states it for the two-pole weights u, z only) with f = v this is -E_v(0)·(restricted) log H + O_k(1) per family, total
log coefficient -T_k/S(k), by the prime-by-prime identity 4 A_gen prod_{p | k odd} p/(p-1) E_v(0) = 2 S({0,k,2k})/S(k)^2
(checked locally: generic (p-3)(p-1)/(p-2)^2, p | k: 1, p = 2: 2; numerically equal to 1e-10). This is the T_k log H term.
For L = 6 there is no degenerate family (the phase is nontrivial modulo 3); for k = 2 this is Merdy's 1/3, 2/3 sector.

## 4. Centred discrepancy C_k(H) -> constant (Merdy secs 4-5 + App. A) -- CHECKED, adapted
4.1 Small moduli m <= H^{1/4} (Prop 4.2) and averaged tail (Prop 4.3): only use u = (tau(n)/n) * e with sum |e(d)| d^delta < oo,
    which holds with the extra p | k factor. Unchanged.
4.2 Outer moduli (Prop 5.1): divisor-sum bounds on i, Li - k, Li + k; Hoelder with tau_64. Unchanged (constants depend on k).
4.3 Asymmetric sectors (Prop 5.2): reciprocity with modulus n = L a c (times a_k). Verified exactly for general k on 3000 random
    configurations (k = 2, 4, 10, 14, 22, 6, 12, 30, 42, 210):
        r/q = k/(L q) - k kappa bbar / n (mod 1),  kappa = 1 + L a (L a)^{-1}_c,  kappa = 1 (L a), = 2 (c).
    (G2) kappa k is not a unit mod n: the phase reduces to modulus n' = n/gcd(k, n), i.e. n' = 3 a' c (L = 6), n' = a' c (L = 2),
    a = a_k a'. As b runs over units mod n', so does (k/gcd) kappa bbar; Steps 2-4 go through with Dbar_{n'} in place of Dbar_n
    (verified exactly on 3575 random configurations by the second reader). Step 4: int Dbar_{n'} dt/t = (1/phi(n')) sum_{d|n'} mu(d) log d,
    nonzero only for n' prime. Consequences:
    - L = 6: n' >= 3, no degenerate family; the limit comes from n' = 3 (a' = c = 1, every a_k | rad k):
        sector limit = -(log 3 / 3) prod_{p >= 5, p not| k} (1 - 1/(p-2)^2)      [= -A E_v(0) log 3 at k = 2]
      confirmed numerically by the second reader (k = 4, 10, 14, 70 within 1.4e-3 at lattice H = 1e7).
    - L = 2: n' = 1 exactly for Dg+- (sec 2-3), so that list is complete; n' = p prime (a' = p or c = p) gives convergent extra terms
      -log p/(p-1) x weights in beta_k.
    Only the constant term is affected; all sector contributions are O_k(1) by Step 3's domination.
4.4 Transition range (Prop 5.3, App. A). Checked line by line:
    - A.1 box counts O(J^3), exceptional O(J (log J)^2), dyadic v-mass O(1): correct.
    - (G3) a_k | rad k is a FIFTH variable, fixed throughout, with at most 2^omega(k) values; boxes are for (a1, a2, b, c), all generic.
    - A.2 phase formulas. Summing over an a-factor: sibling s = a_k a2, modulus n = bc (coprime to 6k), (C, n) = (h, n), no new bad primes.
      Summing over b or c: n = L a_k a1 a2 c (resp. with b), numerator h k kappa, (C, n) = (hk, n).
    - A.3 preparation: bad primes = primes of n dividing 6hk, delta <= 6 |h| rad(k) = O_k(J^80), only when summing over b or c;
      every loss changes by O_k(1).
    - A.4 regular boxes: R1 uses DM Lemma 8 (read in the original: with delta = 1, R = 0 its bound divided by N is exactly Merdy's form).
      R2: n = bc <= |h| Q^{1/10} < H^{1/4}, contradiction. R3: n <= 6 k |h| Q^{3/20} < Q^{1/5}, in the excluded b-sector.
    - A.5 exceptional boxes: one-step two-factor lemma re-derived (CS with |G|^2 <= 1 removes the p-coprimality, Weil with two
      simple poles, gcd average 2^omega): correct. Bad-factor lemma (Rankin + Chebyshev): correct. Case I / Case II split: the
      claim "a1, a2, b are the near-maximal variables" in Case II is right because scales are dyadic exponents with B <= M.
      E1, E2 parameter checks reproduce every exponent he lists (J^-919, J^-4459, J^-2490, J^-1959; J^-3919 for E1).
    - A.6 assembly and the loss table: correct; the Fourier-coefficient total variation O(log K) re-derived.
    Result: transition contribution O((log J)^6 / J) = o(1) for every fixed even k.

## 5. Assembly
S(k)F_k(H) = L S(k) [ model (sec 2, incl. the averaged Dg+- constant) + actual Dg+- (sec 3: -(T_k/(L S(k))) log H + O_k(1))
              + C_k^nd(H) (sec 4: sector constant + o(1)) ] + O_k(1). This gives the Theorem.
For the log H coefficient alone, C_k^nd(H) = o(log H) suffices (Merdy's Remark after his proof); the statement is about the
non-degenerate part, since the full C_k contains -(T_k/(L S(k))) log H when 3 | k.

## 6. What is new versus Merdy
- general k: A*(k) from z(p) = 1/(p-2) at p | k (the corrected Hypothesis T; the old "kappa absolute" version is false);
- the L = 2 lattice when 3 | k and the exact identification of the degenerate lags with T_k;
- bad primes extended to p | k throughout the transition range.

## 7. Open / to do before calling it checked
- An independent second reader (outside reader or a fresh session) of App. A for general k.
- Numerics: our sums agree to ~0.03 (noise floor); a Merdy-style high-precision check (model + discrepancy, 80-digit constants)
  for k = 4, 6, 10 would test the constants sharply.
- The constant beta_k (model constant + sector constant) in closed form.
- Prior art: no general-k paper found (Merdy's 18 Zenodo records checked 3 Dec 09:05 UTC).

## 8. High-precision numerical test (3 Dec, ~09:00 UTC, Ubuntu 22.04 VM on J.S.'s PC)
Code: C:\Users\WMari\OneDrive\Documents\ChatGPT\Goldbach\hypT\ (consts.py = Merdy's 50-digit prime-zeta constants generalised to k;
gk.cpp = his constant61.cpp generalised: lattice L, p|k factors, degenerate point i = k/2 excluded). k = 2 reproduces Merdy's
beta = -0.18084 (ours -0.18093 at H = 2e7). beta_eff = B + (c/2)log^2 H + alpha log H should be flat if the log coefficient is right.
Fit of beta_eff against log H on H = 1e6..2e7 (lattice units), slope / c = error in the h-unit log coefficient:
  k    T* error   old-law error   (old-law error predicted = -sum log p/(p(p-1)))
  2    -0.0012    -0.0012          0
  4    -0.0045    -0.0045          0
  6    -0.0049    -0.188           -0.183
  10   +0.0057    -0.075           -0.080
  14   +0.0005    -0.046           -0.046
  30   -0.0058    -0.269           -0.264
  70   -0.0024    -0.129           -0.127
T* fits to within 0.006 for every k (beta_eff ranges 0.0014-0.0059 over 1e6..2e7); the old "kappa absolute" law is off by exactly the
predicted amounts. beta_eff limits (lattice units): k=2 -0.181, 4 -0.182, 6 +0.032, 10 -0.169, 14 -0.188, 30 -0.038, 70 -0.161.

## 9. Second reader (Fable model, 3 Dec ~09:30 UTC): no error; three fixable gaps
Report: referee_fable_general_k.md (scripts in refs/referee_scripts/). Merdy k = 2: all steps CORRECT line by line, every exponent
recomputed, DM Lemma 8 hypotheses hold at R1 and E2. General k: (a), (b) CORRECT; log H coefficient and T_k term confirmed.
Independent numerics (lattice H to 1e7): k = 2 reproduces Merdy's C(H) column to all printed digits; T* confirmed to ~1e-3.
Fixes to fold into the write-up:
- G1 (3 | k): remove the degenerate families (a_k | rad k, any b, c = 1, and mirror) WHOLE, for every b, before secs 4-5 (D and
  -w(k/2) diverge separately over b; only D - w(k/2) is summable). Their averaged version stays in the model as one extra convergent
  constant. "C_k = o(log H) suffices" applies to the non-degenerate part of C_k.
- G2 (sectors): phase modulus is n' = n/gcd(k, n) (n' = 3a'c for L = 6, a'c for L = 2, a = a_k a'). For L = 6 every a_k | rad k
  contributes at n' = 3: sector limit C_k -> -(log 3/3) prod_{p>=5, p not| k} (1 - 1/(p-2)^2) (new closed form; = Merdy at k = 2).
  For L = 2, n' = 1 is exactly the degenerate family; n' = p prime adds convergent terms to beta_k. Constant term only.
- G3 (minor): a_k is a fifth fixed variable (<= 2^omega(k) values); summing over an a-factor (C, n) = (h, n); delta <= 6|h| rad(k)
  only when summing over b or c. R2/R3 still hold.
- State that error terms are not uniform in k; H not a multiple of L uses Merdy's one-line interpolation.
