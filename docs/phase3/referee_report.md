# Referee report: PROOF_THETA.md (T* for k up to H (log H)^A, constant beta_k(theta))

3 Dec 2026. Independent referee (Fable model). Read: the four requested files, the Phase 2 draft and report, the h-unit
line of phase1/BETA_K.md, and Merdy's LaTeX source (Lemma D, secs 3-6; the appendix itself was not read).
Own checks: the unit-average identity numerically (300 random (n, t, s), error 1e-13). gk.cpp was not rerun.

## Verdict: fixable gaps, no fatal error. One stated formula is wrong (finding 1).

Secs 3, 4 and 5 are correct in substance. The h-unit constant in the Theorem is wrong as printed, sec 2 is false as
stated for large A, and uniformity as theta -> infinity is not proved by the arguments given. I checked algebra and
exponents of a sketch, not a full write-up.

## Findings

**1. Theorem, h-unit constant: wrong for both lattices (error, easy fix).**
Location: Theorem line "S(k)[L beta_k(theta) - (L+1) + 2(1-theta)_+ 1_{L=6}]"; sec 0.
Problem: sec 0's own identity F = L B - (L-1) + 2(1-theta)_+ (L = 6) is correct (I re-derived it: off-lattice mass
H - H_i - 2w(k), lattice baseline H_i - 1). At theta = 0 it gives 6B - 3, matching Phase 1 and theta_run.py. The Theorem
line gives 6 beta - 5 at theta = 0: off by 2 S(k). For L = 2, with B_k excluding i = +-k/2 (the Phase 1 convention,
B = 1 + 2w(k/2) + ...), the same count gives F = 2B - 1 - 2(1-theta)_+; the Theorem has the constant -3, which is right only
at theta = 0 and off by 2 S(k) min(theta, 1) otherwise.
Fix: bracket = L beta_k(theta) - 5 + 2(1-theta)_+ for L = 6, and L beta_k(theta) - 1 - 2(1-theta)_+ for L = 2. Check L = 2
directly as was done at k = 6 in Phase 1 (F against 2B - 1 - 2(1-theta)_+ at theta = 0.5 and 2). No lattice-unit test sees this.

**2. Sec 2 (outer moduli): "nothing depends on theta" is false as stated.**
Location: sec 2. Merdy Prop outer bounds the observed part by Hoelder and sum over n <= Y of tau_64(n) << Y log^63 Y.
Problem: for k >> H the sums over |i| < H_i of tau_64(Li -+ k) are short-interval sums (length H, located near k). The
full-range bound gives H (1+theta)^(2/3) log^63 H / Q_0, i.e. (log H)^(2A/3 - 7): not o(1) for A >= 10.5.
Fix: Shiu's theorem (interval length H >= k^(1-o(1)), modulus L) restores H log^63 with no theta loss. Or raise Q_0 to
H (log H)^(70+A) and K to match; Lambda absorbs the extra powers of J in sec 3. The lower edge and the mean part are unchanged.

**3. Sec 4, uniformity in theta: dominated convergence does not give it; band edge constraint.**
Location: "Domination (Step 3)", "harmless for theta <= (log H)^A".
Problem (a): the majorant grows like log(1+theta) while the limit is being taken with theta = theta(H). Dominated convergence
is then not applicable as stated. Problem (b): the exact tail Dbar = -1/t starts at t >= n'(1+theta) (not n' max(1, theta):
f(tau) = (1-theta)_+ - 1/tau holds exactly for tau >= 1+theta, and the j = -1 triangle is alive for tau < 1+theta). The
band stops at T = (log H)^70, so n' > T/(1+theta) must be handled by the tail bound.
Fix: use the Phase 2 quantitative Step 4 instead of dominated convergence: n' <= N by the rate (variation of
D(t, theta/t) on a dyadic t-range is O(1+theta), so the Stieltjes error is (1+theta) k^(o(1)) H^(-eta)); n' > N by the majorant,
<< log(2+theta) N^(-1+eps). With N = T/(1+theta) this needs A < 70, or the wider band of finding 2. State it.

**4. Sec 4, identity and limit: correct.**
From Lemma D(vi): the sum over j mod m of D(t, j/m + s) = m * sum over h' != 0 of c_{mh'}(1/t) e(mh's), and
c_{mh'}(1/t) = (1/m) c_{h'}(m/t), so the complete sum is D(t/m, ms) (the average is (1/m) D(t/m, ms), as written). Moebius
over d | n with m = n/d gives sum mu(d) D(td/n, ns/d). The sign of u is immaterial (D even, units symmetric). With s = theta/t the second argument is theta/tau for every d. D(tau, theta/tau) =
sum_j (1 - |j tau + theta|)_+ - 1/tau; small tau: O(tau) by D(ii). The mu-sum gives (1-theta)_+ phi(n)^-1 sum mu(d) log d. Correct.
Step 2': correct; the pieces are unnecessary, since t -> D(t, u/n + theta/t) has variation O(1+theta) on a dyadic range
(D(iv), D(v)) and Merdy's summation by parts applies directly.

**5. Sec 3 (twist): correct in substance.**
- a-factor sums: with b, c fixed, r/q = kappa/m exactly, kappa = (L a)^-1 (+-k) mod b, c. No reciprocity, hence no twist. Confirmed.
- Twist terms are exactly the sums over b or c: R1 with x = b or c (DM), E2 = G_{a1} (DM), and R3 (in the excluded
  sector; sizes only). All save a power of Lambda (weakest: Lambda^(-7/4) in R1, Lambda^(-7/2) in E2).
- Log-saving terms: B_b B_c and B_b B_{a1} only; absolute. Truncation, expansion and Moebius tails are counts.
- Variation: g(b) = e(hk/(L a_k a' c b)) has Var <= 4 pi |h| k/(L Q) on a dyadic b-range; with Q >= H_i/log^4 H this is
  << J^84 theta. Correct (a_k is missing in the displayed denominator; harmless).
- Abel: valid for complex g of bounded variation. Write down: (i) it is applied to the innermost sums (after the f_1
  expansion, the Moebius step and the classes mod delta), where the variation along a progression is at most that on the
  interval; (ii) the lemmas hold for every initial subinterval with N_1 as an upper length parameter (stated in Lemma
  one-step; for DM the unnormalised bound is nondecreasing in N term by term, and the start point is arbitrary).

**6. Sec 5 (degenerate families): formula correct, justification loose.**
- g is right: for b > 1 the summand is D(t, theta/t) - (1-theta)_+, = g(t) - (1-theta)_+ 1_{t <= 1}; g = O(t) near 0 and
  g = -1/t exactly for t >= 1+theta. The split gives -(1-theta)_+ E_v(0) log H, the Phase 1 pieces times (1-theta)_+, and dens * I(theta).
- "Euler-Maclaurin" is the wrong tool: v is arithmetic. Use Stieltjes integration against sum_{b <= x} v(b) =
  dens log x + c + O(x^(-delta) k^(o(1))), as in Merdy Prop 3.4. The variation of g is O(1+theta) per dyadic range and is NOT summable
  towards t = 0, so cut at t_0 (cost O(t_0)) and pay (1+theta)(t_0 H/a_k)^(-delta) above it.
- a_k can be as large as k > H. For a_k > H^(1-eps) there is no asymptotic; bound those families trivially by
  u'(a_k) log H and use Rankin (sec 1).
- b = 1: the triple (a_k, 1, 1) carries -2w(k/2) u'(a_k), and its D is already the diagonal J_0 term. Say that it sits
  in (1-theta)_+ Dg_k(0) and is not counted twice.
- Open item closed: I(theta) = -1/2 [(1+theta) log(1+theta) + |1-theta| log|1-theta| - 2 theta log theta] + (1-theta)_+ (1 - log 2 pi).
  (Mellin: zeta(s) times the transform of the shifted triangles, at s = 0.) I(0) = 1 - log 2pi = Merdy's I_0. It reproduces
  theta I = -0.585, -0.523, -0.510, -0.502, -0.500 at theta = 1.2, 2, 3, 6, 20, and the three predicted Dg values for theta < 1
  with one constant Dg(0) - c T_k I(0) = -0.383 (c T_k = 0.820). Derived by hand; not checked by quadrature.

**7. Sec 1: fine, with one statement to add.**
Truncating a_k at Lambda is now needed (Phase 2's "no truncation" used k <= H^(1/5)); M >> (Q/Lambda)^(1/4) is enough.
Phase 2 was proved only for k <= H^(1/5-eps): its k^(o(1)) H^(-eta) terms and "a_k <= H^(1-eps)" conditions must be restated for
k ~ H with a_k <= Lambda. I see no obstruction. Small moduli depend on k only through a unit mod m and coprimality.

**8. Numerics: what they test.**
- 3 not| k table: a real, parameter-free test of the factor (1-theta)_+ in lattice units, convincing at 1.6e-3. It uses
  only k = 2p with p huge, so it tests neither k with small odd primes (the a_k sum) nor the h-unit conversion.
- 3 | k table: parameter-free for theta >= 1; good for theta <= 3. At theta = 6 and 20 the misses are 10% and 40% of the value,
  so those rows do not discriminate. For theta < 1 the rows test the shape of I(theta), with one shared constant.
- The Python h-unit residuals (noise 0.3) do not confirm sec 0: at theta = 2 the mean is -0.07 against a predicted -0.26.
- Nothing tests uniformity or the o(1) rate.
