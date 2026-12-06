# Phase 3: T* for k up to H (log H)^A, with constant beta_k(k/H). Proof sketch (3 Dec 2026)

Method: Merdy (Zenodo 24741964) plus our Phases 1-2 (GeneralK v1.2). Notation as in phase2/UNIFORM_K.md.
theta = k/H in h-units, so theta = k/(L H_i) in lattice units. J = log 2Q, Lambda = exp(40 log^2 J).

## Theorem (target)
Fix Theta > 0. Uniformly for even k <= Theta H, with theta = k/H (the extension to k <= H (log H)^A for small A needs Shiu's theorem in sec 2 and the quantitative Step 4; not claimed):
  S(k)F_k(H) + (1-theta)_+ T_k log H = -1/2 log^2 H - (2gamma + log 4pi - 1 + A*(k)) log H + beta^h_k(theta) + o(1).
Here beta^h_k(theta) is obtained from the lattice constant beta_k(theta) (THETA_RESULTS.md) by the conversion F = 6B - 5 + 2(1-theta)_+ (L = 6) or F = 2B - 1 - 2(1-theta)_+ (L = 2), at lattice length H/L, as in Phase 1.

## 0. h-unit conversion (L = 6)
F = sum over lattice points of (L g - 1) w, minus the off-lattice w(h) with h != +-k. That gives F = L B - (L-1) + 2(1-theta)_+, which reduces to L B - 3 at theta = 0.
The extra -2 min(theta, 1) S(k) explains the sign of the small Python residuals: the net drift is S(k)(1.80 - 2) theta, about -0.26 theta.

## 1. Exact reduction and model
Merdy's Lemma 2.4 is an exact identity for every H and k. Nothing in it assumes k small.
The averaged model (unit averages) does not depend on the phase, so it is unchanged.
The only k-dependence is in the weights: a_k | rad k with u'(p) = 1/(p-2). For large k, truncate a_k at Lambda. Rankin with sigma = 1/log J bounds the tail by J^(-40) (log J)^O(1), because omega(k) << J.

## 2. Small and outer moduli
These use divisor-sum bounds on i, Li - k and Li + k, all of size <= 2H + k <= H^(1+o(1)). The Hoelder/tau_64 bounds hold with the same exponents. Nothing depends on theta.

## 3. Transition range: the twist (the risk item)
After reciprocity (summing over b or c), the phase is h kappa k bbar/n' + h k/(Lq).
Merdy discards the second term at cost O(|h| J^3/Q); for k ~ H that cost is O(1), so the term must be kept.
- **Partial summation.** Keep it as the weight g(b) = e(hk/(L a_k a' b c)) on the interval of b. Over an interval of length N_1 <= 2B, the total variation of g is at most 2 pi |h| k/(L a c B) <= 2 pi K k/Q << J^84 (k/H) << J^(84+A).
  Abel summation turns each exponential-sum bound into (sup|g| + Var g) times the maximal partial sum over subintervals. Lemma DM and Lemma one-step bound every subinterval (Merdy notes that both use N only as an upper bound for the interval length).
- **Savings.** After Phase 2, every exponential-sum term saves a power of Lambda. That covers the regular boxes, prime extraction, the G_{a1} term, and the -G_b G_{a1} term. Lambda^(-1) << J^(-B) for every B, so the factor J^(84+A) is absorbed.
- **Absolute bounds.** The terms Merdy bounds absolutely never see the phase: B_b B_c in Case I and B_b B_{a1} in Case II (two bad factors, mass (log J/J)^2 per box). Neither do the Fourier truncation (cost q/(HK) per triple) or the expansion and Moebius tails.
- **Sums over an a-factor** carry no twist: the modulus is bc and the phase is a pure inverse.
- **Regular-box branches with q0 < Q^(1/20)** use only the sizes of n and n'. They are unchanged.
Conclusion: the transition range contributes O((log log 3k)^C (log log H)^10/log H) for k <= H (log H)^A. Larger k (up to H Lambda^c) should also work.

## 4. Sectors with the shift (main-term change)
The phase is kappa bbar/n' + s, with s = k/(Lq) = theta_L/t, t = q/H_i and theta_L = k/(L H_i) = theta.
- **Step 2'.** Split the b-range into pieces of relative length J^(-B). On each piece s moves by at most theta J^(-B)/t, and |D(t,s) - D(t,s')| <= 2t|s - s'|, so the change is O(theta J^(-B)) per triple. Equidistribution of bbar mod n' on each piece costs O(J^B Q^(1/5 - 4delta/5)). Total: o(1).
- **Unit average.** Sum over units u mod n of D(t, u/n + s) equals sum over d | n of mu(d) D(td/n, ns/d), using the complete m-point average of D(t, j/m + s), which is (1/m) D(t/m, ms) by Lemma D(vi). With tau = td/n the second argument is theta/tau for every d.
- **Limit.** For large tau, D(tau, theta/tau) -> (1-theta)_+ - 1/tau (the j = 0 triangle term). For small tau, |D| << tau. Hence int_0^T f(td/n) dt/t = c log(Td/n) + C_0 + o(1) with c = (1-theta)_+, and the mu-sum gives (1-theta)_+ phi(n)^(-1) sum over d | n of mu(d) log d.
- **Domination (Step 3).** For t > n max(1, theta) the d-terms cancel as in Merdy's argument, giving O(n/(t phi(n)) ...). Below that, the bound is tau(n)/phi(n) per log-unit, so the term is O(tau(n)(1 + log n + log(1+theta))/phi(n)). This is summable, with a log(1+theta) loss, harmless for theta <= (log H)^A.
- Result: sector constant times (1-theta)_+. Verified on the VM to 1.6e-3.

## 5. Degenerate families (3 | k)
Each family is A_k sum over a_k of u'(a_k) sum over b of v(b) g(a_k b/H_i), with g(t) = D(t, theta/t) - (1-theta)_+ 1_{t>1}.
- g is O(t) near 0, and -1/t + O(1/t^2) at infinity for theta >= 1.
- The Mellin argument (the one-pole analogue of Merdy Prop 3.4, which he states for the two-pole weights u, z only, with f = v) gives -(1-theta)_+ E_v(0) log H plus the constant E_v(0) int g dt/t plus the Phase 1 pieces scaled by (1-theta)_+. The b-sum is discrete, but D(t, theta/t) has bounded variation on dyadic t-ranges (Lemma D(iv) with Lipschitz s), so Euler-Maclaurin applies.
- The diagonal term 2w(k/2) = 2(1-theta)_+.
- Verified on the VM to about 3e-3.

## 6. Status
Numerically confirmed main terms. Proof sketch, with the twist check written above. Not yet refereed.
Open:
- the closed form of I(theta);
- the h-unit conversion for L = 2;
- k >> H (log H)^A, where partial summation fails: this is Phase 4 (Pascadi; Dong-Robles-Zeindler).

## 7. Second reader (Fable, 3 Dec ~21:40 UTC): fixable gaps, no fatal error. Report: referee_report.md
- Theorem's printed h-unit constant was wrong (fixed above; conversion: L = 6: F = 6B - 5 + 2(1-theta)_+; L = 2: F = 2B - 1 - 2(1-theta)_+).
- Sec 2: the tau_64 sums over Li +- k are short-interval sums; fine for theta <= Theta fixed, for larger theta use Shiu's theorem. Range now stated as k <= Theta H.
- Sec 3 (twist): confirmed correct.
- Sec 4: identity checked to 1e-13; (1-theta)_+ limit confirmed; uniformity in theta needs the quantitative Step 4 (Phase 2 rate) rather than dominated convergence. Fine for theta <= Theta.
- Sec 5: formula confirmed; justification is Stieltjes integration against the v-measure (not Euler-Maclaurin), with a_k truncated and b = 1 included.
- Closed form for all theta (referee, checked here against the numerical values at theta = 0, 0.3):
  I(theta) = -1/2 [(1+theta) log(1+theta) + |1-theta| log|1-theta| - 2 theta log theta] + (1-theta)_+ (1 - log 2 pi).
