# Phase 3: T* at k ~ H (3 Dec 2026, ~20:45 UTC)

## Prediction (3 not dividing k)
In Merdy's sector argument the reciprocity shift s = k/(Lq) is no longer negligible. With t = q/H_i and theta = k/H (h-units), s = theta/t.
The unit average over u mod n of D(t, u/n + s) equals phi(n)^-1 sum over d | n of mu(d) D(td/n, ns/d). With tau = td/n, the second argument is theta/tau for every d.
As tau -> infinity, D(tau, theta/tau) -> (1 - theta)_+, which is the j = 0 term of the triangle sum. Hence
  int Dbar_n^(theta) dt/t = (1 - theta)_+ * phi(n)^-1 sum over d | n of mu(d) log d.
So the sector constant is multiplied by (1 - theta)_+:
  beta_k(theta) = 1 + M_k - (1 - theta)_+ (W/3) log 3     (lattice units, 3 not dividing k).
In the Goldbach regime k >= H the sector term vanishes, and beta = 1 + M_k.

## Test (Ubuntu VM, gk.cpp, lattice units, beta_eff = B + c/2 log^2 H + alpha log H)
k = 12000022 = 2p. Prediction: beta(0) + 0.300218 min(theta, 1), with beta(0) = -0.18084.
| H_i | theta | beta_eff | predicted |
|---|---|---|---|
| 2e7 | 0.100 | -0.15152 | -0.15082 |
| 1.4e7 | 0.143 | -0.13787 | -0.13795 |
| 1e7 | 0.200 | -0.12030 | -0.12080 |
| 7e6 | 0.286 | -0.09346 | -0.09507 |
| 5e6 | 0.400 | -0.06012 | -0.06075 |
| 3e6 | 0.667 | +0.02002 | +0.01931 |
| 2e6 | 1.000 | +0.11840 | +0.11938 |
k = 120000022 (theta between 1 and 6.7 for H_i = 3e6 to 2e7): beta_eff = 0.1184 to 0.1193; predicted 0.11938.
Agreement is within about 1.6e-3 everywhere, the same as Phase 1.

## 3 | k (L = 2): solved (3 Dec ~21:00 UTC)
Three terms carry theta = k/H.
- **Diagonal term.** The term 2w(k/2) of the exact reduction becomes 2(1 - theta)_+.
- **Sector term.** It is multiplied by (1 - theta)_+, as for 3 not dividing k.
- **Degenerate families.** For each family, sum over b of v(b) [D(q/H, theta H/q) - (1 - theta)_+]. With g(t) = D(t, theta/t) - (1 - theta)_+ 1_{t>1}, the Mellin argument gives:
  - the log H coefficient -(1 - theta)_+ E_v(0) (so T_k log H becomes (1 - theta)_+ T_k log H);
  - the constant c T_k [(1 - theta)_+ K_0 + I(theta)], where I(theta) = int_0^inf g(t) dt/t and K_0 = Dg_k(0)/(c T_k) - I(0), with c = 1/(L S(k)).

Law for 3 | k (lattice units):
  B + c/2 log^2 H + c (b_k + log L + (1 - theta)_+ T_k) log H -> beta_k(theta),
  beta_k(theta) = 1 + 2(1 - theta)_+ + model_k + (1 - theta)_+ Sec_k + (1 - theta)_+ (Dg_k(0) - c T_k I(0)) + c T_k I(theta).
At theta = 0 this is Phase 1. For theta >= 1, beta = 1 + model_k + c T_k I(theta).
I(theta) is about -1/(2 theta) for large theta (theta I(theta) = -0.585, -0.523, -0.510, -0.502, -0.500 at theta = 1.2, 2, 3, 6, 20). Closed form for theta >= 1 (derived 3 Dec ~21:15 UTC): for theta >= 1 the j = 0 term vanishes and D(t, theta/t) = sum over m >= 1 of (1 - |theta - m t|)_+ - 1/t. Each m gives the same integral after x = m t; Euler-Maclaurin in m leaves -F(0)/2. So
  I(theta) = -1/2 [(theta+1) log(theta+1) + (theta-1) log(theta-1) - 2 theta log theta],   theta >= 1,
which is minus half the second difference of x log x. It gives -0.48757 (theta=1.2), -0.26162 (theta=2), -0.16990 (theta=3), -0.08372 (theta=6), -0.02501 (theta=20). These equal the numerical integrals to 5 digits. The case theta < 1 (regularised) is still numerical.

Test, k = 12000018 = 6p, VM (Dg is the data minus the other terms):
| theta | Dg from data | predicted |
|---|---|---|
| 0.30 | -1.080 | -1.0830 |
| 0.60 | -0.840 | -0.8375 |
| 0.857 | -0.617 | -0.6187 |
| 1.2 | -0.399 | -0.3997 |
| 2 | -0.213 | -0.2145 |
| 3 | -0.140 | -0.1393 |
| 6 | -0.062 | -0.0686 |
| 20 | -0.029 | -0.0205 |
The agreement is within about 3e-3, and within 8e-3 at the largest theta, where H_i is smallest (1e5-3e5), so the data are least converged there.

## Bearing on Goldbach pairs (k = N)
In the Goldbach regime N >= H the correlation sum obeys T* with:
- the log H coefficient 2gamma + log 4pi - 1 + A*(N), with no T_N term even when 3 | N;
- an explicit constant: 1 + M_N (3 not dividing N), or 1 + model_N + c T_N I(N/H) (3 | N).
This is numerical so far. The proof needs the twist check (APPROACHES sec 2), which is next.

## Residuals from the Python run (h-units, H <= 2e5)
These are too noisy (+-0.3) to resolve the effect. The VM high-precision runs are the evidence.
