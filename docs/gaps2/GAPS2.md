# Two different gaps k1 != k2 (3 Dec 2026, from ~20:55 UTC)

## Object
rho(h) = S({0,k1,h,h+k2}) / (S({0,k1}) S({0,k2})), d = k1 - k2 != 0.
F_{k1,k2}(H) = sum over 0 < |h| < H, h not in {d, k1, -k2} of (1 - |h|/H)(rho(h) - 1).
The excluded points 0, d, k1, -k2 are where the four-point set degenerates. With k1 = N1 and k2 = N2, this is the correlation of Goldbach representations of N1 and N2: count n with n, N1-n, n+h, N2-n-h all prime, where the roots mod p form {0, N1, -h, N2-h}.

## Prior art (3 Dec)
- Merdy, Zenodo 24649562, treats general pattern pairs A, B: C (log H)^r with remainder (log H)^(sqrt(kl)-1), valid when sqrt(kl) < r+1.
  For two pairs, k = l = 2 and r = 1, so 2 < 2 fails. The case k1 != k2 is NOT covered there, not even its leading term.
- Montgomery-Soundararajan and Kuperberg treat sums over a single set family. No mixed-gap pair sum was found.

## Structure
- Each generic prime has four collision classes: h = 0, d, k1, -k2 (mod p). Each has weight v(p) = 1/(p-4).
- Four variables a | h, a' | h - d, b | h - k1, c | h + k2. This is Merdy's (a1, a2, b, c), but a1 and a2 now have different roots, 0 and d. For k1 = k2 they merge into u = 2v, which gives log^2 H.
- So for k1 != k2 the leading term is a single log H.

## Law (numerically confirmed)
F_{k1,k2}(H) = -alpha log H + beta + o(1), with
  alpha = sum over c in {0, d, k1, -k2} of kappa_c,   kappa_c = prod over all p of (1 - 1/p) r_p(c),
where r_p(c) is the local factor of rho at h = c mod p. A class whose point c is off the mod-6 lattice has kappa_c = 0.
Typical values: alpha = 3.27921 (two lattice classes, nothing special), 3.68911 (4,10 and 2,10), 3.84282 (10,14; 30,42), 4.15025 (12,30).

## VM test (g2.cpp, exact sieved local factors, H up to 1e7): F + alpha log H at H = 1e6, 3e6, 1e7
| k1,k2 | alpha | 1e6 | 3e6 | 1e7 |
|---|---|---|---|---|
| 2,4 | 3.27921 | -1.9536 | -1.9433 | -1.9537 |
| 2,6 | 3.27921 | -1.9438 | -1.9564 | -1.9561 |
| 2,8 | 3.27921 | -2.8569 | -2.8553 | -2.8481 |
| 4,10 | 3.68911 | -2.4320 | -2.4619 | -2.4488 |
| 6,12 | 3.27921 | -1.9512 | -1.9521 | -1.9535 |
| 2,10 | 3.68911 | -1.9677 | -1.9645 | -1.9541 |
| 12,30 | 4.15025 | -1.7503 | -1.7583 | -1.7621 |
| 10,14 | 3.84282 | -1.8831 | -1.8854 | -1.8854 |
| 6,18 | 3.27921 | -1.9524 | -1.9514 | -1.9562 |
| 30,42 | 3.84282 | -1.8846 | -1.8862 | -1.8900 |
All rows are flat to about 1e-2, so the log H coefficient is right. The constant beta is next.

## Closed form for beta (3 Dec ~21:50 UTC)
Notation:
- E is the set of distinct points {0, d, k1, -k2}. E_on is those with K(c) != 0, where K(l) = r_2(l) r_3(l) is the mod-6 lattice weight.
- C = prod over p >= 5 of r_p^gen.
- v_c(p) = r_p(c)/r_p^gen - 1.
- E_c(0) = (1/3) prod over p >= 5 of (1 + v_c(p))(1 - 1/p), so kappa_c = C K(c) E_c(0).
- E_c'/E_c(0) = log 2 + (1/2) log 3 + sum over p >= 5 of [log p/(p-1) - v_c(p) log p/(1 + v_c(p))].
- V_c(p) = sum over the other collision residues x != c (mod p) of v_p(x).

  beta_{k1,k2} = |E|
     + sum over c in E_on of kappa_c [ log 6 - gamma - log 2pi + 1 - E_c'/E_c(0) - sum over p >= 5 of V_c(p)/(1 + v_c(p)) * log p/(p-1) ]
     - sum over c in E, and lattice residues l (mod 6) with n' = 6/gcd(l - c, 6) prime, of C K(l) E_c(0) log n'/(n' - 1).

Where it comes from: the configurations with bounded residual modulus.
- **Pure on-lattice classes** (root fraction s -> 0) give log H plus the Mellin constant of J_0.
- **Every other configuration** has a limiting root fraction s, and contributes its density times int_0^inf D(T,s) dT/T. From c_h(tau) = sin^2(pi h tau)/(pi^2 h^2 tau), this integral is -log|2 sin pi s|.
- **Unit average.** Averaged over units mod n', it gives -Lambda(n')/phi(n') (since prod over units u of |1 - e(u/n)| = Phi_n(1)). So only prime n' survive. The residual moduli are either the lattice modulus (n' = 2, 3) or a single extra prime p. This is Merdy's sector mechanism made general. His -A E_v(0) log 3 is the case n' = 3.

Check against the VM (H up to 1e7, 3e7 where marked):
| k1,k2 | predicted beta | VM |
|---|---|---|
| 2,4 | -1.95590 | -1.9537 (1e7) |
| 2,6 | -1.95590 | -1.9561 |
| 6,12 | -1.95591 | -1.9535 |
| 6,18 | -1.95591 | -1.9562 |
| 2,8 | -2.85655 | -2.8481 to -2.8569 |
| 4,10 | -2.46483 | -2.449 to -2.462 |
| 2,10 | -1.95822 | -1.954 to -1.968 |
| 2,14 | -1.92712 | -1.928 to -1.940 (3e7) |
| 4,28 | -1.92712 | -1.926 (3e7) |
| 30,42 | -1.89491 | -1.8900 |
| 12,30 | -1.76828 | -1.7621 |
| 10,14 | -1.89491 | -1.8852 (1e7), -1.8886 (3e7): still moving toward the prediction |
Agreement is within about 1e-2 everywhere, and within 3e-3 for 8 of the 12 pairs. Code: beta12.py.

## Offset check (3 Dec ~22:00 UTC; J.S. chose "close the 5e-3 offset first")
Sieve to H = 5e8 (cloud, g2c.cpp, 400 log-spaced H; output in GeneralK docs/gaps2/offset). Residual F + alpha log H - beta_pred, band means:
| pair | [1e6,1e7) | [1e7,5e7) | [5e7,2e8) | [2e8,5e8] | at H = 4.9e8 |
|---|---|---|---|---|---|
| 2,8 | +0.0045 | +0.0067 | +0.0048 | +0.0032 | -0.0001 |
| 12,30 | +0.0094 | +0.0055 | +0.0046 | +0.0032 | +0.0023 |
| 2,4 | +0.0095 | +0.0025 | +0.0026 | +0.0007 | +0.0007 |
| 10,14 | +0.0093 | +0.0068 | +0.0041 | +0.0013 | +0.0007 |
The residuals keep falling, (12,30) monotonically. No common offset above 2.5e-3. The prediction is stable to 8 digits (prime sums to 1e6 vs 3e5).
