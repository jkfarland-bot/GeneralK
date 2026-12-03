# Referee report: generalk_paper.tex (draft 1)

3 Dec 2026. Independent second reader. Read: the paper source in full, all twelve supporting files, the v1.4 note, HypT/*.lean, phase4/APPROACHES.md. Own checks: Theorem 6 recomputed from the formulas as printed (primes to 3e6); I(theta) by quadrature; Lemmas 8 and 9 and the h-unit conversions by hand. Not done: Lean build, online check of the bibliography, the PDF.

## Verdict: one factual error, one structural gap, otherwise sound transcription

No formula for beta_k, Dg_k, Sec_k, I(theta), beta_{k1,k2}, the conversions, or the two lemmas is mistranscribed. As printed they reproduce beta_k = -0.18084, +0.03038, -0.16876, -0.18826, -0.03757, -0.16089 (k = 2, 6, 10, 14, 30, 70), beta^h = 1.0233, -2.2781, 0.0739, -3.5643, Dg_6 = -1.071, Sec_6 = -0.987; I(theta) matches quadrature to 2e-4 at theta = 0.3, 0.6, 1, 2. Tables 2-4 match the supporting files. Findings 1 and 2 must be fixed before release.

## Findings

1. **After Theorem 1 and Table 1, columns 3-4 — error.** The text says the k-independent law (coefficient 2 gamma + log 4 pi - 1) has error "exactly -A\*(k) (Table 1)". The table's predicted column is -sum over p | k, p > 2 of log p/(p(p-1)): -0.183 at k = 6, where -A\*(6) = -0.549; -0.080 at k = 10 against -0.402. The columns (from hypT_proof_general_k.md sec 8) test the old "kappa absolute" Hypothesis T, not the k-independent-coefficient law. Fix: relabel columns 3-4 as the old Hypothesis T with predicted error -sum log p/(p(p-1)) and delete "exactly -A\*(k)"; or recompute the column for the law actually named. "T\*" in the header is undefined.

2. **Theorem 3 against the Remark after Theorem 2 — gap.** Section 6.2 presents Theorem 3 as "three changes to the argument of Section 5", but Section 5 is proved only for k <= H^(1/5-eps) and its Remark says the extension to larger k is not claimed. Theorem 3 needs exactly that extension (uniform o(1) for all k <= Theta H). PROOF_THETA sec 1 and its referee (findings 6, 7) supply the missing step: truncate a_k at Lambda by Rankin, restate the k^(o(1)) H^(-eta) and "a_k <= H^(1-eps)" conditions, and bound families with a_k > H^(1-eps) trivially. None of this is in the paper, and the phase 2 referee (finding 10) warned against claiming the range before the Q^c margins are redone. Fix: add the a_k truncation as a fourth change in 6.2, say which Section 5 margins were rechecked, and reword the Remark so the two sections agree.

3. **Section 6.2 item 2 — gap.** "Domination costs a harmless factor log(1+theta)" is dominated convergence with theta = theta(H) varying, which the phase 3 referee (finding 3) said does not give uniformity; the fix there is the quantitative Step 4. Fix: cite the quantitative Step 4 for uniformity in theta <= Theta.

4. **Section 1.3 and Section 7.3, status of Theorem 4 — gap in honesty.** "Found fixable gaps only; all are repaired below" is too strong. (a) The readers found two outright formula errors (h-unit conversion for L = 2 in phase 1; the printed h-unit constant in phase 3) and called the two-gap transition range a "real gap". Say "errors and gaps, all corrected". (b) For Theorem 4 the gaps2 referee's finding 5 lists items still to write: a v-weighted Prop 4.1 uniform in the modulus 6m, the small-moduli proposition for each of the four classes, disjointness of the four sectors. PROOF_GAPS2 does not contain them; the paper says "small and outer moduli carry over". Fix: list these as unwritten in 7.3 and describe the constant of Theorem 4 as derived by a sketch with these steps open.

5. **Theorem 3 — gap.** beta^h_k(theta) is called explicit but never displayed; only the conversion for F is given. Fix: print it, e.g. for L = 6, beta^h_k(theta) = S(k)(6 beta_k(theta) - 5 + 2(1-theta)_+) + b_k log 6 + (1/2) log^2 6, and the L = 2 analogue with (b_k + (1-theta)_+ T_k) log 2. No numerical test in the files sees the h-unit conversion at theta > 0; I re-derived both conversions and they are correct.

6. **Lemma 8, proof — gap (minor).** The values are right: int c_h(1/T) dT/T = (1/(pi^2 h^2)) * pi|h| * (pi/2) = 1/(2|h|); the unit average is -log Phi_n(1)/phi(n) = -Lambda(n)/phi(n) for every n >= 2, squarefree or not (Phi_n(1) = p for prime powers, 1 otherwise). But sum 1/(2|h|) diverges, so the term-by-term integration is not justified by Fubini. Fix: one sentence (truncate the T-integral, or Abel summation in h). Where the paper says "only prime n' survive", add "since n' is squarefree"; otherwise prime powers survive.

7. **Lemma 9 (phase lemma) — correct.** Squarefreeness is not used.

8. **Section 11 (outlook) — wording.** (a) "Pascadi and Dong-Robles-Zeindler require the numerator to be smaller than the moduli": APPROACHES.md records Pascadi for |a| << N^(4/3) with m, n <= N, i.e. larger than each modulus but below (MN)^(2/3). Say "well below the product of the moduli". (b) "Abel summation handles k <= H^(1+o(1))" is stated as fact; the files say "plausibly", and only the twist is covered. The theorem proved is k <= Theta H.

9. **Abstract (iii), Section 6.1 — wording.** "The same log H coefficient" holds for b_k, but the degenerate term becomes (1-theta)_+ T_k log H; say so. "I(theta) -> 0" is true only as theta -> infinity (I(1) = -log 2).

10. **Section 10, Goldbach — wording.** Theorem 4 is for fixed k1, k2 with H -> infinity. Read as Goldbach correlations of N1, N2 this is the range H >> N, outside the arithmetically relevant range (the v1.4 note said so for Theorem 1). State it.

11. **Lean claims (Sections 2.1, 9, abstract) — wording.** The list in Section 9 matches the theorems in HypT (409 lines, no sorry found by grep). Corrections: (a) Section 2.1 "mean-one holds at every prime and is formalised": Lean has it for p >= 5 generic and odd p | k only, as real-variable identities; p = 2 and p = 3 (3 not dividing k) are not there. (b) Identity (3) is formalised with the extra hypothesis k <= 2H. (c) Lemmas 8 and 9 are not formalised; the abstract's "the exact algebraic identities" should read "those of the single-gap argument".

12. **Section 2-3, lattice length — wording.** Identity (3), "J_0(q/H)", "J_0(a_k b/H)" and "moves D by at most k/H" use H for the lattice length H' = H/L. Section 2.2 says "F_k equals" where it is B_k, and omits the prefactor and u'(a_k). The reduction to H a multiple of L (Merdy's interpolation remark) is dropped; add one sentence.

13. **Sections 3 and 5 — inconsistency.** Section 3 says the bad primes divide 6hk; Section 5 item 3 says the bad-prime modulus stays <= 6|h| because n' has no prime of k. Use the Section 5 form in both.

14. **Theorem 2 and Section 5 — wording.** (a) For k <= H^(1/5-eps) the second and third terms are smaller than the first, so the bound is just the first term; say so or keep them only as the k-dependence. (b) The exponent 83 assumes Q about H; Section 6.2 uses Q >= H/log^4 H (hence 84 there), which would give 87 here. (c) Sector rate: the files have (log log 3k)^C and k^(o(1)) H^(-eta); the paper drops C and k^(o(1)). (d) "tail beyond Lambda is << J^(-40)": after convolution with the generic part of f_1 the referee gets J^(-20)(log J)^4.

15. **Equation (1) — wording.** beta_2 in the h-unit formula is 1.0233; the value printed beside it, -0.18084, is the lattice constant.

16. **Table 3 caption — wording.** For k = 12000018 the misses are 6.6e-3 at theta = 6 and 8.5e-3 at theta = 20, which are 10% and 40% of the value; the phase 3 referee said these rows do not discriminate. "Within 3e-3" holds for theta <= 3 (as v1.4 said).

17. **Table 4 and Section 1.3 — wording.** (4,10) at H = 1e7 misses by 1.6e-2, outside "1e-3 to 1e-2". For (2,14) GAPS2 records "-1.928 to -1.940"; the table prints the favourable end.

18. **Citations — to check.** (a) Gallagher is cited by name twice with no entry. (b) Bettin-Chandee has no volume or pages (I believe Adv. Math. 328 (2018), 1234-1262; verify). (c) Merdy's record 24741964 is "v24.4" here and "v1" in BETA_K.md; the gaps2 referee read record 24656865. Fix one version and check every Lemma/Proposition number against it: that referee says the exact reduction is Lemma 2.3 and 2.4 is the weight-mass lemma, while the first referee calls 2.4 the exact reduction. (d) Pascadi 2611.34917 and DRZ 2601.00292 agree with APPROACHES.md; the DRZ title, and the Kuperberg journal data (same as v1.4), I could not verify.

19. **Notation — wording.** Reused symbols: C (Euler product, exponent, phase numerator), c (1/(L S(k)), class, variable), alpha (undefined in Section 4; Theorem 4), Lambda (threshold, von Mangoldt), M and M_k, kappa and kappa_c, k and l in Section 7.1. e_p is never used; K in 6.2 is undefined.
