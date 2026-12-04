# Correlations of larger fixed prime patterns

This note treats two fixed finite admissible sets of integers. The exact reduction and the pure and asymmetric coefficients apply to every such pair. Two estimates for the remaining balanced terms give unconditional leading asymptotics in some cases with more than four collision labels. One concrete pair of triplets is covered by a strict local spectral saving. A reflected pair gives a different example where that saving is unavailable.

## Exact local multiplicities

Let $A,B\subset\mathbb Z$ have sizes $r,s\ge1$. Write $E=A-B$, $R=rs$, and

$$
m_c=\#\{(a,b)\in A\times B:a-b=c\}\qquad(c\in E).
$$

Set $A_p=A\bmod p$ and $B_p=B\bmod p$, as sets of distinct residues. Put $a_p=|A_p|$, $b_p=|B_p|$, and $t_p(h)=|A_p\cap(h+B_p)|$. The exact local normalized ratio is

$$
r_p(h)=\frac{1-(a_p+b_p-t_p(h))/p}{(1-a_p/p)(1-b_p/p)}.
$$

Admissibility gives a positive denominator. For $h\notin E$, the product $\rho(h)=\prod_p r_p(h)$ equals $\mathfrak S(A\cup(h+B))/(\mathfrak S(A)\mathfrak S(B))$. At $h\in E$ use the displayed local ratio only as input to the coefficients below. The true singular-series ratio at a coincident translate uses the smaller cardinality of the union.

The identity $\sum_{h\bmod p}t_p(h)=a_pb_p$ gives $p^{-1}\sum_{h\bmod p}r_p(h)=1$. At a special prime, $t_p(h)$ is an intersection of residue sets. In particular it can differ from counting all ordered pairs of integer representatives with $a-b\equiv h\bmod p$.

Choose a fixed squarefree $L$ including the primes up to $r+s$ and all primes dividing a nonzero difference within $A$, within $B$, or within $E$. For $p\nmid L$ the collision residues are distinct, $a_p=r$, $b_p=s$, and $t_p(c)=m_c$. With $v(p)=1/(p-r-s)$ and

$$
b_p^{(0)}=\frac{1-(r+s)/p}{(1-r/p)(1-s/p)},\qquad
K(l)=\prod_{p\mid L}r_p(l),\qquad C=\prod_{p\nmid L}b_p^{(0)},
$$

the factorization is

$$
\rho(h)=C K(h\bmod L)\prod_{c\in E}\sum_{x_c\mid h-c}v_c(x_c),
\qquad v_c(p)=m_cv(p).
$$

Here every $v_c$ is multiplicative on squarefree integers supported away from $L$. A generic prime may occur in only one $x_c$, since the corresponding residue classes are distinct. The same holds after coloring each label $c$ with $m_c$ identical copies, each with weight $v(p)$. Summing over colors recovers $v_c$ exactly.

## Reduction to one-variable kernels and sectors

Let $w_H(h)=(1-|h|/H)_+$, let $D(T,s)=\sum_{j\in\mathbb Z}(1-T|j+s|)_+-1/T$, and put $J_0(T)=D(T,0)-1$. Expand the factorization with $q=\prod_c x_c$, a residue $l\bmod L$, and CRT root $u\bmod Lq$ given by $u\equiv l\bmod L$ and $u\equiv c\bmod x_c$. The CRT densities sum to one by the local mean identities. In the weighted discrepancy each term is $D(Lq/H,u/(Lq))$ with the weights of the excluded points in that class subtracted.

For $q>1$, an excluded point $c$ lies in the CRT class precisely when $l\equiv c\bmod L$ and all $x_{c'}=1$ for $c'\ne c$. The root is then $c\bmod Lq$. For $q=1$, count each excluded point in its own family. The difference in the coefficient of $D(L/H,l/L)$ is $O_{A,B}(1)$ and therefore contributes $O_{A,B}(1/H)$. At fixed $c$, replacing $D(Lx_c/H,c/(Lx_c))-w_H(c)$ by $J_0(Lx_c/H)$ costs $O_c(1/H)$ per inner term while $Lx_c\ll H$. For $Lx_c>H+|c|$, both expressions equal $-H/(Lx_c)$. This replacement gives $o(1)$ after summation.

Thus

$$
F(H):=\sum_{h\notin E}w_H(h)(\rho(h)-1)
=|E|+\sum_{c\in E}\mathcal P_c(H)+\mathcal R(H)+o(1),
\qquad
\mathcal P_c(H)=C K(c)\sum_xv_c(x)J_0(Lx/H).
$$

The remainder $\mathcal R(H)$ consists of the CRT discrepancies outside these pure families, so none of their CRT classes contains an excluded integer.

One may restrict $\mathcal R$ to $H/J^{R+10}<Lq\le HJ^{C_0}$ with an $o(1)$ error, where $J=\log(2H)$ and $C_0$ is a sufficiently large constant depending on the patterns. For small moduli use $D=O(Lq/H)$ and the $O(J^{R-1})$ dyadic mass of the sum over assignments. For the large moduli separate the finite observed count from the subtracted mean. The mean has the same dyadic mass with an extra factor $H/(Lq)$. To bound the observed part, majorize the large-modulus indicator by $Lq/(HJ^{C_0})$. For a fixed $h\notin E$ its Euler factors are bounded by

$$
\prod_{c\in E}\prod_{\substack{p\mid h-c\\p\nmid L}}(1+p\,v_c(p)).
$$

Each inner product is bounded by $C_1^{\omega(|h-c|)}$ with fixed $C_1$. Hölder over $E$ and the usual integer divisor moments give an $O(HJ^{C_2})$ sum over $h$. Choosing $C_0>C_2+1$ gives the claim. In particular $F(H)=O_{A,B}(J^{R-1}\log J+J^{\max m_c})$ unconditionally before any balanced cancellation.

## Pure and asymmetric coefficients

Let $m=m_c$, $U=\log H$, and

$$
\lambda_{p,c}=(1-1/p)^m r_p(c),\qquad
\kappa_c=\prod_p\lambda_{p,c},\qquad
\mathcal L_{m,c}=\sum_p\log p
\left[\frac{p-m}{p-1}\lambda_{p,c}-(1-1/p)^{m-1}\right]
\prod_{\ell\ne p}\lambda_{\ell,c}.
$$

The generic terms in both products and sums have summable errors. In particular the bracket is $O(p^{-2})$. These definitions also apply when $\kappa_c=0$.

For a total modulus band $[Q,2Q)$, the asymmetric sector of $c$ consists of $b=Lq/x_c\le Q^\eta$, for fixed small $\eta>0$. Distinct sectors are disjoint for large $Q$, because $q\le(q/x_c)(q/x_{c'})\le Q^{2\eta}/L^2$ would contradict $Lq\ge Q$. Write $\mathcal S_c$ for the terms of $\mathcal R$ in this sector. Then the following expansion of the extracted pieces is unconditional.

$$
\mathcal P_c(H)+\mathcal S_c(H)=
-\frac{\kappa_c}{m!}U^m+
\frac{\kappa_c(1-\log(2\pi)-m\gamma)+\mathcal L_{m,c}}{(m-1)!}
U^{m-1}+o(U^{m-1}).
$$

Here is the computation. Define $\mathcal E_c(z)=\zeta(1+z)^{-m}\sum_xv_c(x)x^{-z}$. One has $xv_c(x)=(\tau_m*g_c)(x)$, with $g_c(p)=O(1/p)$ and $g_c(p^j)=O(1)$ for $2\le j\le m+1$, supported at these prime powers. The corresponding absolute moments $\sum_d|g_c(d)|/d^{1-\delta}$ are finite for $0<\delta<1/2$. Harmonic convolution gives

$$
\sum_{x\le X}v_c(x)
=\frac{\mathcal E_c(0)}{m!}(\log X)^m
+\frac{m\gamma\mathcal E_c(0)+\mathcal E_c'(0)}{(m-1)!}(\log X)^{m-1}
+o((\log X)^{m-1}).
$$

For the underlying weight $\tau_m(x)/x$, the first two coefficients follow by induction from $\sum_{n\le X}1/n=\log X+\gamma+O(1/X)$ and partial summation of $\sum_{n\le X}(\log(X/n))^j/n$. The $g_c$ convolution preserves these coefficients and inserts the derivative. Hence on compact intervals of $T=x/X>0$ the normalized measure $v_c(x)/(\log X)^{m-1}$ tends to $\mathcal E_c(0)dT/((m-1)!T)$. Its octave masses are bounded by a constant times $1+|\log T|^{m-1}$. Applying the measure to $D(T,0)-\mathbf1_{T>1}$ adds $(1-\log(2\pi))\mathcal E_c(0)(\log X)^{m-1}/(m-1)!$ to the negative harmonic sum. The integral of this kernel is the one-pole integral evaluated in [the proportional-gap proof](proportional.md). Taking $X=H/L$ gives the pure coefficients.

For a given sector, fix the other variables, put $y=q/x_c$, and let $u_b$ be their inherited residue modulo $b=Ly$. Reciprocity gives $u/(Lq)\equiv(u_b-c)\bar x_c/b+c/(Lq)\pmod1$. The fixed shift $c/(Lq)$ can be removed at cost $O_c(1/H)$ per weighted term. Averaging over reduced classes of $x_c\bmod b$ gives $U_n(T)$, with $T=Lq/H$ and $n=b/\gcd(u_b-c,b)$. Every prime of $y$ belongs to $n$. The case $n=1$ is pure and was already removed.

For clarity, the required weighted equidistribution follows directly from the $\tau_m*g_c$ convolution. On $X<x\le2X$, first fix a convolution divisor $d\le2X$ coprime to $b$. In each $m$-fold product counted by $\tau_m$ choose the first largest factor as the summed variable. The product of the other factors is at most $(2X/d)^{1-1/m}$. Once these are fixed, with product $P$, the largest factor lies in an interval whose lower endpoint is at least $X/(dP)$. The harmonic discrepancy between a reduced residue class and its unit average is $O(dP/X)$, uniformly in the modulus. Multiplying by the weight $1/P$ and counting the fixed products with multiplicities gives $O((X/d)^{-1/m}(1+\log X)^{m-1})$. Summing the convolution divisor using an absolute moment gives an error $O(X^{-\delta}(1+\log X)^m)$ per class for $\delta=\min(1/m,1/3)$ or any smaller positive exponent. Within a sector $X\gg Q^{1-\eta}$, so summing over unit classes and partial summing the lattice weights gives a power saving for sufficiently small $\eta$.

The limit of the averaged sum divided by $U^{m-1}/(m-1)!$ is obtained using the logarithmic density

$$
\mathcal E_c(0)\prod_{p\mid y}(1+v_c(p))^{-1}
$$

and the lattice integral $\int_0^\infty U_n(T)\,dT/T=-\Lambda(n)/\varphi(n)$. The upper cutoff $x\le HJ^{C_0}/b$ keeps the normalized dyadic mass of $\tau_m(x)/x$ bounded uniformly in $b$. Together with the three dilation ranges of the proportional-gap proof this gives the absolute majorant $O(\tau(n)(1+\log n)/\varphi(n))$. Summing over the labels of the other generic primes multiplies this by the squarefree Euler weights $\prod_{p\mid y}\sum_{c'\ne c}v_{c'}(p)$, and the resulting majorant is summable. This justifies extending the averaged sector integrals over all fixed other variables.

Only prime reduced moduli survive. At a generic $p$, the sector term divided by $\kappa_c$ when nonzero is $-(\sum_{c'\ne c}v_{c'}(p))\log p/((p-1)(1+v_c(p)))$. Combining it with the pure Euler derivative gives the generic term in $\mathcal L_{m,c}$. At a prime $p\mid L$, the nonmatching residues have total local weight $p-r_p(c)$. The pure contribution from the scale $L$ and from the Euler derivative at $p$ combines with that sector in the same product-omitting-$p$ expression. This argument includes a zero local factor without division by zero.

## Balanced boxes and a five-label leading theorem

Denote the remainder after all asymmetric sectors by $\mathcal B(H)=\mathcal R(H)-\sum_c\mathcal S_c(H)$. For fixed $A,B$ with $R\ge4$, an unconditional bound is

$$
\mathcal B(H)\ll_{A,B}J^{R-5}(\log J)^{C_3}+o(1).
$$

Use the $R$ colored variables, with each color of weight $v$, and fix their dyadic scales in one central total-modulus band $[Q,2Q)$. A color with largest scale $M$ has $M\gg_{A,B}Q^{1/R}$. Write $q=xzy$, with $x$ the variable summed over in this color, $z$ the product of the other colors carrying its label $c$, and $y$ the product of the other labels. Excluding the asymmetric sector at $c$ gives $Ly>Q^\eta$. Let $u_{Ly}$ be the inherited root modulo $Ly$. Reciprocity gives the exact phase

$$
e(\nu u/(Lq))
=e(\nu c/(Lq))\,
 e\!\left(\frac{\nu (u_{Ly}-c)\overline{xz}}{Ly}\right).
$$

At every prime of $y$ the numerator before multiplication by $\nu$ is nonzero. The sibling product $z$ enters the inverse as a fixed unit, even though it is absent from the modulus. This identity is why large factors carrying the same label can be excluded from the modulus split. All band and sector restrictions on $x$ give an interval, since every grouped product either contains $x$ to the first power or is independent of it. The fixed shift $c/(Lq)$ costs $O_{A,B}(1/H)$ per term when removed from the lattice kernel. Indeed the slopes in its phase variable are bounded by $O(T)$, where $T=Lq/H$.

Use the tent Fourier coefficients $c_\nu(\tau)=\sin^2(\pi\nu\tau)/(\pi^2\nu^2\tau)$ for $\nu\ne0$ and $\tau=H/(Lq)$. A frequency cutoff $J^{C_4}$ with $C_4>C_0+R+10$ makes the total tail $o(1)$. On each octave of $\tau$ the sum of the suprema and variations of these coefficients is $O(\log J)$. The bound follows by differentiating and splitting at $|\nu|\tau=1$. Put $Z=\exp(100(\log J)^2)$.

The convolution $xv(x)=\sum_{d\mid x}g(d)$ is the weight calculation above with $m=1$. First truncate $d\le Z$ using $\sum_{d>Z}|g(d)|/d\ll Z^{-\delta}$ for fixed $\delta>0$. Keep $(d,z)=1$, and implement the residual sibling coprimality by $\mathbf 1_{(x/d,z)=1}=\sum_{e\mid(x/d,z)}\mu(e)$. Truncate this sum at $e\le Z$ after averaging over the sibling variables. For each $e\mid z$, split $e=\prod_i e_i$ among the sibling colors. The dyadic $v$-mass of a sibling divisible by $e_i$ is $O(v(e_i))$ by squarefreeness and multiplicativity. The inner harmonic mass imposes the additional factor $1/e$. Thus the total omitted mass in a box is bounded by a constant times

$$
\sum_{e>Z}\frac{(m_c-1)^{\omega(e)}v(e)}{e}\ll Z^{-\delta}.
$$

This also covers a label of multiplicity two, when there is exactly one sibling and no multiplicity factor in this tail. Write $x=de t$ in the retained terms. Separate the residue classes of $t$ modulo $L\prod_{p\mid y,\ p\mid\nu}p$ and keep only classes compatible with coprimality at these primes. The modulus of these classes is at most $L|\nu|\le Z$ for large $H$. After this separation the moving phase has unit numerator and squarefree modulus $q'=y/\gcd(y,\nu)$, and the length bound for any incomplete sum is $N\asymp M/(deL\prod_{p\mid y,\ p\mid\nu}p)\gg M/Z^3$. Translating the class parameter gives the ordinary inverse sum to which Lemma 12 applies. Its right-hand side before division by $N$ is nondecreasing in $N$, so the same bound applies to all shorter intervals used for partial summation. The sum over residue classes and the weight $1/x$ reduce a bound of size $N$ to $O(1/(de))$. Summing this over $d$ and over $e\mid z$ costs at most a fixed power of $J$. [Dartyge and Martin, Lemma 12](https://arxiv.org/pdf/1802.09090#page=25)

Call a fixed color near if its scale $Y$ satisfies $Y\ge M/Z^{20}$. Inspect only near colors in $y$. Such a color is good if it has a prime factor in $[Z^{80},Y^\epsilon/Z^{80}]$, where $0<\epsilon<1/(2(R-2))$ is fixed. No such prime divides $\nu$. Suppose at most one near color is bad. Leave one near color intact, choosing the bad one if present, and extract one qualifying prime from every other near color. Put the intact good part of the chosen color and all extracted primes into $q_0$. The quotients of the other near colors, after removing primes of $\nu$, are $\ll M/Z^{80}$. The good parts of far colors are $\ll M/Z^{20}$. If there is an extraction, then

$$
Z^{80}\le q_0\le 2M^{1+\epsilon(R-2)}\le 2M^{3/2}.
$$

If there is no extraction and one near color, take its good part for $q_0$. Its size is at least a constant times $M/(Z^{20}|\nu|)$ and at most $2M$. If there is no near color, take the largest good part for $q_0$. The product of good parts is $q'\ge Q^\eta/(L|\nu|)\ge Q^{\eta/2}$, so the largest of at most $R-1$ parts is at least $Q^{\eta/(2(R-1))}$. All other parts are still $\ll M/Z^{20}$. In either case $q_0\ge Z^{80}$ for large $H$. For five singleton labels one may use $\epsilon=1/8$ and $q_0\le 2M^{11/8}$ when extracting. The no-near bound then reads $q_0\ge Q^{\eta/8}$, so this case supplies a large core even if every good part is small relative to $M$.

Writing $q'=q_0q_1\cdots q_k$, the normalized terms of Lemma 12 have the forms $(q_j/N)^{1/2^j}$, $C_k^{\omega(q_0)}q_0^{-1/2^{k+1}}$, and $C_k^{\omega(q_0)}(\sqrt{q_0}/N)^{1/2^k}(\log q')^{1/2^k}$. One may pad with a unit factor if needed. The first terms have $q_j/N\ll Z^{-17}$, and the last has $\sqrt{q_0}/N\ll M^{-1/4}Z^3$. All terms therefore gain a fixed positive power of $Z$ apart from $C_k^{\omega(q_0)}$ and powers of $J$. Since $q_0$ divides the product of the fixed colors, summing $C_k^{\omega(q_0)}$ against their weights costs a fixed power of $J$ by the usual divisor bound. The gain absorbs the sum over boxes, the frequencies by partial summation, and the central modulus bands.

It remains to bound the boxes with at least two bad near fixed colors. This classification is independent of $\nu$, so one may use $|D|\le1$ before Fourier expansion. A bad color of scale $Y\gg H^{1/(2R)}$ has dyadic $v$-mass $O_\epsilon(\log Z/J)$. To see this, split the squarefree integer into its $Z^{80}$-smooth part and its $(Y^\epsilon/Z^{80})$-rough part. A smooth part larger than $Y^{1/2}$ has negligible mass by Rankin's bound at exponent $1/(80\log Z)$. When the smooth part is at most $Y^{1/2}$ there is a rough prime and there are at most $O_\epsilon(1)$ rough primes. After fixing the smooth part and all but one rough prime, the remaining prime is restricted to one octave and has weight mass $O_\epsilon(1/J)$. Each other rough prime has total weight $O_\epsilon(1)$ in its full allowed range, while the sum of smooth weights is $O(\log Z)$.

The relevant boxes have at least three near coordinates including $x$. Choose its index in $O(J)$ ways and the two other near indices in $O((\log Z)^2)$ ways. Of the other $R-3$ indices, choose $R-4$ freely and use the total modulus band to bound the number of choices for the final index. There are $O(J^{R-3}(\log Z)^2)$ boxes in a band. Applying the two bad-color mass bounds and summing over $O(\log J)$ central bands yields the asserted estimate. This is the colored weighted version of the exceptional-box step in the proof of Theorem 4. [Dartyge and Martin, pp. 28–29](https://arxiv.org/pdf/1802.09090#page=28)

In particular, let $A$ be a singleton and $B$ any admissible quintuplet. There are five labels, each with $m_c=1$. At a collision $c$, $A_p$ is contained in $c+B_p$ for every prime, so $r_p(c)=(1-1/p)^{-1}$ and $\kappa_c=1$. The result is

$$
F(H)=-5\log H+O_{A,B}((\log\log(2H))^{C_3}).
$$

For instance $B=\{0,30,60,90,120\}$ is admissible at $2,3,5$ because all residues coincide, and at larger primes because it occupies at most five residues. The balanced bound here leaves the constant term undetermined.

More generally, if $d=\max_c m_c$ and $d-1>R-5$, the bound determines the full expansion through order $(\log H)^{d-1}$ by summing the extracted coefficients at those orders. The explicit $|E|$ term is included when the order is constant.

## A strict root-summed bound

A different estimate keeps all generic collision assignments for a given $q$ in one sum. Write $P_A(t)=\sum_{a\in A}e(at)$ and $P_B(t)=\sum_{b\in B}e(bt)$, with $e(t)=e^{2\pi it}$. Suppose that for every $p\nmid L$ one has

$$
\frac1{p-1}\sum_{t=1}^{p-1}|P_A(t/p)P_B(t/p)|\le b
$$

for a fixed $b>0$. Finitely many additional exceptional primes can be included in $L$. Assuming at least one $\kappa_c>0$, set $m_*=\max_{\kappa_c>0}m_c$. Then

$$
F(H)=\sum_c\mathcal P_c(H)
+O_{A,B}\big((J^{b-1}+J^{m_*-1})(\log J)^{C_5}+1\big).
$$

Here the proof is the smooth–rough and Shiu argument of Proposition 3.3 with the actual mean of the generic local Fourier factors in place of its Cauchy–Schwarz bound. For fixed $l$ and $q$, summing all collision assignments in the $\nu$th Fourier mode gives

$$
Z_q(\nu,l)=e\!\left(\frac{\nu l\bar q}{L}\right)
\prod_{p\mid q}\frac{P_A(\xi_p/p)\overline{P_B(\xi_p/p)}}{p-r-s},
\qquad \xi_p\equiv \nu\overline{Lq/p}\pmod p .
$$

The factorization comes from $\sum_{c\in E}m_ce(ct/p)=P_A(t/p)\overline{P_B(t/p)}$. [Merdy, Proposition 3.3](https://zenodo.org/records/24649562)

To give the uniform estimate, in a central band write $q=uw$ with $u$ smooth up to $z_0=\exp(J/(D_0\log J))$ and $w$ rough above $z_0$. Choose $D_0$ sufficiently large. With the bound $R$ on every local numerator, Rankin's bound at exponent $1/\log z_0$ makes the contribution of $u>Q^{1/4}$ smaller than any prescribed power of $1/J$. For $u\le Q^{1/4}$, bound the rough local numerators by $R$ and fix $w$ in a reduced residue class modulo $u$. The nonnegative multiplicative weight $nR^{\omega(n)}v(n)$ restricted to squarefree $z_0$-rough integers obeys Shiu's hypotheses, with Euler sum

$$
\exp\left(\sum_{z_0<p\ll Q}\frac{R}{p-r-s}\right)\ll_{A,B}(\log J)^R .
$$

The interval for $w$ is an octave of scale $\asymp Q/u$ and $u\ll(Q/u)^{1/3}$, well within Shiu's modulus range. After dividing the weight by $n$, the estimate is $O((\log J)^R/(\varphi(u)J))$ for each reduced residue class. [Shiu, Theorem 1](https://doi.org/10.1515/crll.1980.313.161)

For a prime $p\mid u$ with $p\nmid\nu$, as $w$ varies over the units the argument $\xi_p$ permutes the units modulo $p$. Its absolute local mean is bounded by $b$. At $p\mid\nu$ use $R$. These exceptional primes cost at most a power of $\log J$, since $|\nu|\le J^{C_4}$. Summing the resulting smooth product yields $O((\log z_0)^b(\log J)^{C_6})$ by Mertens. Hence for each fixed frequency and band,

$$
\sum_{Q\le Lq<2Q}|Z_q(\nu,l)|\ll J^{b-1}(\log J)^{C_7}.
$$

The sum over $\nu$ of the supremum of the tent Fourier coefficients in a band is $O(1)$ by splitting at $|\nu|\tau=1$. To bound $\mathcal R$ subtract the pure $D$ terms introduced by summing all assignments in the central bands. A pure family with $K(c)=0$ contributes zero and each other one has mass $O(J^{m_c-1})$ per band. This proves the displayed error bound. In particular when $m_*\ge1$ and $b<m_*+1$ it gives the leading term

$$
F(H)=-\frac{U^{m_*}}{m_*!}\sum_{m_c=m_*}\kappa_c+o(U^{m_*}).
$$

The generic unit means tend to $b_0=\int_0^1|P_A(t)P_B(t)|\,dt$. One can use any fixed $b>b_0$ by enlarging $L$. An elementary bound displaying when the usual Cauchy–Schwarz estimate is strict is

$$
b_0\le\sqrt{rs}
-\frac{\sqrt{rs}}{2(\sqrt r+\sqrt s)^2}
\sum_{d\ne0}\left(\frac{N_A(d)}r-\frac{N_B(d)}s\right)^2 ,
$$

where $N_A(d)=\#\{(a,a')\in A^2:a-a'=d\}$ and similarly for $N_B(d)$. To prove it, normalize $|P_A|$ and $|P_B|$ to have squared mean one, compare the squared norm of their difference to that of the difference of their squares, and use orthogonality on the latter. The same argument holds on the full grid modulo $p$ once the displayed frequencies are distinct. Removing the zero point of the grid can only lower the mean because its value is $rs$, the pointwise maximum.

As a further singleton example, take $B=\{0,30,60,90,120,150\}$, an admissible sextuplet. Here $m_*=1$. Multiplication by $30$ on the unit interval preserves the integral of the periodic Fourier magnitude, so

$$
b_0=\frac{1}{\pi}\int_0^\pi\left|\frac{\sin(6t)}{\sin t}\right|\,dt
=\frac{164-48\sqrt{3}}{15\pi}<\frac74 .
$$

The evaluation splits the integral at the multiples of $\pi/6$ and integrates $2(\cos t+\cos 3t+\cos 5t)$ with alternating signs. Use $b=7/4$ and $\kappa_c=1$ for each of the six singleton collisions. This gives $F(H)=-6\log H+O(J^{3/4}(\log J)^{C_5})$.

## Two admissible triplet examples

Take $A=\{0,2,6\}$ and $B=\{0,2,8\}$. The two doubled labels are $-2$ and $0$. The anchor at $-2$ is inadmissible at $3$. For $p>16$ write $U_t=|P_A(t/p)|$ and $V_t=|P_B(t/p)|$. The identity

$$
U_t^2-V_t^2=2\cos(8\pi t/p)-2\cos(16\pi t/p)
$$

has complete discrete squared mean $4$ by orthogonality. Since $U_t+V_t\le6$, the squared mean of $U_t-V_t$ is at least $1/9$. The complete means of $U_t^2$ and $V_t^2$ are both $3$, so the complete mean of $U_tV_t$ is at most $53/18$. Excluding $t=0$, where $U_0V_0=9$, preserves this bound. Thus $b=53/18$ works and gives an unconditional leading asymptotic. At $c=0$ the factors $\lambda_{p,0}$ for $p=2,3,5$ are $1/2,4/3,4/5$, respectively. At this anchor and for every $p\ge7$, both local supports have size three and their overlap has size two. Writing

$$
\Pi=\prod_{p\ge7}\frac{(p-1)^2(p-4)}{p(p-3)^2},
$$

one obtains

$$
F(H)=-\frac4{15}\Pi\,(\log H)^2
+O\big(J^{35/18}(\log J)^{C_8}\big).
$$

For a different case keep $A=\{0,2,6\}$ and take $B=\{0,4,6\}=6-A$. The labels and generic multiplicities are

| $c$ | $-6$ | $-4$ | $-2$ | $0$ | $2$ | $6$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $m_c$ | $1$ | $2$ | $1$ | $2$ | $2$ | $1$ |

At $3$ the translate is admissible only for $h\equiv2\pmod3$. The admissible doubled anchors are $-4$ and $2$, with $\kappa_{-4}=(16/15)\Pi$ and $\kappa_2=(8/15)\Pi$. The anchor at $0$ has $\kappa_0=0$ and contributes a linear term from the extracted asymmetric sector. Its $\mathcal L_{2,0}$ is $-(2/3)\log 3\prod_{p\ne3}\lambda_{p,0}$. Reflection gives $|P_A|=|P_B|$, and the unit mean of $|P_A|^2$ tends to $3$ as $p\to\infty$. The strict spectral condition fails. The quadratic coefficient supplied by the pure and asymmetric sectors is $-(4/5)\Pi$. Proving it for the full $F$ requires $\mathcal B(H)=o(J^2)$, which the bounds above leave open. For the full linear term one would need $\mathcal B(H)=o(J)$, or an asymptotic for $\mathcal B$ to that accuracy.

The precise remaining exponential sum can be stated using the uncolored variables. In this reflected example one can take $L=2\cdot3\cdot5$. For $Q$ a central total-modulus octave, $t\in[Q,2Q]$, and $l\bmod L$, define

$$
\mathcal T_{\nu,l}(Q,t)=
\sum_{\substack{
Q\le Lq<t,\ q=\prod_{c\in E}x_c\\
(q,L)=1,\ q\ \mathrm{squarefree}\\
Lq/x_c>Q^\eta\ \forall c\in E
}}
\left(\prod_{c\in E}v_c(x_c)\right)
e\!\left(\frac{\nu l\bar q}{L}
+\sum_{c\in E}\frac{\nu c\,\overline{Lq/x_c}}{x_c}\right).
$$

A summand with $x_c=1$ has zero phase at that coordinate. Apart from $o(1)$ tails, $\mathcal B(H)$ is exactly the sum over $Q$, $l$, and $0<|\nu|\le J^{C_4}$ obtained by inserting $C K(l)c_\nu(H/(Lq))$ into the summand at $t=2Q$, with half-open band endpoints. For example let $W_{\nu,Q}$ be the supremum plus total variation of $c_\nu(H/t)$ over that octave. The sufficient transition estimate for the reflected quadratic term is

$$
\sum_Q\sum_{0<|\nu|\le J^{C_4}} W_{\nu,Q}
\max_{l\bmod L}\sup_{t\in[Q,2Q]}|\mathcal T_{\nu,l}(Q,t)|
=o(J^2).
$$

The simultaneous reciprocals matter when trying to apply recent bilinear and trilinear Kloosterman estimates. For example, fix all variables except those at three distinct labels $c,d,f$, of values $x,y,z$. Let $G$ be the product of the fixed moduli including $L$, and let $a_G$ be their inherited CRT root. The phase in the first-coordinate reciprocity form is

$$
e\!\left(\frac{\nu c}{Gxyz}
+\frac{\nu(d-c)\overline{Gxz}}{y}
+\frac{\nu(f-c)\overline{Gxy}}{z}
+\frac{\nu(a_G-c)\overline{xyz}}{G}\right).
$$

In the ordinary Kloosterman fraction the numerator is fixed or has its own independent weight. Here the two large inverse moduli carry different coefficients, the numerator after recombining them depends on the same variables as the moduli, and the fixed modulus phase must also be retained. Freezing a third large coordinate inside the combined modulus alone does not put the sum in the known power-saving range. For instance at $M=N=X$ and fixed modulus $R_{\rm fix}\asymp X$, the first term of the partially fixed modulus bound has relative factor $R_{\rm fix}^{1/4}N^{-1/8}\asymp X^{1/8}$. A direct comparison therefore leaves a weighted estimate coupling the simultaneous moduli, or an additional decomposition that reduces their sizes while preserving the phase. [Pascadi, Theorems 1.1 and 1.2](https://arxiv.org/html/2611.34917v1), [Wright, Theorem 2.1](https://arxiv.org/html/2604.25177v2)

## Independently sampled anchored patterns

The [distant-gap average](averaged-far-gaps.md) extends to a fixed number of
independently sampled internal offsets in each pattern. Let $r,s\ge1$ be
fixed, with $rs\ge2$, and let $L$ be the product of the primes $p\le r+s$.
Start each pattern at zero and sample the other $r-1$ and $s-1$ coordinates
independently and uniformly from the multiples of $L$ in $[K,2K]$.
Take $K$ sufficiently large in terms of $r,s$ so that there are enough
multiples of $L$ to condition on distinct offsets within each pattern.
For integer $2\le H\le K/2$, omit all integer collision shifts of the
sampled patterns, including zero, in the centered tent sum. Its mean is
$$
-\log H+2-\gamma-\log(2\pi)+o(1)
$$
whenever $K\ge H^{1+\varepsilon}$ for fixed $\varepsilon>0$.
An explicit comparison with the ordinary pair Fejér sum has error
$O_{r,s}(H K^{-1}(\log(2K))^{2^{rs-1}}(\log\log(3K))^{C_{r,s}})$.

For $p\mid L$, the residue patterns are both singletons. For $p\nmid L$
they are proper subsets of $\mathbb Z/p\mathbb Z$, even when some offsets
merge modulo $p$. The normalized survival function
$\mathbf1_{x\notin A_p}/(1-|A_p|/p)$ has mean one over $x$ for each pattern.
Its average over the complete internal coordinate residues vanishes at zero
and is constant at all other residues by multiplication by units.
Thus the complete mean normalized local factor of the two independent anchors
is the ordinary pair factor.

For the comparison with sampled offsets, put
$b_p^*=p(p-r-s)/((p-r)(p-s))$ at $p\nmid L$ and expand
$r_p=b_p^*(1+\lambda_p)$ over squarefree subsets of primes $p\le4K$.
Every no-overlap baseline is at least $b_p^*$, and it is equal to $b_p^*$
unless an internal pair of offsets merges. Hence $\lambda_p\ge0$ and
$$
p\lambda_p\le \frac{C_{r,s}}{p}\,\mathbf1_{\{\text{internal merge}\}}
  +\frac p{p-r-s}\sum_{a\in A,\ b\in B}\mathbf1_{p\mid h-a+b}.
$$
For a nondegenerate tuple the factors above $4K$ are exactly $b_p^*$.
For $0<|h|<H$, the ordinary pair factor at $p>4K$ divided by $b_p^*$
is $1+O_{r,s}(p^{-2})$. Its product there is $1+O_{r,s}(K^{-1})$.
The pair product is bounded by a fixed power of $\log(2K)$ in this
shift interval, so the tail replacement fits the error above.
For $q\le K$, each sampled coordinate has relative error $O_{r,s}(q/K)$
from its complete residue frequencies modulo $q$, since $(L,q)=1$.
The same bound holds on the whole coordinate box.
In the complete average the internal merge has probability $O_{r,s}(1/p)$,
and each of the $rs-1$ collision labels involving a sampled coordinate has
probability $1/p$. Multiplying the first moments gives at most
$O_{r,s}((\log(2K))^{rs-1}f(|h|))$, where
$f(n)=\prod_{p\mid n,\ p\nmid L}(1+p/(p-r-s))$.
This controls the sampled-to-complete comparison below $K$ and the complete tail.

For the observed modulus tail, bound it by its first moment divided by $K$.
The product of the internal-merge factors is at most a fixed power of
$\log\log(3K)$: the product of all nonzero internal differences has
size at most a fixed power of $K$, and one can split its prime factors
at $\log(2K)$. The collision factors give the product of $f(|h-a+b|)$ over
all labels. Since $f(n)\ll_{r,s}2^{\omega(n)}(\log\log(3K))^{C_{r,s}}$ and
each nonconstant linear argument ranges over $O_{r,s}(K)$ values when
one participating coordinate varies, set its factor to zero at argument
zero and drop the conditioning for the upper bound. Hölder with $rs-1$ factors and
$2^{(rs-1)\omega(n)}\le\tau_{2^{rs-1}}(n)$ bounds their average by
$(\log(2K))^{2^{rs-1}-1}$ times a fixed iterated-log factor.
Summing the remaining $f(|h|)$ costs $O(H\log(2K))$ with another iterated-log factor.
Finally internal duplicate samples and integer collision samples at a fixed
nonzero shift each have probability $O_{r,s}(1/K)$. Remove them after
truncating at $q\le K$, where the product of absolute local factors is
bounded by a fixed power of $\log(2K)$, in fact by a constant times
$(\log(2K))^{\min(r,s)}$. These errors lie within the stated bound.
