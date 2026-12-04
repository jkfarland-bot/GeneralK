# Distant gaps with a common affine parameter

Fix distinct positive integers $a,b$ and fixed even integers $u,v$.
For an even integer $k$ set $k_1=ak+u$, $k_2=bk+v$. Sample $k$
uniformly from the even integers in $[K,2K]$ and suppose
$K\ge2(H+|u|+|v|+1)$. The three variable collision shifts
$k_1,-k_2,k_1-k_2$ then lie outside the tent of radius $H$.
Only $h=0$ is excluded from its support.

Write $R_p(h)$ for the complete mean of the normalized local
factor over $k\bmod p$ at odd $p$. At $p=2$ set
$R_2(h)=2\mathbf1_{2\mid h}$. Define

$$
\lambda_p=(1-1/p)R_p(0),\qquad
\kappa=\prod_p\lambda_p,\qquad
\mathcal L=\sum_p(\lambda_p-1)\log p
          \prod_{\ell\ne p}\lambda_\ell .
$$

The product and the sum converge, including when one local
factor is zero. The averaged centered tent sum is

$$
\mathbb E_k F_{ak+u,bk+v}(H)
=-\kappa\log H+1+(1-\gamma-\log(2\pi))\kappa+\mathcal L
+O_{a,b,u,v}\!\left(H^{-\eta}
            +\frac{H J_K^8(\log J_K)^C}{K}\right),
\qquad J_K=\log(2K),
$$

for some fixed $\eta>0$ and an absolute $C$. Here $F$ is the
normalized correlation in [the moving-gap
expansion](proportional.md#the-expansion).

## Complete local factors

Put $D=bu-av$. For odd $p$ let $s_1=|\{0,ak+u\}\bmod p|$,
$s_2=|\{0,bk+v\}\bmod p|$, and
$t=|\{0,ak+u\}\cap(h+\{0,bk+v\})\bmod p|$, with the latter
intersection taken between sets of distinct residues. The local
ratio is

$$
r_p(h,k)=\frac{p(p-s_1-s_2+t)}{(p-s_1)(p-s_2)}.
$$

For each $k$ it has mean one over $h\bmod p$, since the sum
of $t$ over $h$ is $s_1s_2$. Therefore $R_p$ has mean one.
Let $L$ be the product of primes dividing $6ab(a-b)D$ if
$D\ne0$, and of primes dividing $6ab(a-b)$ if $D=0$.
At the primes of $L$ use the complete finite mean directly.

Suppose $D\ne0$ and $p\nmid L$. The collapse residues are
$k_A=-u/a$ and $k_B=-v/b$, and they are distinct.
For $k\ne k_A,k_B$, intersections count the four equations

$$
h=0,\qquad k=(h-u)/a,\qquad k=(-h-v)/b,\qquad
k=(h+v-u)/(a-b).
$$

The first holds for all $p-2$ ordinary $k$ when $h=0$.
Among the other three equations, the exclusions $k=k_A,k_B$
remove two solutions at each of $h=0,D/a,D/b$, counted with
multiplicity. Thus the sum of ordinary intersection sizes is
$(p-4)\mathbf1_{h=0}+3-2\mathbf1_{h=D/a}-2\mathbf1_{h=D/b}$.
This remains valid when two ordinary equations give the same
$k$. The two resulting matches are separate intersections
between sets of size two. At $k_A$ the intersection size is
$\mathbf1_{h=0}+\mathbf1_{h=D/a}$ and at $k_B$ it is
$\mathbf1_{h=0}+\mathbf1_{h=D/b}$.

All the indicators below are interpreted modulo $p$. The local
mean is

$$
\begin{aligned}
R_p(h)&=A_p+C_{0,p}\mathbf1_{h=0}
+C_{s,p}(\mathbf1_{h=D/a}+\mathbf1_{h=D/b}),\\
A_p&=\frac{p^2-6p+11}{(p-2)^2}
      +\frac{2(p-3)}{(p-1)(p-2)},\\
C_{0,p}&=\frac{p-4}{(p-2)^2}
      +\frac{2}{(p-1)(p-2)},\qquad
C_{s,p}=-\frac{p}{(p-1)(p-2)^2}.
\end{aligned}
$$

In particular $\lambda_p=1+1/[p(p-2)^2]$ at these primes.
The two side coefficients are signed and $O(p^{-2})$.

For $D=0$ and $p\nmid L$, translating $k$ by the common
collapse residue reduces the local calculation to gaps $ak,bk$.
Indeed $u/a=v/b\bmod p$. Multiplication by units shows that
$R_p(h)$ has a single value $A_p$ for $h\ne0$. At $h=0$ the common collapse
contributes $p/(p-1)$ and the other $p-1$ classes give
$p(p-3)/(p-2)^2$. Thus
$\lambda_p=1-(p-1)/[p(p-2)^2]$ and there are no side coefficients.
The fixed primes of $L$ are still computed from the affine gaps.
The only possible vanishing $\lambda_p$ is at $p=3$. It occurs
exactly when $3\mid a,b$ and $\{u,v\}\equiv\{1,2\}\bmod3$,
because a nonconstant gap modulo $3$ has a collapse residue
with a positive local contribution at $h=0$.

## Evaluating the complete model

Put $C_*=\prod_{p\nmid L}A_p$ and $K_l=\prod_{p\mid L}R_p(l)$
for $l\bmod L$. For generic $p$ let $v_0(p)=C_{0,p}/A_p$
and $s(p)=C_{s,p}/A_p$, with $s=0$ when $D=0$. Extend these
weights multiplicatively on squarefree integers coprime to $L$.
The generic zero weight is $1/p+O(p^{-2})$ and the side weight
is $O(p^{-2})$. In the $D=0$ case take $C_{0,p}=R_p(0)-A_p$
and simply omit the two side variables. For $h\ne0$ the product
factorization is

$$
\rho^{\mathrm{av}}(h)=\prod_pR_p(h)=
C_*K_{h\bmod L}
\left(\sum_x v_0(x)\mathbf1_{x\mid h}\right)
\left(\sum_y s(y)\mathbf1_{y\mid ah-D}\right)
\left(\sum_z s(z)\mathbf1_{z\mid bh-D}\right).
$$

The moduli $x,y,z$ are pairwise coprime since the three roots are distinct
at every generic prime. This expansion is absolutely convergent
even if a side position $D/a$ or $D/b$ is an integer equal to $h$,
because the side weights are summable. The CRT densities sum
to one by the local mean identities.

Use $w(t)=(1-|t|)_+$ and
$D(T,s)=\sum_{j\in\mathbb Z}w(T(j+s))-1/T$.
For each choice of $y,z,l$, let $b_*=Lyz$ and let $u_b$ be its
inherited residue, with $u_b\equiv l\bmod L$ and with the two
side residues specified modulo $y,z$. The full CRT class imposes
$h\equiv0\bmod x$ and $h\equiv u_b\bmod b_*$. Its centered
tent discrepancy after the exclusion is

$$
D(b_*x/H,u_b\bar x/b_*)-\mathbf1_{u_b\equiv0\bmod b_*}.
$$

The full tent sum of $\rho^{\mathrm{av}}-1$ is $1+O(H^{-1})$
plus the weighted sum of these discrepancies. Here $1$ is the
contribution of the excluded baseline at zero. For fixed $y,z,l$,
the absolute $x$-sum is $O(\log(2H))$, uniformly in those choices.
For $x\le H$ this uses boundedness of $D$ and
$\sum_{x\le H}v_0(x)\ll\log(2H)$. For $x>H$, no observed
nonzero shift is divisible by $x$, so the centered bracket is
exactly $-H/(b_*x)$. The dyadic masses of $v_0$ are bounded
by the absolutely convergent harmonic convolution
$xv_0(x)=\sum_{r\mid x}g(r)$ used below. Its weighted tail
is therefore $O(1/b_*)$.
These bounds also justify the CRT rearrangement at integral side
positions.

Choose a small fixed $\varepsilon>0$. Since
$\sum_y |s(y)|y^{1/3}<\infty$, the terms $yz>H^\varepsilon$
cost $O(H^{-\varepsilon/3}\log(2H))$. When $yz\le H^\varepsilon$,
the only case with reduced denominator
$n=b_*/(u_b,b_*)$ equal to one is $y=z=1,l=0$.
Its contribution is the pure family, with kernel
$J_0(Lx/H)=D(Lx/H,0)-1$. Otherwise $n>1$, and $yz\mid n$
because both generic side residues are nonzero.

In the nonpure families the terms $x<H^{1-2\varepsilon}$
cost $O(H^{-\varepsilon}\log(2H))$ by $|D(T,s)|\ll T$,
and $x>H^{1+\varepsilon}$ costs $O(H^{-\varepsilon})$
by the exact upper tail. In the remaining dyadic intervals
use $xv_0(x)=\sum_{r\mid x}g(r)$ with
$\sum_r|g(r)|/r^{2/3}<\infty$. At a generic prime
$g(p)=pv_0(p)-1=O(p^{-1})$ and $g(p^2)=-pv_0(p)=O(1)$.
Harmonic summation gives discrepancy $O(X^{-1/3})$ per
reduced class at scale $X$, uniformly on partial intervals.
Summing the $O(H^\varepsilon)$ classes and using the bounded
octave variation of the kernel saves a fixed power of $H$.
The induced phase is then the unit average $U_n(T)$.

Put $E_v(s)=\zeta(1+s)^{-1}\sum_xv_0(x)x^{-s}$.
The logarithmic density with $(x,b_*)=1$ is
$E_v(0)\prod_{p\mid yz}(1+v_0(p))^{-1}$. The same convolution
proves the density replacement with a power saving on the
retained intervals. The extra forbidden primes in $yz$
give at most an $\exp(O((\log H)^{1/3}))$ factor in its
absolute moment, by splitting the prime sum at $\log(2H)$.
Extend the integral at the lower edge using $D(T,s)=O(T)$,
and at the upper edge using $U_n(T)=-1/T$ for $T>n$.
The [unit integral](proportional.md#the-two-moving-lattice-identities)
is $-\Lambda(n)/\varphi(n)$. Restoring $yz>H^\varepsilon$
to the evaluated constants is harmless by the same side
moment and the boundedness of $\Lambda(n)/\varphi(n)$.

The quantitative pure one-pole formula gives
$\kappa[-\log H+\log L+1-\gamma-\log(2\pi)-E_v'(0)/E_v(0)]$,
with a power-saving error by $\sum_r |g(r)|/r^{2/3}<\infty$,
where $\kappa=C_*K_0E_v(0)$ and
$K_0=K_l$ at $l=0$. This identity for $\kappa$ is valid
when $K_0=0$, since $E_v(0)>0$.
Only prime $n=p$ survive the nonpure integration.
At a generic prime the complementary variables have
$(y,z)=(p,1)$ or $(1,p)$ and $l=0$. Their net contribution is
$-\kappa\,2s(p)\log p/((p-1)(1+v_0(p)))$.
Together with the pure Euler derivative this gives
$(\lambda_p-1)\log p\prod_{\ell\ne p}\lambda_\ell$, by
$A_p(1+(v_0(p)+2s(p))/p)=1$.

At $p\mid L$, a prime reduced modulus requires $y=z=1$
and a residue $l$ that is zero at all other primes of $L$
and nonzero at $p$. The nonmatching weight at $p$ is
$p-R_p(0)$ by the local mean identity. Its contribution is
$-(1-R_p(0)/p)\log p\prod_{\ell\ne p}\lambda_\ell$.
The pure scale and derivative add
$((p-2)/p)R_p(0)\log p\prod_{\ell\ne p}\lambda_\ell$.
Their sum is the same factor $(\lambda_p-1)\log p
\prod_{\ell\ne p}\lambda_\ell$ as above, without dividing
by any local factor. This proves the complete-model expansion
through a power-saving error.

## Sampling the parameter

For $p\ge5$ divide the sampled local factor by
$b_p^*=p(p-4)/(p-2)^2$ and write the ratio as $1+\xi_p$.
One has $\xi_p\ge0$ and the local estimate

$$
p\xi_p\ll
\frac{\mathbf1_{p\mid(ak+u)(bk+v)}}p
+\frac p{p-4}\sum_{c\in\{0,ak+u,-bk-v,(a-b)k+u-v\}}
   \mathbf1_{p\mid h-c}.
$$

Here the four collision labels are counted with multiplicity.
In fact the no-overlap local ratio is at least $b_p^*$,
and its first term differs from one after division by the
baseline only when a local pair collapses. Each intersection
increases the quotient by at most $1/(p-4)$.
For $0<|h|<H$, all the observed arguments are nonzero and
$O_{a,b,u,v}(K)$, so $\xi_p=0$ beyond a fixed multiple of $K$.

Expand the finite product in squarefree $q$. For $q\le K$,
the even sample modulo the odd modulus $3q$ differs from
the complete residue sample by relative $O(q/K)$, with the
bounded factor at $3$ included. Put
$f(n)=\prod_{p\mid n,\ p\ge5}(1+p/(p-4))$ for $n\ne0$.
Outside the fixed slope primes, each of the three variable
collision labels matches with complete probability $1/p$,
and the collapse term has mean $O(p^{-2})$.
The complete first moment is therefore
$O_{a,b,u,v}(J_K^3 f(h))$. It bounds the CRT error below $K$
and the complete tail above $K$ after division by $K$.

For the observed tail, Rankin at exponent one bounds it
by $1/K$ times the first moment. Its local product is bounded
by $(\log J_K)^C$ times the product of $f(h-c)$ over the four
collision labels. The extra factor bounds the contribution
from primes dividing the nonzero internal gap product.
For the three variable arguments use
$f(n)\ll\tau(|n|)(\log J_K)^C$ and Hölder.
Each nonconstant affine argument takes each absolute value
at most twice, and $\tau(n)^3\le\tau_8(n)$, so each cubic
moment is $O_{a,b,u,v}(J_K^7)$ after averaging $k$.
Summing the fixed factor in $h$ uses
$\sum_{0<|h|<H}f(h)\ll HJ_K(\log J_K)^C$.
This gives the stated observed tail bound.
Beyond the observed prime cutoff the complete factors at
$h\ne0$ differ relatively from the generic baseline by
$O(p^{-2})$, even at an integral side position. Both finite
prefix products are $O(J_K^2)$, using $t\le2$ to give
$\xi_p\le2/p+O(p^{-2})$. Replacing the infinite tails
therefore costs $O(HJ_K^2/K)$. This completes the sampled comparison.

## A check with a vanishing logarithmic term

Take $(a,b,u,v)=(3,6,2,10)$, so $D=-18$ and the two side shifts
are the integers $-6,-3$. The mean factor at zero vanishes at $3$,
so the expansion reduces to $1-\log(3)\prod_{p\ge5}\lambda_p$.
At $H=250{,}000$, a sieve of the complete local factors over the
shift window gives $-0.132370824$. The limiting constant is
$-0.132259956$, for a residual of $-0.000110868$.

## First-order prime counts for the affine family

The same affine family gives a first-order prime-counting theorem
when both the common parameter and the shift are averaged over
intervals of length comparable to a prime cutoff $X$.
Fix $\kappa,\xi>0$ and suppose $K/X\to\kappa$, $H/X\to\xi$.
Let $M(X;K,H)$ be the sum over even $k\in[K,2K]$ and integers
$h,n$, including all shifts in the tent, of the product of the
von Mangoldt weights at

$$
n,\qquad n+ak+u,\qquad n+h,\qquad n+h+bk+v.
$$

Require all four arguments to lie in $[1,X]$ and use the
shift weight $w(h/H)$. Define

$$
\begin{aligned}
\mathcal V
=\frac12\int_{\kappa}^{2\kappa}\int_{-\xi}^{\xi}\int_0^1
&w(z/\xi)\,
\mathbf1_{0\le x+at\le1}\,
\mathbf1_{0\le x+z\le1}\\
&{}\cdot\mathbf1_{0\le x+z+bt\le1}\,dx\,dz\,dt .
\end{aligned}
$$

Then $M(X;K,H)=X^3\mathcal V\prod_p\beta_p+o(X^3)$.
For $p\nmid2ab$, the factor is

$$
\beta_p=1+\frac{p\,\mathbf1_{p\mid D}-1}{(p-1)^4}.
$$

At $p=2$ one has $\beta_2=4$. For odd $p\mid ab$, each slope
that vanishes modulo $p$ contributes the ordinary pair factor
$p/(p-1)$ if its offset vanishes, or $p(p-2)/(p-1)^2$ otherwise.
If both slopes vanish, multiply those two factors.

To apply the complexity-one theorem, write $k=2m$ and use
variables $n,m,h$. Every triple of the four homogeneous parts
is linearly independent. The tent is an integral of indicators
of convex strips, so the uniform convex-region estimate applies.
The factor $1/2$ in the volume is the scaling from the even
parameter. The fixed offsets affect the local factors, and
their divided values $u/X,v/X$ tend to zero in the volume.
[Green–Tao, Linear equations in primes](https://arxiv.org/abs/math/0606088)

At a prime away from $2ab$, the four values range over the
three-dimensional affine relation with coefficients
$(-b,b,a,-a)$ and constant $D$. All four coefficients are
units. Multiplying coordinates by these units reduces the local
count to the ordered nonzero quadruple count in the averaged
Goldbach correlation.
[Local count in Lean](../../Model/PrimeCorrelationLocal.lean)

If $p$ divides a slope, the corresponding pair is a fixed
translate modulo $p$. The other pair has two independently
distributed coordinates whenever its slope is a unit.
When both slopes vanish, the two starting residues $n$ and
$n+h$ are still independent. This gives the exceptional
factors, including the two duplicated pairs at $2$.
For unweighted ordered quadruples of primes, the same
constant applies at scale $X^3/(\log X)^4$ by the
prime-power and initial-interval estimates in the
[averaged prime-counting argument](prime-correlation.md).

## Prime counts with the pair normalization

Let $\mathfrak S_2(k_i)$ be the ordinary prime-pair singular
series for the gap $k_i$. In the sum defining $M(X;K,H)$, divide
each summand by $\mathfrak S_2(k_1)\mathfrak S_2(k_2)$.
For the resulting sum $\widetilde M(X;K,H)$,

$$
\widetilde M(X;K,H)=X^3\mathcal V+o(X^3).
$$

First truncate the two pair products to primes $p\le P$.
For fixed $P$, split the even parameter $k=2m$ into residue
classes for $m$ modulo the product of the odd primes up to $P$.
On each class the truncated normalizing weight is constant.
The four homogeneous forms still have complexity one after
this parametrization. At every $p\le P$, the two starting
residues $n$ and $n+h$ are independent, with the two gaps
fixed modulo $p$. Their local survival density factors into
the two pair factors. The truncated normalizing weight
cancels them. At $p>P$ the original prime factor $\beta_p$
is independent of the specified residue class for $m$.
Summing the finitely many classes therefore gives
$X^3\mathcal V\prod_{p>P}\beta_p+o_P(X^3)$.

To control the removed tail, the uniform two-prime upper-bound
sieve gives

$$
\sum_{\substack{1\le n\le X\\1\le n+k_i\le X}}
\Lambda(n)\Lambda(n+k_i)\ll X\mathfrak S_2(k_i).
$$

For the prime terms, apply the shifted-pair bound on the larger
prime in the interval $(k_i,k_i+X]$ and multiply by
$(\log X)^2$. The proper prime powers cost
$O(\sqrt X(\log X)^3)$, and $\mathfrak S_2(k_i)$ has an
absolute positive lower bound for positive even $k_i$.
If $k_i\ge X$ the restricted sum is zero.
[Uniform shifted-prime sieve bound, Lemma 2.1](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/correlations-of-almost-primes/08F8E4E4C36F68ED6DDA373CCAF7A221#sec2)

For each $k$, bounding $w$ by one and using $n,n+h$ as
independent summation variables now bounds the raw quadruple
count by $O(X^2\mathfrak S_2(k_1)\mathfrak S_2(k_2))$.
Writing $\mathfrak S_{2,P}$ for the truncated product,
the difference of the two normalized counts is bounded
in absolute value by $O(X^2)$ times

$$
\sum_k\left|1-\frac{\mathfrak S_2(k_1)\mathfrak S_2(k_2)}
{\mathfrak S_{2,P}(k_1)\mathfrak S_{2,P}(k_2)}\right|.
$$

The ratio is $(1+O(1/P))T_1T_2$, where
$T_i=\prod_{p>P,\ p\mid k_i}(1+1/(p-2))$.
Choose $P$ larger than the prime divisors of $2ab$.
For squarefree $q$ supported on primes above $P$,
the congruence $q\mid k_i$ holds on one residue class
of the even parameter. The probability is $O_{a,b,u,v}(1/q)$
when $q$ can divide $k_i=O(X)$, and it is zero otherwise.
Expanding the finite product for $T_i^2$ shows
$\mathbb E(T_i^2-1)=O_{a,b,u,v}(1/P)$.
Since $T_i\ge1$, the inequality
$0\le T_1T_2-1\le((T_1^2-1)+(T_2^2-1))/2$
gives $\mathbb E|1-(1+O(1/P))T_1T_2|=O_{a,b,u,v}(1/P)$.
Thus removing the truncation costs $O(X^3/P)$.
Letting $X$ tend to infinity and then $P$ tend to infinity
gives the displayed normalized asymptotic.
The same removal of prime powers and short initial intervals
also gives $\mathcal V$ at the unweighted scale
$X^3/(\log X)^4$, since both inverse pair factors are bounded.

For a finite-window check, take $(a,b,u,v)=(1,2,2,2)$,
$K=X/20$ and $H=X/5$. Let $V_X$ be the integer tent count
with all four von Mangoldt weights replaced by one.
A prime-power sieve and prefix sums for the triangular shift
weight give the following ratios.

| $X$ | $M/(V_X\prod_p\beta_p)$ | $\widetilde M/V_X$ |
| ---: | ---: | ---: |
| 4,000 | 0.989309 | 0.992122 |
| 8,000 | 0.997358 | 0.998219 |
| 16,000 | 1.003530 | 1.002290 |
| 32,000 | 0.994408 | 0.995641 |

For the vanishing-logarithm example $(a,b,u,v)=(3,6,2,10)$,
with $X=64{,}000$, $K=X/50$ and $H=X/5$, the ratios are
$1.000925$ and $1.000610$. This also checks the two fixed
translate factors at $3$ in the prime-counting formula.
