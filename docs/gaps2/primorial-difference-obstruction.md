# A primorial obstruction to uniformity in the gap difference

Let $w(t)=(1-|t|)_+$. Write $F_d^*(H)$ for the centered tent sum in
the complete fixed-difference model, where the gaps are $k+d,k$ and the
local factors are averaged over $k$ at each prime. Write $M_d(H)$ for the
explicit expression in the
[two-anchor expansion](averaged-fixed-difference.md#uniformly-growing-differences).
For every fixed $\eta,c>0$ and all sufficiently large $H$, there is a
positive even difference $d\le \exp(cH^\eta)$ such that

$$
F_d^*(H)-M_d(H)\le -b_\eta(\log H)^2
$$

with $b_\eta>0$ depending only on $\eta$. The construction uses
$d=P_Ym$, where $P_Y=\prod_{p\le Y}p$, $Y=(c/2)H^\eta$, and $m$
ranges over a polynomial-length interval. Its signed mean is evaluated
below. An upper bound for that mean suffices for the one-sided discrepancy.

## Local factors

For odd $p$, let

$$
L_p(x;k)=\frac{\mathbf1_{x\notin\{0,k\}}}{1-|\{0,k\}|/p},
\qquad
R_p(h;d)=\mathbb E_{x,k\bmod p}L_p(x;k+d)L_p(x-h;k).
$$

At $p=2$ the local factor is $2\mathbf1_{2\mid h}$, since both gaps
are even. For $p\mid d$, the two values of $R_p(h;d)$ are the
shared-gap factors

$$
a_{\mathrm{sh},p}=1-\frac{2p-3}{(p-2)(p-1)^2}\quad(p\nmid h),
\qquad
b_{\mathrm{sh},p}=1+\frac1{p-2}+\frac1{p-1}\quad(p\mid h).
$$

For $h\not\equiv0$, count $p-2$ allowed $x$ and, for each $x$, one
gap $k=0$ and $p-3$ nonzero gap residues avoiding $x,x-h$. For
$h\equiv0$, each $k$ contributes $(1-|\{0,k\}|/p)^{-1}$
after the $x$-average. These counts give the displayed factors.
For $p\nmid d$, the factors are

$$
a_{\mathrm{off},p}
=1-\frac{2(p-3)}{(p-1)(p-2)^2}\quad(h\not\equiv0,d),
\qquad
b_{\mathrm{off},p}
=1+\frac{p-3}{(p-1)(p-2)}\quad(h\equiv0,d).
$$

Indeed, for $h\not\equiv0,d$, the two gap residues $k=0,-d$ have
local set sizes $1,2$ and no overlap. Among the other gap residues,
the overlap has total size two, from $k=h-d$ and $k=-h$, counting
both matches if the residues coincide. For $h\equiv0,d$, each gap
residue contributes one overlapping point. Substitution in the
normalized complement count gives the stated values.

Let $\rho_d(h)=\prod_pR_p(h;d)$ and write $R_p^{\mathrm{sh}}(h)$ for
the shared-gap factor at $p$. The product $\rho_d(h)$ converges
absolutely at even $h\ne0,d$, since outside finitely many primes each
factor is $1+O(p^{-2})$. For odd shifts we set $\rho_d(h)=0$.
Thus

$$
F_d^*(H)=\sum_{h\notin\{0,d\}}w(h/H)(\rho_d(h)-1).
$$

If the two gap residues at an odd prime are independent and uniform, the
local average is the ordinary pair factor. In fact
$\mathbb E_k L_p(x;k)=p\mathbf1_{x\ne0}/(p-1)$, by the
normalization and invariance under multiplication by units. The two
ordinary factors are consequently

$$
a_{\mathrm{ord},p}=\frac{p(p-2)}{(p-1)^2}\quad(p\nmid h),
\qquad
b_{\mathrm{ord},p}=\frac{p}{p-1}\quad(p\mid h).
$$

## Averaging the primorial multiples

Let $B>1+\eta$, let $L>1/\eta$ be a positive integer, and choose
$D>BL+2$, all fixed. Put $Z=H^B$ and average $m$ over
$1\le m\le M=\lfloor H^D\rfloor$. The prime number theorem gives
$\log d\sim Y$ uniformly in this interval, so $d>H$ and
$d\le\exp(cH^\eta)$ for sufficiently large $H$.

Let $\rho_Y(h)$ be the Euler product with the shared factors at
$p\le Y$ and the ordinary pair factors at $p>Y$, and write
$F_Y(H)=\sum_{0<|h|<H}w(h/H)(\rho_Y(h)-1)$. We claim that

$$
\mathbb E_m F_{P_Ym}^*(H)
=F_Y(H)+O_{\eta,c,B,L,D}\!\left(H(Y/Z+Y^{-L}+Z^L/M)\right)
=F_Y(H)+o(1).
\tag{1}
$$

Fix an even shift $0<|h|<H$. For $p>Y$, put
$x_p(m)=R_p(h;P_Ym)/R_p^{\mathrm{sh}}(h)-1$. The local tables give

$$
|x_p(m)|\ll p^{-2}
+\frac{\mathbf1_{p\mid h}+\mathbf1_{p\mid P_Ym-h}}p .
\tag{2}
$$

Uniformly in $m,h$, the sum of (2) over $p>Y$ is
$O(1/\log Y)$. Indeed, the sum of $1/p$ over prime divisors
of $n\ne0$ above $Y$ is at most
$\log |n|/(Y\log Y)$, and
$\log|P_Ym-h|+\log |h|\ll Y$. For $p>Z$ the same bound
with $Z$ in the denominator gives $O(Y/Z)$. Exponentiating these
bounds shows that deleting the factors $1+x_p$ above $Z$ costs
$O(Y/Z)$.

On a complete residue system for $m\bmod p$, write $\mathbb E_p$
for expectation. Since $P_Y$ is invertible modulo $p>Y$, the map
$(k,m)\mapsto(k+P_Ym,k)$ is a bijection on the pair of residues.
Thus $1+\mathbb E_p x_p$ is the ordinary factor divided by the
shared factor. Also

$$
\sum_{Y<p\le Z}\mathbb E_p|x_p|
\ll \sum_{p>Y}p^{-2}+\sum_{\substack{p>Y\\p\mid h}}p^{-1}
\ll_{\eta,c}Y^{-1},
\tag{3}
$$

since $h$ has $O_\eta(1)$ prime divisors above $Y$.

Expand $\prod_{Y<p\le Z}(1+x_p)$ through subsets of size $<L$.
The absolute remainder is bounded by
$\exp(\sum_{Y<p\le Z}|x_p|)$
times the sum of $\prod_{p\in S}|x_p|$ over subsets of size $L$.
For each subset $S$ with $|S|\le L$, the monomial and its absolute
version are periodic modulo $q=\prod_{p\in S}p\le Z^L$. The discrepancy
between its average on $1\le m\le M$ and its complete average is at most
$(q/M)\prod_{p\in S}(C/p)$, using (2) and the difference of at most one
in the count of each residue. Summing this error over $|S|\le L$ costs
$O_{\eta,c,B,L}(Z^L/M)$, since
$\sum_{Y<p\le Z}p^{-1}=O_{\eta,c,B}(1)$.
The complete averages factor by the Chinese remainder theorem. By (3),
the complete average of the sum at order $L$ is
$O_{\eta,c,L}(Y^{-L})$, and the same bound controls the remainder when
expanding the product of the local means. Above $Z>H$ the local ratios
of the ordinary factors to the shared factors are $1+O(p^{-2})$.
This proves the unweighted comparison with $\rho_Y(h)$ after
multiplying the ratio errors by the shared product $\rho_{\mathrm{sh}}(h)$.

To sum this comparison, write
$\rho_{\mathrm{sh}}(2j)=2A_{\mathrm{sh}}\sum_{r\mid |j|}u_{\mathrm{sh}}(r)$,
where $A_{\mathrm{sh}}=\prod_{p>2}a_{\mathrm{sh},p}$ and
$u_{\mathrm{sh}}$ is supported on odd squarefree integers with
$u_{\mathrm{sh}}(p)=b_{\mathrm{sh},p}/a_{\mathrm{sh},p}-1\ge0$.
The weight $u_{\mathrm{sh}}$ has
$\sum_{r\ge1}u_{\mathrm{sh}}(r)/r<\infty$. Counting multiples of $r$
gives $\sum_{0<|h|<H}\rho_{\mathrm{sh}}(h)\ll H$.
Odd shifts give the same centered contribution in both models.
This proves (1).

## The tent sum of the averaged local factors

Choose $a_p,b_p$ according to the shared factors for $2<p\le Y$ and
the ordinary factors for $p>Y$. Set $A_Y=\prod_{p>2}a_p$, and let
$u_Y$ be the multiplicative weight on odd squarefree integers with
$u_Y(p)=b_p/a_p-1$. Each factor satisfies
$a_p+(b_p-a_p)/p=1$. Hence
$\rho_Y(2j)=2A_Y\sum_{r\mid |j|}u_Y(r)$ and
$A_Y\sum_{r\ge1}u_Y(r)/r=1$.

Define the zero-class discrepancy

$$
J_0(t)=\sum_{j\in\mathbb Z}(1-t|j|)_+-1/t-1.
$$

Counting nonzero multiples of $2r$ and using the density identity gives

$$
F_Y(H)=1+2A_Y\sum_{r\ge1}u_Y(r)J_0(2r/H)+O(H^{-1}).
\tag{4}
$$

Indeed $J_0(t)+1=t\{1/t\}(1-\{1/t\})$, so that
$J_0(t)=-1+O(t)$ for $t\le1$ and $J_0(t)=-1/t$ for $t\ge1$.
In particular, the sum in (4) converges absolutely. Splitting at
$n=X/2$ now gives for $X>0$

$$
\sum_{n\ge1}\frac{J_0(2n/X)}n=-\log_+ X+O(1),
\qquad
\sum_{n\ge1}\frac{|J_0(2n/X)|}n\ll 1+\log_+ X
\tag{5}
$$

with $\log_+ X=\max(0,\log X)$.

Write $\alpha(n)=1/n$. Let $\nu_Y(n)=1/n$ on integers whose prime
factors are all odd and at most $Y$, and zero elsewhere. There is an
exact Dirichlet convolution $u_Y=\alpha*\nu_Y*g_Y$, with the coefficients
of $g_Y(p^k)$ given by the coefficient of $z^k$ in the polynomial

$$
g_{Y,p}(z)=
\begin{cases}
1-z/2,&p=2,\\
(1+u_Y(p)z)(1-z/p)^2,&2<p\le Y,\\
(1+u_Y(p)z)(1-z/p),&p>Y.
\end{cases}
$$

The shared prime weights equal $2/p+O(p^{-2})$ and the ordinary
ones equal $1/p+O(p^{-2})$. Thus $g_Y(p)=O(p^{-2})$ at
odd primes, and the higher coefficients are $O(p^{-k})$ for $k\ge2$,
with degree at most three. The absolute Euler product yields
$\sum_{\ell\ge1}|g_Y(\ell)|\ell^{1/4}\ll1$ uniformly in $Y$.
In particular, $\sum_\ell|g_Y(\ell)|(1+\log\ell)\ll1$.

Put $N_Y=\sum_r\nu_Y(r)$ and $G_Y=\sum_\ell g_Y(\ell)$.
By the absolute bound in (5), the sum in (4) after expanding
the convolution is absolutely bounded by
$O((1+\log H)N_Y\sum_\ell|g_Y(\ell)|)$. Apply (5) and use
$|\log_+(H/(r\ell))-\log_+(H/r)|\le\log\ell$ to obtain

$$
F_Y(H)=1-2A_YG_Y\sum_r\nu_Y(r)\log_+(H/r)+O(N_Y).
\tag{6}
$$

The constants have exact local descriptions. For the shared primes,
$a_p g_{Y,p}(1)=b_p(1-1/p)^2=1+1/[p^2(p-2)]$.
For the ordinary primes, $a_p g_{Y,p}(1)=b_p(1-1/p)=1$. Thus

$$
A_YG_Y=\frac12\prod_{2<p\le Y}\left(1+\frac1{p^2(p-2)}\right)
\longrightarrow C_{\rm eq}:=\frac12\prod_{p>2}
\left(1+\frac1{p^2(p-2)}\right),
\qquad
N_Y=\prod_{2<p\le Y}(1-1/p)^{-1}\sim \tfrac12 e^\gamma\log Y .
\tag{7}
$$

## The Dickman limit

Give $r$ probability $\nu_Y(r)/N_Y$ and put
$T_Y=\log r/\log Y$. The prime exponents $v_p(r)$ for $2<p\le Y$
are independent with geometric laws
$\Pr(v_p(r)=k)=(1-1/p)p^{-k}$ for $k\ge0$.
For $s\ge0$ and $t_p=\log p/\log Y$,

$$
\log\mathbb E e^{-sT_Y}
=\sum_{2<p\le Y}\sum_{k\ge1}\frac{p^{-k}}{k}
(e^{-skt_p}-1)
\longrightarrow \int_0^1\frac{e^{-st}-1}{t}\,dt.
\tag{8}
$$

For $k\ge2$, the sum is dominated by a convergent series and each
fixed summand tends to zero. For $k=1$, apply
$\sum_{p\le x}(\log p)/p=\log x+O(1)$ to the weighted prime
measure with atoms $(\log p)/(p\log Y)$ at $t_p$.
This measure converges to Lebesgue measure on $[0,1]$, including
at zero since its mass on $[0,a]$ is $a+O(1/\log Y)$
uniformly for $0\le a\le1$.
The test function $(e^{-st}-1)/t$ extends continuously to $-s$
at zero, giving (8).

The limiting Laplace transform is that of the sum $T$ of the points
of a Poisson process on $(0,1]$ with intensity $dt/t$ and gives
$T_Y$ converging in distribution to $T$. The sum is finite almost
surely and $\mathbb ET=\int_0^1t\,dt/t=1$. The number of points in
$[1/2,1]$ is Poisson with positive mean, so $T$ has unbounded support.
[Arratia, Barbour, and Tavaré, *The Poisson–Dirichlet Distribution and the Scale-Invariant Poisson Process*](https://www.columbia.edu/cu/simontavare/STpapers-pdf/ABT99a.pdf#page=2)

The ratio $\log H/\log Y$ tends to $\eta^{-1}$. The positive-part
function is bounded on $T_Y\ge0$ at this scale, and changes by at most
the change in its threshold. Therefore

$$
\frac1{N_Y\log Y}\sum_r\nu_Y(r)\log_+(H/r)
\longrightarrow \mathbb E[(\eta^{-1}-T)_+].
$$

Combining (1), (6), and (7) gives the signed average

$$
\mathbb E_m F_{P_Ym}^*(H)
=-e^\gamma C_{\rm eq}\eta^2\,\mathbb E[(\eta^{-1}-T)_+]
(\log H)^2+o((\log H)^2).
\tag{9}
$$

## Comparison with the two-anchor expression

For the constructed $d>H$, the weight at $d$ is zero. The expression
$M_d(H)$ reduces to

$$
1+\kappa_d[-\log H+I(0)-\gamma+I(d/H)]+\mathcal L_d,
\qquad I(d/H)=O(H/d),
$$

where $I$ is the
[tent integral](proportional.md#the-expansion). The decay follows from the
second difference of $x\log x$ in that formula. The Euler coefficients are
$\kappa_d=\prod_p\lambda_p$ and
$\mathcal L_d/\kappa_d=\sum_p(\lambda_p-1)\log p/\lambda_p$, with
$\lambda_p=(1-1/p)R_p(0;d)$. At $p=2$, $\lambda_2=1$. At odd
$p\mid d$, $(1-1/p)\lambda_p=1+1/[p^2(p-2)]$. At odd $p\nmid d$,
$\lambda_p=1-1/[p(p-2)]$.

Every prime $p\le Y$ divides $d$, and only $O_{\eta,D}(1)$ primes
above $Y$ can divide $m$. Hence (7) and Mertens' prime estimates give

$$
\kappa_d\sim e^\gamma C_{\rm eq}\log Y,
\qquad
\frac{\mathcal L_d}{\kappa_d}=\log Y+O(1)
$$

uniformly in the multiplier interval. For the second estimate, the
summands at odd primes $p\le Y$ are $(\log p)/p+O((\log p)/p^2)$.
The generic tail is absolutely bounded by
$O(\sum_{p>Y}(\log p)/p^2)$, and the extra divisors above $Y$
contribute $O_{\eta,D}((\log Y)/Y)$.
Consequently, uniformly in $m$,

$$
M_{P_Ym}(H)
=-e^\gamma C_{\rm eq}\eta(1-\eta)(\log H)^2+o((\log H)^2).
\tag{10}
$$

By $\mathbb ET=1$,
$\mathbb E[(\eta^{-1}-T)_+]=\eta^{-1}-1+\mathbb E[(T-\eta^{-1})_+]$.
The last expectation is strictly positive at every fixed $\eta>0$.
Subtracting (10) from (9), there is a multiplier for which
$F_{P_Ym}^*(H)-M_{P_Ym}(H)\le-b_\eta(\log H)^2$ for sufficiently
large $H$, for example with
$b_\eta=\tfrac12 e^\gamma C_{\rm eq}\eta^2\mathbb E[(T-\eta^{-1})_+]$.

## A subpower scale for $\log d$

The same construction gives a divergent discrepancy while
$\log d=H^{o(1)}$. Fix $0<a\le2$, put $J=\log H$, and take

$$
u=\frac{a\log J}{\log\log J},\qquad
Y=H^{1/u},\qquad Z=H^3,\qquad
L=\lceil3u\rceil,\qquad M=\lceil H^{3L+4}\rceil .
$$

Then $\log M=O(uJ)=o(Y)$, so $\log(P_Ym)\sim Y$ uniformly.
The argument for (1) gives an error $H^{-2+o(1)}$ with these choices.
With the changing $L$, the total CRT error per shift is at most

$$
H^{-4}\prod_{Y<p\le Z}(1+C/p)
\ll H^{-4}u^{O(1)}.
$$

Here $Z^L/M\le H^{-4}$, and Mertens' estimate gives
$\sum_{Y<p\le Z}p^{-1}=\log(3u)+O(1)$. The independent sum in (3)
is $O(u/Y)$, since $0<|h|<H$ permits at most $u$ prime divisors
above $Y$. The remainder at degree $L$ is therefore at most
$(Cu/Y)^L/L!\le H^{-3+o(1)}$.
The factors above $Z$ cost $O(Y/Z)$ per shift, and the shared product
still has mass $O(H)$.

### Matching the full one-pole term

Let $S(X)=\sum_{n\ge1}J_0(2n/X)/n$. The definitions give
$S(X)=U(X/2)-\pi^2X/12$ in the notation of the one-pole calculation.
Writing $C_s=\log 2+1-\gamma-\log(2\pi)$, we have

$$
S(X)=-\log X+C_s-\log_+(1/X)-C_s\mathbf1_{X<1}+e(X),
\qquad |e(X)|\ll\min(X,X^{-1/2}).
$$

For $X<1$ this follows from $S(X)=-(X/2)\sum_n n^{-2}$.
For large $X$ the bound is the square-root estimate for the one-pole
remainder, with bounded intermediate $X$ covered by (5).
[One-pole constant](../../GS/Main.lean),
[square-root estimate](../../Model/OnePoleRate.lean)

In the convolution of (4), first evaluate the term $-\log X+C_s$ at
$X=H/(r\ell)$. The log moment of $\nu_Y/N_Y$ is
$\sum_{2<p\le Y}(\log p)/(p-1)$. Since $g_Y$ has an absolute log
moment, its log moment divided by $G_Y$ is
$\sum_p[g_{Y,p}'(1)/g_{Y,p}(1)]\log p$. The logarithmic derivative at
$2$ equals $-1$, and at odd primes it is

$$
\frac{u_Y(p)}{1+u_Y(p)}
-\begin{cases}
2/(p-1),&p\le Y,\\
1/(p-1),&p>Y .
\end{cases}
$$

For $p>Y$, this derivative vanishes. For $2<p\le Y$, adding the
contribution of $\nu_Y/N_Y$ gives
$u_Y(p)/(1+u_Y(p))-1/(p-1)=1-1/\lambda_p$. The equality uses
$(p-1)a_p+b_p=p$ and $\lambda_p=(1-1/p)b_p$.
The contribution $-\log2$ at $2$ cancels the dilation term in $C_s$.
It follows that the full untruncated term is

$$
1+K_Y\left[
-J+I(0)-\gamma+\sum_{2<p\le Y}\left(1-\frac1{\lambda_p}\right)\log p
\right],
\qquad K_Y=2A_YG_Y N_Y=\prod_{2<p\le Y}\lambda_p.
$$

This agrees with $M_d(H)$ to $O_A(J^{-A})$ for every fixed $A>0$,
uniformly in $m$. Indeed the factors from the extra divisors $p>Y$
change $\kappa_d$ by $O(\log M/Y)$ and the prime sum by
$O(\log M/Y)$. The generic factors and summands above $Y$ have
respective tails $O(\sum_{p>Y}p^{-2})$ and
$O(\sum_{p>Y}(\log p)/p^2)$, and $I(d/H)=O(H/d)$.

For the clipped log term, replacing $\log_+(r\ell/H)$ by
$\log_+(r/H)$ costs at most $(\log\ell)\mathbf1_{r\ell>H}$.
When $\ell\le Y$, this indicator requires $T_Y\ge u-1$.
The same bound applies to the indicator multiplying $C_s$.
For the $e$ term, when $\ell\le Y$ and $T_Y\le u-2$ we have
$X\ge Y$ and $|e(X)|\ll Y^{-1/2}$. On the other values of $T_Y$,
the uniform bound $|e(X)|\ll1$ suffices. The contributions from
$\ell>Y$ in all three estimates are $O(N_YY^{-1/8})$, using the
absolute $1/4$ moment of $g_Y$. Thus

$$
\mathbb E_m\bigl[M_{P_Ym}(H)-F_{P_Ym}^*(H)\bigr]
=K_Y\log Y\,\mathbb E[(T_Y-u)_+]
+O\!\left(N_Y\Pr(T_Y\ge u-2)\right)+O_A(J^{-A}).
\tag{11}
$$

### Bounds for the finite-law tail

Write $\Psi_Y(s)=\log\mathbb E e^{sT_Y}$. For $0<s\le2\log u$,
the geometric expansion and weighted Mertens estimate in (8) give

$$
\begin{aligned}
\Psi_Y(s)&=\int_0^1\frac{e^{st}-1}{t}\,dt+O(1+e^s/\log Y),\\
\Psi_Y'(s)&=\frac{e^s-1}{s}+O((1+e^s)/\log Y),\\
\Psi_Y''(s)&\ll (e^s-1)/s+1.
\end{aligned}
$$

For the degree-one terms in the geometric series, partial summation
against the weighted prime measure costs $O(e^s/\log Y)$, since the
three test functions are monotone and bounded by $O(e^s)$.
The higher-degree terms cost $O(1)$ in $\Psi_Y$ and
$O(1/\log Y)$ in its first derivative. Indeed,
$p^{-1+s/\log Y}\le p^{-3/4}$, and a derivative inserts a
factor $\log p/\log Y$. The same bound with the second derivative
insertion gives a bounded error there.

Choose $s>0$ with $(e^s-1)/s=u+u^{2/3}$. Then
$s=\log u+\log\log u+o(1)$ and $\Psi_Y(s)=(1+o(1))u$,
using the contribution near $t=1$ in the first integral.
Under the probability measure with density
$e^{sT_Y-\Psi_Y(s)}$, the mean is $u+u^{2/3}+o(1)$
and the variance is $O(u)$. Chebyshev's inequality puts
$T_Y$ in $[u+1,u+2u^{2/3}]$ with probability $1-o(1)$
under this measure. Returning to the original law gives

$$
\begin{aligned}
\log\mathbb E[(T_Y-u)_+]&\ge
-u(\log u+\log\log u-1)+o(u),\\
\log\Pr(T_Y\ge u-2)&\le
-u(\log u+\log\log u-1)+o(u),
\end{aligned}
$$

where the second line is Chernoff's bound at the same $s$.
Since $K_Y\asymp N_Y\asymp\log Y$, the ratio of the first error
in (11) to its positive term is $O(e^{o(u)}/\log Y)=o(1)$.
For $a<2$, the lower bound gives some multiplier with

$$
M_d(H)-F_d^*(H)\ge J^{2-a-o(1)},
\qquad
\log d\sim H^{\,(\log\log J)/(a\log J)}.
$$

For $a=2$ one has
$u(\log u+\log\log u-1)=2\log J+(\log2-1+o(1))u$.
After multiplication by $K_Y\log Y\asymp (J/u)^2$,
the discrepancy is at least $\exp((1-\log2-\epsilon)u)$
for every fixed $0<\epsilon<1-\log2$ and all sufficiently
large $H$. This includes the scale
$\log d\sim H^{\,(\log\log\log H)/(2\log\log H)}$.

## Numerical size of the hybrid discrepancy

[check_primorial_hybrid.py](check_primorial_hybrid.py) evaluates the
hybrid tent sum at $Y=\lfloor\sqrt H\rfloor$ and compares it with
$M_{P_Y}(H)$. The finite-window normalized difference
$(M_{P_Y}(H)-F_Y(H))/(\log H)^2$ was $-0.000626$ at $H=10{,}000$,
$+0.001452$ at $H=100{,}000$, and $+0.002699$ at $H=1{,}000{,}000$.
This check evaluates the hybrid Euler product from (1).
