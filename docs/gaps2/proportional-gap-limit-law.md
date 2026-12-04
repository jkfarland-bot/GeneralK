# A limit law for the logarithmic coefficient at proportional gaps

Fix compact intervals $I_1,I_2\subset(0,\infty)$ of positive
length. Independently sample $k_i$ from the even integers in $HI_i$
and condition on $k_1\ne k_2$.
Let $U_i$ be independent continuous uniform variables on $I_i$.
For $w(t)=(1-|t|)_+$ put

$$
A=1+w(U_1-U_2),\qquad B=w(U_1)+w(U_2).
$$

For each odd prime $p$, take independent pairs
$(L_{p,+},L_{p,-})$ with the following local distribution. Write
$g_p=1-(p-2)^{-2}$ and $b_p=1+(p-2)^{-1}$.

| Values | Probability |
| --- | --- |
| $(1,1)$ | $(2p-1)/p^2$ |
| $(b_p,g_p)$ | $(p-1)/p^2$ |
| $(g_p,b_p)$ | $(p-1)/p^2$ |
| $(g_p,g_p)$ | $(p-1)(p-3)/p^2$ |

Take these pairs independently of $U_1,U_2$ and set
$Z_\pm=\prod_{p>2}L_{p,\pm}$. The products converge almost surely
and in every finite moment. The normalized tent correlations satisfy

$$
-\frac{F_{k_1,k_2}(H)}{\log H}
\ \longrightarrow\ A Z_+ + B Z_-
$$

in distribution and in every finite positive moment.

## Local factors and scaled positions

The collision at zero has local coefficient
$(1-1/p)$ times the normalized ratio of the two local pair sets
there. Its opposite signed counterpart, at $k_1-k_2$, has the
same coefficient. Write their common Euler product as $\kappa_+$.
The collisions at $k_1,-k_2$ have a common product $\kappa_-$.
When one of $k_1,k_2$ is zero modulo an odd prime, each collision
has ratio $p/(p-1)$ and hence coefficient one. When both are
nonzero, the two local sets coincide at the first two collisions
exactly if $k_1\equiv k_2\pmod p$ and at the last two exactly if
$k_1\equiv -k_2\pmod p$. These coincidences give coefficient
$b_p$. The other collisions give $g_p$. This yields the table
under complete sampling. It includes $p=3$, where $g_3=0$.
At $2$ both coefficients are one because the gaps are even.
The coefficient and residue counts are formalized in
[ProportionalAnchor.lean](../../Model/ProportionalAnchor.lean).

By the [uniform moving-gap expansion](proportional.md), the
difference between $-F_{k_1,k_2}(H)/\log H$ and

$$
\bigl(1+w((k_1-k_2)/H)\bigr)\kappa_+
+\bigl(w(k_1/H)+w(k_2/H)\bigr)\kappa_-
$$

tends to zero uniformly over the sample. For the constant terms,
the generic coefficients differ from one by $O(p^{-2})$.
The possible exceptional primes divide an integer of size
$O(H^4)$, and their local factors are $1+O(1/p)$ for $p\ge5$.
The products and their logarithmic coefficients are thus at most
fixed powers of $\log\log(3H)$. For the logarithmic sum this follows
by splitting $\sum_{p\mid n}\log p/p$ at $(\log(2H))^2$.
The product-omitting-$p$ formula handles a vanishing factor at $3$.
The archimedean term is bounded on the scaled collision positions.

For any fixed prime cutoff $Y$, the CRT and Riemann sums on
each residue class show joint convergence of the scaled locations
and the residue vectors for $p\le Y$. The limiting locations
and residues are independent. The even samples become uniform
over the residue classes of an odd product modulus, and on each
class the scaled locations form a mesh of spacing tending to zero.
The conditioning removes a set of probability $O(H^{-1})$ from
this finite-prime calculation.

## Removing the prime cutoff

Put $D_+=k_1-k_2$ and $D_-=k_1+k_2$. Both are nonzero and
$|D_\pm|\ll H$. For any odd $q\ge1$,

$$
\mathbb P(q\mid D_\pm)\ll_{I_1,I_2}\frac1q .
$$

For $q\ll H$ this follows by counting the admissible even
$k_2$ in one residue class for each $k_1$.
For $q>\max|D_\pm|$ the probability is zero.
For $C>0$ define $M_C(n)=\prod_{p\mid n,\ p\ge5}(1+C/p)$.
Expanding the product and using the congruence bound shows that
$\mathbb E M_C(D_\pm)^r$ is bounded uniformly in $H$ for
every fixed $r\ge1$. In fact $(1+C/p)^r\le1+C_r/p$, and
the expansion of the expectation is at most a constant times
$\sum_q\mu(q)^2 C_r^{\omega(q)}/q^2$.

The same expansion with primes above $Y$ bounds the $r$th
moment of the corresponding product minus one by $O_r(Y^{-1})$.
The product of the true local factors above $Y\ge5$ is bounded
above by this divisor product and below by $\prod_{p>Y}g_p$.
The latter is $1+O(Y^{-1})$. Thus the random Euler tails tend to
one in every finite moment, uniformly in $H$. Hölder's inequality
allows multiplication by the truncated products, whose moments
are uniformly bounded by the same divisor majorant.

For the independent prime model, the sum of the expected absolute
local deviations is finite. The tails obey the same moment bounds
by independence, since an equality or opposite equality among
nonzero residues has probability $O(1/p)$. This proves convergence
of the limiting Euler products, including the mass at zero from
$p=3$. The finite-prime convergence, uniform tail bounds and
uniform expansion of the tent sum give the claimed limit law.

## Mean and variance

At each odd prime the means of the two local coefficients are one,
and their second moments and mixed moment are

$$
\mathbb E L_{p,\pm}^2
=1+\frac{(p-1)^2}{p^2(p-2)^3},\qquad
\mathbb E L_{p,+}L_{p,-}
=1-\frac{(p-1)^2}{p^2(p-2)^4}.
$$

Let $M_2$ and $M_{+-}$ denote the respective products over odd
primes. The limiting mean is $\mathbb E(A+B)$. The limiting variance is

$$
\operatorname{Var}(A+B)
+(M_2-1)\mathbb E(A^2+B^2)
+2(M_{+-}-1)\mathbb E(AB).
$$

This gives both geometric variation from the scaled gaps and
arithmetic variation from their residues. Each $Z_\pm$ has
probability $2/9$ of being zero, from its factor at $3$.

For example, take $I_1=[1/2,3/4]$ and $I_2=[1/8,3/8]$.
The limiting mean is $11/4$, since $A+B=4-2U_1$.
Here $\operatorname{Var}(A+B)=1/48$,
$\mathbb E(A^2+B^2)=377/96$, and $\mathbb E(AB)=117/64$.
The Euler products give $M_2\approx1.491110003$ and
$M_{+-}\approx0.550395650$, for a limiting variance
of approximately $0.305597334$.
For this example, a finite calculation of the two Euler coefficients
over 65,536 sampled pairs at $H=10^6$ gives mean $2.751461$
and variance $0.303879$ for their weighted combination. Its sample
standard error for the mean is $0.002153$.

For intervals inside $(0,1)$ the tent limit has a bounded density.
Indeed, the factors at $p=3$ make at least one of $Z_+,Z_-$
positive, and
$Z_++Z_-\ge 2\prod_{p\ge5}g_p>0$.
Condition on $Z_+,Z_-$ and split by the ordering of $U_1,U_2$.
On either piece, hold the smaller coordinate fixed. The limiting
statistic is affine in the larger coordinate with slope
$-(Z_++Z_-)$. The two uniform densities and the lower bound
on the slope give a bounded density. Its support is unbounded
above. For any fixed $Y$, the local outcome $(b_p,g_p)$ at all
odd primes through $Y$ has positive probability, and then
$Z_+\ge \prod_{2<p\le Y} b_p\prod_{p>Y}g_p\to\infty$ as $Y$ grows.

## The joint law of the logarithmic coefficient and constant

In the independent-prime model define

$$
L_\pm=\sum_{p>2}(L_{p,\pm}-1)\log p\prod_{\substack{q>2\\q\ne p}}L_{q,\pm}.
$$

This formula includes a zero factor at $3$ without division.
Let $\theta_c$ run through $0,U_1-U_2,U_1,-U_2$.
Use $\sigma(c)=+$ for the first two positions and $\sigma(c)=-$
for the last two. If $C_H$ is the logarithmic coefficient of
the actual sampled gaps, then the pair
$(C_H,F_{k_1,k_2}(H)+C_H\log H)$ converges in distribution
and moments to

$$
\left(AZ_++BZ_-,\
\sum_c\left[w(\theta_c)(1-\gamma Z_{\sigma(c)}+L_{\sigma(c)})
                     +Z_{\sigma(c)}I(\theta_c)\right]\right),
$$

where $I$ is the [moving tent integral](proportional.md#the-expansion).

To control the logarithmic Euler coefficients in the cutoff
argument, their absolute prime tails multiplied by the
remaining products are bounded by a constant times
$M_C(D_\sigma) A_Y(D_\sigma)$, where

$$
A_Y(D)=\sum_{p>Y}\frac{\log p}{p}\mathbf1_{p\mid D}
                  +\sum_{p>Y}\frac{\log p}{p^2}.
$$

By the congruence bound, the $L^r$ norm of $A_Y$ is
$O_r(\sum_{p>Y}(\log p)/p^{1+1/r})$ for every finite
$r\ge1$. It tends to zero uniformly in the sampled gaps.
Hölder's inequality with $2r$ in the two factors gives
uniform convergence of the logarithmic coefficients after truncation. For the terms
with $p\le Y$, the product above $Y$ tends to one by the
previous tail argument. The same estimates apply to the
independent-prime model. The uniformly valid constant term
in the moving-gap expansion now gives the joint law.

The mean of $F_{k_1,k_2}(H)$ consequently has both terms

$$
\mathbb E F_{k_1,k_2}(H)
=-\mathbb E(A+B)\log H
+\mathbb E\sum_c\bigl[(1-\gamma)w(\theta_c)+I(\theta_c)\bigr]+o(1).
$$

For this statement, the mean logarithmic coefficient needs a
rate. At $p\ge5$, divide each local factor by $g_p$ and
write it as $1$ plus a nonnegative weight $O(p^{-2})$
at a collapse and a nonnegative weight $O(p^{-1})$
at a nonzero equality in the respective lane.
Expanding the product gives squarefree moduli $q=q_1q_2$,
with the equality primes assigned to $q_2$ and thus
$q_2\mid D_\sigma$. Since $\Pr(q_2\mid D_\sigma)\ll1/q_2$,
the expected absolute $q^{1/2}$-moment of the expansion
is bounded by a convergent Euler product with local
increments $O(p^{-3/2})$. The same bound holds for the
complete residue mean.

Discard $q>H^{1/2}$ at cost $O(H^{-1/4})$ in the mean.
For the remaining moduli, CRT and Riemann summation of
the bounded Lipschitz positional weight have error
$O(q/H)$ times the complete mean of the nonnegative
local weight. The factor at $3$ is handled in this same
CRT modulus. Removing equal integer gaps, if the intervals
overlap, costs at most $H^{-1}(\log(2H))^C$ here, since the
absolute truncated product is at most a fixed power of
$\log(2H)$. Thus $\mathbb E C_H=\mathbb E(A+B)+O(H^{-1/4})$.
Also $\mathbb E L_\pm=0$, by independence and
$\mathbb E L_{p,\pm}=1$, with absolute integrability
justified by the logarithmic tail bound. These facts give the
stated average.
For the intervals $[1/2,3/4]$ and $[1/8,3/8]$, the constant
term in this mean is approximately $-2.447836332$, from
integrating the four tent contributions over the two intervals.

The mixed moments involving the arithmetic log sums also have
convergent Euler formulas. For $s,t\in\{+,-\}$ put
$m_p=\mathbb E(L_{p,s}L_{p,t})$, $M=\prod_{p>2}m_p$, and
$a_p=(m_p-1)/m_p$. Then

$$
\begin{aligned}
\mathbb E[Z_sL_t]
&=M\sum_{p>2}a_p\log p,\\
\mathbb E[L_sL_t]
&=M\left[\left(\sum_{p>2}a_p\log p\right)^2
       +\sum_{p>2}(a_p-a_p^2)(\log p)^2\right].
\end{aligned}
$$

In the second identity a prime appearing in both log sums
contributes $\mathbb E[(L_{p,s}-1)(L_{p,t}-1)]=m_p-1$.
Distinct primes give the product of the two marked local
expectations. The local deviations have absolute first
moment $O(p^{-2})$, which justifies exchanging the sums and
expectations. Integrating the resulting moments against the
positions gives, for the example above, variance $0.140677643$
for the limiting constant and covariance $0.132993532$
between it and the logarithmic coefficient.

## Compactly supported weights

Let $W$ be continuous and compactly supported, with weak derivative
of bounded variation. For the $W$-weighted centered sum, the same
limit law holds with

$$
A=W(0)+W(U_1-U_2),\qquad B=W(U_1)+W(-U_2).
$$

The [general-weight expansion](smooth-weights.md) gives these
coefficients uniformly for the proportional gaps. Its archimedean
term is bounded on the compact range of the scaled positions.
The same uniform arithmetic bounds therefore make the remaining
terms tend to zero after division by $\log H$. The cutoff argument
uses only that $A$ and $B$ are bounded continuous functions of
the scaled positions. The mean and variance formulas apply
with these weights, including asymmetric or signed $W$.
