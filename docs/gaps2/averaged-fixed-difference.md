# Averaging distant gaps with a fixed nonzero difference

Fix a nonzero even integer $d$. Let $k$ range over the even integers in
$[K,2K]$ and use gaps $k+d,k$. Write $F_{k+d,k}(H)$ for the centered
tent sum in [the proportional-gap note](proportional.md). The following
expansion holds as $H\to\infty$ if $K\ge 2(H+|d|)$ and
$H(\log(2K))^4(\log\log(3K))^C/K=o(1)$ for a sufficiently large
absolute $C$.

The same expansion with the moving coefficient holds uniformly for every
fixed polynomial range of $d$, with a power saving in the complete model.
The [large-displacement argument](#large-displacements) also gives a
superpolynomial range. The [primorial construction](primorial-difference-obstruction.md)
gives a complementary obstruction at larger differences.

$$
\mathbb E_k F_{k+d,k}(H)
=-2\kappa_d\log H+2+2\kappa_d(1-\gamma-\log(2\pi))+2\mathcal L_d+o_d(1),
$$

where

$$
\lambda_2=1,\qquad
\lambda_p=
\begin{cases}
1-\dfrac1{p(p-2)},&p>2,\ p\nmid d,\\[3pt]
1+\dfrac{p-1}{p(p-2)},&p>2,\ p\mid d,
\end{cases}
\qquad
\kappa_d=\prod_p\lambda_p,
\qquad
\mathcal L_d=\kappa_d\sum_p\frac{\lambda_p-1}{\lambda_p}\log p .
$$

All factors are positive. The sum for $\mathcal L_d/\kappa_d$ has
summands $-\log p/(p^2-2p-1)$ when $p>2$ does not divide $d$ and
$(p-1)\log p/(p^2-p-1)$ when $p>2$ divides $d$.

## Complete local means

At each odd prime let $R_p(h)$ be the mean of the normalized local
ratio for the two gaps $k+d,k$ over all $k\bmod p$.
At $p=2$ put $R_2(h)=2\mathbf1_{2\mid h}$, since the sampled gaps are
even. If $p\nmid d$ is odd, the only two values of $R_p(h)$ are

$$
A_p=1-\frac{2(p-3)}{(p-1)(p-2)^2}\quad(h\not\equiv0,d),
\qquad
B_p=1+\frac{p-3}{(p-1)(p-2)}\quad(h\equiv0,d).
$$

The two exceptional values $k=0,-d$ have local set sizes $1,2$ or
$2,1$. When $h\not\equiv0,d$ they give no intersection. Among the
remaining $k$, the two moving labels require $k=h-d$ and $k=-h$.
Their total intersection size is two, even when these values coincide.
In that event the two local size-two sets coincide at the same $k$,
and their intersection has size two. Averaging the ratios gives
$(p^2-6p+10)/(p-2)^2+2(p-3)/((p-1)(p-2))=A_p$.
When $h\equiv0$ or $d$, the intersection has size one for every $k$.
The average is $(p-3)/(p-2)+2/(p-1)=B_p$. At $p=3\nmid d$ both
values equal one.

For odd $p\mid d$, the local sets are translates of the same set.
The equal-gap count gives

$$
R_p(h)=
\begin{cases}
1-\dfrac{2p-3}{(p-2)(p-1)^2},&p\nmid h,\\[4pt]
1+\dfrac1{p-2}+\dfrac1{p-1},&p\mid h .
\end{cases}
$$

For every prime the average over $h\bmod p$ is one. The two
retained collision points $c=0,d$ have the same local factor, and
$\lambda_p=(1-1/p)R_p(c)$ gives the products displayed above.

## Evaluating the two-anchor tent sum

Let $L=\operatorname{rad}(|d|)$, which includes $2$, and set
$C_d=\prod_{p\nmid L}A_p$ and $K_l=\prod_{p\mid L}R_p(l)$.
For $p\nmid L$ define $v(p)=(B_p-A_p)/A_p=1/p+O(p^{-2})$
and extend $v$ multiplicatively on squarefree integers coprime to $L$.
Thus $v(3)=0$ when $3\nmid d$. For $h\notin\{0,d\}$,

$$
\rho_d^{\mathrm{av}}(h)=\prod_pR_p(h)
= C_d K_{h\bmod L}\sum_{x\mid h}v(x)\sum_{y\mid h-d}v(y).
$$

The generic variables $x,y$ are coprime. The residue $u\bmod q$ for
$q=Lxy$ satisfies $u\equiv l\bmod L$, $u\equiv0\bmod x$ and
$u\equiv d\bmod y$. The local mean identities imply that the weighted
CRT densities sum to one.

Use $D(T,s)=\sum_{j\in\mathbb Z}(1-T|j+s|)_+-1/T$ and
$J_0(T)=D(T,0)-1$. In the centered correlation, each CRT discrepancy
is $D(Lxy/H,u/(Lxy))$ with the weights of $0,d$ subtracted if these
integers lie in its class. The contribution from subtracting the
baseline $1$ only at permitted shifts supplies $2+O_d(1/H)$.
The family anchored at $c$ has the other coordinate one and
$l\equiv c\bmod L$. The two anchors share the term $x=y=1$, but the
extra copy of $D(L/H,0)$ costs $O_d(1/H)$. In each anchored family the
discrepancy after exclusion may be replaced by $J_0(Lx/H)$, with $x$
the coordinate at $c$. The phase shift is $O_d(1/H)$ in the kernel
while $Lx\le H+|d|$, and both quantities equal $-H/(Lx)$ beyond that.
The error after summation is $O_d(\log(2H)/H)$.

The unanchored terms may be restricted to $H/J_H^4<q\le HJ_H^{70}$,
with $J_H=\log(2H)$. On a dyadic band of $q$, the weight mass is
$O_d(J_H)$ in the bounded central range, and $O_d(1+\log q)$ in general.
The lower tail uses $D(T,s)=O(T)$. For the upper tail the mean has
the additional factor $H/q$. For the finite observed mass, majorize
the cutoff indicator by $q/(HJ_H^{70})$. The resulting local factors
are bounded by the products of $1+p v(p)$ on the shifted divisors of
$h$ and $h-d$. At generic primes $1+p v(p)\le3$, so Cauchy–Schwarz
and $\sum_{n\le X}\tau_9(n)\ll X(\log(2X))^8$ bound this tail by
$O_d(J_H^{-62})$.

On a retained modulus band $[Q,2Q)$, the sector of $c$ is defined by
$b=Ly\le Q^{1/5}$, with $y$ the complementary coordinate and $x$ the
coordinate at $c$. The two sectors are disjoint for large $Q$.
If $u_b$ is the inherited CRT root, the phase is

$$
u/q\equiv c/q+(u_b-c)\bar x/b\pmod 1.
$$

Omitting $c/q$ costs $O_d(1/H)$ per term. The reduced modulus
$n=b/\gcd(u_b-c,b)$ is divisible by $y$, and $n=1$ is an anchored
family. Use $xv(x)=\sum_{a\mid x}g(a)$, with
$\sum_a |g(a)|/a^{2/3}<\infty$. Here $g(p)=pv(p)-1=O(1/p)$ at the
generic primes and $g(p^2)=-pv(p)=O(1)$.
Harmonic summation in a reduced class over an interval of scale $X$
gives discrepancy $O_d(X^{-1/3})$ from the unit average. Since
$X\gg Q^{4/5}$ and $b\le Q^{1/5}$, summing over the classes and
using bounded octave variation of the kernel saves a fixed power of $H$.
The resulting sector kernel is the usual unit average $U_n(T)$.

For a fixed complementary choice the $x$-measure restricted to
$(x,b)=1$ has logarithmic density
$E_v(0)\prod_{p\mid y}(1+v(p))^{-1}$, where
$\sum_x v(x)x^{-s}=\zeta(1+s)E_v(s)$. The full dyadic absolute
kernel mass is $O(\tau(n)(1+\log n)/\varphi(n))$. Summing this
against $v(y)$ is convergent because $y\mid n$ and $n/y\mid L$.
Thus one may take limits on compact $T$ intervals and then extend to
all complementary choices and to the full integral. The
[moving lattice identities](proportional.md#the-two-moving-lattice-identities)
at zero displacement give $\int_0^\infty U_n(T)\,dT/T=-\Lambda(n)/\varphi(n)$.

For the remaining central terms, sum over the larger coordinate $x$,
fixing the other coordinate $y$ and $l$. Both complementary moduli
exceed $Q^{1/5}$. The tent Fourier series may be cut at
$|\nu|\le J_H^{80}$ with negligible total error. After expanding
$xv(x)$, truncate the divisor at $J_H^{C_1}$ for a sufficiently
large fixed $C_1$. Separate the progression classes at primes dividing
$L\nu$. The remaining inverse phase has unit numerator and squarefree
modulus $q_*$, with $Q^{1/5}/J_H^{O(1)}\ll q_*\ll X$.
The length bound for the class interval is $N\asymp X/J_H^{O(1)}$,
where $X$ is the scale of the larger coordinate. Completion and the
Weil bound bound the incomplete inverse sum divided by $N$ by

$$
O\!\left(\tau(q_*)\left(q_*^{-1/2}
+\frac{\sqrt{q_*}\log(2q_*)}{N}\right)\right).
$$

This saves a fixed power of $H$. Partial summation supplies the
harmonic weight and the Fourier coefficient variation. Summing the
class counts, retained divisor weights, frequencies and dyadic bands
costs only fixed powers of $J_H$. This proves that the remaining
central terms contribute $o_d(1)$. [Dartyge and Martin, completion and Weil bounds for inverse sums](https://arxiv.org/pdf/1802.09090)

Each anchor has coefficient $C_dK_cE_v(0)=\kappa_d$.
The one-pole formula for its $J_0$ sum gives
$\kappa_d[-\log H+\log L+1-\gamma-\log(2\pi)-E_v'(0)/E_v(0)]$.
Only prime reduced moduli survive in its sector. At a generic prime
$p$, the only complementary generic modulus is $y=p$. Its sector
constant divided by $\kappa_d$ is
$-v(p)\log p/((p-1)(1+v(p)))$. At $p\mid L$, the complementary
modulus is $y=1$, and the inherited residues differ at $p$ alone.
Their total local weight is $p-R_p(c)$, giving
$-(p-R_p(c))\log p/((p-1)R_p(c))$.
At a generic prime, use $A_p(1+2v(p)/p)=1$ to combine the sector
with the pure Euler derivative. At a prime of $L$, combine it with
the derivative and the scale term $\log L$. Both give
$(\lambda_p-1)\log p/\lambda_p$. Since the anchors have identical
factors, this proves the asserted polynomial for the expected sum.

## Comparing the complete model with the sampled gaps

Let $J_K=\log(2K)$. As in [the independent-gap average](averaged-far-gaps.md),
factor the generic $b_p^*=p(p-4)/(p-2)^2$ for $p\ge5$ and write
the original local factor as $b_p^*(1+\xi_p)$. Then $\xi_p\ge0$,
and

$$
p\xi_p\ll \frac1p\mathbf1_{p\mid k(k+d)}
+\frac p{p-4}
\left(\mathbf1_{p\mid h}+\mathbf1_{p\mid h-d}
+\mathbf1_{p\mid k+d-h}+\mathbf1_{p\mid k+h}\right).
$$

All $\xi_p$ with $p>4K$ vanish on the sampled gaps in this range
when $h\ne0,d$ and $|h|<H$. The small-prime factor is included by
using the odd CRT modulus $3q$ in the squarefree expansion. For
$q\le K$, the sampled residue weights differ from their complete
weights by $O(q/K)$ relative to the complete weights.
For the complete residue average the two variable indicators each
have probability $1/p$. Put
$f(n)=\prod_{p\mid n,\ p\ge5}(1+p/(p-4))$ for $n\ne0$.
The complete first moment is at most
$O(J_K^2 f(h)f(h-d))$, by multiplying the local bounds.
Rankin's bound at exponent one gives the same first moment divided
by $K$ for the complete tail above $q=K$.

For the observed tail the product of $1+p\xi_p$ is at most
$(\log J_K)^C f(h)f(h-d)f(k+d-h)f(k+h)$.
For the nonzero arguments involved, $f(n)\ll\tau(|n|)(\log J_K)^C$.
When $2h\ne d$, the divisor hyperbola for the two variable arguments
uses divisors $r,s\le\sqrt{3K}$ and the congruences
$k\equiv h-d\bmod r$, $k\equiv-h\bmod s$. They require
$(r,s)\mid2h-d$ and give $O(K(r,s)/(rs))$ choices of $k$.
Expanding the gcd as a sum of totients bounds the variable average
by $O(J_K^2\sum_{a\mid |2h-d|}\varphi(a)/a^2)$, which is
$O(J_K^2(\log J_K)^C)$. At the lone midpoint $2h=d$, the two
variable arguments coincide and their divisor product has mean
$O(J_K^3)$. The analogous divisor hyperbola in $h$, with gcd dividing
the fixed $d$, gives
$\sum_{|h|<H,\ h\ne0,d}\tau(|h|)\tau(|h-d|)\ll_d HJ_K^2$.
Combining these bounds controls the observed tail, including the
midpoint, by $O_d(HJ_K^4(\log J_K)^C/K)$. The complete means have
the same error order. For $p>4K$ the expected factors differ from
the universal generic factors by $O(p^{-2})$, giving a smaller
tail after averaging. The two moving collision points are outside
the supported shifts, so only $0,d$ are excluded throughout.

## Uniformly growing differences

Fix $0\le\delta<1$. Allow any nonzero even $d$ with
$|d|\le H^{1+\delta}$. Put $\theta=d/H$, $w(t)=(1-|t|)_+$,
$W=1+w(\theta)$, and use the function $I$ defined in
[the proportional-gap expansion](proportional.md#the-expansion).
The complete model satisfies, uniformly in this range,

$$
\sum_{h\notin\{0,d\}}w(h/H)(\rho_d^{\mathrm{av}}(h)-1)
=-W\kappa_d\log H+W
+\kappa_d\bigl(I(0)+I(\theta)-\gamma W\bigr)
+W\mathcal L_d+o_\delta(1).
$$

The sampled average satisfies the same formula with additional error
$O_\delta(HJ_K^5(\log J_K)^C/K)$ when $K\ge2(H+|d|)$.
In particular this error is $o(1)$ when
$HJ_K^5(\log J_K)^C/K=o(1)$ for a sufficiently large fixed $C$.
The local definitions of $\kappa_d$ and $\mathcal L_d$ are unchanged.

**Exceptional primes and truncation.** Keep the fixed modulus $2$.
At each odd $p\mid d$ use the noncollision factor from the equal-gap
local mean as the baseline and put
$v_{\rm exc}(p)=R_p(0)/R_p(1)-1=O(1/p)$, with a fixed absolute
constant covering $p=3$. Its assignment is to a squarefree
$a\mid\operatorname{rad}(|d|)$ with $a$ odd and $a\mid h$.
The generic variables $x,y$ use the weights $v(p)$ above, now
extended by zero at primes dividing $2d$. The total modulus
is $q=2axy$. All odd-prime baselines are $1+O(p^{-2})$ and
bounded away from zero after multiplying them. Their local
mean identities give the same exact density subtraction.

Write $J_H=\log(2H)$ and $Z=\exp(C_2(\log J_H)^2)$, where $C_2$ is
a sufficiently large fixed constant. Since
$\sum_{p\mid d}\log p=O_\delta(J_H)$, Rankin at $1/\log J_H$
makes the assignment tail $a>Z$ smaller than any desired fixed
power of $1/J_H$ by choosing $C_2$. It also gives this bound for
$\sum_{r>Z}|g(r)|/r$, with $xv(x)=\sum_{r\mid x}g(r)$.
Indeed $g(p)=-1$ at a forbidden prime. For either Euler moment,
split the exceptional-prime sum at $J_H^2$ to bound the Rankin
product by a fixed power of $\log J_H$. The generic local terms
have uniformly convergent moments. The total assignment and
convolution masses at moment zero are at most fixed powers of
$\log J_H$. For every fixed $0<\beta<1/2$ one also has
$\sum_r |g(r)|/r^{1-\beta}\le \exp(O_{\beta,\delta}(J_H^\beta))$
by splitting the exceptional-prime sum at $J_H$.

The shared term $x=y=1$ contributes one copy of $D(2a/H,0)$,
since $2a$ divides both $0$ and $d$. Counting its discrepancy
twice in the pure families costs $o(1)$ by $a\le Z$ and the
assignment tail. This uses the residue of the anchor, even when
the anchor lies outside the window. The absolute pure-family
mass for each $a$ is $O(J_H)$, by $|D|\le1$ through
$T\le1+|\theta|$ and the exact tail $-1/T$ for its centered
kernel beyond that point.

For the central discrepancy keep $H/J_H^4<q\le HJ_H^{70}$.
The lower and mean tails are bounded as in the fixed-$d$ proof.
In the upper observed tail, an exceptional prime dividing $h$
also divides $h-d$. For $p\ge5$ one has $1+pv_{\rm exc}(p)\le16$,
and a generic prime contributes at most $3$ per matching label.
After absorbing $p=3$ the local product is therefore bounded
by a constant times $4^{\omega(|h|)+\omega(|h-d|)}$.
The sums of $\tau_{16}$ on the two shifted intervals are
$O_\delta(HJ_H^{15})$. When $|d|\le2H$ use the full ranges, and
otherwise use Shiu in an interval of length $2H$ at height
$O(H^{1+\delta})$. This height makes the interval longer than
the $1/2$ power of its endpoint for all sufficiently large $H$.
Cauchy–Schwarz and the factor $1/J_H^{70}$ make the upper
observed tail negligible. [Shiu, Theorem 1](https://geodesic.mathdoc.fr/item/JRAM_1980__313_152201/)

**Moving sectors.** Fix an anchor $c\in\{0,d\}$, let $x$ be its
coordinate and $y$ the other coordinate, and let $u_b$ be the
inherited root modulo $b=2ay$. Since $2a\mid u_b-c$, reciprocity
gives the phase

$$
\frac{c}{2axy}+\frac{(u_b-c)/(2a)}{y}\,\bar x\pmod 1 .
$$

The numerator in the inverse term is a unit modulo $y$, whose
primes avoid $2d$. Thus the reduced modulus is exactly $y$.
Fix $0<\sigma<(1-\delta)/2$ and use the sector $y\le Q^\sigma$
on the total-modulus band $[Q,2Q)$. The two sectors cannot meet
after $a\le Z$, because their intersection would give
$q\le2ZQ^{2\sigma}$. In this sector the summed scale $X$ is
at least a constant times $Q^{1-\sigma}/Z$.
The case $y=1$ already belongs to the pure family.

Put $\theta_c=c/H$ and truncate the harmonic convolution in this
sector at
$R=X/[y(1+|\theta_c|)]\ge H^{1-2\sigma-\delta-o(1)}$.
The omitted divisors have weight at most
$\sum_{r>R}|g(r)|/r\ll R^{-\beta}H^{o(1)}$,
both against the raw discrepancy and against the unit-averaged
kernel, since both are bounded by one. For each retained $r$,
harmonic summation in one reduced class of $x$ differs from
its unit average by $O(r/X)$ before the convolution factor
$|g(r)|/r$. The phase written above is defined on these classes
even at forbidden primes of $d$, which the full convolution
weights by zero. The kernel with phase $u/y+c/(HT)$ has octave
variation $O(1+|\theta_c|)$ by the periodic Bernoulli formula.
After summing classes and partially summing the kernel, the
remaining error is at most

$$
O\!\left(\frac{y(1+|\theta_c|)}{X}
\sum_{r\le R}|g(r)|\right)
\ll R^{-\beta}H^{o(1)}.
$$

The right side saves a fixed power for any fixed $\beta>0$ with
finite absolute moment. The averaged kernel is $U_{y,\theta_c}(T)$.
Its dyadic absolute majorant is
$O(\tau(y)(1+\log y+\log(2+|c|/H))/\varphi(y))$.
The convergent $1/3$-moment of this bound against $v(y)$,
apart from $\log(2+|c|/H)=O(J_H)$, makes $y>J_H^4$ cost
$O(J_H^{-1/3}(\log J_H)^C)$.
For $y\le J_H^4$ the density replacement uses $X\ge H^{1-o(1)}$.
Insert the restriction $(x,y)=1$ into the weight before forming
its convolution, which adds to the forbidden primes only
primes dividing $y$. Its absolute moment has the same
$H^{o(1)}$ bound. Truncate this convolution and the density
coefficient at $X/(1+|\theta_c|)$. The omitted summands in
the discrete and continuous measures contribute
$O((X/(1+|\theta_c|))^{-\beta}H^{o(1)})$ per octave.
Harmonic summation against the retained divisors gives the
same error after accounting for variation. There is one
logarithmic measure here, and no sum over reduced classes.
Thus this replacement saves a power of $H$ as well.
The lower integral edge contributes $O(J_H^{-4})$ before
the outer weights. The
[unit-phase spike estimate](proportional.md#a-subexponential-range-for-the-turning-points)
bounds the upper integral edge by $O(y/J_H^{70})$ uniformly
in the displacement. It applies since $y>1$.
The integrated sector constant is consequently
$-w(c/H)\Lambda(y)/\varphi(y)$.

**Central inverse sums.** Put $\tau_0=1/4$ and fix
$1/3<r_0<(1-\delta/3)/2$. Let $X_0,X_d$ be the
dyadic scales at the two anchors. Sum over the coordinate at
$0$ if $X_0\ge H^{r_0}$, and at $d$ otherwise. In either
case the complementary coordinate satisfies $y>Q^\sigma$.
Truncate $r\mid x$ at $Z$ in the convolution
against the raw discrepancy before Fourier expansion.
Indeed $|D|\le1$ and
$\sum_{X\le x<2X,\ r\mid x}1/x\le2/r$, so these omitted terms
incur no moving-phase variation. The phase extends to every integer
$x$ coprime to $y$. The full coefficient vanishes at nonsquarefree $x$
and at $x$ sharing a prime of $2d$, both of which the extended phase
allows. The convolution divisors $r$ that are not coprime to $y$
give no terms. The retained signed convolution has absolute dyadic
mass at most $2\sum_r |g(r)|/r$.

Truncate frequencies at $J_H^{80}$. For the two completion
cases below, separate the primes of $y$ dividing the frequency.
If $x=rt$ after convolution,
the separated classes are progressions of step at most
$J_H^{80}$ in $t$. In a progression choose a length bound
$N\asymp X/(r\,\text{step})$, so $N\ge X/H^{o(1)}$.
The remaining modulus $q_*$ is squarefree with
$Q^\sigma/J_H^{O(1)}\ll q_*\le y$. Translating the progression
parameter turns the moving inverse phase into $e(A\bar j/q_*)$,
with $A$ a unit modulo $q_*$.

For $X_0\ge H^{r_0}$, the phase has no moving factor. Use
ordinary incomplete completion and partial summation of the
tent coefficients and harmonic weight. The normalized bound is
$q_*^{o(1)}(q_*^{-1/2}+\sqrt{q_*}/N)$. Since
$q_*\le y\ll H^{1-r_0+o(1)}$ and $N\ge H^{r_0-o(1)}$, this is
$O(H^{-\sigma/2+o(1)}+H^{(1-3r_0)/2+o(1)})$.

For $X_0<H^{r_0}$ one has $X_d\ge H^{1-r_0-o(1)}$ from the
product condition and $a\le Z$. The chosen $r_0<1/2$ ensures
$q_*\le y\ll H^{r_0}\le N H^{o(1)}$. If
$|\theta|\le H^{\tau_0}$, complete the weight jointly with the
inverse phase. After factoring
out $1/X$, the weight on a progression is the product of $X/x$,
the tent coefficient
$c_\nu(\tau)=\sin^2(\pi\nu\tau)/(\pi^2\nu^2\tau)$ with
$\tau=H/(2axy)$, and $e(\nu\theta_c\tau)$. Its magnitude is bounded
and its derivative in the real progression parameter is
$O(B/N)$ with $B=J_H^{C_3}(1+|\theta_c|)$ for a fixed $C_3$.
The derivative estimate follows from $x\asymp X$ and
$d\tau/dj=O(\tau/N)$, and holds on a fixed enlargement of
the interval of summation.

Split the progression interval into $O(1+N/q_*)$ chunks
of length at most $\min(q_*,N)/8$. Extend the weight on each
chunk by a cutoff padded by at most $\min(q_*,N)/8$ on either
side. The physical coordinate stays comparable to $X$, and
the padded support occupies less than a full $q_*$-period.
Thus the cutoff weight can be periodized with derivative
$O(1/q_*+B/N)$, including across the boundary of a period.
Let $\widehat V(m)$ denote its normalized discrete Fourier
coefficients modulo $q_*$, with $|m|\le q_*/2$.
Parseval for the weight and its first discrete difference gives

$$
\sum_m|\widehat V(m)|^2\ll1,\qquad
\sum_m m^2|\widehat V(m)|^2\ll(1+Bq_*/N)^2 .
$$

In the second estimate use
$|\sin(\pi m/q_*)|\gg |m|/q_*$.
Cauchy–Schwarz, split at $|m|\asymp1+Bq_*/N$, gives
$\sum_m|\widehat V(m)|\ll\sqrt{1+Bq_*/N}$.
If the split exceeds $q_*/2$, the first Parseval estimate
alone gives this bound. Multiplying by the sharp interval
indicator of the original chunk costs only $O(\log(2q_*))$
in Fourier $\ell^1$.

Every completed Kloosterman sum has size
$O(\tau(q_*)\sqrt{q_*})$ by the Weil bound and the fact that
$A$ is a unit, uniformly in the additive Fourier frequency.
After summing the chunks and normalizing by $N$, this gives

$$
q_*^{o(1)}\sqrt{1+Bq_*/N}
\left(q_*^{-1/2}+\frac{\sqrt{q_*}}{N}\right)
\ll H^{-\sigma/2+o(1)}+H^{(\tau_0-1+r_0)/2+o(1)}.
$$

For this last inequality use $q_*\le NH^{o(1)}$ and
$N\ge H^{1-r_0-o(1)}$. In particular the product of the
first factor inside parentheses with $\sqrt{Bq_*/N}$ is
$\sqrt{B/N}$. Both completion cases save a fixed power
by the inequalities for $r_0$.
[Dartyge and Martin, Lemma 7](https://arxiv.org/pdf/1802.09090#page=16)

For $X_0<H^{r_0}$ and $|\theta|>H^{\tau_0}$, fix the actual
zero-root coordinate $x_0$ and separate the progression
parameter $t$ modulo the entire $x_0$. A retained class has
$x=r(t_0+x_0j)$ and its inverse phase is constant, so only
the moving factor gives an oscillatory phase in $j$. Put

$$
f(j)=\frac{\nu d}{2a x_0\,r(t_0+x_0j)},\qquad
L_*=\frac{X_d}{r x_0},\qquad
V_*=\frac{|\nu d|}{2a x_0 X_d}.
$$

Throughout the dyadic interval of $x$ one has
$|f'''(j)|\asymp V_*/L_*^3$, with constant sign, and a partial
interval in the class has length at most $O(L_*)$. Apply the
third derivative test with $\lambda\asymp V_*/L_*^3$, changing
the sign of $f$ if necessary. For interval length
$M\ll\lambda^{-2/3}$, the bound is
$O(M\lambda^{1/6}+\lambda^{-1/3})$. For
$M\gg\lambda^{-2/3}$ the two additional terms in the classical
bound are both $O(M\lambda^{1/6})$, so the same estimate holds.
An interval of bounded length satisfies it trivially. Dividing
by $L_*$ gives

$$
O\!\left((V_*/L_*^3)^{1/6}+V_*^{-1/3}\right).
$$

Here $V_*\ge H^{\tau_0-o(1)}$ and
$V_*/L_*^3\le H^{\delta-3(1-2r_0)+o(1)}$, both with a
strict power margin. The tent coefficient and harmonic weight
can be summed by parts without the moving factor. The bound on
partial intervals applies even when the modulus band cuts the
progression short.
[Robert and Sargos, equations (1.2) and (1.3)](https://www.impan.pl/shop/en/publication/transaction/download/product/81992)

Restoring $1/X$ and summing the progression classes costs
only $O(1/r)$ from the factor $N/X$ in the two completion
cases. In the third derivative case there are at most $x_0$
classes and $x_0L_*/X_d=1/r$. The remaining divisor weights,
frequencies and boxes cost at most $H^{o(1)}$.

**Coefficients.** Use the square-root remainder in the unweighted
one-pole sum. It follows by splitting the Riemann sum at index
$\lfloor\sqrt Y\rfloor$ and using the telescoping variation
$1/n-1/(n+1)$ of the reciprocal argument on later cells.
For $Y<4$ the remainder is $O(1+|\log Y|)$, which is bounded
by $O_\beta(Y^{-\beta})$ for $0<\beta<1/2$. Harmonic
convolution therefore gives a weighted one-pole remainder
$O_\beta(X^{-\beta}\sum_r |g(r)|/r^{1-\beta})$. Apply this
formula at the three dilation scales $Hb_i/(2a)$ from the
moving kernel identity. After multiplying by a dilation
coefficient of size $O(b_i)$ the error is
$O_\beta(H^{-\beta+\delta(1-\beta)+o(1)})$, including when
one scale approaches zero. Choose $\delta/(1+\delta)<\beta<1/2$.
The unweighted square-root estimate is also checked as
$\texttt{GS.abs\_rU\_le\_sqrt}$ in [OnePoleRate.lean](../../Model/OnePoleRate.lean).
Combine the evaluated dilation terms into $I(c/H)$
before restoring $a>Z$. Both $I(c/H)$ and $w(c/H)$ are
bounded, and the remaining arithmetic logarithms are
$O_\delta(J_H)$, so the assignment tail remains negligible.
For each odd $p\mid d$, the pure scale average gives
$v_{\rm exc}(p)\log p/(1+v_{\rm exc}(p))$. Combining it with
the missing-prime Euler derivative gives
$(\lambda_p-1)\log p/\lambda_p$, using the local mean
identity with one collision residue. At $p=2$ the scale
and derivative cancel. Generic primes acquire the sector
correction as in the fixed-$d$ proof, now multiplied by
$w(c/H)$. This gives $w(c/H)\mathcal L_d$ for each anchor.

**Sampling.** In the sampled comparison the bounds for the
two variable arguments are unchanged. For the two fixed
arguments, Cauchy–Schwarz and Shiu for $\tau_4$ give
$\sum_{|h|<H,\ h\ne0,d}\tau(|h|)\tau(|h-d|)
\ll_\delta H(\log(2H))^3$. If the exceptional midpoint
$2h=d$ occurs in the summation window, its two fixed divisor
factors have product $H^{o(1)}$. Its cost with the larger
variable-argument bound $O(J_K^3)$ is therefore still smaller
than $HJ_K^5$ before division by $K$, up to the same powers
of $\log J_K$. The complete and observed errors have the
advertised order.

### A power-saving remainder

For each fixed $0\le\delta<1$ the complete-model remainder
can be taken to be $O_\delta(H^{-\eta})$ for some
$\eta=\eta(\delta)>0$. The sampled remainder is then
$O_\delta(H^{-\eta}+HJ_K^5(\log J_K)^C/K)$ under the same
condition $K\ge2(H+|d|)$.

Fix $\sigma,r_0,\beta$ as above and put

$$
\mu=\min\left\{
\frac{\sigma}{2},\ \frac{3r_0-1}{2},\
\frac{1-r_0-\tau_0}{2},\ 1-2r_0,\
\frac{3(1-2r_0)-\delta}{6},\ \frac{\tau_0}{3},\
1-2\sigma-\delta,\ 1-\delta,\ \beta-\delta(1-\beta)
\right\}>0 .
$$

Take a fixed $0<\varepsilon<\min(1/20,\mu/100)$.
Use the modulus band $H^{1-\varepsilon}<q\le H^{1+\varepsilon}$,
frequencies $|\nu|\le H^{3\varepsilon}$, and cut the exceptional
assignments and the central convolution divisors at $H^\varepsilon$.
Use $y\le H^{\varepsilon/4}$ for the density replacement in the sectors.
Factors that are fixed powers of logarithms, the absolute Euler
moments of order $\beta$, and divisor weights from completion
are all $H^{o(1)}$ uniformly in $d$.

The lower modulus tail and both upper modulus tails are
$O_\delta(H^{-\varepsilon+o(1)})$ by the same small-$T$ and
shifted divisor estimates as before. Fixed Rankin moments
bound the exceptional and central convolution tails by
$H^{-\beta\varepsilon+o(1)}$ against the raw kernels.
The shared pure discrepancy costs $H^{-1+\varepsilon+o(1)}$.
The omitted Fourier mass is $O(H^{-2\varepsilon})$ per term
since $1/T\ge H^{-\varepsilon}$. The sum of its absolute
weights costs $H^{o(1)}$.

In a sector $y\le Q^\sigma$ one has
$X/[y(1+|\theta_c|)]\gg H^{1-2\sigma-\delta-2\varepsilon}$.
The adaptive class-averaging error is bounded by the
$-\beta$ power of this ratio times $H^{o(1)}$.
The companion tail $y>H^{\varepsilon/4}$, including its
factor $1+\log(2+|\theta_c|)$, costs $H^{-\varepsilon/12+o(1)}$
by the absolute $1/3$-moment. On the remaining companions,
$X\gg H^{1-9\varepsilon/4}$, so the density replacement
saves $H^{-\beta(1-\delta-9\varepsilon/4)+o(1)}$.
The two integral edges contribute $H^{-\varepsilon+o(1)}$
and $H^{-3\varepsilon/4+o(1)}$, respectively, the latter
by the bound $O(y/H^\varepsilon)$ for the unit-phase spikes.
Extending the integrated constants to the omitted companion
range is covered by the same absolute moment.

In the balanced boxes the good inverse modulus now satisfies
$q_*\gg H^{\sigma(1-\varepsilon)-3\varepsilon}$, and the
progression length bound is $N\gg X/H^{4\varepsilon}$.
In the zero-anchor branch $X_0\ge H^{r_0}$, the bound
$q_*\ll H^{1+\varepsilon-r_0}$ and ordinary completion give,
after summing the frequencies,

$$
H^{-\sigma/2+5\varepsilon+o(1)}
+H^{(1-3r_0)/2+15\varepsilon/2+o(1)} .
$$

In the moving-anchor branch $X_0<H^{r_0}$ with
$|\theta|\le H^{\tau_0}$, one has
$N\gg H^{1-r_0-6\varepsilon}$ and $q_*\ll H^{r_0}$, so
$q_*/N\ll1$. In the joint completion the derivative
parameter is $B\ll H^{\tau_0+4\varepsilon+o(1)}$.
Indeed $\tau c_\nu'(\tau)=\sin(2\pi\nu\tau)/(\pi\nu)-c_\nu(\tau)$
and the twist derivative only introduces a factor of size
$|\nu\theta_c|\tau$. After summing frequencies the resulting
bound is

$$
H^{-\sigma/2+5\varepsilon+o(1)}
+H^{(\tau_0-1+r_0)/2+8\varepsilon+o(1)} .
$$

When $|\theta|>H^{\tau_0}$ in this branch, the full residue
classes modulo $x_0$ have length bounds
$L_*\gg H^{1-2r_0-3\varepsilon}$, and
$H^{\tau_0-\varepsilon}\ll V_*\ll H^{\delta+4\varepsilon}$.
After summing the frequencies, the third derivative test gives

$$
H^{(\delta-3(1-2r_0))/6+(31/6)\varepsilon+o(1)}
+H^{-\tau_0/3+(10/3)\varepsilon+o(1)} .
$$

All three bounds save fixed powers by the choice of
$\varepsilon$. The three pure dilation errors are
$O(H^{-\beta+\delta(1-\beta)+\beta\varepsilon+o(1)})$,
where the extra term in the exponent is from $a\le H^\varepsilon$.
Restoring the evaluated arithmetic tails costs at most a fixed
power of $\log H$ times their fixed-moment saving. All these
exponents remain strictly negative, so for example one may
take $\eta=\tfrac14\min(\beta\varepsilon,\varepsilon/12)$
after enlarging the constant for bounded $H$.

## Large displacements

For every fixed $A>1$, the expansion is uniform for $0<|d|\le H^A$.
Its remainder in the complete model is $O_A(H^{-\eta_A})$ for some
$\eta_A>0$, and the sampled average adds $O_A(HJ_K^5(\log J_K)^C/K)$
under $K\ge2(H+|d|)$. In fact, with $J=\log(2H)$ and
$A_H=(\log J)/20$ one may take the superpolynomial range
$|d|\le H^{A_H}$. In this latter range the complete-model remainder is
$O(\exp(-bJ^{3/4}))$ for an absolute $b>0$. For $|d|\ge H^{5/4}$
in that range the sampling error is at most
$O(H^{1+1/10}J_K^3(\log J_K)^C/K)$, which
saves a fixed power of $H$ under the same condition on $K$.
The result already proved covers $|d|\le H^{5/4}$.

For the large range $|d|\ge H^{5/4}$, only the anchor at zero lies
in the window. Write the generic coordinates as $x_0,x_d$, so
$q=2ax_0x_d$. The zero pure family is $x_d=1$. For $x_d>1$
the CRT class never contains zero, since $(x_d,d)=1$, and
the excluded weight at $d$ is zero. Thus the whole remaining
sum has the raw discrepancy kernel, including when $x_0=1$.
The baseline exclusion gives $1$ and the zero pure family is
evaluated as before. Its dilation uses $\theta_0=0$. The term
$\kappa_d I(d/H)$ is $O(H^{-1/4}(\log J)^C)$, so it can be
restored after estimating the nonpure sum.

Use the power cutoffs above with $\varepsilon=10^{-3}$ and
take the zero-anchor sector $x_d\le Q^{1/5}$ on a band $[Q,2Q)$.
Through the cutoffs on $a,q$, this sector has
$x_0\gg H^{4/5-2\varepsilon}$. The class average, density and
sector integral estimates use $\theta_0=0$ and give the same
zero-anchor coefficient with a fixed power saving. In the
remaining boxes with $X_0\ge H^{2/5}$, ordinary completion at zero
has margins $1/10$ in the two normalized terms before the
small cutoff losses. Both parts of this branch can use the
same arithmetic moments as above. If $\log |d|=O(J\log J)$,
splitting the exceptional primes at $(J\log J)^2$ shows that
the zero-moment masses are still bounded by powers of $\log J$.
For fixed $0<\beta<1/2$ the absolute $\beta$-moments are
$\exp(o(J))$, by splitting at $J\log J$.

For $X_0<H^{2/5}$, fix the actual $x_0$ and again split
$x_d=r(t_0+x_0j)$ into classes modulo the entire $x_0$.
When $x_0=1$ there is one progression and its inverse factor
is one. The real phase is the reciprocal $f(j)$ above. Now
$L_*\gg H^{1/5-3\varepsilon}$. For each retained $\nu\ne0$,
$V_*\gg H^{1/4-\varepsilon}$ and
$V_*\ll H^{A-1+4\varepsilon}$ for $|d|\le H^A$.
For derivative order $m\ge3$, bounds $\lambda\le|f^{(m)}|\le\Lambda$
can be chosen with $\Lambda/\lambda\le 2^{m+1}$ and
$\lambda L_*^m\ge 2^{-m-1}m!V_*$. The upper bound is
$\Lambda\le m!V_*/L_*^m$ on the defining octave.

Put $D_m=2^m$. The $m$th derivative estimate on any partial
interval of length $M\ll L_*$, after taking the sign of $f$
into account, gives a bound by a fixed constant times

$$
(\Lambda/\lambda)^{2/D_m}M^{1-2/D_m}
+(\Lambda^2/\lambda)^{1/(D_m-2)}M
+\lambda^{-2/D_m}M^{1-2m/D_m}.
$$

All three powers of $M$ are nonnegative. Intervals of length
at most $m+1$ are bounded trivially. The theorem has constants
bounded independently of $m$. [Arias de Reyna, Section 5](https://arxiv.org/html/2407.02094v1#S5)

Choose $m=\max(3,\lceil6(A+1)\rceil)$. The upper and lower
derivative bounds give
$\Lambda^2/\lambda\ll H^{-1+o(1)}$ and
$\lambda L_*^m\gg H^{1/4-\varepsilon}$, with the same
bounds for $A=A_H$ and this varying $m$. Indeed
$m(1/5-3\varepsilon)>A+1$,
$\log(m!)=o(J)$ in the varying case, and
$2^{-m-1}m!$ is bounded below for $m\ge3$.
Dividing by $L_*$ thus gives $O(\exp(-b_0J/2^m))$ for
some absolute $b_0>0$, including the trivial short-interval
case. In particular $2^m\ll J^{1/4}$ when $A=A_H$, since
$6\log 2/20<1/4$.
Here the frequency sum costs only $O(J)$. In partial summation
the sup norm and octave variation of the tent coefficient are
$O(1/|\nu|)$ by the formula for $\tau c_\nu'(\tau)$, and
the real twist has already been included in $f$.
The total weight of classes is $O(1/r)$ as before and the
remaining zero-moment masses and dyadic indices cost only
powers of $J$. This proves the power saving for fixed $A$
and the stated stretched-exponential saving for varying $A$.

The lower and mean tails, convolution truncation and sector
integral edges still save fixed powers. For a fixed $A$, the
observed upper tail and the sampling error can use Shiu as before,
with a short-interval exponent smaller than $1/A$. For the observed
upper tail in the varying range, take Rankin exponent
$\vartheta=1-\varepsilon/2$. Fix an observed shift $h\ne0,d$.
An odd prime selected by $a,x_0,x_d$ divides $h(h-d)$ and has
coefficient $O(1/p)$. It can occur at most once, since the
exceptional primes are disjoint from the generic primes and a
generic prime dividing both shifts would divide $d$. Thus the
weight of observed moduli $q>H^{1+\varepsilon}$ at this shift is

$$
\ll H^{-(1+\varepsilon)\vartheta}
\prod_{p\mid h(h-d)}(1+C p^{\vartheta-1}).
$$

Put $U=J\log J$. The logarithm of the product is $O(U^\vartheta)$.
Primes up to $U$ contribute at most $O(\sum_{n\le U}n^{\vartheta-1})$,
and there are $O(U/\log U)$ prime divisors above $U$, since
$\log|h(h-d)|=O(U)$. Each contributes $O(U^{\vartheta-1})$.
Consequently the product is $H^{o(1)}$, and summing over the
$O(H)$ observed shifts costs
$H^{-\varepsilon(1-\varepsilon)/2+o(1)}$.

For sampling, $2h=d$ is outside the window. The first moments in
the sampled comparison are
$O(J_K^2(\log J_K)^C f(h)f(h-d))$ per shift. The elementary bound
$n\ge\omega(n)!$ and $|h-d|\le H^{A_H+o(1)}$ imply
$\omega(|h-d|)\le J/10$ for large $H$. Therefore
$f(h-d)\le H^{(\log 2)/10+o(1)}$, using
$1+p/(p-4)=2(1+O(1/p))$ in its Euler factors.
Since $(\log 2)/10<1/10$ and
$\sum_{0<|h|<H}f(h)\ll HJ(\log J)^C$, division by $K$
gives the stated sampling error.

## Sharper sampling at polynomial differences

For every fixed $A>1$ and $M\ge1$, Henriot's divisor bound gives

$$
\sum_{\substack{|h|\le MH\\h\ne0,d}}\tau(|h|)\tau(|h-d|)
\ll_{A,M} H(\log(2H))^2(\log\log(3H))^C
\qquad (0<|d|\le H^A).
$$

Translate $h$ by an integer of size $(M+2)H$ so that all arguments
of the summation parameter are comparable to $H$. The two translated
linear forms are primitive and have distinct roots. Their product
has coefficient norm $O_{A,M}(H^{A+1})$, so the size condition
in Henriot's theorem holds for a fixed exponent below $1/(A+1)$.
Split at the two zeros and into a bounded number of intervals of
length at most their starting points. Intervals shorter than $H^{1/2}$
cost $H^{1/2+o(1)}$ by the individual divisor bound.
The remaining intervals satisfy the short-interval condition.

For primes away from $d$, the generic Euler factor in the divisor
bound is $(1-2/p)(1+2/p)^2=1+2/p+O(p^{-2})$.
The discriminant factor is bounded by
$\prod_{p\mid d}(1+O(1/p))\ll_{A}(\log\log(3H))^C$.
This proves the displayed estimate.
[Henriot, Theorem 5 and Corollary 2](https://arxiv.org/pdf/1102.1643#page=7)

The two variable arguments in the gap sample still cost
$O(J_K^2(\log J_K)^C)$ in their first moment at each
$2h\ne d$. At the single midpoint the $O(J_K^3)$ cost is
multiplied by at most $H^{o(1)}$ from the fixed arguments.
Thus the sampled-to-complete error is
$O_{A,M}(HJ_K^4(\log J_K)^C/K)$ when $K\ge2(MH+|d|)$.
The bound applies directly to bounded shift weights supported
in $[-MH,MH]$, including the averaged rectangular indicator.

## Direct comparison with the shared-gap model at primorial multiples

For any fixed $0\le s\le3$, there are nonzero even differences
$d=d(H)$ with

$$
\log d\asymp \frac{H}{(\log H)^s}
$$

for which the displayed two-anchor expansion has an error of
order $(\log H)^2$ in the complete model. The large-displacement
range therefore cannot include all differences on these scales.

Put $Y=H/(\log H)^s$ when $s<3$, and
$Y=C_0H/(\log H)^3$ when $s=3$, with $C_0$ a sufficiently
large fixed constant. Set $P_Y=\prod_{p\le Y}p$ and take
$d=P_Ym$ with $1\le m\le\lfloor Y^3\rfloor$.
In this family $\log d\asymp Y$, and the complete factors
through $Y$ coincide with the complete shared-gap model.
Write $R_p^{\mathrm{sh}}(h)$ for the latter factors. At primes
$p>Y$, the explicit local tables give, uniformly for
$0<|h|<H$,

$$
\left|\log\frac{R_p(h)}{R_p^{\mathrm{sh}}(h)}\right|
\ll \frac1{p^2}+
\frac{\mathbf1_{p\mid h}+\mathbf1_{p\mid d-h}}{p}.
$$

When $p\mid d$, the ratio is one. Otherwise the baseline
difference is $O(p^{-2})$, and membership in either collision
class can increase the bound by $O(p^{-1})$.
For each $h$ the sum of the right-hand sides is
$O(1/\log Y)$, since a nonzero $n$ has at most
$\log |n|/\log Y$ prime divisors above $Y$, and
$\log |d-h|\ll Y$. Exponentiating the bound thus gives a
relative error of the same order as the sum itself.

Now average over $m$. For $Y<p\le Y^2$, $P_Y$ is invertible
modulo $p$ and the probability of $p\mid d-h$ is at most
$1/p+1/\lfloor Y^3\rfloor$. For $p>Y^2$, the contribution
per $h$ is at most $O(\log |d-h|/(Y^2\log Y))$.
The elementary prime counting upper bound gives
$\sum_{p>Y}p^{-2}\ll 1/(Y\log Y)$ by dyadic summation.
To sum the comparisons with their weights, write the shared
product at $h=2j\ne0$ as $2A_*\sum_{r\mid j}u(r)$,
where $u$ is nonnegative, squarefree supported and
$\sum_r u(r)/r<\infty$. Its sum over $0<|h|<H$ is $O(H)$.
On the additional restriction $p\mid h$ for odd $p$, the
sum is $O(H/p)$, since it is bounded by
$O((H/p)\sum_r u(r)(r,p)/r)$ and the change in the local
Euler factor is bounded. This controls the contribution
from $\mathbf1_{p\mid h}/p$ by $O(H/(Y\log Y))$.
Odd $h$ have zero factor at $2$ in both models.

Consequently there is an $m$ for which the complete-model
centered tent sum differs from the shared-gap sum by at most
$O(H/(Y\log Y))$. For $s<3$ this is $o((\log H)^2)$.
For $s=3$ it is $O((\log H)^2/C_0)$, which can be made
smaller than half the absolute shared-gap quadratic term.
The shared-gap sum has a strictly negative coefficient of
$(\log H)^2$.
[Shared-gap expansion](averaged-far-gaps.md)

On the other hand, the formulas for $\lambda_p$ give
$\kappa_d\asymp\log Y$ and $\mathcal L_d/\kappa_d=\log Y+O(1)$.
At $p\le Y$, the odd factors are $1+1/p+O(p^{-2})$,
and their logarithmic summands are $(\log p)/p+
O((\log p)/p^2)$. Mertens' prime estimates give the two
claims. The multiplier $m$ adds at most three prime
divisors above $Y$, so these extra factors have negligible
effect. At the constructed $d$, $W=1$ and $I(d/H)=O(H/d)$.
The expression predicted by the two-anchor expansion is
therefore $\kappa_d(\log Y-\log H+O(1))+1$.
Its size is $O_s(\log H\log\log H)$, which leaves the
shared-gap quadratic term as the discrepancy.

## A finite-sample check

With shift height $H=64$, starting gap $K=65{,}536$, and prescribed difference
$d=2$, the observed mean over 16,384 samples was $-5.376735$.
The complete local-model tent sum was $-5.368805$ and the sample standard
error was $0.029791$. The same script checks the complete means using rational
arithmetic at small primes, including the midpoint residue.
[check_far_gaps.py](check_far_gaps.py)

The complete-model calculation can also be checked without sampling the large
gaps. [check_fixed_difference.py](check_fixed_difference.py) sieves the expected
local factors over the integer shift window. It includes all exceptional primes
and factors the generic product against the [twin-prime constant](https://www.jstor.org/stable/2003029)
before truncation. At $H=10^6$:

| $d$ | Complete-model sieve | Expansion | Residual |
| ---: | ---: | ---: | ---: |
| 2 | −16.742629136 | −16.742959053 | +0.000329917 |
| 1,000,000 | −11.907984495 | −11.908021753 | +0.000037258 |
| 1,500,000 | −28.659642846 | −28.660203918 | +0.000561073 |
| 4,000,000,000 | −11.358248435 | −11.359111951 | +0.000863516 |
| 100,000,000,034 | −9.370832106 | −9.370361802 | −0.000470303 |
| 400,000,000,000 | −11.360819178 | −11.359013934 | −0.001805244 |

The last two cases test differences of about $H^{1.83}$ and $H^{1.93}$.
The table compares the complete-model sum with its expansion.
At $H=250{,}000$, the differences $1{,}000{,}000{,}000{,}034$
and $100{,}000{,}000{,}000{,}000$ give residuals $+0.003170$
and $+0.000993$, respectively.
