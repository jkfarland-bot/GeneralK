# Single-gap correlations in a logarithmically enlarged window range

Use the definitions of $F_k(H)$, $b_k$, $T_k$, and $\beta_k^h(\theta)$ in the
[manuscript](../../paper/generalk_paper.pdf). Fix $A\ge0$ and write $J=\log(2H)$.
For positive even $k\le HJ^A$ and $\theta=k/H$, the same expansion holds uniformly:
$$
\mathfrak S(k)F_k(H)+(1-\theta)_+T_k\log H
=-\tfrac12\log^2 H-b_k\log H+\beta_k^h(\theta)+o(1).
$$
The changes below concern the error estimates beyond $k\le\Theta H$.
They use the master identity and the same transition cases as
[Merdy's twin-pair proof, version 24.4](https://zenodo.org/records/24741964).

## Common cutoffs and the outer ranges

Use lattice length $H_i=H/L$, where $L=6$ for $3\nmid k$ and $L=2$ for $3\mid k$;
the constant factors between lattice and physical moduli are harmless.
Take upper modulus cutoff $Q_0=H_iJ^{70+A}$ and Fourier cutoff $K=J^{80+A}$,
and keep the lower cutoff $H_i/J^4$. The observed large-modulus bound is Hölder
over the three divisor sums at $i,Li-k,Li+k$, with the zero arguments removed.
Their $\tau_{64}$ full-range bounds are respectively
$O(HJ^{63}), O(HJ^{63+A}), O(HJ^{63+A})$.
Thus their product of cubic roots, divided by $Q_0$, is $O(J^{-7-A/3})$.
The mean tail is bounded by $H_i/Q_0$ times a fixed power of $J$ as in the original
weighted tail estimate. Small moduli use the same $|D(t,s)|\ll t$.
In the Fourier expansion the total mass omitted above $K$ is $O(J^{-10})$
per intermediate modulus.

Write $Z=\exp(C_A(\log J)^2)$ and take $a_k\le Z$ for the part of the
master identity involving intermediate moduli. The discarded mass of $a_k\mid\operatorname{rad}k$
with weights $u'(p)=1/(p-2)$ is $O(J^{-C_A}(\log J)^C)$ by Rankin at $1/\log J$.
On the retained bands the sum of the absolute weights of the other variables is
$O(J^4)$ by dyadic convolution bounds. For a centered pure family the inner absolute
one-pole mass is $O(1+\log H+\log(2+\theta))$ even for omitted $a_k$, so
the same choice of $C_A$ also controls that discarded family mass.

The harmonic convolutions for $v_k$ and $u_k$ have finite absolute moment
of order $\delta$ for every fixed $\delta<1/2$. Their $k$-dependent factors
are bounded by $\exp(O_\delta(\sum_{p\mid k}p^{-1+\delta}))=H^{o(1)}$.
The same estimate holds on excluding the primes of any additional modulus of size
$H^{O(1)}$. For the small-modulus progression step one can take a fixed
$\delta\in(1/3,1/2)$. Truncating $a_k\le Z$ first costs only an $H^{o(1)}$
factor in the low range of the summed coordinate, so all power savings from
that step persist.

## Moving sectors

For an outer modulus with generic factors $a',b,c$, put $a=a_ka'$.
The sector for $b$ has reduced denominator $n_b=3a'c$ if $L=6$ and
$n_b=a'c$ if $L=2$. The physical companion is $La_ka'c$.
The sector condition is $n_b\le Q^{1/5}$ on the modulus band of size $Q$.
It implies $b\gg Q^{4/5}/Z$. The $c$ sector is symmetric. If both conditions
held, then $q=a_ka'bc\ll ZQ^{2/5}$, smaller than the band for large $H$.
The residual case $n_b=1$ is the pure family already extracted.

A unit-class harmonic-convolution estimate for $v_k$ has discrepancy
$O(b^{-1/3}H^{o(1)})$ per class on a subinterval of a dyadic range.
Summing over $n_b$ classes and applying partial summation to the moving discrepancy
costs a power of $J$ times $Q^{-1/15+o(1)}$. The numerator in the reduced phase
is a unit by coprimality to $k$ and the distinct generic roots in the complementary
moduli. The exact reduced-residue average is therefore $U_{n_b,\theta}(T)$,
where $T=q/H_i$.

The moving unit integral is $-(1-\theta)_+\Lambda(n_b)/\varphi(n_b)$.
The full dyadic absolute sum is bounded by
$$
O\!\left(\frac{\tau(n_b)}{\varphi(n_b)}
   (1+\log n_b+\log(2+\theta))\right).
$$
For the outer factors $a',c$, the squarefree weight of their product has local
factor $u(p)+v(p)=3v(p)$. With the factor $\tau(n_b)/\varphi(n_b)$
it has convergent absolute $1/3$-moment, also with a logarithmic weight.
Thus $n_b>J^{20}$ costs $o(1)$ after summing the exceptional weights, even with
the factor $O_A(\log J)$ from the moving position. On $n_b\le J^{20}$ the sector
condition is automatic throughout the bands for large $H$, and the restricted
harmonic-convolution estimate replaces the sum over $b$ by logarithmic density.
The moving kernel has octave variation $O(1+T+\theta)$, a fixed power of $J$.
Extending the integral below $J^{-4}$ costs $O(J^{-4})$ by $|D|\ll T$.
At the upper edge $T=J^{70+A}$ one has $T>n_b(1+\theta)$; beyond it the unit average
is exactly $-1/T$. The same domination restores the removed $n_b$ range in the
limiting expression.

## Cancellation between the sectors

In [Merdy's Appendix A](https://zenodo.org/records/24741964), the four box variables
are $a_1,a_2,b,c$, with $u(a')$ split into the two squarefree $v$ weights
on $a_1a_2=a'$. Since $a_k\le Z$, the largest variable has size
$M\gg Q^{1/4-o(1)}$. The reduced inverse modulus is prime to $k$.
Extend $v_k$ by zero at primes dividing $k$ before expanding
$xv_k(x)=\sum_{d\mid x}g_k(d)$; the divisor expansion already implements that
coprimality. Impose coprimality to the remaining generic variables through the
original progression or sibling Möbius conditions. Truncate the convolution
and sibling Möbius divisors at $Z$. Rankin at $1/\log J$ makes their tails
$O(J^{-C_A}(\log J)^C)$, and the retained progressions have length at worst
$M/Z^3$ up to an absolute factor.

The original branch with a small product of good complementary prime factors
still forces either $bc\le 6KQ^{1/10}<H_i^{1/4}$ or
$n_b\le18KQ^{3/20}<Q^{1/5}$, according to Merdy's cases R2 and R3.
These checks use the reduced denominator and remain independent of $a_k$.
For the other inverse-sum branches, the separations
$Z^{10},Z^{20},Z^{100}$ in the three prime extraction thresholds preserve
a power of $Z$ after the progression loss in the Dartyge–Martin bound and in
the one-step estimate. The minimum size of the retained first modulus is still
a power of $Z$ or a fixed power of $Q$. Summation over an $a$ coordinate has
no moving twist. On a $b$ or $c$ coordinate, keep the twist through partial
summation. Its variation on an octave is $O(K\theta J^4)=O(J^{84+2A})$,
which is absorbed by the power of $Z$.

The exceptional branches bounded without an inverse estimate contain two
near-maximal fixed factors with no prime in the extraction range. Each has
dyadic $v$-mass $O(\log Z/J)$, by separating a part with only small primes from
at most two primes above the square-root threshold. There are
$O(J(\log Z)^2)$ relevant boxes per modulus band. These terms can be bounded
before paying any variation for the twist. The absolute mass of the Fourier
coefficients on each octave is bounded, so the exceptional contribution is
$O(J^{-1}(\log J)^C)$. Its order is unaffected by the wider band, which still has
$O_A(\log J)$ octaves.

## Uniform evaluation of the model and pure families

Apply Merdy's Proposition 3.4 to the whole averaged Euler weight $z_k$.
If $E_{z_k}(s)=\sum_de_k(d)d^{-s}$ after removing the two zeta factors, then
$$
\sum_d|e_k(d)|d^{1/3}\ll
  \exp\!\left(C\sum_{p\mid k} p^{-2/3}\right)=H^{o(1)}.
$$
Harmonic convolution and the divisor hyperbola estimate give the cumulative
quadratic polynomial in $\log X$ with error
$O(X^{-1/3}\sum_d|e_k(d)|d^{1/3})$. In the tail $d>X$, the factor
$(d/X)^{-1/3}(1+\log^2(d/X))$ is bounded. Integrating the remainder against the
centered zero-phase kernel as in Proposition 3.4 gives
$O(X^{-1/6}(1+\log X)\sum_d|e_k(d)|d^{1/3})$: on $x<\sqrt X$ use
$D(x/X,0)=O(x/X)$, and on the remaining octaves use the bounded variation of
$J_0(t)+\mathbf1_{t\le1}$. This is $o(1)$ at $X=H_i$.
The polynomial is the same $M_k$ as in the manuscript.

When $3\mid k$, the pure moving families use the exact rescaling
$$
D(T,\theta/T)-(1-\theta)_+
=\tfrac12|\theta-1|J_0(T/|\theta-1|)
 +\tfrac12|\theta+1|J_0(T/|\theta+1|)
 -|\theta|J_0(T/|\theta|).
$$
Terms with zero coefficient are omitted. The one-pole harmonic-convolution
error at scale $X=H_i|\theta\pm1|/a_k$, or $H_i|\theta|/a_k$, is
$O(X^{-1/3}H^{o(1)})$. Multiplying by the scaling coefficient makes this
$O(H^{-1/3+o(1)}J^{2A/3})$ after $a_k\le Z$, even if one endpoint is arbitrarily
close to zero. It gives exactly the archimedean constant $I(\theta)$
of the manuscript. Its boundedness and the $O(J)$ size of the arithmetic
logarithms allow the omitted $a_k$ to be restored in the evaluated terms.

The $b=1$ zero-root discrepancy already sits in the averaged model. In each
pure family, correct this overlap by subtracting $D(a_k/H_i,0)$ and keep
the duplicate excluded weight appropriate to that family. The correction is
$O(a_k/H_i)$ on the retained range. The averaged side of each pure family,
summed over $b>1$, is $O((a_k/H_i)^\delta)$ for every fixed $0<\delta<1$.
Indeed its Möbius expression is bounded by
$(a_k/H_i)^\delta\tau(b)b^\delta/\varphi(b)$, and the sum against $v(b)$ converges.
Thus there is no additional constant from that averaged side.

## Conversion to shifts in the original integer lattice

Let $w=(1-\theta)_+$. From the original and compressed lattice sums,
$$
F_k(H)-L B_k(H/L)
=-(L-1)+2(1-L\mathbf 1_{L\mid k})w+O_L(H^{-1}).
$$
The error is the difference of the two complete tent sums, and vanishes when
$H/L$ is an integer. This gives $-5+2w$ for $L=6$ and $-1-2w$ for $L=2$.
Substituting $\log(H/L)=\log H-\log L$ gives the $\beta_k^h(\theta)$
in the stated expansion. Multiplication by $\mathfrak S(k)$ preserves the
errors, since $\mathfrak S(k)$ grows at most as a fixed power of $\log J$.

## Subexponential range

The expansion at the start of this note holds uniformly, for every fixed
$B>3/4$, for positive even $k\le H\exp(J^{1/4}/(\log J)^B)$.
This includes every fixed range $k\le H\exp(J^\alpha)$ with
$0<\alpha<1/4$. Write $U=\log_+(k/H)$, assume $U\le J^{1/4}$,
and fix $0<\sigma<1/4$. Set $S=1+U+J^\sigma$ and
$Z=\exp(C_\sigma S)$ for a sufficiently large fixed constant.
Keep the modulus band $H_i/J^4<q\le H_iJ^{70}$ and the Fourier
cutoff $K=J^{80}$.

The observed outer tail still uses the three $\tau_{64}$ sums. For $k\le2H$
the arguments have size $O(H)$. For $k>2H$ the shifted arguments lie in
intervals of length $2H$ at height $X\asymp k+H\le H\exp(O(1+U))$.
In particular $2H\ge X^{9/10}$ for large $H$. Each shifted sum is
$O(HJ^{63})$ by Shiu's theorem with multiplicative weight $\tau_{64}$.
The Hölder argument therefore gives $O(J^{-7})$ for the observed tail with
the stated cutoff. The mean tail, the lower cutoff and the omitted Fourier
mass are controlled as above. [Shiu, Theorem 1](https://geodesic.mathdoc.fr/item/JRAM_1980__313_152201/)

The fixed Rankin moment at $\sigma$ gives

$$
\sum_{a_k>Z}u'(a_k)+\sum_{d>Z}\frac{|g_k(d)|}{d}
\ll_\sigma \exp\bigl(-\sigma C_\sigma S+O_\sigma(J^\sigma)\bigr).
$$

Indeed $\sum_{p\mid k}\log p=O(J)$ and hence
$\sum_{p\mid k}p^{-1+\sigma}=O_\sigma(J^\sigma)$, by splitting at $J$.
The local terms at generic primes have convergent $\sigma$-moment.
For the sibling Möbius truncation, fix $a_k$, and write $s$ for the
stationary color carrying the same zero label as the summed coordinate.
Once the expansion divisor $d$ is fixed, the residual coprimality contributes
$\sum_{e\mid s,\,e\mid x/d}\mu(e)$. In a dyadic interval of $x$ of scale $X$,
restricting to $de\mid x$ bounds its harmonic mass by $O(1/(de))$.
Summing over the dyadic interval of the sibling with $e\mid s$ costs $O(v_k(e))$.
Thus the discarded sibling terms have total mass, per dyadic box, bounded by

$$
\left(\sum_d\frac{|g_k(d)|}{d}\right)
\sum_{e>Z}\frac{v_k(e)}e
\ll_\sigma (\log J)^C Z^{-\sigma}.
$$

Here $\sum_e v_k(e)e^{\sigma-1}$ is bounded uniformly since $v_k\le v$ and the
generic local terms are $O(p^{-2+\sigma})$. The factor $\sum_d |g_k(d)|/d$
is at most a fixed power of $\log J$ by the prime budget at moment zero.
The retained sibling divisors satisfy $\sum_{e\le Z}1/e=O(1+\log Z)$.
The Rankin savings absorb the moving variation $O(K\theta J^4)$ even
if the truncation errors are estimated after partial summation.

To check the inverse-sum branches, fix the dyadic scales of
$a_1,a_2,b,c$, and call a scale near-maximal if it is at least $M/Z^{10}$,
where $M$ is the largest of the four scales. Use the Appendix A.4–A.5
partition with $Z^{10},Z^{20},Z^{100}$ in the respective scale and
prime thresholds. The residue-class modulus is at most $6K\le Z$.
The maximal available interval length $N$ in a class is bounded below
by a constant times $X/Z^3$ for a summed variable of scale $X$.
In the regular branch R1, $X=M$ and the ratios of the two small parts
to $N$ are $O(Z^{-7})$. The first modulus is at least $Q^{1/20}$,
while its square root is at most $\sqrt{2M}$. These inequalities give
at least $Z^{-7/4}$ in the normalized Dartyge–Martin bound, apart
from the fixed powers of $J$ and the divisor factors already accounted for
by the dyadic masses. Branches R2 and R3 still contradict their respective
modulus cutoffs, since $K$ is polylogarithmic.

In the exceptional branch, extract a prime $p$ in $[Z^{100},Y/Z^{100}]$
from a good fixed factor of scale $Y$. In E1 the summed zero color has
$X\ge M/Z^{10}$, so $N\gg M/Z^{13}$, $p/N\ll Z^{-87}$ and $N\ge2p$.
The remaining good modulus $r$ satisfies
$Z^{99}\ll r\ll M^2/Z^{100}$, since deleting primes dividing $6\nu$
costs at most $6K$. Therefore $\sqrt r\log(2r)/N\ll JZ^{-37}$.
These are the three size checks for the one-step bound.
In E2 the summed coordinate is $b$, of scale $B$. The good part of $c$
is $q_3\ll B/Z^{10}$, so $q_3/N\ll Z^{-7}$. The extracted prime is
$q_2=p$ with $q_2/N\ll Z^{-87}$, and $q_1$ lies between a constant
times $Z^{99}$ and a constant times $M^2/Z^{100}$ as in E1.
The Dartyge–Martin bound thus gives a power of $Z$ here as well.
The divisor weights on the fixed coordinates cost at most a fixed
power of $J$, so with large $C_\sigma$ these savings absorb the moving
variation. [Merdy, Appendix A.4–A.5](https://zenodo.org/records/24741964)

The two exceptional absolute terms are determined by the box and the
prime-factor indicators before taking the Fourier expansion. By the
$b,c$ symmetry suppose that their scales satisfy $B\ge C$. In Case I
one has $C\ge B/Z^{10}$ and $B\ge M/Z^{10}$, so the term $B_bB_c$
restricts both scales to at least $M/Z^{20}$. In Case II, $C<B/Z^{10}$,
so the three near-maximal coordinates are $a_1,a_2,b$. The term
$B_bB_{a_1}$ also restricts two scales of at least $M/Z^{20}$.
In each case the identity
$1=G_y+G_{y'}-G_yG_{y'}+B_yB_{y'}$ separates the two-bad term in the
original lattice discrepancy. Here $G_y$ tests for a prime in
$[Z^{100},Y/Z^{100}]$ at the scale $Y$, and $B_y=1-G_y$.
The entire separation is independent of the Fourier frequency.

A bad factor of scale $Y\ge M/Z^{20}$, hence $Y\ge H^{1/4-o(1)}$, has dyadic $v_k$-mass
$O(\log Z/J)$. To see this, use $v_k\le v$ and split at $Z^{100}$ and
$\sqrt Y/Z^{100}$. A bad factor has only a $Z^{100}$-smooth part and
primes above $\sqrt Y/Z^{100}$. There are at most two such primes.
An entirely smooth factor has negligible mass by Rankin's bound
at $1/(100\log Z)$, with saving $\exp(-\Omega(J/\log Z))$.
With one large prime, fixing the smooth part places that prime in
one octave of harmonic mass $O(1/J)$, and the smooth part has total
mass $O(\log Z)$. With two large primes they each lie within
$O(\log Z)$ octaves of $\sqrt Y$ and the smooth part has mass
$O(\log Z)$. After fixing the smooth part and the first prime,
the second lies in one octave. This gives $O((\log Z)^2/J^2)$.

For a fixed $a_k$ and modulus band, choose the largest dyadic index
in $O(J)$ ways and two near-maximal indices in $O((\log Z)^2)$ ways.
The product constraint leaves only a bounded number of choices
for the fourth. Bound $D$ by one in the two absolute terms, use the
two bad masses, and sum over the $O(\log J)$ bands. The total
$a_k$ mass is $O(\log J)$, by comparing
$1+u'(p)=1+1/(p-2)$ with $(1-1/p)^{-1}$ up to a convergent
Euler product. For $p\le J^2$ this gives $O(\log J)$, and for
$p>J^2$ the prime budget gives a bounded product. The generic
Euler prefactor in the lattice reduction is bounded. The
conversion to the normalized formula also multiplies by
$\mathfrak S(k)$, whose reciprocal-prime product gives
$\mathfrak S(k)\ll\log J$ by the same split.
Including the factor $O(\log J)$ for the bands, the resulting
error in the normalized formula is

$$
O\!\left(\frac{S^4}{J}(\log J)^3\right).
$$

In the moving sectors, class averaging and density replacement still
save a fixed power of $H$ since $Z$, the moving position and the kernel
variation are all $H^{o(1)}$. The $1/3$-moment of the companion weights
makes the part $n>J^{20}$ cost
$O((1+U)J^{-20/3}(\log J)^C)$ after the outer weights,
including the factor $\log(2+\theta)=O(1+U)$.
For the retained $n>1$, the
[unit-phase spike estimate for distinct gaps](../gaps2/proportional.md#a-subexponential-range-for-the-turning-points)
gives an absolute upper integral tail $O(n/J^{70})$ uniformly in
$\theta$. This is $O(J^{-50})$ before the outer weights. The lower
integral edge still costs $O(J^{-4})$. Thus the sector constant is
again evaluated by the same complete moving unit integral.

The two-pole model error depends on $k$ only through the moment derived
above and remains power-saving in $H$. For the one-pole moving families,
the rescaling error is $O(H^{-1/3+o(1)}\exp(O(U)))$.
The centered pure-family mass is $O(J)$ since $\log(2+\theta)=O(1+U)$.
The fixed Rankin bound therefore controls the omitted pure assignments,
and restoring the evaluated arithmetic constants uses $\log a_k=O(J)$.
The exact diagonal conversion applies to all of these estimates.
The remaining errors are $O(J^{-1}(\log J)^C)$ in total.
At the stated endpoint, $J^\sigma=o(J^{1/4}/(\log J)^B)$
and the exceptional term is $O((\log J)^{3-4B})=o(1)$.
For $U\le J^\alpha$ choose $\sigma<\alpha$ to retain the
fixed-$\alpha$ power saving in $J$.

## Fixed-gap coefficients with a growing gap

For $k\le H/2$, set $\theta=k/H$ and $J=\log(2H)$.
The log-power proof above with bounded $\theta$ has an error
$O(J^{-1}(\log(2J))^C)$, since the exceptional transition boxes dominate the
remaining power and tail bounds. Its dependence on $\theta$ can be estimated
explicitly. For $0\le\theta\le1/2$,
$$
I(\theta)-I(0)=O\bigl(\theta(1+|\log\theta|)\bigr),
$$
using the convention at zero. Indeed the terms
$(1+\theta)\log(1+\theta)+(1-\theta)\log(1-\theta)$ have zero constant and
linear coefficients, and the remaining terms give this bound.
The factors multiplying $I$ or $w$ in the constant formulas grow at most as
a fixed power of $\log(2J)$. This follows from the absolutely convergent
generic prime sums and the usual reciprocal-prime product bound for the
primes dividing $k$. Hence replacing $\beta_k^h(\theta)$ by $\beta_k^h(0)$
and $(1-\theta)_+T_k$ by $T_k$ gives
$$
\mathfrak S(k)F_k(H)+T_k\log H
=-\tfrac12\log^2H-b_k\log H+\beta_k^h(0)
+O\!\left((\log(2J))^C\left[J^{-1}+\frac{k}{H}J\right]\right).
$$
In particular the fixed-gap coefficients apply uniformly for
$k\le H/J^{1+\varepsilon}$ for any fixed $\varepsilon>0$.
