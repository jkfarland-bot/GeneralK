# Smooth weights from tent weights

Let $W$ be even, twice continuously differentiable, and compactly supported. Write
$$
F^W_{k_1,k_2}(H)=\sum_{h\notin E}W(h/H)(\rho(h)-1),\qquad
w(x)=(1-|x|)_+,
$$
where $E=\{0,k_1-k_2,k_1,-k_2\}$. The tent sum in the manuscript is $F^w_{k_1,k_2}$.

For $x\in\mathbb R$, integration by parts on $[|x|,\infty)$ gives
$$
 W(x)=\int_0^\infty t W''(t)w(x/t)\,dt.
$$
Indeed the right side is $\int_{|x|}^{\infty}(t-|x|)W''(t)\,dt$, with zero boundary terms
at the upper endpoint. Since the support gives a finite shift sum, this implies the exact identity
$$
 F^W_{k_1,k_2}(H)=\int_0^\infty t W''(t) F^w_{k_1,k_2}(tH)\,dt. \tag{1}
$$

## Fixed gaps

For distinct fixed positive even gaps the existing theorem is
$F^w_{k_1,k_2}(X)=-\alpha\log X+\beta+o(1)$.
Consequently,
$$
 F^W_{k_1,k_2}(H)=
 W(0)(-\alpha\log H+\beta)
 -\alpha\int_0^\infty t W''(t)\log t\,dt+o(1). \tag{2}
$$
To justify the error, the tent remainder is bounded on $X\ge1$, by its limit at infinity
and finiteness of the shift sum on bounded intervals. For $X<1$ the tent sum is zero.
With $X=tH<1$ and $H\ge1$, the remainder is bounded by
$O(1+|\log t|)$. Thus dominated convergence applies to (1), since
$t|W''(t)|(1+|\log t|)$ is integrable. The coefficient of $\log H$ uses
$\int_0^\infty tW''(t)\,dt=W(0)$.

## Moving gaps

Use $\theta_c=c/H$, $\kappa_c$, and $\mathcal L_c$ from [the proportional-gap
expansion](proportional.md). Define $0\log 0=0$ and
$$
 \mathcal A_W(\theta)=\frac12\int_{\mathbb R}
    W''(t)|t-\theta|\log|t-\theta|\,dt.
$$
For any fixed $A\ge0$, uniformly for distinct positive even $k_i\le H(\log(2H))^A$, the formula is
$$
\begin{aligned}
F^W_{k_1,k_2}(H)
={}&-\log H\sum_{c\in E}\kappa_c W(\theta_c)\\
&+\sum_{c\in E}\left[
W(\theta_c)+W(\theta_c)\mathcal L_c+
\kappa_c\bigl((1-\gamma-\log(2\pi))W(\theta_c)-\mathcal A_W(\theta_c)\bigr)
\right]+o(1). \tag{3}
\end{aligned}
$$

To see the archimedean term, put
$$
C(u)=\tfrac12 |1-u|\log|1-u|
     +\tfrac12 |1+u|\log|1+u|-|u|\log|u|.
$$
The terms from $\log(tH)$ and $I(\theta_c/t)$ in the tent formula combine via
$$
\begin{aligned}
t\bigl[w(\theta/t)\log t+C(\theta/t)\bigr]
={}&\tfrac12|t-\theta|\log|t-\theta|
   +\tfrac12|t+\theta|\log|t+\theta|-|\theta|\log|\theta|.
\end{aligned}
$$
After multiplication by $W''(t)$ and integration on $t>0$, the last constant integrates
to zero because $\int_0^\infty W''(t)\,dt=-W'(0)=0$. Evenness combines the two remaining
terms into $\mathcal A_W$. All terms containing $w(\theta_c/t)$ integrate to $W(\theta_c)$
by the tent identity.

If $W$ is constant on a neighborhood of zero, the uniform tent theorem for
$k_i\le\Theta H$ is sufficient. In (1), $W''$ is supported in $[\varepsilon,R]$
for fixed $0<\varepsilon<R$, so the tent theorem for
$k_i\le(\Theta/\varepsilon)tH$ applies uniformly to every contributing scale.

For a general $W$, apply the tent theorem in its logarithmic range. Write $J=\log(2H)$.
Uniformly for $0<X\le RH$ and distinct positive even $k_i\le HJ^A$,
$$
 |F^w_{k_1,k_2}(X)|\ll_{A,R}(\log(2H))^4
               (1+\log\log(2H))^{C_0}. \tag{4}
$$
Use the exact discrepancy expansion with the exceptional-prime assignment mass
$O((1+\log\log(2H))^{C_0})$. For total moduli at most $H^5$, the discrepancy and
each of the four subtracted weights are bounded, and the total mass of the four
good variables is at most $O((\log(2H))^4)$. For larger moduli the observed
contribution is zero for sufficiently large $H$: at a nonexcluded shift, every
chosen prime outside $2,3$ divides one of $h-c$, so the modulus is at most
$6\prod_c|h-c|\ll_{A,R}H^4J^{4A}<H^5$. The mean beyond $H^5$ contributes
$O_{A,R}(H^{-4}(\log(2H))^3(1+\log\log(2H))^{C_0})$ by dyadic summation.

Split (1) at $t_0=(\log(2H))^{-B}$ with $B>3$. Below $t_0$, (4) times the
$O(t_0^2)$ mass of $t|W''(t)|$ is $o(1)$. The predicted terms there are also
$o(1)$ after integration: their arithmetic factors are bounded by powers of
$1+\log\log(2H)$, $I$ is bounded on $\mathbb R$, and the remaining factor
$|\log(tH)|$ is bounded by $\log H+|\log t|$. Above $t_0$, we have $X=tH\ge HJ^{-B}$ and $\log(2X)\sim J$ uniformly. Applying
the tent theorem with exponent $A+B+1$ is sufficient, since $k_i\le XJ^{A+B}$.

For fixed gaps, $\theta_c\to0$, $W(\theta_c)=W(0)+O(H^{-2})$, and
$\mathcal A_W(0)=\int_0^\infty tW''(t)\log t\,dt$, in agreement with (2).

## Translated windows and weights without reflection symmetry

The expansion holds for translated tents $w((h-y)/X)$. The collision parameter is
$(c-y)/X$, and the scale inside the logarithm is $X$. This is uniform when
$|y|,k_1,k_2\le X(\log(2X))^A$ for any fixed $A$.

The CRT equations are unchanged. A residue class with root $R$ contributes the discrepancy
$D(Laq/X,(R-y)/(Laq))$, so every occurrence of $c/X$ in the moving proof is replaced by
$(c-y)/X$. In the outer tail, $|h-y|\le X$ implies
$|h-c|=O_A(X(\log(2X))^A)$. In the sum subtracted from the correlation, the complete lattice
gives $X+D(1/X,-y)$ and $D(1/X,-y)=O(1/X)$ uniformly in $y$.
Together with the new collision parameter, these substitutions give the translated version of
the [logarithmic-range theorem](proportional.md).

Let $W$ be continuous and compactly supported, and assume its weak derivative $W'$ has bounded
variation. The distributional second derivative $dW'$ is then a finite signed measure.
Define
$$
\mathcal A_W(\theta)=\frac12\int_{\mathbb R}|x-\theta|\log|x-\theta|\,dW'(x).
$$
Formula (3) holds with this definition of $\mathcal A_W$, uniformly for
$k_i\le H(\log(2H))^A$. The error is also uniform over weights supported in a fixed
interval with a common bound on the total variation of $dW'$.

Choose $L<R$ with the support strictly inside $[L,R]$. Let $W_j$ be
the piecewise linear interpolant on the dyadic subdivision into $2^j$ intervals.
The first interpolant $W_0$ is zero. On each interval at level $j$, the difference
$W_{j+1}-W_j$ is a translated tent with radius $t_j=(R-L)2^{-j-1}$ and coefficient
$$
\Delta_I = W(\operatorname{mid} I)-\tfrac12\bigl(W(\operatorname{left} I)+W(\operatorname{right} I)\bigr).
$$
Integrating the left and right slopes gives
$|\Delta_I|\le(t_j/2)|dW'|(I)$ and hence
$\sum_I|\Delta_I|\le t_j |dW'|(\mathbb R)$, allowing both adjacent closed intervals
when a new node is an atom. This gives a uniformly convergent expansion
$W=\sum_{j\ge0}(W_{j+1}-W_j)$.

For each tent use $y=H\operatorname{mid}I$ and $X=t_jH$. For $t_j\ge J^{-B}$ with
$J=\log(2H)$, the translated result with exponent $A+B+1$ gives an error $o(1)$
uniformly in these windows. The sum of their absolute coefficients is bounded.
At smaller radii, (4) applies to windows centered in $[LH,RH]$ by the same lattice argument.
The complete mean term at any radius differs from $X$ by at most one since $|D|\le1$.
The total coefficient mass is $O(J^{-B})$, so choosing $B>5$ makes the omitted tent statistics $o(1)$.
The model terms on these radii also contribute $o(1)$, using
$\sum_{t_j<J^{-B}} t_j(1+|\log t_j|)=O(J^{-B}\log J)$,
the uniform bound on $I$, and polylogarithmic bounds in $\log J$ for the arithmetic coefficients.

For a basis tent $T(x)=w((x-y)/t)$, its second derivative is
$t^{-1}(\delta_{y-t}+\delta_{y+t}-2\delta_y)$. Substitution gives
$$
\mathcal A_T(\theta)=T(\theta)\log t+C((\theta-y)/t).
$$
This is the archimedean term after separating $\log(tH)$ into
$\log H+\log t$. Its absolute value is bounded by $|\log t|+O(1)$, uniformly
in $\theta$, so the series of archimedean terms converges absolutely. For each fixed
$\theta$, it equals $\mathcal A_W(\theta)$. Indeed, $dW_j'$ converges weakly to
$dW'$ and has uniformly bounded total variation. The slopes of $W_j$ are averages
of $W'$ on successive intervals. Their total variation is bounded by
$|dW'|(\mathbb R)$ by integrating sums of the absolute differences of translates
of $W'$ over one interval. Uniform convergence $W_j\to W$ gives distributional
convergence of their second derivatives. The variation bound extends it to
all continuous tests on $[L,R]$, including $|x-\theta|\log|x-\theta|$.

The translated-tent argument also permits $|y|,k_i\le X\exp((\log(2X))^\alpha)$
for fixed $0<\alpha<1/4$, using the same replacement of the collision position in
the subexponential proof. Thus the weighted expansion extends to
$k_i\le H\exp((\log(2H))^\alpha)$. On retained tent radii $t_j\ge J^{-B}$ apply
the translated theorem with any fixed $\alpha'$ strictly between $\alpha$ and
$1/4$, since the ratios of the gaps and centers to $X=t_jH$ absorb the additional
power of $J$. The discarded short windows obey the same absolute bound: the
product of the four nonzero shifts is $H^{4+o(1)}<H^5$ on the entire support.

The same interpolation reaches the logarithmically trimmed boundary
$k_i\le H\exp(J^{1/4}/(\log J)^B)$ for fixed $B>5/4$.
On retained radii $X=t_jH\ge HJ^{-B_0}$ choose a fixed
$5/4<B'<B$ for the translated-tent estimate. Dividing the gaps
and centers by $X$ adds only $O(\log J)$ to the logarithmic
displacement, and $J_X=\log(2X)=J+O(\log J)$. The margin between
$B'$ and $B$ absorbs both changes. The argument for the discarded
radii remains valid since $k_i\le H^{1+o(1)}$.

The continuous intersection length of the positive ranges in the two Goldbach sums is
piecewise linear in the shift. Multiplying it by a tent gives a continuous piecewise
quadratic weight, to which this formula applies after normalizing the length.


At integral targets and shifts, the integer length differs from the continuous
one by one on the set where the continuous length is positive. After dividing
the length by $H$, its contribution to the centered singular-series statistic
is $o(1)$ for comparable targets. To see this, surround the indicator of that
interval by continuous piecewise linear minorants and majorants with transition
strips of scaled length $\varepsilon$. Multiply by the tent. For fixed
$\varepsilon$ these weights have a common support and signed second-derivative
variation bound. Their weighted sums of $\rho$ have first-order terms given
by their integrals, by (3) and ordinary Riemann summation. The two integrals
differ by $O(\varepsilon)$. Positivity of $\rho$ squeezes the normalized
integer-length correction between bounds differing by $O(\varepsilon)$,
and then $\varepsilon\downarrow0$.

The [weighted sieve check](check_weighted.py) evaluates the normalized
continuous intersection length times the tent. For
$(H,k_1,k_2)=(50{,}000,35{,}002,35{,}000)$ the sieve and expansion
give $-1.441514561$ and $-1.403234965$. At
$(200{,}000,140{,}002,140{,}000)$ the values are $-1.408827764$
and $-1.429381267$. The differences, about $0.038$ and $0.021$, shrink as $H$ grows and are of the size of the
$o(1)$ terms at these heights; the check confirms the main terms but does not test the error term.

## General weights in the averaged distant-gap model

Fix $A>1$, $M\ge1$ and $V<\infty$. Let $W$ be continuous,
supported in $[-M,M]$, and have weak derivative of bounded variation
with $|dW'|(\mathbb R)\le V$. The weight may be asymmetric.
For a nonzero even integer $|d|\le H^A$, use the
complete local model $\rho_d^{\mathrm{av}}$ and the coefficients
$\kappa_d,\mathcal L_d$ from [the averaged fixed-difference
expansion](averaged-fixed-difference.md). Set $\theta_c=c/H$ and

$$
\mathcal A_W(\theta)=\frac12\int_{\mathbb R}
 |u-\theta|\log|u-\theta|\,dW'(u),\qquad 0\log0=0.
$$

There exists $\eta_A>0$ depending only on $A$ such that, uniformly
under the stated support and variation bounds,

$$
\begin{aligned}
\sum_{h\notin\{0,d\}}W(h/H)(\rho_d^{\mathrm{av}}(h)-1)
={}&-\kappa_d\log H\sum_{c\in\{0,d\}}W(\theta_c)\\
&+\sum_{c\in\{0,d\}}\left[
 \bigl(1+\mathcal L_d+(1-\gamma-\log(2\pi))\kappa_d\bigr)W(\theta_c)
 -\kappa_d\mathcal A_W(\theta_c)
 \right]
 +O_{A,M,V}(H^{-\eta_A}).
\end{aligned}
$$

If even $k$ is sampled in $[K,2K]$ and the two gaps are $k+d,k$,
the same formula holds for the sampled weight average with additional
error $O_{A,M,V}(HJ_K^5(\log J_K)^C/K)$, where
$J_K=\log(2K)$ and $K\ge 2((M+1)H+|d|)$.
The two other collision shifts are outside the support.

### Translated tents at retained radii

For a physical radius $X$ and real center $B$, the CRT equation
is unchanged. Write $q=2axy$ as in the uniform fixed-difference
proof and $T=q/X$. For a residue with root $u$, the translated
tent discrepancy is $D(T,(u-B)/q)$.
For the coordinate at $c\in\{0,d\}$ the phase is

$$
\frac{c-B}{q}+\frac{(u_b-c)/(2a)}{y}\bar x\pmod 1,\qquad b=2ay ,
$$

where $u_b$ is the inherited root. Since $2a$ divides both anchors,
the reduced modulus remains $y$, and the inverse numerator remains
a unit modulo $y$. The term shared by the two pure families is
$D(2a/X,-B/(2a))$, which is $O(a/X)$ uniformly in $B$.
The complete integer tent has total mass $X+D(1/X,-B)$,
so its discrepancy costs $O(1/X)$ uniformly as well.

First suppose $|d|\le H^{5/4}$ and fix $1/4<\delta_1<1$.
Use the power cutoffs and the three
central estimates in the [uniform fixed-difference
proof](averaged-fixed-difference.md#uniformly-growing-differences)
with $X$ in place of $H$ and with $\delta_1$ as the bound on the
moving phases. Choose $0<\sigma<(1-\delta_1)/2$ and
$1/3<r_0<(1-\delta_1/3)/2$. The translated proof is uniform when

$$
|B|/X\le X^\lambda,\qquad |d-B|/X\le X^{\delta_1},\qquad
0<\lambda<\min\bigl(\delta_1,\sigma/4,(3r_0-1)/4\bigr).
$$

For the first central case, where the coordinate at $0$ has
scale at least $X^{r_0}$, ordinary completion still suffices.
On a band of total moduli, for $|\nu|\le X^{3\varepsilon}$
the added twist variation costs at most $O(X^{\lambda+4\varepsilon})$
since $q\ge X^{1-\varepsilon}$. Thus the two exponents after summing
frequencies are at most $-\sigma/2+\lambda+9\varepsilon$ and
$(1-3r_0)/2+\lambda+23\varepsilon/2$.
They are negative for sufficiently small fixed $\varepsilon$.
In the other central cases replace $d$ by $d-B$ in the
real phase. Joint completion and the third derivative test use
only its magnitude. The adaptive class and density truncations,
spike integral tails, and pure dilation errors use the bound
$X^{\delta_1}$ for both displacements. The exceptional assignments
and the central convolution divisors are discarded against the raw
bounded kernel before Fourier expansion, so neither tail carries
the twist.

The observed outer tail needs a shifted divisor estimate on the
physical support $|h-B|<X$. For each $c\in\{0,d\}$, if
$|B-c|\le2X$ the nonzero arguments $|h-c|$ lie in the full range
up to $3X$. Otherwise they lie in an interval of length $2X$
with endpoint $Y=O(X^{1+\delta_1})$. Because $\delta_1<1$,
$2X\ge Y^{1/2}$ for all sufficiently large $X$. Thus the sums
of $\tau_{16}(|h-c|)$ are $O(X(\log(2X))^{15})$ in either
case, by the full-range estimate or Shiu. This is the estimate
for the full observed range before imposing the modulus cutoff.
Cauchy–Schwarz then gives the same upper tail saving as in the
untranslated proof. The same argument with $\tau_4$ is available
for the shifted sampling estimates. [Shiu, Theorem 1](https://geodesic.mathdoc.fr/item/JRAM_1980__313_152201/)

Consequently the translated tent has a power-saving uniform
expansion with the scales $\log X$ and $(c-B)/X$:

$$
\sum_{h\notin\{0,d\}}w((h-B)/X)(\rho_d^{\mathrm{av}}(h)-1)
=\sum_{c\in\{0,d\}}\left[
w(z_c)\bigl(1+\mathcal L_d-\kappa_d(\log X+\gamma)\bigr)
+\kappa_d I(z_c)\right]+O(X^{-\eta_1}),\qquad z_c=(c-B)/X .
$$

Here $\eta_1>0$ depends only on the fixed margins
$\delta_1,\lambda,\sigma,r_0$ and the chosen cutoffs.

### Translated tents at large displacements

Suppose $H^{5/4}\le|d|\le H^A$, $|B|\ll_M H$ and
$H^{1-\upsilon}\le X\ll_M H$, with a sufficiently small fixed
$\upsilon>0$. Then $d$ is outside the translated support. The
pure family is the one at zero, and $x_d=1$ characterizes it.
For $x_d>1$ the class cannot contain zero, so the rest is the
raw discrepancy. The term at the other anchor in the displayed
translated expansion reduces to $\kappa_d I((d-B)/X)$, which
is $O(H^{-1/4}(\log\log(3H))^C)$ and can be restored after
estimating the raw sum. Here we used $I(z)=O(1/|z|)$ for $|z|\ge2$.

Use the [large-displacement proof for centered
tents](averaged-fixed-difference.md#large-displacements) with $X$
as the scale. Fix $\varepsilon=10^{-3}$ for the power cutoffs
and choose $\upsilon$ so that $|B|/X\le X^\lambda$ with a fixed
$\lambda<1/40$. The zero-anchor sector $x_d\le Q^{1/5}$
uses displacement $-B/X$ and the adaptive class and density
truncations. The class scale ratio is at least
$X^{1-2/5-\lambda-2\varepsilon}$, so that replacement still saves
a fixed power. The zero pure dilation error is bounded by
$X^{-\beta+\lambda(1-\beta)+\beta\varepsilon+o(1)}$, for instance
with $\beta=1/4$. The spike integral bound applies at the upper
sector edge. The zero-anchor constants therefore have the same
functions of $-B/X$ as in the translated formula.

Outside this sector use ordinary completion in the boxes with
$X_0\ge X^{2/5}$, retaining the extra twist from $-B$. Here
$X_0$ denotes the scale of the zero coordinate. Both normalized
completion terms save $X^{-1/10}$ before the cutoff losses.
After summing the frequencies and accounting for the twist,
the two exponents are bounded by $-1/10+\lambda+9\varepsilon$
and $-1/10+\lambda+23\varepsilon/2$, both negative.

When $X_0<X^{2/5}$, fix the actual zero coordinate $x_0$ and
split the moving coordinate $x_d=r(t_0+x_0j)$ into classes
modulo the full $x_0$. The inverse term is constant in each
class, so the real phase for the derivative test is

$$
f(j)=\frac{\nu(d-B)}{2a x_0\,r(t_0+x_0j)},\qquad
L_*=\frac{X_d}{r x_0},\qquad
V_*=\frac{|\nu(d-B)|}{2a x_0X_d},
$$

where $X_d$ is the scale of the moving coordinate. With
the power cutoffs, $L_*\gg X^{1/5-3\varepsilon}$ and
$V_*\gg X^{1/4-\varepsilon}$. For fixed $A$, take $A'=2A$,
so $V_*\ll X^{A'-1+4\varepsilon}$ once $\upsilon<1/4$.
Choose derivative order $m=\max(3,\lceil6(A'+1)\rceil)$.
On the defining octave the derivative bounds
$\lambda_m\le |f^{(m)}|\le\Lambda_m$ satisfy
$\Lambda_m\le m!V_*/L_*^m$,
$\Lambda_m/\lambda_m\le2^{m+1}$, and
$\lambda_m L_*^m\ge2^{-m-1}m!V_*$.
As in the centered proof these give
$\Lambda_m^2/\lambda_m\ll X^{-1+o(1)}$ and
$\lambda_m L_*^m\gg X^{1/4-\varepsilon}$.
The derivative test then saves a power of $X$ after normalizing
by $L_*$, on every partial interval. Summing the classes and
restoring the harmonic weight costs $O(1/r)$. The tent
coefficients and their octave variations are $O(1/|\nu|)$,
so summing the frequencies costs only $O(\log X)$.
[Arias de Reyna, Theorem 11](https://arxiv.org/html/2407.02094v1#S4)

For fixed $A$, the full shifted $\tau_{16}$ sums on the
translated support of length $2X$ still satisfy the bound
$O_A(X(\log X)^{15})$. For an argument near zero use the
full range through $3X$. Else the interval endpoint is at
most $O(X^{2A})$, and Shiu applies with exponent $1/(4A)$.
The exceptional-prime logarithmic budget is $O_A(\log X)$.
These estimates supply the same power-saving outer and
assignment tails. Thus the translated expansion displayed
above also holds for the large-displacement split, with
some power saving depending only on $A$.

### Power truncation of the tent representation

Use the dyadic interpolants described above on a fixed interval
containing the support. At level $j$ their difference is a sum
of translated tents of scaled radius $t_j$, with total absolute
coefficient at most $Vt_j$. Their physical centers are $O_M(H)$
and their physical radii are $X=t_jH$. Choose a fixed
$\upsilon>0$ sufficiently small that

$$
\frac{\upsilon}{1-\upsilon}<\lambda,\qquad
\frac{1/4+\upsilon}{1-\upsilon}<\delta_1 .
$$

For every retained $t_j\ge H^{-\upsilon}$ the required center
bound holds uniformly for large $H$, and the small-displacement
phase bound holds when $|d|\le H^{5/4}$. In particular
$X\ge H^{1-\upsilon}$. Summing the retained errors gives a fixed
power saving in both displacement ranges.

For omitted $t_j<H^{-\upsilon}$ use a bound for arbitrary
translated radii, including radii below one. Fix $|B|\ll_M H$
and $0<X\ll_M H$. If a nonexcluded observed shift contributes
to the exact CRT expansion, then $ax\mid h$ and $y\mid h-d$.
In particular $q=2axy\le2|h||h-d|\ll H^{A+1}<H^{A+2}$
for large $H$. Up to $H^{A+2}$ each translated discrepancy and
each excluded weight is bounded by one. The total weight mass
is $O_A((\log(2H))^2(\log\log(3H))^C)$ from the two generic
variables and the exceptional assignment mass. Above $H^{A+2}$
only the subtracted mean remains, after removing the excluded
points. It has dyadic weight $O(X(1+\log q)/q)$ times the
exceptional mass. The two baseline exclusions and complete
integer tent discrepancy are bounded. This proves the same
polylogarithmic bound for the complete-model statistic for all
such centers and radii, uniformly in $d$.

The absolute coefficient mass below the cutoff is $O(VH^{-\upsilon})$,
so the omitted true statistics have a power saving.
The omitted model terms do as well, since $I$ is bounded,
$\kappa_d,\mathcal L_d$ are at most fixed powers of $\log\log(3H)$,
and
$\sum_{t_j<H^{-\upsilon}}t_j(1+|\log t_j|)\ll H^{-\upsilon}\log(2H)$.
For each retained basis tent use $\log X=\log H+\log t_j$
and the identity for $\mathcal A_T$ above. The full series of
these archimedean terms represents $\mathcal A_W$ by the
weak convergence of the interpolant second derivatives.
The explicit tail bound on the basis terms also gives
uniformity as the anchor positions vary with $H$.
This proves the claimed formula with a power saving after
slightly decreasing $\eta$.

Finally, the sampled-to-complete comparison applies directly to
$W(h/H)$. Its proof bounds the absolute per-shift errors and
needs only bounded weights supported on $|h|\le MH$. The weak
derivative assumption is used for the complete-model expansion.
The fixed support and variation bounds give a uniform sup norm
for $W$. This avoids a loss from applying the sampling comparison
separately at every tent radius.

### Superpolynomial displacements

The same formula is uniform for $|d|\le H^{A_H}$, where
$J=\log(2H)$ and $A_H=(\log J)/20$, with complete-model error
$O_{M,V}(\exp(-bJ^{3/4}))$ for an absolute $b>0$.
Use the preceding small-displacement proof through $H^{5/4}$.
Above $H^{5/4}$ use the retained translated radii with the
same fixed small $\upsilon,\lambda,\varepsilon$, taking also
$\upsilon\le1/100$. On the support $|h-B|<X$ there are $O(X)$
observed shifts, with $|h|=O_M(H)$ and
$\log |h(h-d)|=O_M(J\log J)$ for $h\ne0,d$.
Use the Rankin bound from the
[centered large-displacement proof](averaged-fixed-difference.md#large-displacements)
at $\vartheta=1-\varepsilon/2$. At each shift, the weight of
the moduli above $X^{1+\varepsilon}$ is at most

$$
O\!\left(X^{-(1+\varepsilon)\vartheta}
\prod_{p\mid h(h-d)}(1+C p^{\vartheta-1})\right).
$$

The product is $\exp(O((J\log J)^\vartheta))=X^{o(1)}$ by
the split at $J\log J$ and the bound $X\ge H^{1-\upsilon}$.
Summing the observed shifts therefore costs
$X^{-\varepsilon(1-\varepsilon)/2+o(1)}$.
The exceptional-prime logarithmic budget is $O(J\log J)$, so the
zero-moment masses are still bounded by powers of $\log J$ and the
fixed positive moment masses are $\exp(o(J))$.

For the real reciprocal phase in the small-$X_0$ branch set
$A'=A_H/(1-\upsilon)+1$ and again take
$m=\max(3,\lceil6(A'+1)\rceil)$. The bound
$|d-B|\le X^{A'}$ follows from $X\ge H^{1-\upsilon}$ and
$|B|=O_M(H)$, so the same scale inequalities hold.
In particular $\log(m!)=o(J)$,
$\Lambda_m^2/\lambda_m\ll X^{-1+o(1)}$, and
$\lambda_m L_*^m\gg X^{1/4-\varepsilon}$.
The derivative-test constants are bounded independently of
$m$, and $2^m\ll J^{1/4}$ since $6\log 2/[20(1-\upsilon)]<1/4$.
The normalized real-phase sum is
therefore $O(\exp(-b_0J^{3/4}))$ for an absolute $b_0>0$.
The remaining branches save powers. For the omitted radii
use the cutoff $H^{2+A_H}$ in the exact discrepancy
bound. Its logarithm is $O(J\log J)$, so the combined weight
mass is still polylogarithmic in $H$. The dyadic coefficient
tail keeps a power saving.

For $|d|\ge H^{5/4}$ the sampled comparison adds
$O_{M,V}(H^{1+1/10}J_K^3(\log J_K)^C/K)$ under the same
condition on $K$. To see the uniformity on the support of $W$,
the midpoint $2h=d$ lies outside $|h|\le MH$ for large $H$.
The two variable shifted divisor factors have averaged bound
$O(J_K^2(\log J_K)^C)$ as in the fixed-difference comparison.
For the two fixed factors, $f(h-d)\le H^{(\log 2)/10+o(1)}$
by the factorial estimate and
$\sum_{0<|h|\le MH}f(h)\ll_M HJ(\log J)^C$.
The complete residue terms obey the same bound.
The comparison again applies to $W$ directly.
