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

The continuous intersection length of the positive ranges in the two Goldbach sums is
piecewise linear in the shift. Multiplying it by a tent gives a continuous piecewise
quadratic weight, to which this formula applies after normalizing the length.
