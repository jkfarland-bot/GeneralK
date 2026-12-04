# Rectangular windows averaged over a shrinking range of widths

For the unequal-gap singular-series correlation, keep the labels and coefficients
from [the moving-gap expansion](proportional.md). Write
$$
S(x)=\sum_{\substack{|h|<x\\ h\notin E}}(\rho(h)-1),\qquad
\phi(y)=|y|\log|y|,\qquad
A_c=1+(1-\gamma-\log(2\pi))\kappa_c+\mathcal L_c
$$
with $\phi(0)=0$. The gaps are held fixed as the width $x$ varies in a single average.
They may vary with $H$ between evaluations.

The quantitative bounds in the moving-gap proof give remainder
$O(J^{4\alpha-1}(\log J)^C)$ when $k_i\le H\exp(J^\alpha)$,
$J=\log(2H)$ and $0<\alpha<1/4$. Indeed, the exceptional transition boxes
give this bound. The small-modulus range costs $J^{-1}$ times a power of $\log J$.
The estimate for $m>J^4$ in the sectors costs
$J^{-4/3+\alpha}$ times a power of $\log J$, the large denominator tail is smaller,
and the retained sectors and anchor approximations save a fixed power of $H$
up to factors $H^{o(1)}$. The same proof in the logarithmic gap range gives
$O(J^{-1}(\log J)^C)$.

Let $\eta=J^{-\beta}$ with $0<\beta<1-4\alpha$ in the subexponential range,
or $0<\beta<1$ for $k_i\le HJ^A$ with fixed $A$. Define
$$
B_\eta(\theta)=
\frac{(1+\eta-|\theta|)_+-(1-|\theta|)_+}{\eta}.
$$
Then the average of the rectangular statistic over $x\in[H,(1+\eta)H]$ is
$$
\begin{aligned}
\frac1{\eta H}\int_H^{(1+\eta)H}S(x)\,dx
={}&\sum_{c\in E} B_\eta(\theta_c)(A_c-\kappa_c\log H)\\
&-\sum_{c\in E}\frac{\kappa_c}{2\eta}
 \left[\phi(1+\eta-\theta_c)-\phi(1-\theta_c)
       +\phi(1+\eta+\theta_c)-\phi(1+\theta_c)\right]+o(1).
\end{aligned}
\tag{1}
$$
The error is uniform. The formula retains the finite differences at the window
boundary, where derivatives of the endpoint term need not exist.

Indeed, $xF^w(x)=\int_0^x S(t)\,dt$ by integrating each shift indicator.
Multiplying the moving-gap expansion by $x$ gives
$$
xF^w(x)=\sum_{c\in E}\left\{A_c(x-|c|)_+
-\tfrac{\kappa_c}{2}\bigl[\phi(x-c)+\phi(x+c)-2\phi(c)\bigr]\right\}
+x\,\mathrm{err}(x).
$$
Here the scale logarithm in the expansion cancels the one extracted from the
three $\phi$ terms. Subtract the expressions at the two endpoints and divide by
$\eta H$. The error is $O(J^{4\alpha-1+\beta}(\log J)^C)=o(1)$
in the subexponential range, with the analogous logarithmic bound.
The identity $|x-c|+|x+c|=2\max(x,|c|)$ gives the factor of $\log H$
after extracting $H$ from the finite differences.

For a collision which stays a fixed distance inside the scaled boundary, its
contribution is
$$
-\kappa_c\log H+1+\mathcal L_c
-\kappa_c\left(\gamma+\log(2\pi)+\tfrac12\log(1-\theta_c^2)\right)+o(1).
$$
For one which stays a fixed distance outside, only
$-\tfrac12\kappa_c\log\bigl((|\theta_c|+1)/(|\theta_c|-1)\bigr)+o(1)$ remains.
At $|c|=H$, the one-sided average in (1) includes the endpoint term
$-\tfrac12\kappa_c\log\eta$. It comes from
$\phi(\eta)/\eta=\log\eta$.

For fixed gaps, all four collisions eventually lie strictly inside. This gives
a logarithmic-width average of the sharp cutoff with constant
$\sum_c[1+\mathcal L_c-\kappa_c(\gamma+\log(2\pi))]$.

At the logarithmically trimmed boundary
$k_i\le H\exp(J^{1/4}/(\log J)^B)$, with fixed $B>5/4$,
the unequal-gap proof gives a remaining error
$O((\log J)^{5-4B})$ from the exceptional boxes, with all
other errors smaller by a fixed power of $J$.
Formula (1) therefore also holds there with
$\eta=(\log J)^{-\beta}$ for $0<\beta<4B-5$.

## Power-shrinking width for distant gaps with a prescribed difference

Sample even $k\in[K,2K]$ with gaps $k+d,k$. Fix $A>1$ and let
$0<|d|\le H^A$ be even. Write $\eta_A>0$ for an exponent
in the [complete-model tent expansion](averaged-fixed-difference.md).
Take $\tau=H^{-\beta}$ with $0<\beta<\eta_A$ and
$K\ge2((1+\tau)H+|d|)$, keeping the same $d,K$ over the interval of widths.
Then

$$
\begin{aligned}
\mathbb E_k\frac1{\tau H}\int_H^{(1+\tau)H}S_{k+d,k}(x)\,dx
={}&\sum_{c=0,d} B_\tau(c/H)
  (A_d-\kappa_d\log H) \\
&-\frac{\kappa_d}{2\tau}\sum_{c=0,d}
  \left[\phi(1+\tau-c/H)-\phi(1-c/H)
       +\phi(1+\tau+c/H)-\phi(1+c/H)\right]\\
&+O_A\!\left(H^{-\eta_A+\beta}
         +\frac{H J_K^5(\log J_K)^C}{K}\right),
\qquad J_K=\log(2K).
\end{aligned}
$$

Here $A_d=1+(1-\gamma-\log(2\pi))\kappa_d+\mathcal L_d$ and both
anchors have the coefficient $\kappa_d$ from the prescribed-difference model.
The bound for the sample comparison follows by applying the absolute
per-shift estimates in that model directly to the averaged rectangular
indicator. Its absolute value is at most one and its support lies in
$|h|\le(1+\tau)H$. After this replacement, apply the tent identity to the
complete model. The difference of the two complete-model errors costs
$O_A(H^{-\eta_A}/\tau)$.

The moving anchor also has a transition on the scale of the width interval.
Put $\xi=(|d|-H)/(\tau H)$ and keep $\xi$ in a bounded interval. Its
contribution is

$$
\begin{aligned}
&\bigl((1-\xi)_+-(-\xi)_+\bigr)(A_d-\kappa_d\log H)\\
&\quad-\frac{\kappa_d}{2}
  \left[(|1-\xi|-|\xi|)\log\tau
  +\phi(1-\xi)-\phi(\xi)+1+\log2\right]+O(\kappa_d\tau).
\end{aligned}
$$

This uses the exact identity
$\phi(\tau v)=\tau|v|\log\tau+\tau\phi(v)$ in the finite difference
near zero and Taylor's formula in the one near two. At $|d|=H$ the moving
anchor contributes $A_d-\kappa_d\log H
-\frac12\kappa_d(\log\tau+1+\log2)+O(\kappa_d\tau)$.
The zero anchor contributes $A_d-\kappa_d\log H-\kappa_d+O(\kappa_d\tau)$.

The same finite-difference formula holds throughout the
superpolynomial range in the prescribed-difference theorem if
$\tau=\exp(-(\log(2H))^{2/3})$. Dividing the stretched-exponential
complete-model remainder by this width leaves a remainder of
the same stretched-exponential order with a smaller constant
in the exponent. The direct sampling estimate for the averaged
indicator remains the one in the prescribed-difference theorem.

## Fluctuations at individual integer widths

For each fixed pair of distinct positive even gaps, there are
infinitely many integers $H$ for which

$$
S(H+1)-S(H)\gg_{k_1,k_2}\log\log H.
$$

In particular, for every fixed $A\in\mathbb R$ the remainder
$S(H)+A\log H$ has absolute value $\gg_{k_1,k_2}\log\log H$
along a sequence of integer widths.

To construct the widths, take $L$ to be the fixed exceptional
prime product from the [unequal-gap expansion](proportional.md).
At each prime of $L$, the mean-one local identity supplies a
residue with positive local ratio. Choose a residue $l\bmod L$
having all these values. Let $P_Y$ be the product of the primes
$p\le Y$ with $p\nmid L$. Choose $m_Y$ in $[L,2L)$ with
$P_Ym_Y\equiv l\bmod L$, and set $H_Y=P_Ym_Y$.

At a generic prime the local factor is the positive baseline
$p(p-4)/(p-2)^2$ times a factor at least one. Each prime
in $P_Y$ adds the factor $1+1/(p-4)$ at the zero label.
The generic baseline product is positive. Consequently

$$
\rho(H_Y)\gg_{k_1,k_2}\prod_{\substack{p\le Y\\p\nmid L}}
\left(1+\frac1{p-4}\right)\gg_{k_1,k_2}\log Y
\gg_{k_1,k_2}\log\log H_Y.
$$

The middle estimate follows from the Mertens prime product,
since the ratio of each displayed factor to $(1-1/p)^{-1}$
is $1+O(p^{-2})$. For sufficiently large $Y$ the two shifts
$H_Y,-H_Y$ avoid every excluded collision. The difference of
the sharp sums is exactly $\rho(H_Y)+\rho(-H_Y)-2$.
Nonnegativity of the singular-series factors gives the lower
bound. Adding $A\log H$ changes the difference by $O_A(1/H)$.
