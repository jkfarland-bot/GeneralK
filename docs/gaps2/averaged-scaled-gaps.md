# Distant gaps in a fixed ratio

Fix distinct positive integers $a,b$ and sample even $k$ uniformly from
$[K,2K]$. Use the two gaps $ak,bk$ in the centered tent correlation
$F_{ak,bk}(H)$, with $2\le H\le K/2$. For every fixed $0<\beta<1/2$,

$$
\mathbb E_k F_{ak,bk}(H)
=-\kappa_{a,b}\log H+1+(1-\gamma-\log(2\pi))\kappa_{a,b}
 +\mathcal L_{a,b}
+O_{a,b,\beta}\!\left(H^{-\beta}
 +\frac{H J_K^4(\log J_K)^C}{K}\right),\qquad J_K=\log(2K),
$$

where $C$ is absolute. The factors are $\lambda_2=1$ and

$$
\lambda_p=
\begin{cases}
1,& p>2,\ p\mid ab,\\
1+\dfrac{p-1}{p(p-2)},&p>2,\ p\nmid ab,\ p\mid a-b,\\
1-\dfrac{p-1}{p(p-2)^2},&p>2,\ p\nmid ab(a-b).
\end{cases}
$$

The coefficients are

$$
\kappa_{a,b}=\prod_p\lambda_p,\qquad
\mathcal L_{a,b}=\kappa_{a,b}\sum_p \frac{\lambda_p-1}{\lambda_p}\log p .
$$

The three other collision shifts $ak,-bk,(a-b)k$ lie outside the
window. Only the common anchor at zero contributes a logarithmic term.

## Complete local factors

Let $R_p(h)$ be the average normalized local factor for the two gaps
over $k\bmod p$ for $p>2$. Multiplying $k$ and $h$ by a unit preserves
all local set sizes and is a bijection on the sampled residues.
Consequently $R_p$ takes a single value $A_p$ for nonzero $h\bmod p$.
Write $B_p=R_p(0)$. Each fixed pair of local sets has mean one over
$h\bmod p$, so $A_p=(p-B_p)/(p-1)$.

At $h=0$, the two sets are $\{0,ak\}$ and $\{0,bk\}$.
If $p\mid ab$, at least one set is the singleton $\{0\}$ and the
ratio is always $p/(p-1)$. Otherwise, at $k=0$ both are singletons,
and the ratio is again $p/(p-1)$. For $k\ne0$, the two sets have
size two. When $p\mid a-b$ they coincide and the ratio is $p/(p-2)$.
When $p\nmid a-b$ their union has size three and the ratio is
$p(p-3)/(p-2)^2$. These averages give $B_p=\lambda_p/(1-1/p)$
with the three factors above. At $2$ the even-gap condition yields
$R_2(h)=2\mathbf 1_{2\mid h}$.

The numbers $A_p,B_p$ are positive, including $p=3$ in the third
case, where $B_3=1/2$ and $A_3=5/4$. Define $v(p)=B_p/A_p-1$
at odd primes and $v(2)=0$, and extend $v$ multiplicatively on
squarefree integers, with zero value on nonsquarefree integers.
The $p=3$ factor can have $v(3)=-3/5$. This single signed
coefficient is allowed in the absolute convergence estimates.
At generic primes $v(p)=1/p+O(p^{-2})$, so
$A_*=\prod_{p>2}A_p$ converges absolutely and is positive. For
$h=2j\ne0$, the complete product is
$2 A_*\sum_{d\mid j}v(d)$. It vanishes at odd shifts.

## One-pole evaluation

Put $J_0(T)=D(T,0)-1=\sum_{j\ne0}w(Tj)-1/T$ and let
$E(s)=(1-2^{-1-s})\prod_{p>2}(1-p^{-1-s})(1+v(p)p^{-s})$.
The normalized complete-product tent sum becomes

$$
1+2A_*\sum_{d\ge1}v(d)J_0(2d/H)+O(H^{-1}).
$$

The observed terms are finite in $d$ and the mean terms are
absolutely summable. The mean contribution is $H A_*\sum_d v(d)/d=H$,
by $A_p(1+v(p)/p)=1$. The integer tent sum over $h\ne0$ is
$H-1+O(H^{-1})$. The convolution
$v(n)=\sum_{rm=n}g(r)/(rm)$, with
$\sum_r g(r)/r^{1+s}=E(s)$, satisfies
$\sum_r|g(r)|/r^{1-\beta}<\infty$ for $\beta<1/2$. At generic
primes $g(p)=p v(p)-1=O(1/p)$ and $g(p^2)=-p v(p)=O(1)$.
The exceptional primes and $2$ contribute only finite local
polynomials.

The scalar one-pole formula with its square-root remainder
gives, after convolving and putting $X=H/2$,

$$
\sum_d v(d)J_0(d/X)
=-E(0)\log X+(1-\gamma-\log(2\pi))E(0)-E'(0)+O_{a,b,\beta}(X^{-\beta}).
$$

Here the unweighted remainder at scale $Y$ is
$O_\beta(Y^{-\beta})$ for all $Y>0$, using the square-root estimate
for $Y\ge1$ and the logarithmic bound for small $Y$.
[OnePoleRate.lean](../../Model/OnePoleRate.lean)

The local identities give $2A_*E(0)=\kappa_{a,b}$. The derivative
at $2$ cancels the $\log 2$ from changing scale. Each odd prime
contributes the multiple of $\log p$ given by

$$
\frac{v(p)}{1+v(p)}-\frac{1}{p-1}
=\frac{\lambda_p-1}{\lambda_p},\qquad
\lambda_p=\frac{(p-1)(1+v(p))}{p+v(p)}.
$$

This evaluates the complete-model remainder and the constant.

## Sampling over a finite interval

At $p\ge5$ divide the original local factor by
$b_p^*=p(p-4)/(p-2)^2$ and write the quotient as $1+\xi_p$.
The local first-moment estimate gives $\xi_p\ge0$ and

$$
p\xi_p\ll \frac{\mathbf1_{p\mid abk}}{p}
 +\frac p{p-4}\sum_{c\in\{0,a,-b,a-b\}}\mathbf1_{p\mid h-ck},
$$

where the sum counts the four labels with multiplicity. For the
observed product all contributions have $p\ll_{a,b} K$.
For any squarefree modulus $q\le K$, the odd residue sample
modulo $3q$ differs from the complete sample by relative
$O(q/K)$, with the factor at $3$ included in the average.
Put $f(n)=\prod_{p\mid n,\ p\ge5}(1+p/(p-4))$ for $n\ne0$.
Except for finitely many slope primes, each of the three
variable congruences has probability $1/p$ at a complete
residue sample. The complete first moment is
$O_{a,b}(J_K^3 f(h))$, by multiplying the local estimates.
This controls the CRT error below $K$ and the complete tail.

For the observed tail, the first moment of the Euler expansion
is bounded by

$$
(\log J_K)^C f(h) f(h-ak) f(h+bk) f(h-(a-b)k).
$$

The internal-collapse factors contribute only a fixed power of
$\log J_K$, since the product of the internal arguments has
size $O_{a,b}(K^2)$. All arguments in the three variable factors
are nonzero and $O_{a,b}(K)$. The elementary bound
$f(n)\ll \tau(|n|)(\log J_K)^C$ allows Hölder with three
factors. Each argument runs injectively through an interval
as $k$ varies, up to a constant from its sign. On each one,
$\tau(n)^3\le\tau_8(n)$ and
$\sum_{n\le CK}\tau_8(n)\ll_C KJ_K^7$. For the inequality,
at a prime power $p^e$ encode a triple of divisor exponents
by the counts of the eight subsets of $\{1,2,3\}$ below
each of the $e$ levels. The counts determine the exponents
and form a weak composition of $e$ into eight parts.

The elementary observed-tail bound thus costs
$O_{a,b}(f(h)J_K^7(\log J_K)^C/K)$ per shift.
Summing the fixed factor uses
$\sum_{0<|h|<H}f(h)\ll HJ_K(\log J_K)^C$.
Beyond the observed prime cutoff the complete local factors
on these nonzero shifts differ relatively from $b_p^*$ by
$O_{a,b}(p^{-2})$. Their omitted product changes the sum
by $O_{a,b}(H(\log J_K)^C/K)$, using the bound
$O_{a,b}((\log J_K)^C)$ for the complete factor on each
shift. These estimates give the sample comparison with
$J_K^8$ in place of $J_K^4$ by elementary means.

For the stated bound, apply Henriot's discriminant-uniform
upper bound to the three variable divisor factors. Divide each
form $h-ck$ by its content, which is at most $|c|$.
By submultiplicativity of $\tau$, removing the content costs
at most a factor $\tau(|c|)$ up to a constant depending on $c$.
The resulting primitive linear forms are pairwise coprime
as polynomials since $h\ne0$ and $a,-b,a-b$ are distinct.
Their product has coefficient norm $O_{a,b}(K^3)$, so the
length condition holds with $x=y=K$ and any fixed
$\delta<1/3$ in that theorem. Including or excluding the
interval endpoints costs $K^{o(1)}$. One may upper-bound
the even sample by the sum over all $k$ in the interval.

Outside the primes dividing the leading coefficients and
the discriminant, the local factor for the triple of divisor
functions in Corollary 2 is
$(1-3/p)(1+2/p)^3=1+3/p+O(p^{-2})$.
The discriminant primes divide $C_{a,b}|h|$ for a fixed
nonzero integer $C_{a,b}$. Their factor in the discriminant
bound has size $1+O(1/p)$, since a nonzero valuation in a
primitive linear factor confines $k$ to one class modulo $p$.
The discriminant factor is therefore $O_{a,b}((\log J_K)^C)$.
This gives $O_{a,b}(J_K^3(\log J_K)^C)$ for the mean of the
three variable divisor factors and the $J_K^4$ error after
summing $f(h)$. [Henriot, Theorem 5 and Corollary 2](https://arxiv.org/pdf/1102.1643#page=7)

## Numerical checks

[check_scaled_gaps.py](check_scaled_gaps.py) enumerates the local
means in rational arithmetic at the first six odd primes. For
$(a,b)=(1,2)$ and $H=250{,}000$ the complete model is $-3.626817008$,
with expansion $-3.626894121$ and residual $+0.000077114$.
For $(a,b)=(1,4)$, $H=64$ and $K=65{,}536$, the mean over
32,768 sampled gaps is $-6.722565128$, with standard error
$0.011477615$, against the complete-model value $-6.717971543$.
