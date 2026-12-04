# Averaging over gaps far beyond the shift window

Let $H,K$ be integers with $2\le H\le K/2$. Put
$\mathcal K=\{k\in[K,2K]\cap\mathbb Z:2\mid k\}$, $M=|\mathcal K|$,
and $J=\log(2K)$. The average over ordered pairs of distinct gaps is
$$
\frac1{M(M-1)}\sum_{\substack{k_1,k_2\in\mathcal K\\ k_1\ne k_2}}
 F_{k_1,k_2}(H)
 =\sum_{0<|h|<H}w(h/H)
   \bigl(\mathfrak S(\{0,h\})-1\bigr)
   +O\!\left(\frac{HJ^4(\log(2J))^C}{K}\right)
\tag{1}
$$
for an absolute $C$. In particular, uniformly for $K\ge H(\log(2H))^{4+\varepsilon}$
with fixed $\varepsilon>0$, this is
$$
-\log H+2-\gamma-\log(2\pi)+o(1).
\tag{2}
$$
The last step uses the ordinary pair-series Fejér asymptotic proved in
[GS/Main.lean](../../GS/Main.lean).

## The local average

For odd $p$, define
$$
L_p(x;k)=\frac{\mathbf1_{x\notin\{0,k\}}}{1-|\{0,k\}|/p}
\qquad(x,k\in\mathbb Z/p\mathbb Z).
$$
Each $k$ gives average one over $x$. Averaging over $k$ gives zero at $x=0$
and the same value at each $x\ne0$, because multiplication by units permutes
both the gaps and the nonzero residues. Thus
$\mathbb E_k L_p(x;k)=\frac p{p-1}\mathbf1_{x\ne0}$.
Since the local normalized correlation is
$r_p(h;k_1,k_2)=\mathbb E_xL_p(x;k_1)L_p(x-h;k_2)$, two independent uniform
residues give
$$
\mathbb E_{k_1,k_2}r_p(h;k_1,k_2)
 = \frac{1-|\{0,h\}|/p}{(1-1/p)^2}.
$$
At $p=2$ both even gaps give singleton supports, so the local correlation is
already this pair factor.

## Separate the generic product

For $p\ge5$, factor out $b_p^\star=p(p-4)/(p-2)^2$. Let
$\lambda_p=r_p/b_p^\star-1$ and $E=\{0,k_1-k_2,k_1,-k_2\}$, counting the four
labels with multiplicity if necessary. With $a,b$ the two local sizes and
$m$ their overlap, the no-overlap factor is
$b_p(a,b)=1-ab/((p-a)(p-b))\ge b_p^\star$ and
$r_p=b_p(a,b)+pm/((p-a)(p-b))$. Thus $\lambda_p\ge0$ and
$$
p\lambda_p\le
  \frac{C_0}{p}\mathbf1_{p\mid k_1k_2}+
  \frac p{p-4}\sum_{c\in E}\mathbf1_{p\mid h-c}.
\tag{3}
$$
The first term follows by comparing $b_p(a,b)$ with $b_p^\star$, which are equal
unless at least one local support is a singleton. For the second, each distinct
element of the intersection comes from at least one pair of labels. Also
$\lambda_p\le 2/p+O(p^{-2})$ for all residues, since $m\le2$.

Fix $0<|h|<H$ and cut the Euler expansion at primes $p\le Y=4K$.
For a pair of distinct gaps with $h\notin E$, the factors above $Y$ are
exactly $b_p^\star$, as every root difference is nonzero and of absolute
value less than $Y$. The observed series is therefore the constant
$\prod_{p\ge5} b_p^\star$ times $r_2r_3\prod_{5\le p\le Y}(1+\lambda_p)$.
Use $\lambda_q=\prod_{p\mid q}\lambda_p$ to expand the finite product over
squarefree $q$, leaving $r_2r_3$ outside.

## The sampled and complete residue means

For $q\le K$ compare the sampled mean of $r_2r_3\lambda_q$ on all pairs with its
complete residue mean modulo $3q$. Writing $k=2j$ gives an interval of $M$
consecutive integers in $j$. Because $3q$ is odd, each class of $k$ has
frequency $1/(3q)+O(1/M)$. On a pair of classes, the discrepancy of the product
frequencies is $O(q/K)$ times the complete frequency. The function being
averaged is nonnegative. Its complete mean factors by CRT, with $r_2r_3$
contributing a bounded factor.

For $p\nmid h$, the three possible matching equations in the two gap
residues each hold with probability $1/p$. The baseline term in (3) has
probability at most $2/p$. Hence
$p\,\mathbb E\lambda_p\le 3/p+O(p^{-2})$ when $p\nmid h$.
For $p\mid h$ add $p/(p-4)$ for the deterministic matching label.
Let $v(n)=\prod_{p\mid n,\,p\ge5}(1+p/(p-4))$ for positive $n$.
Then
$$
\sum_q q\,\mathbb E\lambda_q
 =\prod_{5\le p\le Y}(1+p\,\mathbb E\lambda_p)
 \ll J^3v(|h|).
\tag{4}
$$
This bounds both the total comparison error for $q\le K$ and the complete
mean tail $q>K$ after division by $K$. By the local average computed above,
extending the complete Euler product from $Y$ to infinity gives
$\mathfrak S(\{0,h\})$. The normalized factors above $Y$ differ from one by
$O(p^{-2})$ in complete mean, so the extension costs $O(J^2/K)$ at the shift.

There are $O(M)$ excluded pairs at fixed $h$. The conditions $k_1=h$ and
$k_2=-h$ cannot occur here, and each of $k_1=k_2$ and $k_1-k_2=h$ leaves one
free gap. Remove these pairs after the residue comparison for $q\le K$.
Even on excluded pairs the finite product extends using residue overlaps, and
$\sum_q\lambda_q\ll J^2$ by $\lambda_p\le 2/p+O(p^{-2})$. Thus their
removal costs $O(J^2/K)$.

## An observed first moment

On an unexcluded pair, use (3) and Bernoulli's inequality:
$$
\sum_q q\lambda_q
 \ll (\log(2J))^{C_1}
 v(|h|)\,v(|h-k_1|)\,v(|h+k_2|)\,v(|h-k_1+k_2|).
\tag{5}
$$
Indeed the first product has factors $1+C_0/p$ only at primes dividing
$k_1k_2$. For any nonzero $n$ of size at most $O(K^2)$,
$\prod_{p\mid n}(1+C_0/p)\ll(\log(2J))^{C_1}$.
Below $J$ use the prime harmonic estimate. Above $J$, there are
$O(J/\log J)$ prime divisors of $n$, each with contribution $O(1/J)$.

The same argument and $1+p/(p-4)=2+O(1/p)$ show that
$v(n)\ll(\log(2J))^{C_2}\tau(n)$ for nonzero $n\le 3K$.
For the three variable factors in (5), put $s=h-k_1$ and $t=h+k_2$.
The arguments are $|s|$, $|t|$, and $|s+t-h|$.
We claim the sum of the product of their divisor functions over the
unexcluded pairs is $O(K^2J^3)$ uniformly in $h$.

All three arguments are at most $3K$ and nonzero. Apply
$\tau(n)\le2\sum_{d\mid n,\ d\le\sqrt n}1$. For fixed
$d_1,d_2,d_3\le\sqrt{3K}$, the congruences are
$d_1\mid s$, $d_2\mid t$, $d_3\mid s+t-h$.
Writing $g=\gcd(d_2,d_3)$, first choose $s$ in the possible class
modulo $\operatorname{lcm}(d_1,g)$, then choose $t$ in its class modulo
$\operatorname{lcm}(d_2,d_3)$.
Both moduli are at most $3K$, so counting points in intervals of length
$O(K)$ gives at most $O(K^2\gcd(d_1,d_2,d_3)/(d_1d_2d_3))$ points.
Any incompatibility of the congruences makes the count zero.
The sum of these bounds is $O(K^2J^3)$: use
$\gcd(d_1,d_2,d_3)=\sum_{r\mid d_1,d_2,d_3}\varphi(r)$
and the convergent series $\sum_r\varphi(r)/r^3$.

By (5), the observed mean of $\sum_{q>K}\lambda_q$ is therefore
$O(K^{-1} J^3(\log(2J))^{C_3}v(|h|))$, with the bounded small-prime factor
causing only a constant loss. Add (4), the exceptional-pair error and
the normalization error from replacing $M^2$ by $M(M-1)$. The omitted
baseline $-1$ also costs $O(1/K)$ for this shift.
Finally $\sum_{1\le |h|<H}v(|h|)\ll HJ(\log(2J))^{C_2}$ by the usual full-range
divisor bound. The summation with the tent weights yields (1).

## A common gap chosen from the same interval

Now sample a single $k\in\mathcal K$ and use it for both pairs. For odd $p$ put
$$
a_p=\frac{p-2}{(p-1)^2}+\frac{p-3}{p-2},
\qquad
b_p=\frac{1}{p-1}+\frac{p-1}{p-2}.
$$
The complete local mean is $a_p$ when $p\nmid h$ and $b_p$ when $p\mid h$.
In the first case, for each $x\notin\{0,h\}$ the gap residue may be $0$
or one of the $p-3$ residues outside $\{0,x,x-h\}$. The corresponding
denominators are $(1-1/p)^2$ and $(1-2/p)^2$. In the second case, average
the surviving local factor $(1-|\{0,k\}|/p)^{-1}$ directly over $k$.
At $p=2$ the factor is again $2\mathbf1_{2\mid h}$.

Let $\rho_{\rm diag}(h)$ be the Euler product of these local means for
$h\ne0$. Then
$$
\frac1M\sum_{k\in\mathcal K}F_k(H)=
\sum_{0<|h|<H} w(h/H)(\rho_{\rm diag}(h)-1)
   +O\!\left(\frac{HJ^5(\log(2J))^C}{K}\right).
\tag{6}
$$
To see this, use the same generic factor and squarefree expansion as above,
with $k_1=k_2=k$. For fixed $0<|h|<H$ the labels in (3) are $0,0,k,-k$.
There are no excluded gap samples because $H\le K/2$.
The complete first moment is bounded by $J^2 v(|h|)^2$, since each of the two
variable matching equations occurs with probability $1/p$, and the baseline
term requires $p\mid k$. Sampling over a single interval still gives relative
error $O(q/K)$ for $q\le K$.

For the observed first moment replace the two variable weights by divisor
functions at cost a power of $\log(2J)$. The hyperbola now gives
$$
\sum_{k\in\mathcal K}\tau(|h-k|)\tau(|h+k|)
 \ll KJ^2\sum_{r\mid 2|h|}\frac{\varphi(r)}{r^2}.
$$
Indeed if $d\mid h-k$ and $e\mid h+k$, a solution requires
$\gcd(d,e)\mid 2h$. Both hyperbola divisors are at most $\sqrt{3K}$,
so the sample count is $O(K\gcd(d,e)/(de))$.
Expand the gcd by its divisor sum and keep only divisors of $2|h|$.
The sum of $\varphi(r)/r^2$ over these divisors is at most
$\sum_{r\mid 2|h|}1/r\ll(\log(2J))^{C_1}$.
Summing the resulting errors over $h$ uses
$v(|h|)^2\ll(\log(2J))^{C_2}\tau(|h|)^2$ and
$\sum_{n\le H}\tau(n)^2\le \sum_{n\le H}\tau_4(n)\ll HJ^3$.
This proves (6).

### The logarithmic polynomial

Put $A=\prod_{p\ge3}a_p$ and let $u$ be supported on odd squarefree
integers with $u(p)=b_p/a_p-1$. The Euler factor
$a_p+(b_p-a_p)/p=1$. Consequently $A\sum_d u(d)/d=1$.
At even shifts $h=2j$ one has
$\rho_{\rm diag}(h)=2A\sum_{d\mid |j|}u(d)$, and at odd shifts it is zero.
With $X=H/2$, the normalized lattice tent sum gives the exact reduction
$$
\sum_{0<|h|<H} w(h/H)(\rho_{\rm diag}(h)-1)
 =1+2A\sum_d u(d)J_0(d/X)+O(H^{-1}).
\tag{7}
$$
Here $J_0(t)=D(t,0)-1$. For each divisor, the tent mass of nonzero multiples
is $X/d+J_0(d/X)$. The identity for $A\sum_d u(d)/d$ cancels the full mean.

The Euler product
$$
E(s)=(1-2^{-1-s})^2
       \prod_{p\ge3}(1+u(p)p^{-s})(1-p^{-1-s})^2
$$
is regular at zero because $u(p)=2/p+O(p^{-2})$. Define
$E_j=E^{(j)}(0)$ for $j=0,1,2$,
$a_W=1-2\gamma-\log(2\pi)$ and
$$
B_W=\zeta''(0)+\log(2\pi)-1+
     2\gamma(1-\log(2\pi))-\gamma^2+2\gamma_1.
$$
The double-pole model expansion gives
$$
\begin{aligned}
\frac1M\sum_{k\in\mathcal K}F_k(H)
={}&1-AE_0\log^2(H/2)
 +2A(a_WE_0-E_1)\log(H/2)\\
 &+2A\bigl(E_0B_W+a_WE_1-\tfrac12E_2\bigr)+o(1)
\end{aligned}
\tag{8}
$$
uniformly for $K\ge H(\log(2H))^{5+\varepsilon}$ for fixed $\varepsilon>0$.
The error follows from (6) and the fixed Euler weight in (7).
The constant $B_W$ is the finite term of the model with Dirichlet series
$\zeta(1+s)^2$, as evaluated in
[Merdy's Proposition 3.4](https://zenodo.org/records/24741964).

## Numerical check

[check_far_gaps.py](check_far_gaps.py) checks the complete local means by exact
rational arithmetic at small primes, then evaluates the sampled and modeled
tent sums using the finite Euler product. In this test all exceptional prime
factors are included. The generic Euler products use primes through one million.

At $H=64$, with 32,768 samples per mode:

| Start of gap interval $K$ | Sampling mode | Observed mean | Complete model | Sample standard error |
| ---: | --- | ---: | ---: | ---: |
| 4,096 | Independent | −4.671660 | −4.560048 | 0.017808 |
| 4,096 | Shared | −11.719004 | −11.723990 | 0.016957 |
| 65,536 | Independent | −4.570739 | −4.560048 | 0.017353 |
| 65,536 | Shared | −11.748248 | −11.723990 | 0.016882 |

The independent mean at the smaller gap scale differs visibly from the complete
model. At the larger gap scale both deviations are less than two sample standard
errors. These comparisons use the exact tent sums of the complete local models
at $H=64$.

For the asymptotic shared-gap polynomial in $\log H$, twice the magnitude of
the quadratic coefficient simplifies to
$$
2AE_0=\tfrac12\prod_{p>2}\left(1+\frac1{p^2(p-2)}\right).
$$
Using primes through $10^7$, the polynomial coefficients in descending powers
are approximately $-0.2832304$, $-1.69486$, and $+0.2390$.

## Related averaging results

Akeno's approach to translations of one fixed Goldbach pair uses a similar
squarefree expansion and a CRT comparison with an outer modulus tail.
Kowalski's general Euler-product averaging framework also separates a
truncated residue calculation from the sampled and complete tails.
The averages here vary the gaps of the two normalized pairs at a fixed shift,
leading to the ordinary pair factor when the two gaps are sampled independently
and the local factors $a_p,b_p$ when the gap is shared.
[Akeno, Small gaps between Goldbach primes, §3.2](https://impan.pl/shop/en/publication/transaction/download/product/116619#page=27),
[Kowalski, Averages of Euler products, Proposition 2.1](https://arxiv.org/abs/0805.4682).
