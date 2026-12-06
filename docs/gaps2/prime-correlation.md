# From singular-series correlations to Goldbach representation counts

For an integer $N>0$, put $B_N(n)=\Lambda(n)\Lambda(N-n)$ on $1\le n<N$, extended by zero to $\mathbb Z$. Define
$$
R(N)=\sum_n B_N(n),\qquad
C_{N_1,N_2}(h)=\sum_n B_{N_1}(n)B_{N_2}(n+h).
$$
The correlation counts ordered representations and uses von Mangoldt weights. For each fixed $N_1,N_2$,
$$
\sum_{h\in\mathbb Z}C_{N_1,N_2}(h)=R(N_1)R(N_2).
\tag{1}
$$
This follows by the bijection $(n,h)\mapsto(n,n+h)$. For an integer $H\ge1$, let $S_{N,H}(x)=\sum_{n\in[x,x+H)} B_N(n)$ with $x\in\mathbb Z$. Then
$$
\sum_h (1-|h|/H)_+ C_{N_1,N_2}(h)=
\frac1H\sum_{x\in\mathbb Z}S_{N_1,H}(x)S_{N_2,H}(x).
\tag{2}
$$
A pair $n,m$ belongs to exactly $(H-|m-n|)_+$ of the common windows. The weighted prime correlation is therefore a product of local representation counts, and a sum of squares when $N_1=N_2$.

## The four forms and their interval

For distinct positive even integers $N_1,N_2$, set
$$
E=\{0,N_1-N_2,N_1,-N_2\}.
$$
For $h\notin-E$ the forms $n,N_1-n,n+h,N_2-n-h$ have distinct roots $0,N_1,-h,N_2-h$ over $\mathbb Q$. The positivity interval contains
$$
L(h)=\max(0,\min(N_1,N_2-h)-\max(0,-h)-1)
\tag{3}
$$
integers. The local factors give $\mathfrak S_2(N_1)\mathfrak S_2(N_2)\rho(-h)$ in the paper's orientation of $\rho$.
The interval cardinality is formalized in [GoldbachGeometry.lean](../../Model/GoldbachGeometry.lean).
An even test weight is invariant under the reflection $h\mapsto-h$.
At $h=0$ the first and third forms coincide, and at $h=N_2-N_1$ the second and fourth coincide. These shifts contribute a squared von Mangoldt factor.
At $h=-N_1$ or $h=N_2$, the length in (3) is zero.

For fixed $\varepsilon>0$ and $H\le(1-\varepsilon)\min(N_1,N_2)$, the length satisfies $L(h)\ge\varepsilon\min(N_1,N_2)-1>0$ on the tent for sufficiently large $N_i$.
The statistic whose singular-series model is the even tent formula is
$$
T(H;N_1,N_2)=\sum_{h\notin-E} w(h/H)
 \left(\frac{C_{N_1,N_2}(h)}
 {\mathfrak S_2(N_1)\mathfrak S_2(N_2)L(h)}-1\right).
\tag{4}
$$
The unnormalized model in (2) instead has effective weight $w(h/H)L(h)$.
Where the length is positive there are breaks at $0$ and $N_2-N_1$.
The [extension to weights with corners](smooth-weights.md) accommodates the continuous version of this weight.

The singular-series result determines the predicted logarithmic and constant terms of (4). To transfer both terms, the required arithmetic estimate is
$$
\sum_{h\notin-E} w(h/H)
 \frac{C_{N_1,N_2}(h)-L(h)\mathfrak S_2(N_1)\mathfrak S_2(N_2)\rho(-h)}
 {L(h)\mathfrak S_2(N_1)\mathfrak S_2(N_2)}
=o(1).
\tag{5}
$$
An error $o(\log H)$ here would transfer the leading logarithmic term when its coefficient stays bounded away from zero.
An individual relative error tending uniformly to zero gives $o(H)$ by direct summation.
Green–Tao gives a first-order error after averaging targets. Estimate (5) asks for a secondary-order error for prescribed $N_1,N_2$.

## A second rearrangement when the target varies

For any real finitely supported $f:\mathbb Z\to\mathbb R$, put
$R_f(N)=\sum_a f(a)f(N-a)$ and $C_f(h)=\sum_a f(a)f(a+h)$.
For all $d\in\mathbb Z$,
$$
\sum_N R_f(N)R_f(N+d)=\sum_h C_f(h)C_f(d-h).
\tag{6}
$$
On the left, call the first ordered pair $(a,b)$ and the second $(c,e)$.
The equality $c+e=a+b+d$ lets us substitute $h=c-a$, so $c=a+h$ and $e=b+d-h$.
Reordering the finite sums in $a,b,h$ gives the right side.
The identity holds with the common cutoff $f(n)=\mathbf 1_{[1,X]}(n)\Lambda(n)$.

## A first-order prime-counting theorem with averaged targets

For $f_X(n)=\mathbf 1_{1\le n\le X}\Lambda(n)$, define
$$
M_X(d)=\sum_N R_{f_X}(N)R_{f_X}(N+d),\qquad
G(u)=\tfrac16\sum_{j=0}^4(-1)^j\binom4j(2+u-j)_+^3.
$$
Uniformly for integers $|d|\le 2X$, the complexity-one case of Green–Tao gives
$$
M_X(d)=X^3G(d/X)
 \prod_p\left(1+\frac{p\,\mathbf 1_{p\mid d}-1}{(p-1)^4}\right)+o(X^3).
\tag{7}
$$
Here $G$ is the density of the sum of four uniform variables on $[0,1]$, evaluated at $2+u$, so $G(0)=2/3$.
For odd $d$ the factor at $2$ is zero.

Apply the theorem to $\Lambda(a)\Lambda(b)\Lambda(c)\Lambda(e)$ on $1\le a,b,c,e\le X$ with $c+e-a-b=d$.
In the parameters $a,b,c$ the forms are $a,b,c,a+b-c+d$.
Every three of the homogeneous parts are independent. For each form, partition the other three into a pair and a singleton. The form is outside the affine span of each class, so the system has complexity at most one.
The coefficients are fixed and the constant term divided by $X$ is bounded.
The number of integer points in the positivity region is $X^3G(d/X)+O(X^2)$ uniformly.
To compute the volume, replace $a,b$ by $X-a,X-b$ in the real slice. The sum of the four coordinates has prescribed value $2X+d$.
Inclusion–exclusion for the coordinate upper bounds followed by differentiation of the simplex volume yields $G$.
For the lattice error, only $O(X^2)$ unit cubes in three parameters meet the boundary planes.

For the local factor, the number of solutions modulo $p$ with all four coordinates nonzero is
$$
\frac1p\left((p-1)^4+\sum_{\nu=1}^{p-1}e(-\nu d/p)\right).
$$
The zero frequency contributes $(p-1)^4$. At each nonzero frequency each nonzero-coordinate sum is $-1$, whose fourfold product is one. Divide the count by $p^3$ and multiply by $(1-1/p)^{-4}$ to obtain the von Mangoldt local factor in (7). The Euler product converges absolutely.
The exact residue count and its normalized factor are also
formalized by partitioning the quadruples into pair-sum fibers.
[PrimeCorrelationLocal.lean](../../Model/PrimeCorrelationLocal.lean)

The same argument handles a tent in the shift $h=c-a$ by using
$w(h/H)=\int_0^1\mathbf 1_{\{|c-a|\le tH\}}\,dt$.
For each $t$ the region is convex, and the error in Green–Tao is uniform in that region. The archimedean factor becomes the weighted volume.
Removing any fixed number of collision planes costs $O(X^2(\log X)^4)$ by counting points and bounding the four weights.
The resulting averaged prime theorem has scale $X^3$. The secondary terms of the centered average need a finer error estimate.

The [short target interval theorem](short-target-correlation.md) gives the same
Euler product when the targets are restricted to a bulk interval of length
$X/(\log X)^B$. It uses a quantitative mean-square estimate for the fixed-cutoff
Goldbach convolution.

## Ordered prime representations without weights

Let $r_X(N)$ count ordered pairs of primes $a,b\le X$ with
$a+b=N$. Uniformly for integers $|d|\le2X$,

$$
\sum_N r_X(N)r_X(N+d)
=\frac{X^3}{(\log X)^4}G(d/X)
\prod_p\left(1+\frac{p\,\mathbf1_{p\mid d}-1}{(p-1)^4}\right)
+o\!\left(\frac{X^3}{(\log X)^4}\right).
$$

There are $O(\sqrt X\log X)$ proper prime powers in the
coordinate range. Fixing any one coordinate leaves at most
$X^2$ choices for the other three in the linear equation.
Removing proper prime powers from (7) therefore costs
$O(X^{5/2}(\log X)^5)$ in the weighted sum.
For a coordinate at most $X/(\log X)^6$, the same count
gives an unweighted cost $O(X^3/(\log X)^6)$ and a
weighted cost $O(X^3/(\log X)^2)$. On the remainder,
every coordinate is a prime with logarithm
$\log X+O(\log\log X)$, so the product of the four weights
is $(\log X)^4(1+O(\log\log X/\log X))$.
These estimates are uniform in $d$, and also apply to the
bounded shift weights and plane exclusions in the preceding
argument.

## Diagonal terms at secondary scale

For real finitely supported $f$, write $S_j=\sum_n f(n)^j$.
In the four-variable sum for (6), let the cross-pair diagonal consist of
quartets for which at least one of $a=c$, $a=e$, $b=c$, $b=e$ holds.
Its exact contribution is
$$
D_f(0)=2S_2^2-S_4,
\qquad
D_f(d)=4S_2C_f(d)-2\sum_n f(n)^3\bigl(f(n+d)+f(n-d)\bigr)\quad(d\ne0).
\tag{8}
$$
Each individual equality contributes $S_2C_f(d)$. The two intersections using
disjoint equalities occur only at $d=0$ and each contributes $S_2^2$.
For $d\ne0$ the four other intersections leave three coordinates equal and the
fourth shifted by $d$ or $-d$. Triple intersections require $d=0$.
At $d=0$ all the adjacent intersections, triple intersections, and the fourfold
intersection consist of the all-equal quartets. Inclusion–exclusion gives (8).

For $f=f_X$, the prime number theorem and partial summation give
$\sum_{n\le X}\Lambda(n)^2\sim X\log X$ and $\sum_{n\le X}\Lambda(n)^4=O(X(\log X)^3)$.
Thus $D_{f_X}(0)\sim 2X^2(\log X)^2$. Formula (8) keeps the exact pair correlation
$C_{f_X}(d)$ at nonzero offsets.

There is also an unconditional secondary-scale asymptotic for the diagonal
within one representation. For example, the $a=b$ contribution is
$$
I_X(d)=\sum_{\substack{1\le a,c,e\le X\\c+e=2a+d}}
         \Lambda(a)^2\Lambda(c)\Lambda(e).
$$
Put $A(u)=\operatorname{area}\{(v,w)\in[0,1]^2:0\le 2v+u-w\le1\}$.
Uniformly for integers $|d|\le 2X$,
$$
I_X(d)= X^2\log X\, A(d/X)\,
  2\mathbf 1_{2\mid d}
  \prod_{p>2}\left(1-\frac{p\mathbf1_{p\mid d}-1}{(p-1)^3}\right)
  +o(X^2\log X).
\tag{9}
$$
For the three forms $a,c,2a+d-c$, every two homogeneous parts are independent,
so the complexity-one linear-forms theorem applies. At odd $p$ the three
coefficients in the equation are units. The same nonzero Fourier frequencies as in (7)
give $(-1)^3=-1$ in the local count, giving the stated factor. At $p=2$ the only
all-nonzero residue choice exists when $d$ is even, giving normalized factor two.
The lattice count in two parameters is $X^2A(d/X)+O(X)$ uniformly by a unit-square
comparison.

For the squared factor, the terms with $a$ a proper prime power cost
$O(X^{3/2}(\log X)^5)$, even after restricting to the equation.
At a prime $a$, $\Lambda(a)^2=\log a\,\Lambda(a)$. Fix $0<\eta<1$.
The terms with $a<X^{1-\eta}$ cost $O(X^{2-\eta}(\log X)^4)$.
On the remaining range $\log a/\log X\in[1-\eta,1]$.
The three-form sum with one power of $\Lambda(a)$ is nonnegative and
$O(X^2)$ uniformly by its first-order asymptotic. The difference from replacing
$\log a$ by $\log X$ is therefore $O(\eta X^2\log X)+o(X^2\log X)$.
Letting $\eta\downarrow0$ proves (9). The $c=e$ contribution is $I_X(-d)$.

These diagonal sizes show which terms can enter a centered prime-counting
expansion. In particular, subtracting only the leading term of (7) leaves
diagonals on the same or a larger scale than order $X^2\log X$.

## Numerical check of the averaged formula

[check_prime_correlation.py](check_prime_correlation.py) evaluates the left side of (7) with a zero-padded fast Fourier transform. It checks the transform against direct convolution on a finite example. The Euler product includes all prime divisors of $d$ and omits a generic tail bounded by summing $O(p^{-4})$ over all remaining integers. For $d=0$, every omitted prime has an $O(p^{-3})$ contribution instead.

Running it at $X=10{,}000$, $40{,}000$, $160{,}000$, and $640{,}000$ tests fixed even and odd offsets as well as $d=X/2$. At $X=640{,}000$ the observed and predicted values of $M_X(d)/X^3$ are:

| $d$ | Observed | Predicted | Residual |
| ---: | ---: | ---: | ---: |
| 0 | 1.532736547 | 1.533974363 | −0.001237816 |
| 1 | 0.000082830 | 0 | +0.000082830 |
| 2 | 1.242817678 | 1.243929705 | −0.001112027 |
| 6 | 1.491514388 | 1.492715646 | −0.001201258 |
| 320,000 | 0.910619794 | 0.911605348 | −0.000985553 |

## Centered errors in a dyadic target window

```sh
python docs/gaps2/check_prime_correlation.py --centered --cutoffs 10000 40000 160000 640000
```

This mode computes both ordered logarithmic prime counts and von Mangoldt counts for even
targets in $[X,2X]$, with both summands allowed up to $2X$. It compares them to
$M(N)=N\mathfrak S_2(N)$. With $D=R_\Lambda-R_{\mathrm{prime}}$ and
$E_{\mathrm{prime}}=R_{\mathrm{prime}}-M$, the change in squared error is
$\sum_N D(N)^2+2\sum_N E_{\mathrm{prime}}(N)D(N)$.

On a target with no prime representation, the von Mangoldt count is at most
$B(N)=2Q(N)(\log N)^2$, where $Q(N)$ counts proper prime powers below $N$.
The Lean transfer charges such a target at least $(M(N)-B(N))_+^2$ in squared error.
A positive uniform margin $2C_2X-B(2X)$ gives the corresponding exception-count bound.
The checker brackets the omitted twin-prime product tail. Its exception ceilings are
numerical estimates because the convolutions and arithmetic use floating point.

## Convolution convention in the public Goldbach project

The public project's `Conjectures.Goldbach.ConvolutionBasics_aux.conv` sums
`u a * v (N - a)` over `Finset.range (N + 1)`. GeneralK's representation sums
use `Finset.Ioo 0 N`. At the two endpoints the product has a weight evaluated
at zero. Both von Mangoldt and prime-supported logarithmic weights vanish
there, so the sums coincide for every natural target, including zero.
[Upstream convolution definition](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/81c933c15be15a8ff8c0decc4e31a00ea194cf40/lean/Conjectures/Goldbach/ConvolutionBasics.lean#L3-L7)

`MS.sum_range_mangoldt_eq_goldbachMangoldtWeight` and
`MS.sum_range_primeLog_eq_goldbachPrimeWeight` are the pointwise Lean rewrites.
`MS.goldbachRange_primePowerCorrection` combines them with GeneralK's proper
prime-power count. For $N\ge 2$, it bounds the inclusive von Mangoldt convolution
minus the inclusive prime-only convolution between $0$ and
$(4/\log 2)\sqrt N(\log N)^3$.
[GeneralK proofs](../../Model/GoldbachRepresentations.lean) · [Upstream correction statement](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/81c933c15be15a8ff8c0decc4e31a00ea194cf40/lean/Conjectures/Goldbach/ProperPowerCorrection.lean#L6-L18)

### The fixed-target B22 reduction

The upstream B22 theorem fixes one target $n$ and retains ordered prime pairs
$p,q>\sqrt n$ with $|p-q|>\lfloor n^{1/4}\rfloor$. The two inverse residues
$a=[np^{-1}]_q$ and $b=[nq^{-1}]_p$ determine the weights. Each cofactor lies in
$(\lfloor n^{1/4}\rfloor,\lfloor n^{1/3}\rfloor]$ for a nonzero term, with
$ap,bq\le n$, so the active inverse moduli $p,q$ are below $n^{3/4}$.
The row at $p,a$ carries $\log p$ times the signed Möbius divisor
sum over $d\mid a$ with $d>\lfloor n^{1/16}\rfloor$. The subtraction uses the
same prime pairs on wide arcs of denominator $r\le\lfloor n^{1/3}\rfloor$
and radius $256\lfloor n^{1/3}\rfloor\lfloor\log_2(n+2)\rfloor^2/(rn)$.
The verified $O(n^{125/128})$ error controls the reduction to this difference.
The pointwise $o(n)$ estimate for the difference is the remaining analytic input.
[Upstream B22 theorem](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/81c933c15be15a8ff8c0decc4e31a00ea194cf40/lean/Conjectures/Goldbach/Type2FixedTargetReciprocalError.lean#L2549-L2572)

GeneralK's proportional-gap calculation expands its harmonic divisor weight,
separates residue classes, and completes an inverse sum over an integer
interval with a fixed squarefree modulus and unit numerator. In the
fixed-difference central range, the modulus bounds depend on which anchor is
summed. The completion takes a length bound $N\ge X/H^{o(1)}$, where $X$ is the
scale of the summed coordinate. A B22 transfer would need cancellation for the
prime-supported sum with both residue-selected
Möbius weights and the matching wide-arc integral, at the same target $n$.
[Proportional gaps](proportional.md#uniform-cancellation-outside-the-sectors) · [Fixed gap difference](averaged-fixed-difference.md)

## Source for the first-order comparison

Ben Green and Terence Tao, [Linear equations in primes](https://arxiv.org/abs/math/0606088), Theorem 1.8.
