# Goldbach correlations on short target intervals

The paper (Section "Short intervals of targets", Lemmas on the cutoff mean square and the model average)
now gives the complete proof below in theorem-lemma form, with the classical inputs (Siegel–Walfisz and
Vaughan's minor-arc bound) quoted from Davenport, *Multiplicative Number Theory*, Chapters 22 and 25.

Use the common summand cutoff from [the averaged correlation theorem](prime-correlation.md).
For an integer $X\ge 2$, let
$$
R_X(N)=\sum_{\substack{1\le a,b\le X\\a+b=N}}\Lambda(a)\Lambda(b),
\qquad T_X(N)=\max(0,\min(N-1,2X+1-N)).
$$
Here $T_X(N)$ counts the ordered pairs in the same cutoff without weights.
Write $\mathfrak S_2(N)$ for the binary Goldbach singular series with twin-prime
constant $C_2=\prod_{p>2}(1-(p-1)^{-2})$, and set
$$
\mathfrak C(d)=\prod_p\left(1+\frac{p\,\mathbf 1_{p\mid d}-1}{(p-1)^4}\right).
$$

## Short-interval theorem

For every fixed $A>0$, uniformly over integer intervals $I$ and shifts $d\in\mathbb Z$,
$$
\sum_{N\in I}R_X(N)R_X(N+d)
=\mathfrak C(d)\sum_{N\in I}T_X(N)T_X(N+d)
+O_A\!\left(\frac{X^3}{(\log X)^A}\right).
\tag{1}
$$
Only targets with both $N$ and $N+d$ in $[2,2X]$ contribute. For even $d$ the
Euler product lies between the positive constants $2\prod_{p>2}(1-(p-1)^{-4})$
and $2\prod_{p>2}(1+(p-1)^{-3})$. If the two
target intervals $I$ and $I+d$ lie in $[\eta X,(2-\eta)X]$ for fixed $0<\eta<1$,
the main term is of order $|I|X^2$ uniformly in even $d$. Thus for any fixed
$B,C>0$, on such intervals of length $|I|\ge X/(\log X)^B$ the relative error is
$O_{B,C,\eta}((\log X)^{-C})$, by taking $A=B+C$. For odd $d$ the Euler
product is zero and (1) gives the absolute error bound.

## Mean-square approximation for the cutoff convolution

Put $L=\log X$ and $P_X(N)=T_X(N)\mathfrak S_2(N)$ on $2\le N\le 2X$,
extended by zero. We prove, for every fixed $A>0$,
$$
\sum_N |R_X(N)-P_X(N)|^2\ll_A X^3 L^{-A},
\qquad \sum_N P_X(N)^2\ll X^3.
\tag{2}
$$
Take $Q=\lfloor L^D\rfloor$ with $D>A+12$. With $e(t)=e^{2\pi it}$, let
$S(\alpha)=\sum_{n\le X}\Lambda(n)e(n\alpha)$ and $V(\beta)=\sum_{n=1}^X e(n\beta)$.
The coefficient of $e(N\alpha)$ in $S^2$ is $R_X(N)$. On the circle take major
arcs $|\beta|=|\alpha-a/q|\le 2Q/X$ about reduced fractions $a/q$, with one
representative of each reduced residue class for $q\le Q$. These arcs are
disjoint for large $X$ since $Q^3=o(X)$.

On their complement, Dirichlet approximation with denominator bound
$\lfloor X/Q\rfloor$ gives $Q<q\le X/Q$ and $|\beta|\le q^{-2}$.
The Vinogradov–Vaughan bound gives
$$
\sup_{\alpha\text{ on minor arcs}} |S(\alpha)|
\ll (XQ^{-1/2}+X^{4/5})L^4.
$$
By Parseval, $\int_0^1 |S|^2\ll X L$ since $\Lambda(n)\le L$ and
$\sum_{n\le X}\Lambda(n)\ll X$. Applying Parseval again to $S^2$ restricted
to the minor arcs therefore bounds the sum of squares of those coefficients by
$O((X^3/Q+X^{13/5})L^9)$. [Vinogradov–Vaughan bound, Proposition 4.1](https://arxiv.org/html/2607.27282v2#S4.SS3)

On the major arcs, Siegel–Walfisz and partial summation give, for any fixed $K>0$,
$$
S(a/q+\beta)=\frac{\mu(q)}{\varphi(q)}V(\beta)+O_{D,K}(X L^{-K}).
\tag{3}
$$
To obtain this uniformly in $\beta$, apply the prime number theorem in reduced
residue classes to partial sums up to $t\in[\sqrt X,X]$, using
$q\le (\log t)^{D+1}$ for sufficiently large $X$. The trivial estimate suffices
for smaller $t$. Replacing the cumulative main term $t/\varphi(q)$ by
$\lfloor t\rfloor/\varphi(q)$ costs $O(1)$ and yields the discrete sum $V$
after partial summation. Summation over residue classes gives $\mu(q)$ from
their exponentials and costs at most a factor $q$ in the error. The terms supported
on prime powers with prime dividing $q$ have total weight at most $\omega(q)L$.
Partial summation costs $O(1+X|\beta|)$, and both logarithmic losses can be
absorbed by choosing a stronger initial saving. [Siegel–Walfisz and the major-arc approximation, §§4.1–4.2](https://arxiv.org/html/2607.27282v2#S4.SS1)

The total arc measure is $O(Q^3/X)$. Squaring (3) and integrating gives a
coefficient error $O_{D,K}(XQ^3 L^{-K})$ since $|S|,|V|\ll X$. The main term
separates, because all arcs have the same width, as
$$
\mathfrak S_{\le Q}(N)\int_{|\beta|\le 2Q/X}V(\beta)^2e(-N\beta)\,d\beta,
\qquad
\mathfrak S_{\le Q}(N)=\sum_{q\le Q}\frac{\mu(q)^2}{\varphi(q)^2}c_q(N),
$$
where $c_q$ is the Ramanujan sum. The integral over the entire circle equals
$T_X(N)$ by orthogonality. The extension costs $O(X/Q)$ since
$|V(\beta)|\ll\min(X,\|\beta\|^{-1})$.

For $N\ge 1$, multiplicativity and the prime values $c_p(N)=p\mathbf1_{p\mid N}-1$
give the full Ramanujan expansion of $\mathfrak S_2(N)$ by multiplying its Euler
factors. To control the tail, use $q^{1/2}>Q^{1/2}$ for $q>Q$ and the bound
$$
\sum_{q\ge1}\frac{\mu(q)^2 q^{1/2}|c_q(N)|}{\varphi(q)^2}
\ll F(N),\qquad F(N)=\prod_{p\mid N}\left(1+\frac{\sqrt p}{p-1}\right).
$$
The factors for $p\nmid N$ are bounded in product by
$\prod_p(1+\sqrt p/(p-1)^2)<\infty$. Expand $F(N)^2$ as a sum over squarefree
divisors of $N$ with multiplicative weights given at primes by
$h(p)=(1+\sqrt p/(p-1))^2-1=O(p^{-1/2})$. Counting multiples gives
$$
\sum_{1\le N\le 2X} F(N)^2\le 2X\prod_p(1+h(p)/p)\ll X.
$$
Consequently both the full and truncated series have squared norm $O(X)$,
and the squared norm of their difference is $O(X/Q)$ on $1\le N\le 2X$.
The integral extension thus costs $O(X^3/Q^2)$ in squared norm, and the
series replacement costs $O(X^3/Q)$ since $T_X\le X$. The integrated error
in (3) costs $O_{D,K}(X^3 Q^6 L^{-2K})$ on this range. Choose
$K>3D+A/2$ and add these squared-norm estimates and the minor-arc estimate
to obtain (2).

## Averaging the model on an interval

For every interval $J$ with $N,N+d\in[1,Y]$ throughout, we have
$$
\sum_{N\in J}\mathfrak S_2(N)\mathfrak S_2(N+d)
=|J|\mathfrak C(d)+O(\log^2(2Y)),
\tag{4}
$$
with an absolute constant. For odd $d$ both terms vanish by parity. For even
$d$, define $a(r)=\prod_{p\mid r}(p-2)^{-1}$ on odd squarefree $r$, and zero
otherwise. Then the series at a positive $N$ is
$2 C_2\mathbf1_{2\mid N}\sum_{r\mid N}a(r)$. In the product expansion, a pair
$(r,s)$ requires $N$ even, $N\equiv 0\pmod r$ and $N\equiv-d\pmod s$.
The congruences are compatible exactly when $(r,s)\mid d$, and in that case
one residue class modulo $2[r,s]$ contributes $|J|/(2[r,s])+O(1)$.

Only $r,s\le Y$ occur in the divisor sums. To bound the accumulated error
and extend the density to all $r,s$, put
$b(r)=a(r)\prod_{p\mid r}(1+a(p))$. The sum of $a(r)a(s)/[r,s]$ over all $s$
for a fixed $r$ is at most $b(r)/r$ times the finite constant
$\prod_{p>2}(1+a(p)/p)$, by factoring the $s$-sum at each prime. Define the
nonnegative multiplicative weight $c$ on odd squarefree integers by
$c(p)=p b(p)-1=(3p-4)/(p-2)^2$ and zero on other integers. Since
$b(r)\le r^{-1}\sum_{u\mid r}c(u)$ and $\sum_u c(u)/u<\infty$, the harmonic
sum and the reciprocal-square tail give
$$
\sum_{r\le Y} a(r)\le \sum_{r\le Y} b(r)\ll\log(2Y),\qquad
\sum_{r>Y}\frac{b(r)}r
\le\sum_{u\ge1}\frac{c(u)}{u^2}\sum_{v>Y/u}\frac1{v^2}\ll\frac1Y.
$$
Thus the congruence count errors total $O(\log^2(2Y))$, and the density tail
costs $O(|J|/Y)=O(1)$. The full density, including the factor $4C_2^2$ from
the two series, is
$$
2C_2^2\prod_{p>2}\left(1+\frac{2}{p(p-2)}+
\frac{\mathbf1_{p\mid d}}{p(p-2)^2}\right)=\mathfrak C(d).
$$
Here the indicator arises when $p$ divides both $r$ and $s$. Multiplying the
odd-prime factors by $(1-(p-1)^{-2})^2$ gives the stated Euler product.

## Passing from the model to the prime counts

Intersect $I$ with the common support of the two cutoff lengths. Apply (4)
with $Y=2X$ to every initial subinterval of that intersection. The weight
$T_X(N)T_X(N+d)$ has supremum at most $X^2$ and total variation at most
$4X^2$, since each cutoff length is bounded by $X$ and has variation $2X$.
Partial summation gives the right side of (1) for the product of the two
models, with error $O(X^2\log^2(2X))$.

Write $E_X=R_X-P_X$. The difference of products is
$$
E_X(N)R_X(N+d)+P_X(N)E_X(N+d).
$$
Cauchy–Schwarz bounds the absolute value of its interval sum by
$\|E_X\|_2(\|R_X\|_2+\|P_X\|_2)$ using global norms, since translation
preserves those norms. Equation (2) with exponent $2A$ bounds this by
$O_A(X^3 L^{-A})$, proving (1). The constants obtained through
Siegel–Walfisz are ineffective.
[Lean's finite Cauchy–Schwarz comparison](../../Model/FiniteCorrelation.lean)
uses the two squared-error sums over the window before enlarging to global norms.

The same mean-square estimate supplies an analytic input to the
[Lean exception bound](../../Model/GoldbachExceptions.lean). Applying (2)
with summand cutoff $2X$ gives the full von Mangoldt count on $[X,2X]$.
There $T_{2X}(N)=N-1$, so using $N\mathfrak S_2(N)$ as the center changes
the model by a term of squared norm $O(X)$. The uniform prime-power correction
is $O(\sqrt X(\log X)^3)$ by the [proper-power count bound](../../Model/GoldbachRepresentations.lean).
Thus the transfer yields the classical bound $O_A(X(\log X)^{-A})$ for genuine
Goldbach exceptions in $[X,2X]$. The mean-square estimate and the short-interval
asymptotic are analytic arguments in this note.
