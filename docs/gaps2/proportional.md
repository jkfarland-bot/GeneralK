# Singular-series correlations for proportional unequal gaps

The fixed-difference regime $k_1-k_2=d\ne0$, $k_1,k_2\asymp H$, has two collision points that stay near the center of the window and two that move across it. The calculation below gives an expansion uniformly for distinct positive even $k_1,k_2\le\Theta H$. In particular, the difference can be fixed while the gaps grow proportionally to $H$.

## The expansion

Put $E=\{0,k_1-k_2,k_1,-k_2\}$, $w(t)=(1-|t|)_+$, $\theta_c=c/H$, and $w_c=w(\theta_c)$. Let $r_p(h)$ be the local factor of the normalized singular series $\rho(h)$ of the two translated pairs. For $c\in E$ define

$$
\lambda_{p,c}=(1-1/p)r_p(c),\qquad
\kappa_c=\prod_p\lambda_{p,c},\qquad
\mathcal L_c=\sum_p(\lambda_{p,c}-1)\log p\prod_{\ell\ne p}\lambda_{\ell,c}.
$$

As in the fixed-gap theorem, $r_p(c)$ counts distinct residues at a collision. The definition of $\mathcal L_c$ applies when a local factor is zero. The products and sums converge absolutely away from their finitely many special primes. Define the even function

$$
I(\theta)=w(\theta)(1-\log(2\pi))
-\frac12\left[|1+\theta|\log|1+\theta|+|1-\theta|\log|1-\theta|-2|\theta|\log|\theta|\right],
$$

with $0\log0=0$. The expansion is

$$
\boxed{\begin{aligned}
\sum_{h\notin E}w(h/H)(\rho(h)-1)
={}&-\log H\sum_{c\in E}w_c\kappa_c\\
&+\sum_{c\in E}\left[w_c+\kappa_c\bigl(I(\theta_c)-\gamma w_c\bigr)+w_c\mathcal L_c\right]
+o_\Theta(1).
\end{aligned}}
$$

The remainder tends to zero uniformly in the stated gap range. The fixed-gap formula follows by taking $\theta_c\to0$, since $(w_c-1)\log H=o(1)$ for fixed $c$. When a moving collision point has $|c|\ge H$, its logarithmic term and local correction vanish. Its term $\kappa_c I(c/H)$ can remain. For example, $I(1)=-\log2$.

## The two moving lattice identities

Write $D(T,s)=\sum_{j\in\mathbb Z}w(T(j+s))-1/T$, $D_0(T)=D(T,0)$, and $D_\theta(T)=D(T,\theta/T)$. For $b_- = |\theta-1|$, $b_+=|\theta+1|$, and $b_0=|\theta|$, set $a_-=b_-/2$, $a_+=b_+/2$, and $a_0=-b_0$. Terms with $b_i=0$ are omitted. Then

$$
D_\theta(T)=\sum_{i\in\{-,+,0\}}a_iD_0(T/b_i),\qquad
\sum_i a_i=w(\theta),\qquad \sum_i a_i b_i=1.
$$

Pair the terms indexed by $j$ and $-j$. For $v\ge0$, $w(\theta+v)+w(\theta-v)$ equals $(b_--v)_++(b_+-v)_+-2(b_0-v)_+$. The terms at $j=0$ and the subtraction of $1/T$ match by the two sums of coefficients. Consequently, with $J_0=D_0-1$,

$$
D_\theta(T)-w(\theta)=\sum_i a_i J_0(T/b_i).
$$

For $n>1$ define $U_{n,\theta}(T)=\varphi(n)^{-1}\sum_{(u,n)=1}D(T,u/n+\theta/T)$. Möbius inversion on the residue classes gives

$$
U_{n,\theta}(T)=\frac1{\varphi(n)}\sum_{d\mid n}\mu(d)D_\theta(dT/n).
$$

Summing over the classes $u\equiv0\bmod d$ combines their lattices into one with step $dT/n$ and the same displacement $\theta$. The lattice bound yields $D_\theta(T)=O(T)$ near zero. For $T>1+|\theta|$, only the translate indexed by zero can contribute, so $D_\theta(T)=w(\theta)-1/T$. Subtract $D_\theta(T/n)$ in each summand of the Möbius formula. Integrating the difference of the two dilations from $\varepsilon$ to $A$ leaves an upper endpoint integral tending to $w(\theta)\log d$ and a lower endpoint integral tending to zero. Therefore

$$
\int_0^\infty U_{n,\theta}(T)\frac{dT}{T}
=-w(\theta)\frac{\Lambda(n)}{\varphi(n)}.
$$

The domination used here is uniform for $|\theta|\le\Theta$. The difference $D_\theta(dV)-D_\theta(V)$ is $O(dV)$ when $V<1/d$, bounded when $1/d\le V\le 2+\Theta$, and $O(1/V)$ above that interval. The same bounds apply when the integral is replaced by a sum with bounded weight mass on every octave. For boundedness at all $T,s$, the two shifted differences in the periodic Bernoulli formula for $D(T,s)/T$ are each at most $1/T$ by the Lipschitz estimate. Thus $|D(T,s)|\le1$ independently of $\theta$.

## Keeping the varying primes out of the fixed modulus

Use the fixed modulus $L=6$. For $p\ge5$ let $A_p,B_p\subset\mathbb Z/p\mathbb Z$ be the sets $\{0,k_1\}$ and $\{0,k_2\}$ modulo $p$, of sizes $\alpha_p,\beta_p$. Put

$$
b_p=\frac{1-(\alpha_p+\beta_p)/p}{(1-\alpha_p/p)(1-\beta_p/p)},\qquad
\eta_p(r)=\frac{|A_p\cap(r+B_p)|}{p-\alpha_p-\beta_p}.
$$

Then $r_p(h)=b_p(1+\eta_p(h))$, and $\sum_{r\bmod p}\eta_p(r)\le4/(p-4)$. Each residue is counted once in this sum even when several collision points coincide modulo $p$. Write $\mathcal B$ for the primes $p\ge5$ dividing $k_1k_2(k_1-k_2)(k_1+k_2)$. At every $p\ge5$ outside $\mathcal B$ there are four distinct collision residues, each of weight $1/(p-4)$. The factor $C=\prod_{p\ge5}b_p$ is bounded and bounded away from zero uniformly, since $b_p=1+O(p^{-2})$ with a uniform implied constant.

Put $K(l)=r_2(l)r_3(l)$ and $v(p)=1/(p-4)$ at the generic primes. Extend $v$ multiplicatively on squarefree integers supported on those primes, and set it to zero elsewhere. Expand the extra local factors at the primes of $\mathcal B$ into a squarefree $a$ and a residue $\xi\bmod a$, with weight $W_a(\xi)=\prod_{p\mid a}\eta_p(\xi)$. At the generic primes use four pairwise coprime variables $x_c$, one per $c\in E$, and set $q=\prod_c x_c$. The local factorization gives a CRT discrepancy with modulus $Laq$ and root $R$ determined by $l\bmod L$, $\xi\bmod a$, and $c\bmod x_c$. Its weight is $C K(l)W_a(\xi)\prod_c v(x_c)$. The local mean-one identities show that the corresponding CRT densities sum to one.

Write $J=\log(2H)$ and choose $Z=\exp(100(\log J)^2)$. The following estimates are uniform in the gap range. The absolute exponent $A$ in powers of $\log J$ can change between estimates.

- The total exceptional-prime assignment mass is $O((\log J)^A)$ for some absolute $A$. The mass with $a>Z$ is $O(J^{-100}(\log J)^A)$. For the tail use Rankin with exponent $1/\log J$. Split the local sum at $p=J^2$, where $p^{1/\log J}\le e^2$ on the lower range. On the upper range, the number of primes in $\mathcal B$ is $O_\Theta(J)$, and each weighted local term is $O(J^{-2})$. This uses $\sum_{p\in\mathcal B}\log p=O_\Theta(J)$.
- Write $n v(n)=(1*g)(n)$. At a generic prime $g(p)=4/(p-4)$ and $g(p^2)=-p/(p-4)$. At a forbidden prime $g(p)=-1$ and $g(p^j)=0$ for $j\ge2$. The same Rankin argument gives $\sum_{d>Z}|g(d)|/d=O(J^{-100}(\log J)^A)$. Also $\sum_d|g(d)|/d^{2/3}=H^{o(1)}$, since $\sum_{p\in\mathcal B}p^{-2/3}=O_\Theta(J^{1/3})$ by splitting at $p=J$. The last estimate holds if one also excludes the primes of a modulus of size $H^{O(1)}$.
- On every dyadic interval, $v$ has bounded mass. The mass weighted by $3^{\omega(x)}$ is $O((\log(2X))^2)$ on $[X,2X)$. This follows from the fixed-gap convolution with $1$ or $\tau_3$, since our $v$ is bounded by the weight with no growing prime exclusions.

## Exact subtraction and tails

For each $c\in E$, take the CRT terms with $l\equiv c\bmod L$, $\xi\equiv c\bmod a$, and $x_{c'}=1$ for $c'\ne c$. For $q>1$ this is exactly the family whose residue class contains the excluded integer $c$. It cannot contain another excluded point, because no generic prime identifies two collision residues. Subtracting that point gives $D_{\theta_c}(La x_c/H)-w_c$ exactly.

The terms with $q=1$ may contain several excluded points. Count their subtraction once per point, in that point's own family. After the individual families are extracted, the difference in the coefficient of their $D$ is at most $1+|E|$. Its total is $o(1)$, by $D=O(La/H)$ for $a\le Z$ and the assignment tail for $a>Z$. Removing the excluded points from the subtracted mean contributes $\sum_c w_c$. For real $H$, the difference between $\sum_h w(h/H)$ and $H$ is $O(1/H)$.

In the remaining CRT terms $q>1$, none of the excluded points belongs to the residue class. Terms with $Laq\le H/J^4$ contribute $O(J^{-1}(\log J)^A)$, using $D=O(Laq/H)$ and the $O(J^3)$ dyadic mass of the four variables. For $Laq>Q_0=HJ^{70}$, separate the finite observed count from the mean term. The latter is $O(HQ_0^{-1}J^3(\log J)^A)$ by dyadic summation. For $La\le Q_0$ sum over $q>Q_0/(La)$ and include the factor $H/(La)$. For $La>Q_0$ use $H/(La)\le H/Q_0$ and the convergent product $\prod_{c\in E}\sum_{x_c}v(x_c)/x_c$. Majorize the observed count by multiplying its weights by $Laq/Q_0$. For each $h\notin E$, the local divisor factors then obey

$$
1+p\eta_p(h)\le\prod_{c\in E:\,p\mid h-c}\left(1+\frac p{p-4}\right).
$$

Each actual intersection of the two local sets comes from at least one of the four pairs of points giving the collision labels. Different intersections can be assigned distinct labels. The analogous bound at a generic prime is immediate. Absorbing $p=5,7$ into a constant, use $1+p/(p-4)\le18/7$. Hölder with four factors and $(18/7)^4<44$ bounds the observed tail by $O_\Theta(HJ^{43}/Q_0)$, using $\sum_{n\le X}\tau_{44}(n)\ll X(\log(2X))^{43}$. Counting a double collision with both labels is what preserves this cutoff.

Thus the remainder lies in $H/J^4<Laq\le HJ^{70}$. Its assignment tail $a>Z$ is negligible by boundedness of $D$ and the dyadic mass bounds. The anchor families have absolute $x_c$-mass $O_\Theta(1+\log H)$ at every $a$, since $D_\theta(T)-w(\theta)=-1/T$ for $T>1+\Theta$. Their assignment tails are negligible as well.

## The anchor families and sectors

Let $\mathcal E(s)=\zeta(1+s)^{-1}\sum_{n\ge1}v(n)n^{-s}$, defined by continuation of the Euler product from $\operatorname{Re}s>0$. For $J_0$, the one-pole model is

$$
\sum_x v(x)J_0(x/X)=\mathcal E(0)(-\log X+1-\gamma-\log(2\pi))-\mathcal E'(0)
 + O\left(X^{-1/3}\sum_d\frac{|g(d)|}{d^{2/3}}\right).
$$

This follows by harmonic convolution from the unweighted kernel sum $\sum_{n\ge1}J_0(n/X)/n$. For $X\ge1$ its exact expression is

$$
-\sum_{n\le X}\frac1n+\frac1X\sum_{n\le X}\{X/n\}(1-\{X/n\})-X\sum_{n>X}\frac1{n^2}.
$$

The middle term differs by $O(X^{-1/3})$ from $\int_1^\infty\{u\}(1-\{u\})\,du/u^2=2-\log(2\pi)$. Split its Riemann sum at $n/X=X^{-1/3}$ and use the derivative bound $O(t^{-2})$ above that split. For the integral, each interval $[m,m+1]$ gives $(2m+1)\log(1+1/m)-2$, and telescoping followed by Stirling gives the stated value. If $X<1$, the kernel sum is $-X\zeta(2)$, and the same error estimate applies since $1+|\log X|\ll X^{-1/3}$. This also justifies the convolution remainder for large divisors $d>X$.

Apply the moving kernel identity to each anchor family with $X=Hb_i/(La)$. The factor $a_i=O(b_i)$ makes the error $O_\Theta(H^{-1/3+o(1)}b_i^{2/3})$ uniformly even as $b_i\to0$. Write $v_{p,c}=\eta_p(c)$ for $p\in\mathcal B$. After summing over the anchored $a$, the result for $c$ is

$$
\kappa_c\left[-w_c\log H+I(\theta_c)-\gamma w_c+
w_c\left(\log L-\frac{\mathcal E'(0)}{\mathcal E(0)}+
\sum_{p\in\mathcal B}\frac{v_{p,c}}{1+v_{p,c}}\log p\right)\right].
$$

Here $C K(c)\mathcal E(0)\prod_{p\in\mathcal B}(1+v_{p,c})=\kappa_c$. Adding back the anchored $a$-tail in the main term is harmless. Its logarithms are bounded by $O_\Theta(J)$, since $\log a=O_\Theta(J)$ and the Euler logarithmic derivative is $O((\log J)^A)$. For the latter, the additional local derivative is $\log p/(p-1)$ at forbidden primes. The primes up to $J^2$ contribute $O(\log J)$ by the prime harmonic estimate with logarithmic weights, and the primes above $J^2$ contribute $O_\Theta(1/J)$ by the bound for $\sum_{p\in\mathcal B}\log p$.

For the remaining terms and a total modulus band $[Q,2Q)$, the sector of $c$ is $b=La m\le Q^{1/5}$, where $x=x_c$ and $m=q/x$. Two sectors would imply $q\le(q/x_c)(q/x_{c'})\le Q^{2/5}/(La)^2$, impossible because $Laq\ge Q$. Fix the other three variables and an assignment of $l,\xi$. The root is

$$
R/(Laq)\equiv (R_b-c)\bar x/b+c/(Laq)\pmod1,
$$

where $R_b$ is the inherited residue modulo $b$. Its reduced inverse modulus is $n=b/\gcd(R_b-c,b)$, and $m\mid n$ because a generic prime in $m$ carries a different collision point. The case $n=1$ would be an extracted anchor. Averaging over unit classes of $x\bmod b$ gives $U_{n,\theta_c}(T)$ with $T=Laq/H$.

Uniform equidistribution follows from $n v(n)=1*g(n)$. On any subinterval of $[X,2X]$, where $X\gg Q^{4/5}$, expanding the convolution and comparing harmonic sums in one reduced class modulo $b$ against their unit average costs $O(X^{-1}\sum_{d\le2X}|g(d)|)=X^{-1/3}H^{o(1)}$. After extracting $d$, the counting discrepancy per class is $O(1)$, so the harmonic discrepancy is $O(d/X)$. Summing over at most $b\le Q^{1/5}$ classes gives a power saving. The supremum and dyadic variation of $D(T,s+\theta/T)$ are $O_\Theta(1+T)$, uniformly in $s$. This follows from the periodic Bernoulli formula for $D$, using the Lipschitz bound for $B_2(\{s\})$. The polynomial losses in $J$ from variation and outer weights do not affect the power saving.

After averaging, the complete $x$-mass against $|U_{n,\theta_c}|$ is $O_\Theta(\tau(n)(1+\log n)/\varphi(n))$. Apply the three ranges for the dilation differences to $V=T/n$ and use bounded dyadic mass of $v$. Since $n$ is squarefree, $\tau(n)/\varphi(n)\le2\tau(m)/\varphi(m)$. The outer $m$-terms have $3^{\omega(m)}$ possible assignments, and their majorant contains $\prod_{p\mid m}6v(p)/(p-1)$. Its absolute $1/3$-moment and logarithmic moment converge. In particular $m>J^4$ costs $O(J^{-4/3}(\log J)^A)$ after summing the $a$-weights. For $m\le J^4$, the additional range $n>J^8$ is negligible from $\tau(n)/\varphi(n)\ll n^{-1/2}$ and the polylogarithmic mass of $a$ and $m$. Here $\log n=O((\log J)^2)$ since $a\le Z$.

On the remaining range the sector condition is automatic and $x\gg H^{1-o(1)}$ throughout the retained band. The harmonic density of $v$ restricted to $(x,b)=1$ is $\mathcal E(0)\prod_{p\mid m}(1+v(p))^{-1}$. This follows by the same convolution, with $m$ added to the forbidden primes. On a subinterval of an octave the error against logarithmic density is $X^{-1/3}H^{o(1)}$, by ordinary harmonic summation. Partial summation replaces the $x$-sum by the integral of $U_{n,\theta_c}$ against this density times $dT/T$. Extending the range below $J^{-4}$ costs $O(J^{-4})$ in the integral, from the small-$T$ bound for $D$. Above $J^{70}$, $T/n>1+\Theta$, so $U_{n,\theta_c}(T)=-1/T$ exactly and the extension costs $O(J^{-70})$. These errors remain negligible with the outer weights. The unit-average identity now gives the sector constant, uniformly for varying $n$ and $\theta_c$.

The integral has the same absolute majorant as the averaged $x$-sum, obtained by integrating the three ranges for each dilation difference in place of dyadic summation. Thus one can restore the omitted $m,n$ ranges in the limiting expression. To restore $a>Z$, use that the integral is zero unless $n$ is prime and that $m\mid n$. The only possible $m$ are $1$ and one generic prime. Their total weight after multiplying by $\Lambda(n)/\varphi(n)$ is bounded uniformly, by convergence of $\sum_p v(p)\log p/(p-1)$. The assignment tail then makes the restored contribution negligible.

Only prime $n=p$ contribute. There are three possibilities.

- If $p\mid L$, then $m=1$, all assigned exceptional-prime residues agree with $c$, and $l$ differs from $c$ only modulo $p$. Summing its local weight over the differing residues gives $p-r_p(c)$, by mean one.
- If $p\notin\mathcal B$ and $p\nmid L$, then $m=p$ and its prime is assigned to one of the other three classes. All fixed and exceptional residues match $c$. The sector contribution is $-w_c\kappa_c(3v(p)/(1+v(p)))\log p/(p-1)$.
- If $p\in\mathcal B$, then $m=1$, the residue modulo $L$ matches $c$, and $p\mid a$ is the only assigned prime whose residue differs from $c$. Define $V_p(c)=\sum_{r\ne c\bmod p}\eta_p(r)$ over distinct residues. This sector contributes $-w_c\kappa_c V_p(c)\log p/((p-1)(1+v_{p,c}))$.

For a variable exceptional prime combine the third contribution with the anchor's local coefficient $w_c\kappa_c[v_{p,c}/(1+v_{p,c})-1/(p-1)]\log p$. The identity $b_p[1+(v_{p,c}+V_p(c))/p]=1$ gives $w_c(\lambda_{p,c}-1)\log p\prod_{\ell\ne p}\lambda_{\ell,c}$. The generic-prime calculation is the same identity with $v_{p,c}=v(p)$ and $V_p(c)=3v(p)$. For $p\mid L$ the term from $\log L$ and the local logarithmic derivative combines with the first sector contribution to give the same expression, including when $r_p(c)=0$. This yields $w_c\mathcal L_c$.

## Uniform cancellation outside the sectors

The Fourier coefficients of $D(T,s)$ are $c_\nu(\tau)=\sin^2(\pi\nu\tau)/(\pi^2\nu^2\tau)$, with $\tau=1/T$ and $\nu\ne0$. Truncate at $|\nu|\le J^{80}$. Since $T\le J^{70}$, the omitted absolute mass is $O(J^{-10})$ per tuple, which is sufficient after all outer weights and bands are summed.

In each four-variable dyadic box sum over a variable $x=x_c$ of largest scale $M\gg Q^{1/4-o(1)}$, choosing a fixed tie rule. Group the boxes by that choice of $c$. Use the inverse phase above with the twist $e(\nu\theta_c\tau)$ retained in the common coefficient of each group. The sum over $\nu$ of the supremum and variation of $c_\nu(\tau)e(\nu\theta_c\tau)$ on an octave is $O_\Theta(\log(2J))$. The additional variation from the twist is $O_\Theta(|\nu|\tau_0^2)$ when $|\nu|\tau_0\le1$ and $O_\Theta(1/|\nu|)$ otherwise, where $\tau_0$ is the octave's lower endpoint. This retains the macroscopic phase with the same order of Fourier variation used for fixed gaps.

For fixed other variables, the band, a partial upper endpoint, and all sector exclusions restrict $x$ to an interval. Expand $xv(x)=\sum_{d\mid x}g(d)$ and omit $d>Z$ by the bound above. Put $x=dt$. Terms with $(d,La m)>1$ are absent by coprimality. The convolution runs over all remaining $x$, since the weight itself vanishes at a forbidden prime. Separate the residue classes of $t$ modulo $\delta=La\prod_{p\mid m,\,p\mid\nu}p$, where $\delta\le Z^2$ for sufficiently large $H$. At generic primes dividing $m$ and avoiding $\nu$, the coefficient of the inverse phase is a unit, since the fixed root there differs from $c$. In each class of $t$, translate the class parameter modulo the remaining good modulus to obtain an ordinary inverse phase with unit numerator. A length bound $N\asymp X/(d\delta)+1\gg X/Z^3$ is available on a dyadic interval of scale $X$, where $X=M$. The unnormalized terms in the inverse-sum bound are nondecreasing in length, so the same $N$ can bound all subintervals for partial summation. The factor $1/x$ contributes $O(1/X)$, and summing the classes multiplies by at most $\delta$. Thus $\delta N/X\ll 1/d$, since $d\delta\ll X$. Summing over the retained $d$'s costs $O((\log J)^A)$ times the normalized bound, because $\sum |g(d)|/d\ll(\log J)^A$. [Dartyge–Martin, Lemma 8](https://arxiv.org/abs/1802.09090)

Call a coordinate near-maximal if its dyadic scale is at least $M/Z^{20}$. Use the following cases for the three fixed factors, whose good parts omit primes dividing $\nu$.

- If at most two coordinates including $x$ are near-maximal, take $q_1$ as the largest good part and $q_2,q_3$ as the other two. If $q_1<Q^{1/20}$, then $La m\le La|\nu|Q^{3/20}<Q^{1/5}$, placing the tuple in the excluded sector of $x$. Otherwise $q_1\le2M$, $q_2,q_3\ll M/Z^{20}$, and Dartyge–Martin's bound saves $Z^{-4}$ apart from the factor $3^{\omega(q_1)}$.
- If exactly three coordinates including $x$ are near-maximal, inspect the two fixed near-maximal factors. If either has a prime $p\in[Z^{80},Y_1/Z^{80}]$, with $Y_1$ its dyadic scale, take $q_2=p$, $q_3$ as the good part of the far factor, and $q_1$ as the remaining product. Then $q_2\ll M/Z^{80}$, $q_3\ll M/Z^{20}$, and $Z^{79}\ll q_1\ll M^2/Z^{80}$. The lower bound follows since the residual part of the extracted factor is at least $Z^{80}$ before removing the primes dividing $\nu$. This gives the same saving. Otherwise both fixed near-maximal factors lack such primes.
- If all four coordinates are near-maximal, inspect the three fixed factors. If two have primes $p_i\in[Z^{80},\sqrt{Y_i}/Z^{80}]$, take $q_2,q_3$ as their good parts divided by their respective $p_i$. Put both extracted primes into $q_1$ with the third good part. Now $q_2,q_3\ll M/Z^{80}$ and $Z^{160}\le q_1\ll M^2/Z^{160}$. The same bound applies. If fewer than two have such primes, at least two fixed factors lack them.

The $Z^{-4}$ savings follow from the explicit normalized terms $(q_3/N)^{1/2}$, $(q_2/N)^{1/4}$, $3^{\omega(q_1)}q_1^{-1/8}$, and $3^{\omega(q_1)}(\sqrt{q_1}/N)^{1/4}(\log q_1)^{1/4}$. In particular the $q_2$-term in the regular boxes is $O(Z^{-17/4})$. The factor $3^{\omega(q_1)}$ costs at most $O(J^6)$ when the fixed variables are summed. The $O(J^3)$ general boxes and the remaining logarithmic factors leave $o(1)$ in these cases.

A near-maximal factor of scale $Y_1=H^{\Omega(1)}$ with no prime in $[Z^{80},\sqrt{Y_1}/Z^{80}]$ has dyadic $v$-mass $O(\log Z/J)$. It can have at most two prime factors larger than $\sqrt{Y_1}/Z^{80}$. With none, the element is $Z^{80}$-smooth and Rankin with exponent $1/(80\log Z)$ makes the mass negligible. With one, the dyadic prime mass is $O(1/J)$ after fixing the smooth part, whose weight mass is $O(\log Z)$. With two, the smooth part is at most $2Z^{160}$. One large prime has $O(\log Z)$ octaves available, each of mass $O(1/J)$, and the other lies in one octave after fixing the first and the smooth part. This gives $O((\log Z)^2/J^2)$. Lacking a prime in the wider interval of the three-coordinate case implies lacking one in this narrower interval.

The boxes with at least three near-maximal coordinates number $O(J(\log Z)^2)$, by choosing the largest dyadic index and the two indices within $O(\log Z)$ of it. Where the inverse-sum estimate is unused, two fixed coordinates have the exceptional small mass just bounded. The total per frequency and band is $O((\log Z)^4/J)$ from these boxes. All restrictions on good and bad factors are imposed on fixed factors, so they leave the interval of the summed variable intact. Summing the Fourier variation, the $O(\log J)$ bands, and the polylogarithmic assignment mass gives $o(1)$ for the part outside the four sectors.

## Extension to $k_i\le H(\log(2H))^B$

For any fixed $B\ge0$, the same expansion holds uniformly for distinct positive even $k_i\le HJ^B$. The moving parameters now satisfy $|\theta_c|\le 2J^B$. The special-prime estimate $\sum_{p\in\mathcal B}\log p=O_B(J)$ still holds. Four changes retain the uniform errors.

1. Use the total modulus range $H/J^4<Laq\le HJ^{70+B}$ and Fourier cutoff $J^{80+B}$. The observed upper-tail estimate can bound the four shifted divisor sums by their full ranges $|h-c|\ll HJ^B$, which costs a factor $J^B$ absorbed by the new upper cutoff. The lower tail, the number of dyadic bands, and the Fourier tail still satisfy the bounds used above.
2. Choose $Z=\exp((100+2B)(\log J)^2)$. The anchor-family absolute mass is $O(1+\log H+\log(2+|\theta_c|))$, using the exact tail beginning at $T>1+|\theta_c|$. The model error after multiplication by $a_i$ is $O(H^{-1/3+o(1)}b_i^{2/3})$, and $b_i\ll J^B$. For restoring the anchor's $a$-tail, $I(\theta)$ is bounded on all real $\theta$. Outside $[-2,2]$ its logarithmic expression is a second difference of $t\log t$, with $O(1/|\theta|)$ bound from its second derivative.
3. In the sectors the absolute majorant gains at most an additive $\log(2+|\theta_c|)$ alongside $1+\log n$. The dyadic variation bound for $D(T,s+\theta_c/T)$ is $O(1+T+|\theta_c|)$, which remains a power of $J$ and is absorbed by the equidistribution saving. Keep $n\le J^8$, so $T/n>1+|\theta_c|$ at the new upper endpoint. All sector integrations and their Euler recombination hold with the same coefficients.
4. Treat the assignments with two exceptional small-mass fixed factors before Fourier expansion, bounding their $D$ by one. This partition is independent of $\nu$. The primes required for the good families exceed $Z^{80}$, hence exceed the frequency cutoff, so none can be affected by the primes removed from the modulus. The directly estimated assignments still cost $O((\log J)^A/J)$ for an absolute exponent $A$ up to constants depending on $B$. In the remaining families, the combined Fourier variation is $O((1+|\theta_c|)\log(2J))$. This factor is absorbed by the $Z^{-4}$ inverse-sum saving. Increasing $Z$ in step 2 also absorbs that variation in the convolution-truncation error of the good families.

Thus the extra range changes the remainder estimates but does not change the four collision contributions in the expansion.

## A subexponential range for the turning points

Retain $J=\log(2H)$. For any fixed $B>5/4$, the same expansion
is uniform for distinct positive even gaps

$$
k_i\le H\exp\!\left(\frac{J^{1/4}}{(\log J)^B}\right).
$$

This includes every fixed range $k_i\le H\exp(J^\alpha)$ with
$0<\alpha<1/4$. To track the errors, put
$U=\log_+(\max(k_1,k_2)/H)$ and suppose $U\le J^{1/4}$.
Fix $0<\sigma<1/4$, define $S=1+U+J^\sigma$ and use
$Z=\exp(C_\sigma S)$ with a sufficiently large fixed constant.
The absolute contribution of the exceptional transition boxes determines
the endpoint.

**Outer moduli.** Keep $Q_0=HJ^{70}$ and $K=J^{80}$.
When $|c|\le 2H$, the shifted $\tau_{44}$ sum has the full-range bound
$O(HJ^{43})$. Otherwise the arguments $|h-c|$ lie in an interval of length
$2H$ at height $X\asymp |c|+H\le H\exp(O(1+U))$.
In particular $2H\ge X^{9/10}$ for sufficiently large $H$.
[Shiu's short-interval theorem](https://geodesic.mathdoc.fr/item/JRAM_1980__313_152201/)
applies to $\tau_{44}$ and gives $O(HJ^{43})$ there as well, since the prime
value of $\tau_{44}$ is $44$. The same Hölder bound therefore controls the
observed tail. The mean tail, lower cutoff and Fourier truncation are unchanged.

**Convolution and assignment tails.** The bad-prime budget still gives
$\sum_{p\in\mathcal B}\log p=O(J)$. Splitting the prime sum at $J$ gives
$\sum_{p\in\mathcal B}p^{-1+\sigma}=O_\sigma(J^\sigma)$.
At the lower end one may bound by the sum over all integers up to $J$.
At the upper end, there are $O(J/\log J)$ primes and each contributes at most
$J^{-1+\sigma}$. All the generic local terms have convergent $\sigma$-moment.
Thus both the exceptional assignment tail and the harmonic-convolution tail
at $Z$ are at most $\exp(-\sigma C_\sigma S+O_\sigma(J^\sigma))$.
Taking $C_\sigma$ sufficiently large absorbs the Fourier variation loss
$O(e^U\log(2J))$ on the branches estimated by cancellation.
The $1/3$-moment estimates remain $H^{o(1)}$.

**Sectors and their upper integral edge.** The equidistribution estimate and
density replacement still save a fixed power of $H$. The variation factor
$O(1+T+|\theta|)$ on an octave is $H^{o(1)}$. In the discrete absolute majorant,
$\log(2+|\theta|)=O(1+U)$ and $\log n\ll S+\log(2m)$ when $a\le Z$.
The range $m>J^4$ costs $O(SJ^{-4/3}(\log J)^C)$ using its
absolute $1/3$-moment and logarithmic moment. For $m\le J^4$,
the range $n>J^8$ costs $O(SJ^{-4}(\log J)^C)$ by
$\tau(n)/\varphi(n)\ll n^{-1/2}$. Since $S\ll J^{1/4}$, these
are both smaller than $J^{-1}$ times powers of $\log J$.

For a unit class $s=u/n$ with $n>1$ and $T_0\ge4n$, uniformly in the displacement,
$$
\int_{T_0}^{\infty}|D(T,s+\theta/T)|\,\frac{dT}{T}
\ll \frac n{T_0}.
$$
To prove it, note that $|j+s|\ge1/n$. When $|\theta|\le2$ there are no tent
contributions on $T>T_0$ and the bound follows from $1/T$.
If $|\theta|\ge2$ a contributing $j$ has $j+s$ of the opposite sign to
$\theta$. With $x=|j+s|$, its support in $T$ lies between
$(|\theta|-1)/x$ and $(|\theta|+1)/x$. Its integral against $dT/T$
is $O((|\theta|-1)^{-1})$. There are
$O(1+(|\theta|+1)/T_0)$ admissible $j$, and if any occur then
$|\theta|+1\ge T_0/n$. Summing the tent contributions and the $1/T$ term
proves the bound. The uniform unit average has the same bound.
Taking $T_0=J^{70}$ extends the compact-band integrals at cost
$O(J^{-62})$ per retained companion modulus before the outer weights.
The exact integrated constant is still $-w(\theta)\Lambda(n)/\varphi(n)$.

**Transition boxes.** The counting of the exceptional boxes with at least three
near-maximal coordinates is $O(J(\log Z)^2)$ per band. The bound
$O(\log Z/J)$ for one exceptional dyadic factor is still valid.
The smooth-part Rankin saving in its proof is now
$\exp(-\Omega(J/\log Z))$, and the prime-harmonic estimates for the other cases
have the same constants. As before, perform this split before the Fourier
expansion. For each assignment of the exceptional primes and each band,
the two small absolute masses thus give $O((\log Z)^4/J)$.
The total assignment mass is $O((\log J)^4)$:
for $p\le J^2$ compare $1+\sum_r\eta_p(r)\le1+4/(p-4)$
to $(1-1/p)^{-4}$ up to a convergent Euler product. The primes
of $\mathcal B$ above $J^2$ contribute a bounded product by their
logarithmic budget. The six fixed residue classes have bounded
weight, and the number of central bands is $O(\log J)$. Hence
the full absolute exceptional contribution is

$$
O\!\left(\frac{S^4}{J}(\log J)^5\right).
$$

The good boxes save $Z^{-4}$ apart from polynomial factors in $J$,
and absorb the twist with sufficiently large $C_\sigma$.
All tested prime-extraction intervals still have endpoints separated by
powers of $H$, since $Z=H^{o(1)}$.

Finally the anchor rescaling error is
$O(H^{-1/3+o(1)}\exp(O(U)))=o(1)$, and the tail of the evaluated anchor
constant is controlled by the same assignment moment. The other errors
are $O(J^{-1}(\log J)^C)$ in total. At the stated endpoint,
$J^\sigma=o(J^{1/4}/(\log J)^B)$, so the exceptional term is
$O((\log J)^{5-4B})=o(1)$. For $U\le J^\alpha$ one may choose
$\sigma<\alpha$ to recover the error $O(J^{4\alpha-1}(\log J)^C)$.

## A fixed-difference numerical check

The existing sieve in [g2.cpp](g2.cpp) computes the sum using the full local table at the small primes and an estimated tail for the generic Euler product. The following cases use $H=10^6$ and $k_1-k_2=2$. The predicted values were evaluated independently from the local factors above, using primes up to $300{,}000$ for the generic products and including all special primes exactly. These comparisons test the formula at interior, boundary, and exterior collision points. The residuals are numerical evidence for the expansion.

| $k_1$ | $k_2$ | Sieve | Expansion | Sieve minus expansion |
| ---: | ---: | ---: | ---: | ---: |
| 500,002 | 500,000 | −28.286526 | −28.249165 | −0.037361 |
| 1,000,002 | 1,000,000 | −27.761611 | −27.754300 | −0.007311 |
| 1,500,002 | 1,500,000 | −28.194921 | −28.193788 | −0.001134 |

For a superlinear-window check, take $H=300{,}000$, $k_2=3{,}783{,}460\approx H\log H$, and $k_1=k_2+2$. The sieve gives $-24.336914$ and the expansion gives $-24.325965$, with a residual of $-0.010949$. These predictions can be evaluated with [check_proportional.py](check_proportional.py).

At $H=10^6$ the same driver checks five gap geometries. In the
straddling case $(k_1,k_2)=(999{,}998,1{,}000{,}004)$ it gives
$-47.534174579$ against $-47.524781187$. For the growing
difference at $(400{,}000,1{,}200{,}000)$ the residual is
$-0.002438061$.

## Fixed-gap coefficients for slowly growing unequal gaps

For distinct positive even $k_i\le H/2$, put $K_*=\max(k_1,k_2)$.
The transition estimate in the bounded moving range gives
$O(J^{-1}(\log(2J))^C)$ for the remainder. The variation of the main terms
from replacing every $\theta_c$ by zero costs
$O((K_*/H)J(\log(2J))^C)$: the tent is Lipschitz, and
$I(\theta)-I(0)=O(|\theta|(1+|\log|\theta||))$ for $|\theta|\le1/2$.
The Euler coefficients carry at most powers of $\log(2J)$ from the
exceptional primes. Consequently the fixed-gap formula
$-\alpha\log H+\beta_{k_1,k_2}+o(1)$ holds uniformly for
$k_i\le H/J^{1+\varepsilon}$ for any fixed $\varepsilon>0$.
