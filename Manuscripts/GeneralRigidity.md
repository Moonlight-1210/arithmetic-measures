# Arithmetic moment bodies and extremal Frobenius distributions

**Research manuscript, 15 December 2026.** This is a companion to *Quantitative rigidity at the Schur–Siegel–Smyth trace minimum*. Numbers in parentheses refer to that paper. The arguments in this manuscript are candidates for independent review. There is no claim of peer review or priority.

## 1. A rigidity alternative

Fix a closed interval $J=[a,b]$ of length greater than four. Write $\mathcal A(J)$ for its arithmetic probability measures, defined by $\int\log|P|\,d\mu\ge0$ for every nonzero integer polynomial $P$. Write $I$ for logarithmic energy with positive logarithm sign. The [theorems of A. Smith, 1.5, 5.7 and 5.11](https://arxiv.org/pdf/2111.12660) identify this class with the limits of conjugate distributions, give $I(\mu)\ge0$ and supply the finite auxiliary inequalities used below. The class is convex, compact for weak convergence by upper semicontinuity of the logarithmic integrals, and nonempty because the equilibrium probability of $J$ has positive minimum potential.

Suppose $F:J\to\mathbb R$ has derivative equal on $J$ to a real rational function $R$ without poles there. Put
$$
 \lambda_F=\min_{\mu\in\mathcal A(J)}\int F\,d\mu .
$$

**Theorem A (proposed).** Unless the following exact identity holds for a finite list of nonconstant integer polynomials without roots in $J$ and positive $b_i$,
$$
 F(x)=\lambda_F+\sum_i b_i\log|P_i(x)|\qquad(x\in J),                 \tag{A}
$$
the minimizer is unique and has energy zero. Moreover, for every $\mu\in\mathcal A(J)$ with $\int F\,d\mu\le\lambda_F+\delta$,
$$
 I(\mu)\ll_{J,F}\frac{1}{\log\log(1/\delta)},\qquad
 W_1(\mu,\mu_F)\ll_{J,F}\frac{1}{\sqrt{\log\log(1/\delta)}}
 \quad(\delta\downarrow0).                                          \tag{B}
$$
The empty list is allowed in (A). The implication is one-way. A field in (A) can also have a unique minimizer.

**Corollary B.** Every nonconstant rational function without poles on $J$ satisfies (B) at both extrema. For each $m\ge1$ the body
$$
 \left\{\left(\int x^j\,d\mu\right)_{j=1}^m:\mu\in\mathcal A(J)\right\}
$$
has nonempty interior and is strictly convex. Every boundary point is represented by exactly one arithmetic probability measure, which has energy zero.

Indeed, the derivative of a rational function has residue zero at every pole. The derivative of a nonempty sum in (A) has at least one pole, with strictly positive residue. Equality on $J$ implies identity of the rational derivatives, which is impossible. Apply the same argument to the negative objective. Every nonzero support direction of the moment body is a nonconstant polynomial. Consequently each supporting hyperplane meets the body in just one point, with a unique representing measure. There are distinct arithmetic measures, for example the equilibrium measures of two different subintervals of length greater than four. If the body lay in a proper affine subspace some nonconstant polynomial objective would be constant on all the measures. This proves the assertion on dimension as well as strict convexity.

## 2. Regularization on an interval

Smith's duality gives $F_n=\lambda_n+\sum_P a_{n,P}\log|P|\le F$ on $J$, with $\lambda_n\to\lambda_F$. Normalize exactly as in (1). The arcsine probability on $J$ has minimum potential $\log((b-a)/4)>0$ and yields (3) with a constant depending only on $F,J$. Since $J$ is compact all statements about the energy and the slack (4) continue to hold.

Here is the counterpart of (6). For a point $x$ choose an ordering $A,B$ of the endpoints such that
$$
 x=\phi(s),\qquad \phi(u)=\frac{A+B u^2}{1+u^2},\qquad 0\le s\le1 .
$$
This can be done by choosing $A$ to be the closer endpoint. Average at $\phi(s+t)$ with the Cauchy law $p_y(t)\,dt$ in (7), $0<y\le 1$. On $|t|\le1$ Taylor's formula for $F\circ\phi$ gives a linear term integrating to zero and a bounded quadratic remainder. The complement has probability $O(y)$ and $F$ is bounded. Thus the average of $F_n$ is at most $F(x)+O(y)$ uniformly.

For a single root $\alpha\ne B$ the numerator of $\phi(u)-\alpha$ is $(B-\alpha)(u^2-r^2)$, where $r^2=(\alpha-A)/(B-\alpha)$. The two linear factors and (7) give an average logarithm of the absolute numerator at least
$$
 \log\max\{y^2|B-\alpha|,(1+s^2)|x-\alpha|\}.
$$
For $\alpha=B$ this holds directly, since the numerator is constant. The average logarithm of $1+(s+t)^2$ is $\log(s^2+(1+y)^2)\le\log(1+s^2)+2y$. If $|x-\alpha|<y^2/2$, then $|B-\alpha|\ge(b-a)/2-1/2>1$, while $1+s^2\le2$. Hence the averaged log distance is at least
$$
 \log\max(y^2/2,|x-\alpha|)-2y .
$$
Integrating over roots with their weights costs $O(y)$ by (3). Taking $y=\sqrt 2\,v$ gives
$$
 \lambda_n+\sum_P a_{n,P}\left(\log\ell_P+
   \sum_{P(\alpha)=0}\log\max(v^2,|x-\alpha|)\right)
 \le F(x)+O(v),\qquad 0<v\le1/\sqrt 2.                              \tag{C}
$$
All uses of (8) in Sections 4–5 are within that range, since their largest smoothing parameter is $e^{-1}$.

## 3. The only possible cancellation

Use $n$ and $s$ as in the trace manuscript, and retain the family $A_s$. Let
$$
 \rho=\sum_{P\in A_s}a_{n,P}\sum_{P(\alpha)=0}\delta_\alpha,\qquad
 g(z)=R(z)-\mathcal C\rho(z),\qquad
 \mathcal C\rho(z)=\int\frac{d\rho(w)}{z-w}.
$$
This $g$ is the derivative of $F-\lambda_n-\sum_{A_s}a_{n,P}\log|P|$ on the real line in $J$ away from its poles. The following argument allows **arbitrary subfamilies** of each finite dual.

**Lemma.** If (A) fails, there is a fixed bounded region away from the poles of $R$ and constants $c,\eta>0$ such that for every sufficiently large $n$ and every subfamily, $|g|\ge c$ on a subset of this region of planar area at least $\eta$.

Suppose it fails. Exhaust the complement of the poles by compact sets and take successively $c,\eta\to0$. This gives a sequence of subfamilies with $n\to\infty$ and $g\to0$ locally in measure off the poles. Their root measures have bounded mass and uniformly bounded $\int\log^+|z|\,d\rho$, by (3), hence are tight. Pass to a weak limit $\rho_0$. The Cauchy transforms converge in $L^1_{\rm loc}$: truncate the kernel continuously at distance $h$ from its singularity, use weak convergence and dominated convergence on bounded sets, and bound the removed $L^1$ integral by $O(h)$ times the total mass. Therefore $\mathcal C\rho_0=R$ almost everywhere off the poles. The Cauchy transform is locally integrable even at a pole, so all poles of $R$ are simple. On each open set where $R$ is holomorphic, the distributional identity $\partial_{\bar z}\mathcal C\rho_0=\pi\rho_0$ proves that $\rho_0$ vanishes. This identity follows by testing the locally integrable kernel against a smooth compactly supported function and using the Cauchy integral formula on a punctured disk before letting the puncture shrink. Thus $\rho_0$ is supported on the finitely many poles, and $R$ is its Cauchy transform, with no additional polynomial part.

We now verify the arithmetic restriction on these atoms. Along a further subsequence assume that every retained coefficient, set to zero when absent, has a limit $b_P$. For any $u>0$ only finitely many polynomials can ever carry weight at least $u$, by (3) and the integer coefficient bound $|\operatorname{coeff}_j(P)|\le 2^{d_P} M(P)$. Remove all these polynomials. The remaining root measures converge to $\nu_u$ obtained by subtracting their limiting point masses from $\rho_0$. We claim that for any $z$,
$$
 \nu_u(\{z\})^2\le C u.                                              \tag{D}
$$
For $T>0$ consider the continuous bounded kernel
$$
 k_T(v,w)=\max\{-T,\log|v-w|-\log^+|v|-\log^+|w|\}.
$$
The resultant and discriminant calculation of (9), now with the diagonal fixed at $-T$, yields for each remaining measure $\nu$
$$
 \iint k_T\,d\nu\,d\nu \ \ge\
 -2\|\nu\|\sum_{\rm remaining}a_{n,P}\log M(P)
 -T\sum_{\rm remaining} a_{n,P}^2 d_P
 \ \ge -C-C T u .
$$
In the diagonal block the correction beyond the discriminant is $2\log M(P)\ge0$. The off-diagonal blocks use the nonzero integer resultant. Take the weak limit, then use $k_T\le\log2$ and the value $-T$ at $(z,z)$, and let $T\to\infty$. This proves (D).

Every positive $b_P$ contributes all the roots of $P$ to the finite support of $\rho_0$. Distinct irreducibles share no roots, hence there are only finitely many such $P$. By (D) and $u\downarrow0$ their contributions account for the entire limit. Thus
$$
 R=\sum_{b_P>0} b_P P'/P .
$$
No listed polynomial has a root in $J$. By (4) evaluated at any fixed optimizer, every such polynomial has zero logarithmic integral there. Integrate the rational identity on the connected interval $J$ and determine its additive constant by integrating against the optimizer. This gives (A), a contradiction. This also handles the case where $R$ has no poles. The lemma follows.

## 4. Completion of the proof

Let $D_s$ be the total degree retained. In (18), factor $g$ as a quotient of polynomials with a scalar leading constant, keeping denominator factors for $R$ and the conjugate roots, even when canceled. The numerator and denominator degrees are at most $D_s+O_F(1)$. Use the region of the lemma. The integral there of $(\log^+|w|-\log|z-w|)_+$ is bounded uniformly in $w$ by local integrability and boundedness of the region. Thus one can select a point $z$ with $|g(z)|\ge c$ and the sum of these quantities for the denominator roots at most $C(D_s+1)$. For every numerator root $\beta$, $\log |z-\beta|\le\log^+|\beta|+O(1)$. Subtract $\log|g(z)|$ from $\int\log|g|\,d\tau$ as in (17). The scalar leading constant cancels. This gives the same lower bound $-O(D_s+1)$ as before. The positive part is controlled by boundedness of $R$ on $J$, the total residue bound and (17). This proves (18) without a monicity assumption.

There are $O_{F}(D_s+1)$ monotonicity intervals after cutting at the real poles and the solutions of $g(x)=\pm e^{-s/4}$. An identically constant $g$ equal to either threshold is excluded by the lemma for large $s$. All estimates in Sections 4–6 now apply, including the dyadic sum and the level-set covering. If necessary choose $n$ large enough for both the lemma and (4). This proves the energy bound, uniqueness by strict concavity, and the Wasserstein estimate by the compact version of Section 7. This proves Theorem A.

There is also a transfer to empirical conjugate sets in $J$. Use the law of $\phi(s+t)$ from Section 2, separately at each root. Since $\phi$ is uniformly Lipschitz and bounded, the coupling costs $O_J(y\log(2/y))$. The analogue of (21) has truncation $y^2/2$ and loss $2y$. The proof of (19) applies with $y=d^{-2}$, replacing $\log2$ by $\log((b-a)/4)>0$ in the mixing coefficient and $2\log y$ by $\log(y^2/2)$ in the diagonal term. All measures stay in $J$. For degree $d$ and empirical mean field $m$ this gives (20) with $q=(m-\lambda_F)_++C_{F,J}(\log d)/d$, using the Lipschitz bound for $F$ on $J$.


### Uniformity over directions in the moment body

Fix the interval and a positive integer $m$. In (B) all constants are uniform over $F_u(x)=\sum_{j=1}^m u_j x^j$ with $\|u\|_2=1$. Indeed $F_u$ and its first two derivatives are uniformly bounded, $\lambda_{F_u}$ is Lipschitz in $u$, and the degrees of the polynomial derivatives are bounded. If the noncancellation lemma failed uniformly for dual constants within $o(1)$ of optimum, pass to a subsequence $u\to u_0$ on the unit sphere. Then $F'_u$ converges locally uniformly in the plane to the nonzero polynomial $F'_{u_0}$. The same argument with the Cauchy transform would make $F'_{u_0}$ the transform of a measure supported on its empty pole set, which is impossible. No arithmetic classification of atoms is needed for this subcase. The remaining estimates only use the preceding uniform bounds.

In particular, two arithmetic measures whose moment vectors lie in the same supporting cap of Euclidean height $\delta$ have $W_1$-distance $O_{J,m}((\log\log(1/\delta))^{-1/2})$. For the support function $h(u)$ of this body let $y_u$ be its unique maximizer. Compactness and uniqueness imply continuity of $u\mapsto y_u$ away from zero. The inequalities
$$
 0\le h(v)-h(u)-(v-u)\cdot y_u\le (v-u)\cdot(y_v-y_u)
$$
give continuous differentiability there. On the unit sphere the same modulus holds for the gradient, since $h(u)-u\cdot y_v\le 2\sup\|y\|_2\|u-v\|_2$ and every moment coordinate is Lipschitz for $W_1$ on $J$.

## 5. Application to simple abelian varieties

Let $q$ be a prime power, $c=q-1$ and $J_q=[(\sqrt q-1)^2,(\sqrt q+1)^2]$. By [Kadets, Proposition 2.1](https://arxiv.org/pdf/1906.02264) and [Smith, Proposition 5.12](https://arxiv.org/pdf/2111.12660), the extrema of the limiting values of $g^{-1}\log\#A(\mathbb F_q)$ for $\mathbb F_q$-simple abelian varieties of increasing dimension $g$ are the minimum and maximum of $L(\mu)=\int\log x\,d\mu$ on $\mathcal A(J_q)$. The coordinate $x=q+1-\pi-q/\pi$ is associated to a Frobenius eigenvalue $\pi$. The normalized point count logarithm is exactly the mean of $\log x$ over the conjugates. Multiplicities in the characteristic polynomial cancel after normalization. The degree $d$ of this real coordinate tends to infinity, since bounded degrees and bounded conjugates give finitely many polynomials, hence finitely many simple isogeny classes. We use $d$ in the empirical error term.

**Corollary C (proposed).** For every $q$ there is exactly one limiting real-coordinate distribution at each of the two extrema. Both measures have zero energy. The compact arithmetic estimate (B) and the empirical analogue of (20) hold, allowing constants depending on $q$.

For the maximum use $F=-\log x$, whose derivative has negative residue at zero, excluding (A). For the minimum, the only possible representation (A) would use the polynomial $X$ with coefficient one, forcing $\lambda_F=0$. We check this possibility directly rather than relying on a numerical lower bound.

For the involution $T(x)=c^2/x$ of $J_q$, set $\mu'=T_*\mu$ and $\nu=(x+T(x))_*\mu$. The latter is carried by $[2c,2c+4]$, of capacity one, so $I(\nu)\le0$, with equality only for the arcsine measure. Indeed that measure has potential zero throughout the interval, and (2) gives this assertion. The change of variables in the log kernel gives
$$
 I(\mu')=I(\mu)+2\log c-2L(\mu),\qquad
 I(\nu)=I(\mu)+I(\mu,\mu')-L(\mu).
$$
These identities use $x+c^2/x-y-c^2/y=(x-y)(x-c^2/y)/x$. The terms on the right are finite since inversion on this interval is bi-Lipschitz and the mutual integral is finite by the argument for (2). Thus
$$
 0\ge I(\nu)\ge 2I(\mu)+\log c-2L(\mu).                            \tag{E}
$$
For $q>2$ this gives $L(\mu)\ge\frac12\log(q-1)>0$. Theorem A therefore applies.

For $q=2$ the minimum is zero. One explicit arithmetic construction uses the conjugates of $u_p=4+2\cos(2\pi/p)$ for odd primes $p$ and, for each such conjugate $u$, both roots of $X^2-uX+1$. Their combined empirical measures on $J_2$ converge to the symmetric lift of the arcsine law on $[2,6]$, by Riemann sums. The product of these quadratics over the conjugates is monic integral. For any fixed integer polynomial it has nonzero resultant for all sufficiently large $p$, since the sets of $u$ for distinct primes are disjoint. Upper semicontinuity passes the log constraints to the limit. The lifts have mean logarithm zero by pairing. This is consistent with the existence of infinitely many simple varieties of order one, studied by [Kedlaya](https://www.numdam.org/item/10.5802/pmb.55.pdf).

If $L=0$, (E) forces $I(\mu)=I(\nu)=0$ and equality in (2) for $\mu-\mu'$. Thus $\mu=\mu'$ and $\nu$ is arcsine. Each fibre consists of two inverse points or a single fixed point, so this symmetric lift is unique.

There is a stronger direct stability estimate. For general $c=q-1$ let $\omega_c$ be the symmetric lift of the arcsine law on $[2c,2c+4]$ by the same map $x\mapsto x+c^2/x$. The fibre factorization gives
$$
 2 U_{\omega_c}(x)=\log x,\qquad I(\omega_c)=\tfrac12\log c
 \quad(x\in J_q).
$$
Indeed $(x-y)(x-c^2/y)=x(x+c^2/x-y-c^2/y)$, and the arcsine potential vanishes on its interval. The second identity uses $L(\omega_c)=\log c$ by pairing. In particular
$$
 -I(\mu-\omega_c)=L(\mu)-I(\mu)-\tfrac12\log c .
$$
For $q=2$ this proves $W_1(\mu,\omega_1)\ll\sqrt{L(\mu)}$ by Section 7 of the trace manuscript, as well as $I(\mu)\le L(\mu)$. The empirical smoothing argument then gives $W_1(\eta,\omega_1)\ll\sqrt{L(\eta)+(\log d)/d}$ for irreducible conjugate sets of degree $d\ge2$. For $q>2$ the lower bound $L(\mu)\ge\tfrac12\log c$ is strict, since equality would force $\mu=\omega_c$ and $I(\omega_c)=0$ simultaneously.

A related estimate follows by comparison with the arcsine measure $\beta$ of $J_q$. Write $b=\log q$, $k=\log(q/(q-1))$. Then $U_\beta=b/2$ on $J_q$ and $L(\beta)=b$, by the circle average of $\log|\sqrt q+e^{it}|^2$. Hence
$$
 -I(\omega_c-\beta)=k/2,\qquad
 -I(\mu-\beta)=b/2-I(\mu),\qquad
 2 I(\mu-\beta,\omega_c-\beta)=L(\mu)-b .
$$
Cauchy–Schwarz in the energy inner product gives
$$
                    (L(\mu)-b)^2\le k\, (b-2 I(\mu)).              \tag{F}
$$
For clarity, no claim of optimal point-count bounds is attached to this inequality. It records how a nonzero energy reduces the allowed deviation.

In these statements the limiting distribution is taken along simple isogeny classes, with the field fixed. No equidistribution assertion over the moduli space as the field varies is intended.

## 6. What still requires verification

This argument uses the quantitative estimates in the trace manuscript. Its new steps are the uniform interval regularization, the classification of rational cancellation, and the reciprocal transformation at the logarithmic minimum. The analytic compactness argument in Section 3 and the Honda–Tate application have not been formalized end to end. The classification in Theorem A deliberately leaves the equality case (A) open except in the examples treated above.

