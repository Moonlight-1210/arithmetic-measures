# A variational approach to weighted integer Chebyshev polynomials

**Research draft for independent review.** We study the probability dual to weighted integer polynomial approximation. We propose a uniqueness theorem, a quantitative stability estimate and a derivative formula for entire external fields on real compact sets of capacity below one. By sweeping circular averages of algebraic orbits onto the compact set, we derive candidate quantitative equidistribution estimates for general small points at the complex and finite places, including a refinement for relative orbits. This conclusion concerns the algebraic numbers in the dual problem. Norm-minimizing integer polynomials can have quite different root distributions.

## 1. Formulation and candidate theorem

Let $K\subset\mathbb R$ be compact of logarithmic capacity $c$ with $0<c<1$. Assume the Green function $g_K$ with pole at infinity extends continuously by zero on $K$ and satisfies $g_K(z)\le C\,\operatorname{dist}(z,K)^\alpha$ near $K$ for some $\alpha>0$. This includes nondegenerate intervals of length less than four. Let $F$ be the restriction of an entire function real on the real line. For every probability $\mu$ on $K$ define

$$
 h(\mu)=\sup_{P}\frac{-\int\log|P|\,d\mu}{d_P},\qquad
 D(F)=\sup_{P}\frac{-\log\|e^{-d_P F}P\|_K}{d_P},
$$

where $P$ runs over integer polynomials of **positive actual degree** $d_P$. Infinite values are allowed for $h$. Write $I(\mu,\nu)$ for the mutual integral of $\log|x-y|$ and $I(\mu)=I(\mu,\mu)$.

**Proposed theorem.** The following minimum is attained by exactly one probability $\mu_F$.

$$
 D(F)=\min_{\mu}\left(h(\mu)+\int F\,d\mu\right),\qquad
 I(\mu_F)=-2h(\mu_F).
$$

Uniformly for $h(\mu)+\int F\,d\mu\le D(F)+\delta$, as $\delta$ decreases to zero,

$$
 0\le I(\mu)+2h(\mu)\ll_{K,F}\frac1{\log\log(1/\delta)},\qquad
 W_1(\mu,\mu_F)\ll_{K,F}\frac1{\sqrt{\log\log(1/\delta)}}. \tag{1}
$$

Consequently $D$ is Fréchet differentiable at $F$ in the norm $\|G\|_\infty+\operatorname{Lip}(G)$ on real Lipschitz functions on $K$, with derivative $G\mapsto\int G\,d\mu_F$.

For $K=[0,1]$ and $F=0$ this predicts a single limiting distribution for all sequences of distinct primitive irreducible polynomials with positive leading coefficients $A_n$, degrees $d_n$, roots in $[0,1]$, and $(\log A_n)/d_n\to-\log t_{\mathbb Z}([0,1])$. The existence of such sequences follows from [Qu and Yang, Theorem 9.1 and Remark 9.2](https://arxiv.org/pdf/2609.39505#page=73). The value of the integer Chebyshev constant is not evaluated here. For numerical bounds see [Niedbala Giraudin](https://arxiv.org/abs/2610.00386). The proposed conclusions about uniqueness, energy and response to an external field require further independent scrutiny and a priority check.

## 2. Duality and a sharp energy inequality

For related duality over the complex plane and examples of nonuniqueness, see [Burgos Gil, Menares, Qu and Sombra, Theorem 5.3 and Remark 5.5](https://arxiv.org/pdf/2601.18978#page=22). Here every polynomial is charged its full degree and the support is fixed.

The variational formula works for every continuous field. Indeed any $\mu$ bounds $D(F)$ above by $h(\mu)+\mu F$ by integrating the sup-norm inequality, where $\mu F=\int F\,d\mu$. The equilibrium measure $\omega_K$ gives a finite upper bound since its potential is $\log c+g_K$, and integer leading coefficients have modulus at least one. For the reverse assertion put $W=D(F)-F$. For each nonzero integer polynomial there exists a point of $K$ where $e^{d_P W}|P|\ge1$. Include constant polynomials here. For any finite list of the continuous tests

$$
 f_{P,N}=\log\max(e^{-N},e^{d_P W}|P|),\qquad N=1,2,\ldots,
$$

each nonnegative integer combination is nonnegative somewhere by applying the assertion to the product with those multiplicities. Rational weights follow by dilation and real weights by uniform approximation on $K$. Separation of the compact convex set of integral vectors from the nonnegative orthant now gives a probability passing all tests on the list. Compactness of the space of probabilities gives one probability for all lists. Monotone convergence applied after subtraction from an upper bound removes each cutoff, excludes mass at roots and proves $\int\log|P|\ge-d_P\mu W$. This proves the formula. Continuous functions on $K$ may be extended continuously to the real line.

Here is the energy input valid even for a probability on the full line. Suppose $H\ge0$ and all nonzero integer polynomial logarithms are integrable in the extended-log convention with $\int\log|P|\ge-Hd_P$. Then

$$
 \mu\text{ is atomless},\qquad \log|x-y|\in L^1(\mu\otimes\mu),\qquad I(\mu)\ge-2H. \tag{2}
$$

In the [weighted determinant argument](SmithEnergy.md), use a box of radius $e^{-nH}/(2n)$. A violating determinant would give a polynomial of degree at most $n-1$ with logarithmic integral at most $-nH+\log(3/4)$, a contradiction. The log determinant lower bound therefore becomes $-n^2H-n\log(2n)$. The finite Gram inequality becomes $\iint T_N\le 2\int\log(1+x^2)+4H$. The same monotone limit proves (2). The test $X^2+1$ supplies the needed moment. Here and below the energy upper bound on $K$ follows from the defining maximum property of logarithmic capacity. In particular on $K$ every finite $h$ is positive, since $I\le\log c<0$ and one can take $H=\max(0,h)$. Thus $h\ge-\tfrac12\log c$.

The constant in (2) is attained for every $H\ge0$. Take the arcsine law of $X$ on $[a,a+4]$, where $a=e^H+e^{-H}-2$. Its potential is everywhere nonnegative, its energy is zero and $\mathbb E\log X=H$. The last identity follows by averaging $\log|u+e^H|+\log|u+e^{-H}|$ over $|u|=1$. The law of $1/X$ passes the tests with allowance $H$ by reversing the polynomial. Its energy is $-2H$ and the test $P=X$ is tight. For $H=0$ the reciprocal is defined almost surely.

## 3. Polynomial certificates and circle averaging

Fix a near minimizer and put $H=h(\mu)$ and $E=I(\mu)+2H$. Both $H$ and $E$ are bounded uniformly for $\delta\le1$. Choose $Q$ of degree $n>0$ with

$$
 n^{-1}\log|Q(x)|\le F(x)-b\quad(x\in K),\qquad D(F)-\delta\le b\le D(F).
$$

Remove the content and factor into distinct primitive irreducibles $P_i$ with positive leading coefficients $A_i$ and multiplicities $n a_i$. With $Z_i$ the roots and $d_i=|Z_i|$ we have $\sum_i a_i d_i=1$. Set

$$
 L_i(z)=\log A_i+\sum_{w\in Z_i}\log|z-w|,\qquad
 H_i(z)=L_i(z)+Hd_i.
$$

Write $H_i^r$ when each distance in the logarithms is replaced by its maximum with $r$. Integration against $\omega_K$ yields the uniform budget

$$
 \sum_i a_i\left(\log A_i+\sum_{w\in Z_i}\log^+|w|\right)\le C_0. \tag{3}
$$

Indeed $g_K(w)-\log^+|w|$ is bounded below. On a fixed large circle surrounding $K$ this budget bounds the subharmonic function $u=\sum_i a_i L_i-\Re F+b$ above independently of $Q$. It is nonpositive on $K$. The maximum principle on the disk minus $K$ gives $u\le C g_K$ there, since the Green function has positive minimum on the circle. Average on radius-$r$ circles about points of $K$, using the harmonic mean for $\Re F$. For all sufficiently small $r>0$ we get

$$
 \sum_i a_i H_i^r(x)\le F(x)-b+H+Cr^\alpha,\qquad
 0\le\sum_{i\in S}a_i\int H_i^r\,d\mu\le2\delta+Cr^\alpha \tag{4}
$$

for every sublist $S$. The second inequality uses the nonnegative integrals of *each* $H_i$.

For arbitrary positive weights $w_i$ on a sublist and small radii $r_i$, let $\sigma$ distribute weight $w_i$ around each root in $Z_i$ on its radius-$r_i$ circle. Put $M=\sum w_i d_i$ and $B=\sum w_i\log A_i$. Nonzero integer resultants between distinct factors and the integer discriminants within factors give

$$
 I(\sigma)+2MB\ge-\sum_i w_i^2d_i\log(1/r_i).
$$

Indeed the two successive circle averages dominate the log distance between distinct centers. At equal centers the average is $\log r_i$. The off-diagonal ordered sum within a factor is at least $-2(d_i-1)\log A_i$. Conditional negative definiteness for equal masses now gives

$$
 0\le -I(M\mu-\sigma)
 \le 2M\sum_i w_i\int H_i^{r_i}\,d\mu
       +\sum_i w_i^2d_i\log(1/r_i)-M^2 E. \tag{5}
$$

The $2HM^2$ contributed by shifting the tests cancels the same term in $M^2 E$. This cancellation allows the method to work below capacity one.

## 4. Rigidity

Set $T=\tfrac12\sqrt{\log(1/\delta)}$, $t_i=\log(1/a_i)\ge0$ and choose a fixed $r_0\in(0,1)$ small enough for (4). It suffices to handle $E\ge1/\log T$. For $s\in[T,T^2]$ delete the terms $t_i>s$. Applying (5) on the deleted sublist with $w_i=a_i$ and $r_i=r_0 e^{-s/\alpha}$ gives the deleted mass bound

$$
 M_s E\le 4\delta+C(1+s)e^{-s}.
$$

Here $\sum_{\rm deleted} a_i^2d_i\le e^{-s}M_s$. In particular the retained mass is at least $1/2$ for all sufficiently large $T$. On $K$ the remainder

$$
 f_s=F-b+H-\sum_{t_i\le s}a_i H_i
$$

has integral at most $2\delta$ and is bounded below by $-C(1+s)M_s-Ce^{-s}$ by (4) and $H_i^r\ge d_i\log r$. As in Section 6 of [Exposed faces](../AnalyticFaces.pdf), restriction to a set of mass at least $1/2$ gives a probability $\tau\le2\mu$ with $\sup_z\int\log^-|x-z|\,d\tau(x)\le L$ uniformly. In fact the double integral of the negative part is uniformly bounded because $I(\mu)\ge-2H$. Restrict to the closed set of points with negative-part potential at most twice this bound plus one, and compare each $z$ to a nearest point of that set. It follows that

$$
 \int|f_s|\,d\tau\le C(1+s)^2(\log T)e^{-s}. \tag{6}
$$

We next bound a weighted sum of degrees and write $D_s=\sum_{t_i\le s}d_i$. Apply (5) simultaneously to all $t_i\le T^2$, with $r_i=r_0e^{-2t_i/\alpha}$ and $w_i=(1+\log(1/r_i))^{-1}$. The diagonal cost is at most $M$. The first sum $\sum_i w_i\int H_i^{r_i}\,d\mu$ is bounded by a constant by applying (4) separately to each index and using $\sum_i a_i\le1$ and $\delta/a_i\le a_i$ on this list. Dividing by $M$ when positive gives

$$
 \sum_{t_i\le T^2}\frac{d_i}{1+t_i}\le C/E. \tag{7}
$$

The key obstruction here is simpler than the analytic classification in the companion paper. Let $\rho_s$ place mass $a_i$ at each retained root. Its mass is at least $1/2$ and at most one, and by (3) its mass in some fixed disk is at least $1/4$. Write $R$ for a radius containing that disk, large enough that $K\subset(-R,R)$. In the plane let

$$
 g_s(z)=F'(z)-\int(z-w)^{-1}\,d\rho_s(w).
$$

On the annulus $A=\{R<|z|<2R\}$, the residue theorem gives $|\oint_{|z|=r}g_s(z)\,dz|=2\pi\rho_s(B_r)\ge\pi/2$ for almost every $r\in(R,2R)$. Hence $\int_A|g_s|\,dA\ge\pi R/2$. For a measurable subset $B$ of the annulus of area $b$, split at distance $\sqrt b$ from each pole. This gives $\int_B|z-w|^{-1}\,dA(z)\le (2\pi+1)\sqrt b$, uniformly in $w$. Therefore there are fixed $c_1,\eta>0$ such that $|g_s|\ge c_1$ on a set of area at least $\eta$ in the annulus. Use the disk $\Omega=\{|z|<3R\}$ in the following analytic estimate. The contour argument uses the entire extension and also works for a constant field.

Section 5 of [Exposed faces](../AnalyticFaces.pdf) now applies on the hull of $K$. Its hypotheses are the area bound just proved, the mass bound, holomorphy of $F'$ and the negative-potential bound on $\tau$. For clarity, multiplying $g_s-u$ by the product of $(z-w)/\max(1,|w|)$ over the retained poles gives a holomorphic function of modulus at most $\exp(C(D_s+1))$. The area bound and the integrability of the negative log of every normalized factor give a point in the fixed compact subset at which the modulus is at least $\exp(-C(D_s+1))$ for $|u|\le c_1/2$. Factoring off the zeros in an inner disk by Blaschke factors and applying Harnack to the zero-free quotient gives

$$
 \int\log^-|g_s|\,d\tau\le C(D_s+1),\qquad
 \#\{x\in\operatorname{hull}(K):g_s(x)=u\}\le C(D_s+1).
$$

Each removed zero costs at most a uniform constant plus $L$ in the integral. On the real line $f_s'=g_s$ away from poles. By (6), $|f_s|\le e^{-s/2}$ outside a set of $\tau$-mass at most $1/4$. If $|g_s|<e^{-s/4}$ has mass at least $1/4$, the first bound gives $D_s+1\gg s$. Otherwise cut the hull at the poles and the two level sets $g_s=\pm e^{-s/4}$. The good points have mass at least $1/2$ and within each resulting piece have diameter at most $2e^{-s/4}$ by the mean value theorem. Such a piece has good mass at most $L/(s/4-\log 2)$. This again gives $D_s\gg s$.

Summing $D_s/s$ over $s=2^j T\le T^2$ gives $\log T\ll 1/E$ by (7), since each index contributes at most $C d_i/(1+t_i)$. This proves the energy estimate in (1).

For two near optimizers the midpoint is also near optimal by convexity of $h$. To control energy distance, apply the proof to that midpoint with the allowance $H$ equal to the **average** of the two individual heights. All steps used only feasibility at $H$ and the bound on $H+\mu F$. The midpoint identity then bounds the negative energy of the difference by four times the bound for $E$. Strictness gives uniqueness. The Fourier estimate in Section 6 of the companion paper gives (1). Finally a minimizer for $F+G$ is $2\|G\|_\infty$-optimal at $F$. Comparing the two variational values bounds the absolute error in the claimed derivative by $\operatorname{Lip}(G)$ times the distance in (1). This proves Fréchet differentiability.

## 5. Conjugates in an interval

Let $K$ be an interval of length less than four. Let $R$ be a primitive irreducible integer polynomial of degree $d\ge2$ with all roots in $K$ and leading coefficient $A>0$. Write $\nu_R$ for its normalized root measure. Put $q=(\log A)/d+\nu_R F-D(F)$. For every fixed test polynomial coprime to $R$ the resultant estimate has loss at most $(\log A)/d$ per degree. To pass all tests at once, apply the interval smoothing in Section 2 of [Exposed faces](../AnalyticFaces.pdf) after affinely rescaling from a reference interval of length eight. With parameter $y=d^{-2}$, the smoothed law $\nu'$ has $W_1(\nu',\nu_R)=O_K(y\log(1/y))$ and replaces each log distance by at least the logarithm of its maximum with $c_K y^2$, less $2y$. The distance estimate follows by integrating $\min(1,|t|)$ against the Cauchy density of scale $y$.

For the test $R$ itself, the ordered off-diagonal sum is bounded below by $-2(d-1)\log A$ by the discriminant. Thus

$$
 \int\log|R|\,d\nu'\ge -\log A+2(\log A)/d+\log(c_K y^2)-2dy .
$$

Consequently $h(\nu')\le (\log A)/d+C_K\log(d)/d$. Factoring the tests handles products, including powers of $R$. If $\epsilon=|q|+C_{K,F}\log(d)/d$ is small, (1) gives $W_1(\nu_R,\mu_F)\ll_{K,F}1/\sqrt{\log\log(1/\epsilon)}$. In a sequence of distinct such polynomials with $q\to0$, the degrees necessarily tend to infinity by bounded coefficients at bounded degree. Along this sequence $(\log A)/d\to h(\mu_F)$. By truncating the logarithm below, the upper limit of the ordered off-diagonal sum divided by $d^2$ is at most $I(\mu_F)$. Hence

$$
 \frac{\log|\operatorname{disc}R|}{d^2}\longrightarrow 0.
$$

The same argument using two distinct polynomials from two such sequences gives convergence to zero of their log absolute resultant divided by the product of the degrees. The leading-coefficient terms cancel by the energy identity. For $[0,1]$ the equality $D(0)=-\log t_{\mathbb Z}([0,1])$ follows from taking powers and the existence of a polynomial of norm less than one, for instance $X(1-X)$.

## 6. A boundary example

Analyticity only near $K$ does not suffice. Let $K=[1/7,1]$ and $F(x)=\log x$. The test $P=X$ gives $h(\nu)+\nu F\ge0$. Take the arcsine law $\mu$ of any subinterval of $[1,7]$ of length at least four and let $\nu$ be its image under $x\mapsto1/x$. Its original potential is everywhere nonnegative. Reversal of each test polynomial gives $h(\nu)\le\int\log x\,d\mu(x)=-\nu F$, so all these distinct laws minimize. For the full interval the change in the logarithmic kernel under inversion gives $I(\nu)+2h(\nu)=I(\mu)=\log(6/4)>0$.

## 7. A candidate equidistribution theorem without a conjugate restriction

Write $G=g_K$. On the Riemann sphere minus $K$ let $\mathcal H F$ be the bounded harmonic extension of the boundary data $F|_K$, regular at infinity. Extend by $F$ on $K$ and set $g=G+\mathcal H F$. The Green regularity in Section 1 ensures the continuous Dirichlet solution for every continuous boundary function. Complex conjugation preserves $g$, and $g(z)-\log|z|$ has a finite limit at infinity.

For a primitive irreducible integer polynomial $P$ of degree $d$ and positive leading coefficient $A$ let $\tau$ be the probability on its complex roots and put

$$
 \ell=\frac{\log A}{d},\qquad h_g(P)=\ell+\int g\,d\tau .
$$

**Proposed theorem.** For every sequence of distinct such polynomials with $h_g(P)$ tending to the essential minimum, the complex conjugate distributions tend weakly to $\mu_F$. No condition on the location of the roots is imposed. More precisely, let $d\ge2$ and

$$
 \epsilon=(h_g(P)-D(F))_+ + C_{K,F}\frac{\log d}{d}.
$$

For a sufficiently large fixed $C_{K,F}$ and sufficiently small $\epsilon$, using the usual spherical distance on the Riemann sphere,

$$
 W_{1,\mathrm{sph}}(\tau,\mu_F)^2 + \frac{\log|\operatorname{disc}P|}{d^2}
 \ll_{K,F}\frac1{\log\log(1/\epsilon)}. \tag{8}
$$

In particular the conjugate distributions also converge to the Gauss point at every finite place, in the sense specified below.

### 7.1. Essential minimum

The essential minimum is $D(F)$. For the zero field the corresponding value identity is already in [Qu and Yang, Theorem 1.6](https://arxiv.org/pdf/2609.39505#page=11) in their setting. For the general comparison we use [Burgos Gil, Menares, Qu and Sombra, Theorem D](https://arxiv.org/pdf/2601.18978#page=6). Their dual formula is the supremum of $\inf_{\mathbb C}(g-\sum a_i\log|P_i|)$ over finite nonnegative combinations of integer polynomial logarithms. A finite lower bound requires $\sum a_i d_i\le1$ by growth at infinity. Integrating on $\mu_F$ gives an upper bound of $\mu_F F+h(\mu_F)=D(F)$ because $h(\mu_F)>0$. Conversely, every certificate $d^{-1}\log|Q|\le F-b$ on $K$, with $d=\deg Q$, extends to $d^{-1}\log|Q|\le g-b$ on the whole plane. The difference on the complement of $K$ is subharmonic and extends harmonically near infinity, where the logarithmic singularities cancel. Apply the maximum principle there, including infinity as an interior point. The single coefficient $1/d$ is allowed in the dual, proving the equality.

### 7.2. Smoothing all conjugates

Decrease $\alpha$ if necessary so $0<\alpha\le1$. Set $r=d^{-1/\alpha}$, $L=\log(1/r)$, $H=\ell+L/d$. Replace every root by its radius-$r$ circle with the same mass to obtain $\sigma$. The estimates

$$
 \int\log|Q|\,d\sigma\ge-H\deg Q,\qquad
 I(\sigma)+2H\ge\frac{\log|\operatorname{disc}P|}{d^2}\ge0 \tag{9}
$$

hold for every nonzero integer polynomial $Q$. Indeed for an irreducible factor coprime to $P$ the resultant gives the first estimate already with $\ell$, and circle averaging increases each log distance. For $P$ itself, the lower bound on the integral is $-\log A+2\ell-L+d^{-1}\log|\operatorname{disc}P|$. Factoring proves the assertion. For the energy the equal-center pairs contribute $-L/d$, and distinct-center pairs contribute at least $d^{-2}(\log|\operatorname{disc}P|-(2d-2)\log A)$. All these energies are finite.

On a fixed neighborhood of $K$, $|g-\Re F|\le C G$ by applying the maximum principle to both signs on a large disk minus $K$. For a circle whose closed disk meets $K$ this gives an $O(r^\alpha)$ change in the mean of $g$, since $\Re F$ is harmonic. On any other disk the mean is unchanged. Therefore $\sigma g=\tau g+O(1/d)$ with a constant independent of the size of the roots.

### 7.3. Sweeping and the energy comparison

Let $\nu$ be the balayage of $\sigma$ onto $K$, defined by $\nu f=\sigma(\mathcal H f)$ for all continuous boundary data $f$. Points already on $K$ are fixed. Put $B=\sigma G$. For every $w\in\mathbb C$ we have

$$
 U_\nu(w)\ge U_\sigma(w)-B. \tag{10}
$$

Indeed $\log|z-w|-G(z)$ is subharmonic in the exterior domain, with a removable singularity at infinity. It is bounded above there by the solution with boundary data $\log\max(t,|x-w|)$ for every $t>0$. The same inequality holds on $K$. Integrate in $\sigma$ and decrease $t$ to zero. The potential of $\sigma$ is finite and continuous, being a sum of truncated logarithms.

Apply (10) at the roots of each test and use (9). We obtain $h(\nu)\le H+B$, so (2) gives finite energy. In addition,

$$
 D(F)\le h(\nu)+\nu F\le H+B+\nu F=H+\sigma g\le D(F)+\epsilon.
$$

The proof of (1) with the feasible allowance $H+B$ bounds $E_\nu=I(\nu)+2(H+B)$ by $O(1/\log\log(1/\epsilon))$. Integrating (10) against $\nu$ now gives the key comparison

$$
 0\le -I(\nu-\sigma)\le E_\nu-(I(\sigma)+2H). \tag{11}
$$

Both terms on the left of $-I(\nu-\sigma)+(I(\sigma)+2H)\le E_\nu$ are nonnegative. This controls the original distribution as well as the discriminant, without a bound on the diameter of the complex orbit.

For clarity, if $\xi$ is the difference of two compactly supported probabilities in the plane with finite energies, the integral of any smooth spherical test $\phi$ against $\xi$ has square at most

$$
 (-I(\xi))\,\frac1{2\pi}\int_{\mathbb S^2}|\nabla\phi|^2\,dA .
$$

In stereographic coordinates take the signed measure $(2\pi)^{-1}\Delta\phi\,dA$ on the plane. It has mass zero, finite log moment and potential $\phi-\phi(\infty)$ by the fundamental solution of the Laplacian. Its negative energy is the displayed Dirichlet factor by integration by parts and conformal invariance. Cauchy–Schwarz for the nonnegative form $-I$ on zero-mass measures proves the assertion. The plane density is $O((1+|z|^2)^{-2})$, which justifies the identities at infinity. Smooth spherical Lipschitz tests approximate arbitrary Lipschitz tests by averaging over rotations with no increase in Lipschitz constant. Thus $W_{1,\mathrm{sph}}(\nu,\sigma)^2\ll-I(\nu-\sigma)$. Couple $\sigma$ to $\tau$ at cost $O(r)$ and use (1) for $\nu$ to obtain (8). Bounded $h_g$ bounds the usual Weil height up to an additive constant since $g-\log^+$ is bounded. Hence distinct polynomials in such a sequence have degrees tending to infinity by the finiteness theorem for bounded degree and height.

### 7.4. Finite places and the logarithmic moment

At a prime $p$, normalize $|p|_p=p^{-1}$. Write $z_i$ for the roots over the complete algebraic closure and $\delta_p$ for chordal distance. The Gauss norm of a primitive polynomial is one, so $|A|_p\prod_i\max(1,|z_i|_p)=1$. It follows exactly that

$$
 \sum_{i\ne j}-\log\delta_p(z_i,z_j)=-\log|\operatorname{disc}P|_p .
$$

The sum over the finite places is $\log|\operatorname{disc}P|$. Any chordal ball of radius $0<\rho<1$ containing $k$ roots therefore satisfies

$$
 \frac{k}{d}\le\frac1d+
 \sqrt{\frac{\log|\operatorname{disc}P|}{d^2\log(1/\rho)}} .
$$

This estimate is uniform in the prime and center. For each fixed prime, the complement of a neighborhood of the Berkovich Gauss point is compact and can be covered by finitely many Berkovich disks of chordal radii strictly below one. Indeed each other point lies in a residue direction, and the direction is exhausted by smaller disks, using the inverse coordinate for the direction at infinity. This proves the weak convergence assertion there.

Finally $\ell+\tau G\to h(\mu_F)$ by convergence against the bounded continuous function $\mathcal H F$. For a sequence of monic polynomials realizing the essential minimum, available by [Burgos Gil, Menares, Qu and Sombra, Theorem A](https://arxiv.org/pdf/2601.18978#page=3), $\tau G\to h(\mu_F)>0$ although $\mu_F G=0$. Equivalently the excess in the logarithmic moment tends to $h(\mu_F)$, because $G-\log^+$ is bounded continuous. Weak convergence here cannot be upgraded to convergence of the logarithmic moment.

### 7.5. Relative orbits

One can pass from the full distribution to individual orbits over any fixed number field. More generally let $S$ be any subset of $n\ge1$ roots of $P$ and let $S_1,\ldots,S_m$ be its distinct absolute Galois translates, including $S$ itself. They may overlap. Each root appears exactly $f=mn/d$ times by transitivity. Consider

$$
 \Delta=A^{2f(n-1)}
 \prod_{j=1}^m\ \prod_{\{z,w\}\subset S_j,\ z\ne w}(z-w)^2 ,
$$

using unordered pairs. This nonzero number is rational by Galois invariance. At each prime the bound $|z-w|_p\le\max(1,|z|_p)\max(1,|w|_p)$ and the Gauss norm formula above give $|\Delta|_p\le1$. Thus $\Delta$ is a nonzero integer.

Use the same radius $r$ to smooth the uniform measures on the translates, obtaining $\sigma_j$. Their average is $\sigma$. The circle estimate gives

$$
 \frac1m\sum_j I(\sigma_j)\ge
 \frac{\log|\Delta|}{mn^2}-2(1-1/n)\ell-L/n .
$$

Average $-I(\nu-\sigma_j)$ and use $I(\nu,\sigma)\le I(\nu)+B$ from (10). It follows that

$$
 \frac1m\sum_j -I(\nu-\sigma_j)+\frac{\log|\Delta|}{mn^2}
 \le E_\nu+L/n .
$$

Every summand on the left is nonnegative. The squared spherical Wasserstein distance from the original uniform measure on $S$ to $\mu_F$ is therefore bounded by a constant times

$$
 \frac{m}{\log\log(1/\epsilon)}+\frac{m^2\log d}{d}+r^2,
$$

using $d/n\le m$. In particular any orbit under the absolute Galois group of a number field of degree $k$ has at most $k$ translates since its setwise stabilizer contains that subgroup. This gives convergence uniformly over all such orbits for fixed $k$, and even for $k=o(\log\log(1/\epsilon))$. In the latter case $k^2\log(d)/d\to0$ by the lower bound on $\epsilon$ in terms of $d$.

### 7.6. Conditional distributions of joint orbits

The preceding average also gives a statement with no bound on the number of translates. Suppose $n\to\infty$ and $h_g(P)\to D(F)$. Repeat the argument with $r=n^{-1/\alpha}$ and $\epsilon_n=(h_g(P)-D(F))_++C_{K,F}\log(n)/n$. The full-orbit smoothing is valid with this radius because $d\ge n$. The average over the $m$ translates of the squared spherical Wasserstein distance to $\mu_F$ is at most

$$
 C'_{K,F}\left(\frac{1}{\log\log(1/\epsilon_n)}
                    +\frac{\log n}{n}+r^2\right).
$$

Indeed apply the squared triangle inequality to the smoothed measure of each translate, the common swept probability and $\mu_F$, then use the preceding average bound.

Let $x$ be an algebraic tuple, $\beta$ a root of $P$, and $S$ its orbit over $\mathbb Q(x)$. Conditional on a particular conjugate of $x$, the joint orbit of $(x,\beta)$ has uniform conditional distribution on the corresponding translate of $S$. The translates are sampled equally often by transitivity, even if several conjugates give the same translate. Thus as $[\mathbb Q(x,\beta):\mathbb Q(x)]\to\infty$ the joint orbit approaches the product of the orbit measure of $x$ and $\mu_F$ in Wasserstein distance for the sum of the spherical distances. Couple the first coordinates identically and average the conditional costs using Cauchy–Schwarz. No small-height hypothesis on $x$ enters this assertion.

## 8. Scope of machine verification

[ChebWeightedDual](../Lean/ChebWeightedDual.lean) proves the weighted threshold alternative for continuous real fields and compact sets. [ChebEnergy](../Lean/ChebEnergy.lean) proves (2), and [ChebEveryHeight](../Lean/ChebEveryHeight.lean) verifies the exact witnesses. [ChebStrict](../Lean/ChebStrict.lean) proves strictness and escape of the degree for the unweighted interval problem. [ChebMain](../Lean/ChebMain.lean) proves attainment under the existence of a finite unweighted threshold. [ChebEscape](../Lean/ChebEscape.lean) gives a positive proportion of the degree outside each fixed finite factor list on an interval, for near minimizers. For the earlier infinite-factor theorem for exact minimizers see [Pritsker, Theorem 1.5](https://arxiv.org/pdf/math/0101166#page=7). [ChebOrbit](../Lean/ChebOrbit.lean) checks both inequalities in (9) for circle smoothing including common factors. [ChebSweep](../Lean/ChebSweep.lean) proves the energy transfer under the potential comparison and integrability hypotheses. The proof of (1), differentiability, the Dirichlet construction of (10) and the full equidistribution conclusions remain in prose. The separate Lean theorems for the trace objective concern monic polynomials, a different specialization.
