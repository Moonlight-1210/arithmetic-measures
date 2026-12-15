# Exposing integral polynomials with no conjugate in the interval

**Status.** The sign criterion for polynomial fields, minimal degree and a cubic of discriminant $-23$ have been checked in Lean. The explicit example in Section 5 is a second, paper-only certificate. [NeonOrbitAction](../Lean/NeonOrbitAction.lean) checks the orbit change of variables. The continued-fraction family and its asymptotics remain paper proofs. The [main draft](../Orbit.pdf) uses the cubic in Section 8 and the sum of successive rows from [the continued fraction note](BoundedQuotients.md). See Section 8 for the precise scope.

## 1. Statement

Put $I=[0,1]$. Let $P\in\mathbb Z[X]$ be primitive and irreducible of degree $d\ge1$, with positive leading coefficient $a$, and with no root on $I$. Write its roots as $z_1,\ldots,z_d$. Put
$$
 J(u)=\frac{(1+u)^2}{4u},\qquad
 J(u_i)=z_i,\quad 0<r_i=|u_i|<1 .
$$
For every $z\notin I$, the two solutions of $J(u)=z$ are reciprocal, and neither is on the circle since $J(e^{it})=(1+\cos t)/2$. Thus the indicated choice $u(z)$ is unique and commutes with conjugation.

Write $\beta_z$ for the image of normalized Haar measure on the circle by
$$
 \zeta\longmapsto J\bigg(\frac{u(z)+\zeta}{1+\overline{u(z)}\zeta}\bigg).
$$
Define
$$
 \mu_P=\frac1d\sum_{i=1}^d\beta_{z_i},\quad
 H(P)=\frac{\log a-\sum_i\log r_i}{d},\qquad
 S(P)=H(P)+\frac1d\int_I \log|P(x)|\,d\mu_P(x).
$$
All logarithms are natural. The sign of $S(P)$ detects whether a real polynomial external field can make this orbit exceptional, as proved in Section 3.

**Theorem.** The following statements hold.

1. If all roots are real, or if $d\le 2$, then $S(P)\ge0$.
2. The cubic $85X^3+137X^2-24X+1$ has discriminant $-23$, no root in $I$, and $S(P)<0$. Thus degree three is minimal.
3. Fix any primitive irreducible $f\in\mathbb Z[X]$ of degree $d\ge3$ with exactly one real root $b$. Let $p/q$ and $u/v$ be consecutive continued fraction convergents to $b$, with $p/q$ the later convergent. Define $P_q$ by giving
$$
 (qX-v)^d f\left(\frac{pX-u}{qX-v}\right)
 \tag{1}
$$
positive leading coefficient by an overall sign. The polynomials $P_q$ have the same degree, discriminant and splitting field as $f$. Their unique real root is less than $-1$. As the convergent denominators tend to infinity,
$$
 H(P_q)=\frac{d-2}{d}\log q+O_f(1),\qquad
 S(P_q)=-\frac{2}{d^2}\log q+O_f(1).
 \tag{2}
$$
In particular there are infinitely many distinct examples in every odd degree $d\ge3$, using $f=X^d-2$ by Eisenstein's criterion. Taking $f=X^3-X-1$ gives an infinite family of discriminant $-23$. That cubic is irreducible by the rational root test, and its negative discriminant implies it has exactly one real root.

## 2. Computing the self-test

Let $z\notin I$, $U=u(z)$. For any $w\in\mathbb C$ choose $V$ with $J(V)=w$ and $0<|V|\le1$. Such a choice exists also for $w\in I$ by the formula for $J(e^{it})$. Then
$$
 \int_I\log|x-w|\,d\beta_z(x)
 =\log|1-\overline U V|+\log|1-UV|-\log(4|V|).
 \tag{3}
$$
Indeed for $|\eta|=1$,
$$
 |J(\eta)-J(V)|=\frac{|1-\eta\overline V|\,|1-\eta V|}{4|V|}.
$$
For $|V|<1$ the two log terms composed with the disk automorphism $\eta=(U+\zeta)/(1+\overline U\zeta)$ are harmonic in a neighborhood of the closed disk. Their means equal their values at $\zeta=0$. When $|V|=1$, replace $V$ in the right hand side by $\rho V$, $1/2\le\rho<1$, and pass to the limit. The identity
$$
 |1-\rho e^{it}|^2=(1-\rho)^2+\rho |1-e^{it}|^2
$$
bounds the absolute logarithm by a constant plus $\big|\log|1-e^{it}|\big|$, integrable since the singularity is logarithmic. The disk automorphism and its inverse have bounded derivatives on the circle. This also proves integrability at the two endpoints.

The multiset $(u_i)$ is invariant under conjugation. Factoring $P$ inside the integral, summing (3) and changing $u_i$ to $\overline{u_i}$ in one sum give
$$
 S(P)=2H(P)-\log4+\frac{2}{d^2}\sum_{i,j=1}^d\log|1-u_i u_j|.
$$
Equivalently, with $B=a/(2^d\prod_i r_i)=\exp(dH(P))/2^d$,
$$
 \boxed{\displaystyle \exp(d^2 S(P)/2)=B^d\prod_{i,j=1}^d|1-u_i u_j|.}
 \tag{4}
$$
The product is over **ordered pairs, including the diagonal**.

## 3. Relation to the variational problem

For a continuous real field $W$ on $I$, use the actual-degree normalization
$$
 V(W)=\sup_{\substack{Q\in\mathbb Z[X]\\ e=\deg Q\ge1}}
 \inf_{x\in I}\left(W(x)-\frac{\log|Q(x)|}{e}\right),
 \qquad
 D_W(P)=V(W)-H(P)-\int_I W\,d\mu_P .
$$
At zeros of $Q$ the expression under the infimum is $+\infty$. This convention agrees with the uniform weighted norm formulation. For every such $P$,
$$
 -S(P)\le\sup_{W\in\mathbb R[X]}D_W(P)
 \le\sup_{W\in C(I,\mathbb R)}D_W(P)\le\max(0,-S(P)).
 \tag{5}
$$

To see the upper bound, use
$$
 |1-\overline U V|^2-|U-V|^2=(1-|U|^2)(1-|V|^2)\ge0 .
$$
Together with $4|UV||z-w|=|U-V||1-UV|$ and (3), this gives $\int \log|x-w|\,d\beta_z\ge\log|z-w|+\log|U|$ for $z\ne w$. For $Q$ coprime to $P$ over $\mathbb Q$, sum over its roots with multiplicities and include its leading coefficient. The resultant product formula yields
$$
 \int_I\log|Q(x)|\,d\mu_P(x)
 \ge -eH(P)+\frac1d\log|\operatorname{Res}(P,Q)|\ge-eH(P).
$$
The last step uses a nonzero integer resultant. For arbitrary $Q$, write $Q=P^m Q_0$ with $Q_0$ integral and coprime to $P$, using primitivity. The same estimate holds for a nonzero constant $Q_0$ with degree zero. It follows that
$$
 \frac1e\int_I\log|Q|\,d\mu_P\ge-H(P)+\frac{md}{e}S(P)
 \ge-H(P)+\min(0,S(P)).
$$
Bounding the infimum in $V(W)$ by the integral proves the upper bound of (5).

For the lower bound take $L=\log|P|/d$, continuous on $I$. Any polynomial $W$ with $\|W-L\|_\infty\le\epsilon$ satisfies $V(W)\ge-\epsilon$ by the single test $P$, and hence $D_W(P)\ge-S(P)-2\epsilon$. Such polynomials can be written down. For $M\ge\max_I P^2$, use
$$
 W_N=\frac1{2d}\left(\log M-\sum_{j=1}^N\frac{(1-P^2/M)^j}{j}\right).
$$
The series converges uniformly since $\min_I P^2>0$. This proves (5), including equality of both suprema to $-S(P)$ when $S(P)<0$. In particular a strictly positive deficit for some real polynomial field is equivalent to $S(P)<0$.

## 4. Real roots and quadratics

If all the roots of $P$ are real and outside $I$, then $\log|P(x)|$ is concave on $I$, since its second derivative is $-\sum_i(x-z_i)^{-2}$. Both endpoint values are nonnegative by integrality. Therefore $\log|P|\ge0$ throughout the interval, and $H(P)\ge0$ by definition.

In the remaining quadratic case the roots are $z,\overline z$. Put $U=u(z)$ and $r=|U|$. Formula (4) gives
$$
 e^{2S(P)}=\left(\frac{a}{4r^2}\right)^2 |1-U^2|^2(1-r^2)^2 .
$$
Since $4r^2|z-\overline z|=|U-\overline U|(1-r^2)$, this becomes
$$
 e^{2S(P)}=|\operatorname{disc}P|\,
 \frac{|1-U^2|^2}{|U-\overline U|^2}\ge1
$$
by $|1-U^2|^2=|U-\overline U|^2+(1-r^2)^2$ and the nonzero integer discriminant.

## 5. A strictly negative cubic with rational error bounds

Take $P=85X^3+137X^2-24X+1$. Its reduction modulo 2 is $X^3+X^2+1$, with no root in the two-element field. Since the reduction has degree three and $P$ is primitive, $P$ is irreducible. Substituting its coefficients into the cubic discriminant formula gives $-23$. There is one real root $c$, and the other two are $z=x+ih$ and its conjugate, $h>0$. The evaluations
$$
 P(-9/5)=-191/25,\qquad P(-7/4)=449/64
$$
give $-9/5<c<-7/4$. Vieta's formula $2x=-137/85-c$ gives $1/16<x<1/8$. By the discriminant product,
$$
 h=\frac{\sqrt{23}}{2\cdot85^2 |z-c|^2}
 <\frac{5}{2\cdot85^2(29/16)^2}<\frac1{9000}.
$$

Write $U=u(z)$, $r=|U|$, $u(c)=-s$ with $0<s<1$. For $y=J(V)$ and $\rho=|V|$, direct expansion gives
$$
 |y|+|1-y|=\frac{\rho+\rho^{-1}}2,\quad
 4|\Im y|=(\rho^{-2}-1)|\Im V|.
 \tag{6}
$$
For the real root, $s^{-1}\le2+4|c|<46/5$. For the complex root, with $E=|z|+|1-z|$,
$$
 E-1=\frac{h^2}{|z|+x}+\frac{h^2}{|1-z|+1-x}
 \le \frac{h^2}{2x}+\frac{h^2}{2(1-x)}<9h^2 .
$$
Consequently $r^{-1}=E+\sqrt{E^2-1}<1+9h^2+5h<101/100$.
This gives $B=85/(8sr^2)<100$. Also
$$
 \Re U=\frac{4x-2}{1+r^{-2}}<-\tfrac12,
 \qquad |1+sU|^2=1+2s\Re U+s^2r^2<1 .
$$
Put $\delta=1-r^2$. Formula (6) gives $\delta^2=2r(1+r)^2(E-1)<72h^2$, and
$$
 |1-U^2|\delta\le (\delta+2|\Im U|)\delta
 =\delta^2+8r^2h<9h<1/1000 .
$$
Separating the pairs in (4) now gives the strict certificate
$$
 e^{9S(P)/2}=B^3(1-s^2)|1+sU|^4\big(|1-U^2|\delta\big)^2
 < 100^3(1/1000)^2=1.
$$
No floating point computation is used.

## 6. The unimodular change of variables

Use the letter $a_0>0$ for the leading coefficient of $f$, after changing its sign if needed. Its nonreal roots form $m=(d-1)/2$ conjugate pairs. The real root $b$ is irrational. For completeness, write $b=[a_0';a_1',\ldots]$ and let the convergents have numerators and denominators obtained by the recurrence
$$
 p_j=a_j'p_{j-1}+p_{j-2},\quad q_j=a_j'q_{j-1}+q_{j-2},
 \quad(p_{-2},p_{-1})=(0,1),\quad(q_{-2},q_{-1})=(1,0).
$$
The partial quotients after the first are positive integers. Thus $q_j\to\infty$, and eventually $1\le q_{j-1}<q_j$. Write $p=p_j,q=q_j,u=p_{j-1},v=q_{j-1}$. The determinant $pv-qu=\pm1$ follows by induction since it changes sign at every step. For the complete quotient $\tau=[a_{j+1}';a_{j+2}',\ldots]>1$, successive substitution in the continued fraction gives
$$
 b=\frac{p\tau+u}{q\tau+v},\qquad
 |qb-p|=\frac1{q\tau+v},\qquad \frac{vb-u}{qb-p}=-\tau .
$$
In particular $p/q=b+O(q^{-2})$. The inverse fractional map on roots is
$$
 T(\alpha)=\frac{v\alpha-u}{q\alpha-p}.
$$
Its denominator never vanishes at any root of $f$. Formula (1) has degree $d$ and leading coefficient in absolute value
$$
 a=a_0 |qb-p|\prod_{\alpha\ne b}|q\alpha-p| .
 \tag{7}
$$
Its roots are $T(\alpha)$. The substitutions on homogeneous degree-$d$ forms are inverse over $\mathbb Z$, so they preserve primitivity. Each transformed root generates the original root field over $\mathbb Q$, by the rational inverse map, which proves irreducibility and equality of splitting fields. Moreover
$$
 T(\alpha)-T(\gamma)=\frac{(qu-pv)(\alpha-\gamma)}
 {(q\alpha-p)(q\gamma-p)} .
 \tag{8}
$$
In the discriminant $a^{2d-2}\prod_{i<j}(T(\alpha_i)-T(\alpha_j))^2$ the denominators cancel (7) exactly, and the determinant has even exponent. Thus the discriminant is unchanged. The unique real root is $c=-\tau<-1$.

Here and below $A\asymp_f B$ means their ratio is bounded above and below by strictly positive constants depending only on $f$, for all sufficiently large $q$. For the nonreal roots
$$
 |q\alpha-p|\asymp_f q,\quad
 T(\alpha)-v/q=\frac{vp-qu}{q(q\alpha-p)},\quad
 |\Im T(\alpha)|=\frac{|\Im\alpha|}{|q\alpha-p|^2}\asymp_f q^{-2}.
 \tag{9}
$$
In view of (8), distinct transformed nonreal roots are separated by distances $\asymp_f q^{-2}$. Their real parts lie in $(0,1)$ eventually. In fact with $\lambda=\min(v/q,1-v/q)\ge1/q$, each such real part differs from $v/q$ by $O_f(q^{-2})$, so its distance to the nearer endpoint is $\asymp_f\lambda$. No lower bound independent of $q$ on $\lambda$ is needed.

For the real root write $u(c)=-s$. Since $s+s^{-1}=2+4\tau$ we have $s^{-1}\asymp \tau$ and $s<1/5$. Also $\tau|qb-p|=\tau/(q\tau+v)\asymp 1/q$. It follows from (7) that $a/s\asymp_f q^{d-2}$. The moduli of the nonreal disk coordinates tend to 1 by (6) and (9). Thus
$$
 B\asymp_f q^{d-2},
$$
which proves the height assertion in (2).

## 7. Counting the small factors in the disk product

For each conjugate pair of transformed nonreal roots, choose a representative $z_i=x_i+iy_i$, $1\le i\le m$. Put $U_i=u(z_i)$, $r_i=|U_i|$, $\delta_i=1-r_i^2$. As in Section 5,
$$
 \delta_i^2
 \le 8(|z_i|+|1-z_i|-1)
 \le 4y_i^2\left(\frac1{x_i}+\frac1{1-x_i}\right)
 \ll_f q^{-4}/\lambda .
 \tag{10}
$$
Here $\ll_f$ denotes an upper bound by a positive constant depending only on $f$ times the displayed quantity. Let $e$ be a nearest endpoint to $v/q$ and put $\sigma=2e-1$. The identity $|U_i-\sigma|^2=4r_i|z_i-e|$ implies
$$
 |1-U_iU_j|\le |U_i-\sigma|+|U_j-\sigma|\ll_f\sqrt{\lambda}.
 \tag{11}
$$
The choice of endpoint is common to all the pairs.

The four factors of (4) for an ordered pair of conjugate pairs have product
$$
 A_{ij}=|1-U_iU_j|^2|1-U_i\overline{U_j}|^2
 =16r_i^2r_j^2|z_i-z_j|^2+\delta_i\delta_j|1-U_iU_j|^2 .
$$
Indeed, $|1-U_i\overline{U_j}|^2=|U_i-U_j|^2+\delta_i\delta_j$, and the first term then follows from the difference formula for $J$. Equations (8)–(11) give $A_{ij}\ll_f q^{-4}$ in all cases and $A_{ij}\gg_f q^{-4}$ when $i\ne j$. On the diagonal,
$$
 \sqrt{A_{ii}}=|1-U_i^2|\delta_i\ge2|\Im U_i|\delta_i
 =8r_i^2|y_i|\gg_f q^{-2}
$$
by (6) and (9). Thus all $m^2$ blocks have size $\asymp_f q^{-4}$. Every factor involving the disk coordinate of the real root is between $1-s$ and $1+s$. Applying (4),
$$
 \exp(d^2 S(P_q)/2)\asymp_f q^{d(d-2)} q^{-4m^2}
 = q^{d(d-2)-(d-1)^2}=q^{-1}.
$$
This proves (2). The heights tend to infinity, so a subsequence consists of distinct polynomials. By (5), for all sufficiently large denominators the supremum of their deficits over real polynomial fields is $2\log q/d^2+O_f(1)$. The field varies with the polynomial. For any fixed continuous field the integral is bounded independently of the orbit, whereas $H(P_q)\to\infty$, so the deficits tend to minus infinity.

## 8. Verification boundary

[CubicKernel.formula](../Lean/CubicKernel.lean) proves the integral identity including diagonal terms in logarithmic form. [CubicMain.criterion](../Lean/CubicMain.lean) proves for each $T\ge0$ that there exists a **rational** polynomial field with deficit greater than $T$ if and only if $T<-S(P)$. The proof uses [LocalConverse](../Lean/LocalConverse.lean), [LocalExpose](../Lean/LocalExpose.lean) and [LocalReconstruction](../Lean/LocalReconstruction.lean). The latter recovers all the singular polynomial tests from a countable family of ordinary polynomial fields. It includes integrability and the condition of assigning no mass to roots. [CubicMain.minimal](../Lean/CubicMain.lean) applies to the real parts of arbitrary entire fields.

**A separate checked example.** The polynomial used by [CubicMain.witness](../Lean/CubicMain.lean) is $P=83X^3+199X^2-274X+77$. Its discriminant is $-23$. [CubicRoots](../Lean/CubicRoots.lean) verifies irreducibility, isolates one real root $-7/2<s<-17/5$ and a conjugate pair with representative $z$ satisfying $1/2<\Re z<3/5$ and $0<\Im z<1/40000$. In particular the polynomial has no root on the interval. [CubicDisk](../Lean/CubicDisk.lean) bounds $1/17\le |u(s)|\le 2/15$, $|u(z)|\ge99/100$ and $1-|u(z)|^2\le1/8000$. Thus [CubicPairs](../Lean/CubicPairs.lean) and [CubicHeight](../Lean/CubicHeight.lean) give the certificate
$$
 \exp(9S(P)/2)
 \le \frac{83^3\,17^3}{2^9}\left(\frac{100}{99}\right)^6
 \frac{11}{10}\left(\frac{17}{15}\right)^4 2^2
 \left(\frac{1}{8000}\right)^2 < 1 .
$$
The formal proof uses inequalities between logarithms. The rational polynomial field is obtained by existence, without an explicit bound on its degree.

The [signature classification](Signature.md) gives a second proof of the family estimate and treats all root signatures under unimodular transformations. It remains a paper proof. For context on interval factors see [Pritsker](https://arxiv.org/abs/math/0101166), and on the essential minimum see [Qu and Yang](https://arxiv.org/abs/2609.39505). The present discussion concerns the range of deficits **as the field varies**. It supplies no new numerical bound for the unweighted integer Chebyshev constant. No priority claim is made.
