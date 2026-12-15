# Real roots and the lower bound for a swept logarithmic integral

**Status.** Paper proof for independent review. [NeonOrbitAction](../Lean/NeonOrbitAction.lean) verifies the change of coordinates and real root count. The full classification remains a paper proof. The [main draft](../Orbit.pdf) sharpens the bound for no real roots to an exact infimum and treats the slope for one real root.

Let $f\in\mathbb Z[X]$ be primitive and irreducible of degree $d\ge2$, and put $I=[0,1]$. Write $F(X,Y)=Y^d f(X/Y)$ for its homogenization. For
$$
 M=\begin{pmatrix}a&b\\ c&e\end{pmatrix}\in\mathrm{GL}_2(\mathbb Z),
 \qquad T_M(t)=\frac{at+b}{ct+e},
$$
define
$$
 P_M(X)=\pm F(eX-b,a-cX),
 \tag{1}
$$
choosing the sign to make the leading coefficient $A_M=|F(e,-c)|$ positive. Thus $T_M$ acts on the **roots** of $f$, and the substitution in the binary form uses the adjugate matrix. Since $f$ has no rational root, $F(e,-c)\ne0$ and $ct+e\ne0$ at every root $t$ of $f$. The roots of $P_M$ are precisely the $T_M(t)$. The substitution is invertible over $\mathbb Z$, so primitivity is preserved. The inverse fractional transformation shows that each transformed root still has degree $d$ over $\mathbb Q$, proving irreducibility.

Let $\mathcal O_I(f)$ consist of those $P_M$ with no zero on $I$. This set is nonempty by integer translation. For $z\notin I$, let $U(z)$ be the unique solution of
$$
 J(U)=z,\qquad J(U)=\frac{(1+U)^2}{4U},\qquad 0<|U|<1 .
$$
Indeed the two solutions are reciprocal, and the unit circle maps to $I$. Let $\beta_z$ be the image of normalized arc length on that circle under
$$
 \zeta\longmapsto J\left(\frac{U(z)+\zeta}{1+\overline{U(z)}\zeta}\right).
$$
For $P\in\mathcal O_I(f)$ write $A$ for its leading coefficient, $z_i$ for its roots, $U_i=U(z_i)$ and $r_i=|U_i|$. We use the normalizations of [Exposing integral polynomials with no conjugate in the interval](CubicFamily.md), §§1–2,
$$
 \mu_P=\frac1d\sum_{i=1}^d\beta_{z_i},\qquad
 H(P)=\frac{\log A-\sum_i\log r_i}{d},\qquad
 S(P)=H(P)+\frac1d\int_I\log|P(x)|\,d\mu_P(x).
$$
In particular, $\mu_P$ is a probability measure and $H(P)\ge0$.

**Theorem.** Write $k$ for the number of real roots of $f$. Then
$$
 \inf_{P\in\mathcal O_I(f)} S(P)=-\infty
 \quad\Longleftrightarrow\quad k=1 .
$$
More precisely, the following estimates hold with constants depending only on $f$.

* If $k=0$, then $S(P)\ge (2/d)\log m_f$, where $m_f=\min_{s^2+t^2=1}|F(s,t)|>0$ on the real unit circle.
* If $k\ge2$, then $S(P)\ge H(P)-O_f(1)$. In particular, each sublevel set of $S$ in $\mathcal O_I(f)$ is finite.
* If $k=1$, the consecutive convergents of the real root give an explicit sequence $P_q\in\mathcal O_I(f)$ with
  $$
    H(P_q)=\frac{d-2}{d}\log q+O_f(1),\qquad
    S(P_q)=-\frac{2}{d^2}\log q+O_f(1).
    \tag{2}
  $$

The first two bounds hold with any probability on $I$ in place of $\mu_P$. The last assertion is the construction of the companion paper, §§6–7. We include a proof using a distance estimate that applies uniformly at both endpoints of $I$.

## 1. No real roots

Homogeneity and compactness give
$$
 |F(s,t)|\ge m_f(s^2+t^2)^{d/2}
$$
for every real pair. The minimum $m_f$ is positive because neither a real affine root nor a root at infinity exists. Write $N=(c^2+e^2)^{1/2}$. Then $A_M\ge m_f N^d$. The determinant identity
$$
 c(ex-b)+e(a-cx)=ae-bc=\pm1
$$
gives $\|(ex-b,a-cx)\|_2\ge N^{-1}$, hence $|P_M(x)|\ge m_f N^{-d}$ for every real $x$. Since $e^{dH(P_M)}\ge A_M$, we have $e^{dH(P_M)} |P_M(x)|\ge m_f^2$. Integrating the logarithm proves the first bound.

## 2. At least two real roots

Fix two distinct real roots $\beta_1,\beta_2$ of $f$. The map
$$
 (c,e)\longmapsto(c\beta_1+e,c\beta_2+e)
$$
is invertible over $\mathbb R$. Thus for some $\kappa_f>0$ one can choose $\beta$ among the two roots so that $|c\beta+e|\ge\kappa_f N$. Its image $y=T_M(\beta)$ is real and lies outside $I$.

For any nonreal root $\alpha$ put $w=T_M(\alpha)$ and $h_w=|\operatorname{Im} w|$. The determinant identities for the difference and the imaginary part give
$$
 \frac{|y-w|}{h_w}
 =\frac{|\beta-\alpha|\,|c\alpha+e|}
        {|c\beta+e|\,|\operatorname{Im}\alpha|}
 \le C_f ,
$$
where $C_f\ge1$ is uniform since $|c\alpha+e|\le N(1+|\alpha|^2)^{1/2}$ and the original root set is fixed. Using $h_w\le|x-w|$ and the triangle inequality in both directions gives
$$
 \frac{|x-y|+h_w}{C_f+2}
 \le |x-w|\le C_f(|x-y|+h_w)
 \qquad (x\in I).
$$
The function $|x-y|+h_w$ is positive and affine on $I$. For each real root $v$ of $P_M$, the same holds for $|x-v|$. Therefore
$$
 L(x)=A_M\prod_{v\ \mathrm{real}}|x-v|
              \prod_{w\ \mathrm{nonreal}}(|x-y|+h_w)
$$
has concave logarithm on $I$. Writing $m=d-k$, we have
$$
 (C_f+2)^{-m}L(x)\le |P_M(x)|\le C_f^m L(x).
$$
Both endpoint values of $P_M$ are nonzero integers. Concavity now gives
$$
 |P_M(x)|\ge [C_f(C_f+2)]^{-m}
     |P_M(0)|^{1-x}|P_M(1)|^x\ge [C_f(C_f+2)]^{-m}.
$$
This proves the second bound, including $S(P_M)\ge H(P_M)$ when all roots are real.

For finiteness, the identity $z_i=J(U_i)$ yields $|z_i|\le 1/r_i$. Each coefficient of $P$ is bounded in absolute value by
$$
 2^d A\prod_i\max(1,|z_i|)\le 2^d e^{dH(P)} .
$$
An upper bound on $S(P)$ thus bounds every integer coefficient when $k\ge2$.

## 3. A disk estimate for conjugate pairs

We record the product identity needed for the remaining case. On the unit circle, for $V=U(w)$ one has
$$
 |J(\eta)-w|=\frac{|1-\eta\overline V|\,|1-\eta V|}{4|V|}.
$$
After composing with the disk automorphism defining $\beta_z$, the logarithms of the two numerator factors are harmonic on a neighborhood of the closed disk because $|V|<1$. Their averages equal their values at zero. Consequently
$$
 \int_I\log|x-w|\,d\beta_z(x)
 =\log|1-U(z)\overline V|+\log|1-U(z)V|-\log(4|V|).
$$
The root set and its disk coordinates are invariant under complex conjugation. Summing over ordered pairs, including the diagonal, gives
$$
 \exp(d^2 S(P)/2)
 =\left(\frac{e^{dH(P)}}{2^d}\right)^d\prod_{i,j}|1-U_iU_j|.
 \tag{3}
$$

Write $\delta_i=1-r_i^2$, $D_i=\delta_i|1-U_i^2|$, and $\rho_i=\operatorname{dist}(z_i,I)$. The identity
$$
 |z_i|+|1-z_i|=(r_i+r_i^{-1})/2
$$
follows by adding the absolute values of $J(U_i)$ and $J(U_i)-1$. Bounding the sum of distances via a nearest point of $I$ gives
$$
 \delta_i^2=2r_i(1+r_i)^2(|z_i|+|1-z_i|-1)\le16r_i\rho_i .
$$
Taking imaginary parts in $4z_i=2+U_i+U_i^{-1}$ gives $2\delta_i|\operatorname{Im}U_i|=8r_i^2|\operatorname{Im}z_i|$. Since
$|1-U_i^2|^2=\delta_i^2+4(\operatorname{Im}U_i)^2$, we obtain
$$
 8r_i^2|\operatorname{Im}z_i|\le D_i\le24r_i\rho_i .
 \tag{4}
$$
For two representatives of conjugate pairs, the product of the four corresponding factors in (3) is
$$
 A_{ij}=|1-U_iU_j|^2|1-U_i\overline{U_j}|^2 .
$$
The difference formula for $J$ and
$|1-U_i\overline{U_j}|^2=|U_i-U_j|^2+\delta_i\delta_j$ yield
$$
 A_{ij}=16 r_i^2r_j^2|z_i-z_j|^2+\delta_i\delta_j|1-U_iU_j|^2 .
$$
Using
$$
 (1-U_iU_j)^2=(1-U_i^2)(1-U_j^2)+(U_i-U_j)^2,\qquad
 \delta_i\delta_j\le |1-U_iU_j|^2
$$
in the second term gives the two-sided estimate
$$
 16r_i^2r_j^2|z_i-z_j|^2
 \le A_{ij}\le32r_i^2r_j^2|z_i-z_j|^2+D_iD_j .
 \tag{5}
$$
On the diagonal $A_{ii}=D_i^2$. No condition on the position of a nearest point of $I$ is needed in (4)–(5).

## 4. Exactly one real root

Let $\beta$ be the real root of $f$, necessarily irrational. Write $p/q,h/\ell$ for successive simple continued fraction convergents with $p/q$ the later one. For all sufficiently large indices,
$$
 1\le \ell<q,\qquad p\ell-qh=\pm1,\qquad
 \beta=\frac{p\tau+h}{q\tau+\ell}
$$
where $\tau>1$ is the next complete quotient. These identities follow by multiplying the continued fraction matrices
$\left(\begin{smallmatrix}a_j&1\\1&0\end{smallmatrix}\right)$ through the partial quotient for $p/q$ and applying the resulting matrix to $\tau$. The denominator recurrence gives $q\to\infty$.

Use $M=\left(\begin{smallmatrix}\ell&-h\\q&-p\end{smallmatrix}\right)$. Formula (1) gives, up to the sign chosen there,
$$
 P_q(X)=F(pX-h,qX-\ell),\qquad
 T_M(t)=\frac{\ell t-h}{qt-p}.
$$
In particular $T_M(\beta)=-\tau<-1$, so $P_q\in\mathcal O_I(f)$. For every nonreal root $\alpha$, write $z=T_M(\alpha)$. We have
$$
 |q\beta-p|=\frac1{q\tau+\ell},\qquad
 |q\alpha-p|\asymp_f q,\qquad
 z-\frac{\ell}{q}=\frac{\ell p-qh}{q(q\alpha-p)},\qquad
 |\operatorname{Im}z|=\frac{|\operatorname{Im}\alpha|}{|q\alpha-p|^2}.
$$
Here and below $\asymp_f$ denotes two-sided bounds by positive constants depending only on $f$. Thus $\operatorname{dist}(z,I)\ll_f q^{-2}$, $|\operatorname{Im}z|\asymp_f q^{-2}$, and $r=|U(z)|\to1$ by the focal distance identity. For any distinct nonreal roots $\alpha,\gamma$, the distance of their images is
$$
 \frac{|\alpha-\gamma|}{|q\alpha-p|\,|q\gamma-p|}\asymp_f q^{-2}.
$$

The leading coefficient of $P_q$ is
$$
 A=|\operatorname{lc}(f)|\,|q\beta-p|\prod_{\alpha\ne\beta}|q\alpha-p|
 \asymp_f q^{d-2}/\tau .
$$
For the image of $\beta$, its disk radius $s$ satisfies $s+s^{-1}=2+4\tau$, hence $s<1/5$ and $s^{-1}\asymp\tau$. It follows that $e^{dH(P_q)}\asymp_f q^{d-2}$, uniformly even when the complete quotients are unbounded.

There are $m=(d-1)/2$ nonreal conjugate pairs. For each ordered pair of representatives, (4)–(5) give $A_{ij}\asymp_f q^{-4}$, using $A_{ii}=D_i^2$ when $i=j$. Every factor in (3) involving the real root lies between $1-s$ and $1+s$. Therefore
$$
 \exp(d^2 S(P_q)/2)\asymp_f q^{d(d-2)-4m^2}=q^{-1}.
$$
This proves (2) and completes the classification.


