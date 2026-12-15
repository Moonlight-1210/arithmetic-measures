# The integer self-test and continued fraction digits on a unimodular orbit

**Status.** Research note for independent review. [DigitBlocks](../Lean/DigitBlocks.lean) verifies the real diagonal and the inequalities for individual pairs in the disk product. [NeonDigitLower](../Lean/NeonDigitLower.lean) verifies the factorization lower bound and the height comparisons for the specified root data. [NeonCF](../Lean/NeonCF.lean) verifies the continued fraction and lattice estimates. See the [main draft](../Orbit.pdf) for the stronger reduction and counting results. For the connection with polynomial fields see the [sign criterion](CubicFamily.md) and for the other root signatures see the [classification](Signature.md).

## 1. Setup and results

Fix a primitive irreducible $f\in\mathbb Z[X]$ of odd degree $d=2m+1\ge3$ with exactly one real root $\beta$. Take its leading coefficient $a_0>0$ by changing sign if necessary. Write the other roots as $\alpha_i,\overline{\alpha_i}$ for $1\le i\le m$, with $\Im\alpha_i>0$. For
$$
 T=\begin{pmatrix}a&b\\c&h\end{pmatrix}\in {\rm GL}_2(\mathbb Z),\qquad
 T\xi=\frac{a\xi+b}{c\xi+h},
$$
let $P_T$ be $(a-cX)^d f((hX-b)/(a-cX))$ with its sign chosen to have positive leading coefficient. Call $T$ admissible when $T\beta\notin[0,1]$. This is exactly the condition that $P_T$ have no zero in the interval. No root of $f$ is rational, so no denominator vanishes. The homogeneous substitutions have integral inverses. Primitivity follows, and irreducibility follows from $\mathbb Q(T\xi)=\mathbb Q(\xi)$ for each root. The absolute leading coefficient is $a_0\prod_\xi |c\xi+h|$, where $\xi$ runs over the roots of $f$. The identity
$$
 |T\xi-T\eta|=\frac{|\xi-\eta|}{|c\xi+h|\,|c\eta+h|}
 \tag{1}
$$
and its signed version show directly that the discriminant is unchanged.

Use $J(u)=(2+u+u^{-1})/4$ and choose $u(z)$ with $J(u(z))=z$, $0<|u(z)|<1$ for $z\notin[0,1]$. The two solutions are reciprocal and $J$ maps the unit circle onto $[0,1]$, proving existence and uniqueness. Write $\nu_z$ for the pushforward of normalized circle measure under $\zeta\mapsto J((u(z)+\zeta)/(1+\overline{u(z)}\zeta))$. For a transformed polynomial $P$ with roots $z_k$ and leading coefficient $L>0$, set
$$
 \mu_P=d^{-1}\sum_k\nu_{z_k},\qquad
 H(P)=d^{-1}\left(\log L-\sum_k\log|u(z_k)|\right),\qquad
 S(P)=H(P)+d^{-1}\int\log |P|\,d\mu_P .
$$
Define
$$
 E(T)=e^{d^2 S(P_T)/2},\qquad Y(T)=e^{d H(P_T)},\qquad
 \Psi(T)=E(T)Y(T)^{1/(d-2)} .
$$
Let $\beta=[b_0;b_1,b_2,\ldots]$ be the regular continued fraction with convergents $p_j/q_j$, indexed from $j=0$. Define the denominator cutoff
$$
 Q(T)=\max(|a|,|a-c|),\qquad
 D(X)=\max_{j\ge0,\ q_j\le X} b_{j+1}.
$$
Thus $Q$ uses the two linear forms that test the endpoints of the interval. It depends on the representing matrix. The following infimum is over matrices. The assertions without a cutoff depend only on the polynomials. All implicit constants in $\ll_f,\gg_f,\asymp_f$ are positive and may depend on $f$.

**Theorem.** For all sufficiently large real $X$,
$$
 \boxed{\quad
 \inf_{\substack{T\ {\rm admissible}\\Q(T)\le X}}\Psi(T)
 \ \asymp_f\ (1+D(X))^{-1/2} .\quad}
 \tag{2}
$$
In particular,
$$
 \inf_{T\ {\rm admissible}}\exp\left(\frac{d^2}2 S(P_T)+\frac{d}{d-2}H(P_T)\right)>0
 \quad\Longleftrightarrow\quad
 \sup_{j\ge1} b_j<\infty .
 \tag{3}
$$
Independently of the boundedness of the digits, Roth's theorem implies
$$
 \boxed{\quad\liminf_{\substack{T\ {\rm admissible}\\H(P_T)\to\infty}}
 \frac{S(P_T)}{H(P_T)}=-\frac{2}{d(d-2)} .\quad}
 \tag{4}
$$
The lower limit in (4) is over the whole restricted orbit. A sequence chosen in some other way need not attain it. The equivalence (3) gives no decision about bounded digits for any particular algebraic irrational of degree greater than two.

## 2. A uniform lower bound from the ordered disk product

Put $w_\xi=u(T\xi)$, $r_\xi=|w_\xi|$ and $M_\xi=|c\xi+h|/r_\xi$. Use
$$
 A=|a\beta+b|,\qquad B=|(a-c)\beta+b-h|,\qquad
 N=\max(|a|,|b|,|c|,|h|).
$$
For every admissible matrix,
$$
 Y=a_0\prod_\xi M_\xi,\qquad
 E=2^{-d^2}Y^d\prod_{\xi,\eta}|1-w_\xi w_\eta|.
 \tag{5}
$$
For clarity, the second identity includes the diagonal. For $|\zeta|=1$ and $v=u(z)$,
$$
 |J(\zeta)-z|=\frac{|1-\zeta v|\,|1-\zeta\bar v|}{4|v|}.
$$
Composing with the disk automorphism defining $\nu_{T\xi}$, the mean-value property for the two harmonic logarithms evaluates their means at $w_\xi$. All parameters are strictly inside the disk. Summing over the roots, using conjugation symmetry and the constant factor $L$, gives (5).

There is an exact formula for $M_\xi$. For $y=J(w)$, $r=|w|$,
$$
 |y|+|1-y|=\frac{r+r^{-1}}2 .
$$
Set $L_\xi=|a\xi+b|+|(a-c)\xi+b-h|$. Then
$$
 M_\xi=L_\xi+\sqrt{L_\xi^2-|c\xi+h|^2},\qquad
 M_\beta=(\sqrt A+\sqrt B)^2 .
 \tag{6}
$$
Indeed, for the real root, the two signed endpoint forms have the same sign by admissibility, so $|c\beta+h|=|A-B|$. Each fixed nonreal $\xi$ gives an invertible real-linear map $(v,w)\mapsto v\xi+w$ from $\mathbb R^2$ to $\mathbb C$, and the two rows $(a,b),(a-c,b-h)$ determine $T$ by subtraction. Thus $M_\xi\asymp_f N$ for all nonreal roots. Moreover
$$
 1=|a((a-c)\beta+b-h)-(a-c)(a\beta+b)|
 \le Q(T)(A+B).
$$
It follows, writing $Q=Q(T)\ge1$, that
$$
 Y\asymp_f N^{d-1}(A+B)
 \gg_f N^{d-1}/Q
 \gg_f N^{d-2},\qquad Y\gg_f Q^{d-2}.
 \tag{7}
$$
Here $Q\le2N$. In particular bounded height allows only finitely many matrices.

We claim the following lower bound with an explicit constant,
$$
 E\ge c_f\sqrt{AB},\qquad
 c_f=2a_0^d\prod_i|\beta-\alpha_i|^2
                   \prod_{i,j}|\alpha_i-\overline{\alpha_j}|^2>0 .
 \tag{8}
$$
Write $t=w_\beta\in(-1,1)$, $U_i=w_{\alpha_i}$, $r_i=|U_i|$, $M_i=M_{\alpha_i}$, and $\delta_i=1-r_i^2$. The real diagonal contributes
$$
 1-t^2=4|t|\sqrt{|T\beta(T\beta-1)|}=4\sqrt{AB}/M_\beta.
$$
Each real and complex pair of root groups contributes four ordered factors, with product
$$
 |1-tU_i|^4\ge
 |1-tU_i|^2|t-U_i|^2
 =\frac{16|\beta-\alpha_i|^2}{M_\beta^2M_i^2}.
 \tag{9}
$$
This uses $|1-tU_i|^2-|t-U_i|^2=(1-t^2)\delta_i$ and
$$
 |u-v|\,|1-uv|=4|uv|\,|J(u)-J(v)|.
 \tag{10}
$$
For each ordered pair $i,j$ of conjugate pairs, use (10) with $u=U_i$, $v=\overline{U_j}$. The product of the four factors is
$$
 \begin{aligned}
 C_{ij}
 &=|1-U_iU_j|^2\,|1-U_i\overline{U_j}|^2\\
 &=\frac{16|\alpha_i-\overline{\alpha_j}|^2}{M_i^2 M_j^2}
       +\delta_i\delta_j\,|1-U_i\overline{U_j}|^2 .
 \end{aligned}
 \tag{11}
$$
The first term is strictly positive even when $i=j$. The powers of $M_\beta$ and $M_i$ in all denominators are $1+2m=d$ and $2+4m=2d$, respectively. They cancel $Y^d/a_0^d$ in (5). The remaining factor $2^{-d^2}4\cdot16^{m+m^2}$ is 2. This proves (8).

## 3. A family realizing individual digits

The initial vectors $(q_{-1},p_{-1})=(0,1)$, $(q_0,p_0)=(1,b_0)$ obey the recurrence $(q_{j+1},p_{j+1})=b_{j+1}(q_j,p_j)+(q_{j-1},p_{j-1})$. In particular the consecutive determinants alternate between $1$ and $-1$. Take any sufficiently large $j$ and write
$$
 p=p_j,\ q=q_j,\quad u=p_{j-1},\ v=q_{j-1},\qquad
 \tau=[b_{j+1};b_{j+2},\ldots]>1 .
$$
Use the **sum** of successive rows,
$$
 (a,b)=(q,-p),\qquad (c,h)=(q+v,-p-u).
 \tag{12}
$$
The convergent determinant is $\pm1$, so (12) is unimodular. The formulas
$$
 \beta=\frac{p\tau+u}{q\tau+v},\qquad
 v\beta-u=-\tau(q\beta-p)
$$
follow by expanding the continued fraction. They give
$$
 T\beta=-\frac1{\tau-1}<0,\qquad
 A=\frac1{q\tau+v},\quad B=\frac{\tau}{q\tau+v},\quad
 Q=q,\quad N\asymp_f q.
 \tag{13}
$$
In particular $Y\asymp_f q^{d-2}$ by (7), uniformly even when $\tau$ approaches 1 or infinity.

We show that the lower bound (8) is asymptotically an equality along (12). The more precise estimates are
$$
 \begin{aligned}
 E&=c_f\sqrt{AB}\left(1+O_f(q^{-3/2})\right),\\
 Y&=|f'(\beta)|\,(q+v)^{d-1}(\sqrt A+\sqrt B)^2
                      \left(1+O_f(q^{-3/2})\right).
 \end{aligned}
 \tag{14}
$$
Write $z_i=T\alpha_i=x_i+iy_i$, $\theta=q/(q+v)$, $\lambda=1-\theta=v/(q+v)$. Then $1/2<\theta<1$ and $1/(2q)\le\lambda<1/2$ for all sufficiently large $j$. Since $|c\beta+h|\le A+B=O(1/q)$, (1) and the determinant give
$$
 \begin{aligned}
 |c\alpha_i+h|&=c|\alpha_i-\beta|(1+O_f(q^{-2})),\\
 z_i&=\theta+O_f(q^{-2}),\qquad |y_i|\asymp_f q^{-2},\\
 |z_i-z_j|&\ll_f q^{-2}.
 \end{aligned}
 \tag{15}
$$
All $y_i$ have the same sign, the sign of the determinant. For all sufficiently large $q$ we have $x_i\ge1/3$ and $1-x_i\asymp_f\lambda$. Consequently
$$
 0\le |z_i|+|1-z_i|-1
 =\frac{y_i^2}{|z_i|+x_i}+\frac{y_i^2}{|1-z_i|+1-x_i}
 \ll_f q^{-4}/\lambda .
$$
The focal identity preceding (6) implies
$$
 1-r_i\le\delta_i\ll_f q^{-2}/\sqrt{\lambda}\ll_f q^{-3/2}.
 \tag{16}
$$
Inserting (15) and (16) into $M_i$ proves the estimate for $Y$, since $a_0\prod_i|\alpha_i-\beta|^2=|f'(\beta)|$.

For the estimate of $E$, first consider (9). The identity $(1+r_i^{-2})\Re U_i=4x_i-2$ gives $\Re U_i\ge-O_f(q^{-2})$. As $-1<t<0$, this ensures $|1-tU_i|\gg1$. The discarded quantity $(1-t^2)\delta_i$ is $O_f(q^{-3/2})$, so (9) has relative error $O_f(q^{-3/2})$.

For (11) note that
$$
 |\Im U_i|\delta_i=4r_i^2 |y_i|,
$$
so $|\Im U_i|\gg_f\sqrt\lambda$ by (15) and (16). The signs of all $\Im U_i$ agree. Therefore
$$
 |1-U_iU_j|\ge |U_i-\overline{U_j}|\gg_f\sqrt{\lambda}.
$$
Apply (10) now to $U_i,U_j$, without conjugating, to obtain
$$
 |U_i-U_j|\ll_f q^{-2}/\sqrt\lambda,\qquad
 |1-U_i\overline{U_j}|^2=|U_i-U_j|^2+\delta_i\delta_j
     \ll_f q^{-4}/\lambda .
$$
Hence the second term in (11) is $O_f(q^{-8}/\lambda^2)$, while the first is $\asymp_f q^{-4}$. The relative error $O_f(q^{-4}/\lambda^2)$ is $O_f(q^{-2})$. Multiplication of the fixed number of factors proves (14).

Since $q_{j+1}=b_{j+1}q+v$ and $b_{j+1}<\tau<b_{j+1}+1$, we have proved the uniform estimates
$$
 E\asymp_f (q_j q_{j+1})^{-1/2},\qquad
 \Psi\asymp_f(1+b_{j+1})^{-1/2}.
 \tag{17}
$$
The construction requires no hypothesis on the digits before or after $b_{j+1}$.

## 4. The finite cutoff

For $1\le k\le X$, choose the largest $j$ with $q_j\le k$, so $k<q_{j+1}$. The two consecutive pairs form a lattice basis by their determinant. Write
$$
 (k,\ell)=m'(q_j,p_j)+n'(q_{j-1},p_{j-1})
$$
for integers $m',n'$. Then $|k\beta-\ell|=|m'-\tau n'|\,|q_j\beta-p_j|$. If $|m'-\tau n'|<1$, the case $n'=0$ forces $k=0$, the case $n'>0$ forces $m'\ge b_{j+1}n'$ and $k\ge q_{j+1}$, and the case $n'<0$ forces $k<0$. Thus for every $\ell\in\mathbb Z$,
$$
 |k\beta-\ell|\ge \frac1{q_j\tau+q_{j-1}}
 \ge \frac1{k(D(X)+2)} .
 \tag{18}
$$
For $Q(T)\le X$, use (18) on the two endpoint forms, changing signs if needed. A zero coefficient of $\beta$ gives a nonzero integer by unimodularity. Hence
$$
 \min(A,B)\ge\frac1{Q(D(X)+2)},\qquad
 \max(A,B)\ge\frac1{2Q}.
$$
The second bound is the determinant estimate of Section 2. Combining (7) and (8) gives $\Psi\gg_f (1+D(X))^{-1/2}$. For the opposite inequality choose a maximizing index $j$ and apply (17) with $Q=q_j\le X$. If all maximizing indices are among the finitely many omitted initial indices, $D(X)$ is bounded by a constant depending on $f$ and a fixed admissible member of (12) suffices for large $X$. This proves (2) and (3).

## 5. The limiting slope

The only deep external input in this section is [K. F. Roth, *Rational approximations to algebraic numbers*, Mathematika 2 (1955), 1–20](https://doi.org/10.1112/S0025579300000644). For the fixed algebraic irrational $\beta$ and each $\varepsilon>0$, this gives
$$
 |k\beta-\ell|\gg_{f,\varepsilon} |k|^{-1-\varepsilon}
 \quad(k,\ell\in\mathbb Z,\ k\ne0).
$$
One absorbs the finitely many exceptional reduced fractions into the constant. Clearing any common factor preserves the bound. Consequently $\min(A,B)\gg_{f,\varepsilon}Q^{-1-\varepsilon}$, including the zero-coefficient case as before. Since $\max(A,B)\ge1/(2Q)$, equations (7) and (8) give
$$
 \log E\ge -(1+\varepsilon/2)\log Q-O_{f,\varepsilon}(1)
 \ge -\frac{1+\varepsilon/2}{d-2}\log Y-O_{f,\varepsilon}(1).
$$
Divide by $\log Y$, use $S/H=(2/d)\log E/\log Y$, and let $\varepsilon\downarrow0$. This yields the lower bound in (4). On the sequence (12), equation (17) gives $E\ll_f q_j^{-1}$ and (14) gives $Y\asymp_f q_j^{d-2}$. Thus (4) follows, and this particular sequence attains the limiting slope.

## 6. Scope

Equations (2), (3) and (14) are elementary consequences of the ordered disk product, the unimodular determinant and continued fraction identities. Equation (4) uses Roth's theorem and gives no effective constant at the critical exponent. The statements concern the restricted unimodular orbit of one fixed form. No distribution law for algebraic continued fractions is used or deduced. This is an analytic proof for review. The uniform asymptotics and the full theorem have not been verified in Lean.



