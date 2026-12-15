# Finite orbit estimates at the weighted integer Chebyshev threshold

Research note, 15 December 2026. The linked Lean statements cover finite orbits of arbitrary location in the complex plane. The constants in the stability estimates are existential. No claim of priority or peer review is made.

## 1. The result

Let $I=[0,1]$ and let $f=\Re F|_I$ with $F$ entire. Use the actual positive degree $m$ of each integer polynomial in

$$
D(f)=\sup_{P\in\mathbb Z[X],\ m=\deg P>0}
-\frac1m\log\|P e^{-mf}\|_I.
$$

A pair $(\mu,J)$ is feasible if $\mu$ is a probability on $I$ and every nonzero integer polynomial $P$ has integrable log absolute value, zero mass at its roots, and $\int\log |P|\,d\mu\ge-J\deg P$. By [interval rigidity](../Lean/ChebRigidity.lean) there is a unique minimizing pair $(\mu_f,J_f)$ for $J+\int f\,d\mu$. Its objective is $D(f)$ and $\mathcal I(\mu_f)=-2J_f$, where $\mathcal I(\mu)=\iint\log|x-y|\,d\mu(x)d\mu(y)$.

Let $R$ be irreducible in $\mathbb Z[X]$, of degree $d>0$ and positive leading coefficient $a$. Let $\tau_R$ be the uniform probability on its complex roots. Write

$$
J(u)=\frac{(1+u)^2}{4u},\quad J(u_z)=z,\quad 0<|u_z|\le1,\quad
G(z)=-\log|u_z|,\quad q(z)=1-|u_z|^2.
$$

Here $J(u)$ denotes the disk parametrization. The real allowance $J_f$ will always have a subscript. Equivalently $e^{G(z)}=s+\sqrt{s^2-1}$ for $s=|z|+|z-1|$ by [SweepClassical](../Lean/SweepClassical.lean). For $\zeta$ uniform on the unit circle let $\beta_z$ be the law on $I$ of $J((u_z+\zeta)/(1+\bar u_z\zeta))$. At a boundary parameter this is the point mass at $z$. The possible zero denominator is a null event.

Set
$$
H_R=\frac{\log a}{d}+\tau_R G,\quad
W_R=\frac{\log a}{d}+\tau_R\log^+|z|,\quad
Q_R=\tau_R q,\quad
h_f(R)=H_R+\frac1d\sum_{R(z)=0}\int f\,d\beta_z .
$$

In particular $W_R$ is the usual absolute logarithmic height expressed through the archimedean roots and the leading coefficient. The Lean statements use this explicit formula. When all roots are in $I$, $h_f(R)=d^{-1}\log a+\tau_R f$.

**Theorem.** For constants $C,A,\delta_0>0$ depending only on $f$, put

$$
b_C(d)=\frac{C+4+4\log(d+1)}d,\qquad
Z=\frac A{\log\log(1/\delta)} .
$$

For every $R$ as above, $D(f)\le h_f(R)+b_C(d)$. If $0<\delta\le\delta_0$ and $h_f(R)+b_C(d)\le D(f)+\delta$, then the denominator of $Z$ is positive and

$$
\frac{\log|\operatorname{disc}R|}{d^2}+\frac{Q_R^2}{8}\le Z .
$$

For every real test $g$ on $\mathbb C$ satisfying $|g(z)-g(w)|\le\min(1,|z-w|)$, one has

$$
\left|\tau_R g-\int_I g(x)\,d\mu_f(x)\right|
\le \sqrt{2\sqrt{8Z}}+\frac1{d+1}+\sqrt{2Z}.
$$

The two heights satisfy
$$
\max(|H_R-J_f|,|W_R-J_f|)
  \le \delta+b_C(d)+\frac{A}{\sqrt{\log\log(1/\delta)}}.
$$

See [RadialRate.finite](../Lean/RadialRate.lean), [RadialUniform.finite](../Lean/RadialUniform.lean) and [RadialHeights.bound](../Lean/RadialHeights.lean). The statements quantify their constants separately. Enlarging $C,A$ and decreasing $\delta_0$ gives a common choice. The size of the constants and the range of the estimates have not been optimized.

**Qualitative consequence.** Every injective sequence has lower limit of $h_f$ at least $D(f)$. When $h_f\to D(f)$ the original complex probabilities converge weakly to the image of $\mu_f$, both heights tend to $J_f$, and normalized log discriminants tend to zero. For two such sequences, eventually different from one another termwise, the log absolute resultant divided by the product of the degrees tends to zero. These implications have a separate [direct proof](../Lean/SweepLimit.lean). Bounded $H_R$ forces degree growth along an injective sequence by [integer interpolation](../Lean/SweepHeight.lean). In the direct proof a single norm witness excludes all its nondivisors from a fixed subthreshold level.

## 2. A probability satisfying all tests at finite degree

Fix $0<r<1$. Replace $u_z$ by $r u_z$ in the circle formula for $\beta_z$ to obtain $\nu_{r,z}$, and let $\rho_r=d^{-1}\sum_z\nu_{r,z}$. Write
$$
 B_r(z,w)=\log|1-r\bar u_z u_w|+\log|1-r u_z u_w|-\log4,\qquad
 L(r)=\log4-2\log(1-r).
$$

The [one-point](../Lean/RadialExact.lean) and [two-point](../Lean/RadialPair.lean) integration formulas hold even at $z=w$,
$$
 \int\log|x-w|\,d\nu_{r,z}(x)=G(w)+B_r(z,w),\qquad
 \iint\log|x-y|\,d\nu_{r,z}(x)d\nu_{r,w}(y)=B_{r^2}(z,w).
$$
Both assertions include integrability. All mixtures use finite sums. No global measurable choice of $u_z$ is required.

Define $\ell(z,w)=\log|z-w|$ for distinct points and $\ell(z,z)=0$ for an omitted diagonal. The [kernel estimate](../Lean/RadialKernel.lean) reads
$$
 B_r(z,w)\ge \ell(z,w)-G(z)-G(w)
 +\frac{q(z)q(w)}8+\log r-\mathbf 1_{z=w}L(r).
$$

Indeed, for $|t|\le1$, $|1-rt|^2-r|1-t|^2=(1-r)(1-r|t|^2)\ge0$. At $r=1$ the difference of the squares $|1-\bar u_z u_w|^2-|u_z-u_w|^2$ is $q(z)q(w)$. The larger square is at most four, giving the factor $1/8$ after taking logs. On the diagonal both moduli in $B_r$ are at least $1-r$. The inequality $q\le2G$ absorbs the diagonal defect.

In the sum over roots of $R$, any given test root incurs the diagonal cost at most once. For a different irreducible test the resultant has absolute value at least one. For the self test the discriminant supplies the off-diagonal estimate. Factorization extends the bound to every nonzero integer polynomial with its multiplicities. Consequently [RadialRepair.feasible](../Lean/RadialRepair.lean) gives the feasible pair
$$
 (\rho_r,H_R+c_r),\qquad c_r=L(r)/d-\log r .
$$
Keeping the degree corrections in the double sum gives the stronger [finite energy inequality](../Lean/RadialEnergy.lean)
$$
 \mathcal I(\rho_r)+2(H_R+c_r)
 \ge\frac{\log|\operatorname{disc}R|+2\log a}{d^2}
 +\frac{Q_R^2}{8}+\frac{2L(r)-L(r^2)}d .
$$

The last term is nonnegative. The same circle variable couples the radial and unmodified disk maps. [RadialField](../Lean/RadialField.lean) bounds the change of the field average by $C\sqrt{1-r}$ for a Lipschitz constant on $I$. With $r=1-(d+1)^{-2}$ the sum $c_r+C\sqrt{1-r}$ is at most $b_C(d)$ by [RadialScale](../Lean/RadialScale.lean). Applying [the interval stability estimate](../Lean/ChebRate.lean) now proves the discriminant and defect bound.

## 3. From the energy difference to the original roots

Put $\mathcal E(\rho,\mu)=-\mathcal I(\rho-\mu)$, with the mixed terms interpreted by bilinearity. The midpoint estimate gives $\mathcal E(\rho_r,\mu_f)\le 4Z$. For probabilities of finite logarithmic energy on $I$ the series for $-\log|x-y|$ in powers of $k=1-|x-y|$ gives a sum of nonnegative quadratic forms. Indeed $k(x,y)$ is the length of the set of cuts $t\in I$ putting $x,y$ on the same side. Restricting both measures to each side and integrating in $t$ proves positivity for every power by induction. The first term is exactly twice the squared $L^2$ distance between the distribution functions. See [HatPositive](../Lean/HatPositive.lean), [HatExpansion](../Lean/HatExpansion.lean) and [HatSeries](../Lean/HatSeries.lean).

For a unit Lipschitz function, the fundamental theorem of calculus and Cauchy–Schwarz thus give a difference of means at most $\sqrt{\mathcal E/2}$ by [HatTest](../Lean/HatTest.lean). This is a convenient nonsharp interval transport inequality. The [coupling back to the original roots](../Lean/RadialTransport.lean) costs at most $\sqrt{2 Q_R}+\sqrt{1-r}$ for the tests in the theorem. The height comparison also uses [the pointwise estimate](../Lean/SweepMetric.lean) $0\le G(z)-\log^+|z|\le 2q(z)$. No first moment bound on the unmodified complex roots is used.

## 4. Resultants with moving lists of exceptional tests

Call $P$ exceptional if it is a positive-leading irreducible of positive degree and $h_f(P)<D(f)$. Such a polynomial gives an active constraint at $\mu_f$. More precisely, [SweepExceptional](../Lean/SweepExceptional.lean) constructs positive weights $w_P$ depending on the individual deficit and discriminant, with $\sum w_P\deg P\le1$ over every finite sublist. They also give a simultaneous bound on the logarithmic slacks of every feasible pair.

For any finite sublist $S$ excluding $R$ and the degree-dependent $r$ from Section 2, [RadialRate.fixed](../Lean/RadialRate.lean) gives
$$
 \sum_{P\in S} w_P\left(
 \frac{\log|\operatorname{Res}(R,P)|}{d}+
 \frac{Q_R}8\sum_{P(w)=0}q(w)+\frac{L(r)}d\deg P\right)
 \le h_f(R)+b_C(d)-D(f).
$$

This bound permits $S$ to vary with $R$. In particular any single fixed exceptional test gives a bound with only the moving degree in the denominator. The direct limit argument [SweepFixed.limit](../Lean/SweepFixed.lean) applies to any fixed irreducible test active at the limiting pair. [RadialRate.cross](../Lean/RadialRate.lean) gives a separate two-orbit bound using a common radius.

## 5. Scope and prior work

* The unweighted identification with an essential minimum, Montgomery's conclusion and a strong realization statement already appear in [Qu and Yang, Theorem 1.6 and Section 9](https://arxiv.org/pdf/2609.39505#page=73). The [weighted realization argument](UnitInterval.md#6-actual-orbit-limits-and-where-existence-enters) also uses external theorems. The Lean development establishes the finite inequalities and the implications for sequences. It does not construct the approximating sequences.
* [Burgos Gil, Menares, Qu and Sombra](https://arxiv.org/abs/2601.18978) study essential minima by linear programming. [Ballaÿ and Sombra, Section 6](https://arxiv.org/pdf/2407.14978#page=30) relate equidistribution to differentiability. Quantitative regularization in arithmetic equidistribution has substantial precedent, including [Favre and Rivera-Letelier](https://arxiv.org/abs/math/0407471).
* Transport controlled by logarithmic energy is classical in this context. Compare [Popescu, Theorem 1 and Corollary 3](https://arxiv.org/pdf/1209.2970#page=7) and [Chafaï, Hardy and Maïda, Theorem 1.1](https://arxiv.org/pdf/1610.00980#page=6). The triangular-kernel series here is a route to a formal bound.
* The proposed contribution to check is the simultaneous repair of every polynomial test, the positive defect and discriminant terms retained under that repair, and their use at this particular weighted minimum. A search through 15 December 2026, including a separate check for the preceding three days, did not identify an exact match. The [Zhang–Zagier Lean certificate](https://github.com/tejasvi/zhang-zagier-lower-bound) concerns a different height and a numerical lower bound. Searches of papers and code are incomplete and can miss very recent work.
* The [finite-place note](FinitePlaces.md) now gives a formal proof in chordal and polynomial coordinates. Nothing here asserts convergence for the zero counting measures of arbitrary reducible integer polynomials minimizing the uniform norm.
