# A linear cost for local roots near the integer Chebyshev threshold

Research note for independent review, 15 December 2026

Write $D=D(0)=-\log t_{\mathbf Z}([0,1])$. For an irreducible integer polynomial $R$ of degree $d>0$ with positive leading coefficient $a$, let $H_R$ be the [interval Green height](FiniteSweep.md#1-the-result), and set

$$
T_R=\frac{\log|\operatorname{disc}R|+2\log a}{d^2}+\frac{Q_R^2}8 .
$$

Here $Q_R$ is the mean disk defect defined in the [self-test note](SelfTest.md). Let $k_p$ be the number of distinct roots in $\mathbf Q_p$, equivalently the number of linear factors over that field. The complex roots are unrestricted.

## 1. The unweighted interval

**Theorem.** There is a constant $c>0$ such that every such $R$ of degree $d>1$ satisfies

$$
c k_2\le d(H_R-D)+\min\{2\log(d+2)+2,\ 6d\exp(-dT_R/2)\}.
$$

Consequently $H_R\le D+\log(d+2)/d$ implies $k_2=O(\log(d+2))$. A positive proportion of rational roots at 2 forces a positive asymptotic height gap, linear in that proportion. [LocalPenalty.penalty and logarithmic](../Lean/LocalPenalty.lean) give the finite statements. The constants depend on the exceptional tests and are existential.

*Proof.* The three linear tests $X,X-1,2X-1$ are exceptional. The three centres $0,1,1/2$ meet all residue classes of the projective line over the field with two elements. At every rational root the distance to at least one centre is at most $1/2$. The mixed [energy identity](FinitePlaces.md) gives

$$
k_2\log 2\le \log|R(0)|+\log|R(1)|+\log|\operatorname{Res}(R,2X-1)|.
$$

For each test $P$, multiply its log resultant by its positive weight $w_P$. The [finite slack estimate](../Lean/LocalLinear.lean) at radius $d/(d+2)$ bounds this by $d(H_R-D)+2\log(d+2)+2$. The adaptive radius in [RadialUnit](../Lean/RadialUnit.lean) bounds it by $d(H_R-D)+6d\exp(-dT_R/2)$. Adding the three inequalities after division by the weights gives the result with $c=(\log 2)/\sum_P w_P^{-1}$. See [LocalBinary](../Lean/LocalBinary.lean) and [LocalCountTwo](../Lean/LocalCountTwo.lean).

## 2. When a single obstruction suffices

There is $B>0$ such that, for $d>2$ and $H_R\le D+B/d$, any one of the following conditions implies the bound below.

* The degree drops modulo 2 or the reduction has a common factor of positive degree with $X^4-X$.
* There is a linear or quadratic factor over $\mathbf Q_2$.
* Some root $z$ in $\mathbf C_2$ satisfies $|z^4-z|_2<1$.
* At least one resultant with $X,X-1,2X-1,5X^2-5X+1$ has absolute value different from one.

The conclusion of [LocalForce.force](../Lean/LocalForce.lean) is

$$
T_R\le\frac{2\log d-2\log B}{d}.
$$

In particular $\log|\operatorname{disc} R|\le 2d\log d-2d\log B$. The same rate for $T_R$ bounds the sum of normalized local energies over **all** primes, the sum of squared excess concentrations, and the squared mean disk defect divided by eight. Compare [LocalForce.consequences](../Lean/LocalForce.lean) and [LocalScarcity](../Lean/LocalScarcity.lean).

*Proof.* For any finite collection of exceptional tests, [LocalDichotomy.alternative](../Lean/LocalDichotomy.lean) gives such a constant in the weighted setting. Indeed an absolute resultant greater than one costs at least $\log 2$. The weighted exponential estimate then implies $d\exp(-dT_R/2)\ge B$ if the score is at most $D(f)+B/d$. Take logarithms.

The fourth test is exceptional because $D>\frac12\log 5$. For this strict inequality use the polynomial $x^2(1-x)^2(2x-1)$. Its squared norm on the interval is at most $1/3125$, and the [strict interval inequality](../Lean/ChebStrict.lean) excludes equality at the limiting constant. See [LocalFive](../Lean/LocalFive.lean).

If all four resultants are units, reduction preserves the degree by the test $2X-1$. The other three tests multiply to $X^4-X$ modulo 2. [LocalModTwo](../Lean/LocalModTwo.lean) proves coprimality. Independently, [LocalScreen](../Lean/LocalScreen.lean) proves $|z|_2=|z-1|_2=|z^4-z|_2=1$ for every root. Thus $1,z,z^2$ give an isometric copy of the three-dimensional maximum norm space over $\mathbf Q_2$ by [LocalUnramified.isometry](../Lean/LocalUnramified.lean). This excludes local factors of degrees one and two, including ramified factors. [LocalFactor](../Lean/LocalFactor.lean) also gives a residue-field obstruction for any embedded extension containing a root.

## 3. Choosing a field

[LocalBump](../Lean/LocalBump.lean) proves that any fixed normalized irreducible with at least one conjugate $b$ in $[0,1]$ can be made exceptional with arbitrarily large deficit by a polynomial field $-A(1-(x-b)^2)^j$. Its swept orbit places mass at least $1/\deg P$ at $b$. A polynomial logarithmic test bounds the optimal value from below independently of $A$ after choosing $j$ sufficiently large.

If an exceptional test also has a conjugate outside the interval, [LocalDefect](../Lean/LocalDefect.lean) controls $Q_R$ by a constant times $\exp(-dT_R/2)$ for scores at most $D(f)$ and $R$ different from the test. In a window of width $B_\varepsilon/d$ a single root with defect at least $\varepsilon>0$ forces $dT_R\le2\log d+O_\varepsilon(1)$. [LocalMixed](../Lean/LocalMixed.lean) constructs such fields using $X^2-3X+1$. This construction varies the field.

A useful family for prescribing local reductions is
$P=M(\ell+1)X^{n+1}+\ell X^n-\ell X-M\ell$, with $n\ge2$, $M>0$ and a prime $\ell$ coprime to $M$. It is primitive, Eisenstein at $\ell$ and has a real root in the unit interval. For $p\mid M$ its reduction is $\ell(X^n-X)$ and its leading term disappears. [LocalLiftFactor](../Lean/LocalLiftFactor.lean), [LocalParameters](../Lean/LocalParameters.lean) and [LocalLiftNorm](../Lean/LocalLiftNorm.lean) verify the construction and the charge of at least $\log p$ for each rational conjugate when $p-1$ divides $n-1$ and $R\ne P$.

## 4. Scope and prior work

All four interval factors occur in the classical literature. See [Pritsker, equations (1.20) and (3.23)](https://arxiv.org/pdf/math/0101166#page=6). For the essential minimum setting compare [Qu and Yang, Section 1.5](https://arxiv.org/pdf/2609.39505#page=10). For earlier splitting estimates compare [quantitative height bounds under splitting conditions](https://arxiv.org/abs/1508.01498). The point to check independently is the linear cost in the *number* of local roots near this particular threshold, with both finite corrections. Neither the existence of an infinite family in the stated windows nor priority for these estimates is asserted.
