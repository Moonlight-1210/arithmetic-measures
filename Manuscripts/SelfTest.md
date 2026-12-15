# Discriminant savings in the self test

Research note for independent review, 15 December 2026

The [finite orbit estimates](FiniteSweep.md) use a uniform loss for a test polynomial that vanishes on the orbit. Keeping the exact contribution of the remaining roots in that test has two consequences. The degree estimate for the normalized discriminant improves from a double logarithm to a single logarithm in a narrow range of scores. In the same framework, integrality turns a bound for a log resultant into an exact unit condition.

The main Lean entry is [RadialMain.arithmetic](../Lean/RadialMain.lean). The estimates below are implications for individual polynomials. They do not require, or prove, that an infinite family meets the hypotheses.

## 1. Estimates

Keep the notation of [Section 1 of the finite orbit note](FiniteSweep.md#1-the-result). In particular $R$ is an irreducible integer polynomial of positive degree $d$ with positive leading coefficient $a$. Its roots can be anywhere in the complex plane. The external field on $[0,1]$ is the real part of an entire function. Put

$$
T_R=\frac{\log|\operatorname{disc} R|+2\log a}{d^2}+\frac{Q_R^2}8,\qquad
Q_R=\frac1d\sum_{R(z)=0}(1-|u_z|^2),\qquad
z=\frac{(1+u_z)^2}{4u_z},\quad 0<|u_z|\le1 .
$$

**Finite lower bounds.** There is $C\ge0$ depending only on the field such that

$$
D(f)-h_f(R)\le
\min\left\{\frac{2\log(d+2)+2+2C}{d},
(6+2C)\exp(-dT_R/2)\right\}.
$$

The unweighted case admits two estimates with no uncomputed constants,

$$
D(0)\le H_R+\frac{2\log(d+2)}d+\log(1+2/d),\qquad
1-\exp(H_R-D(0))\le 2\exp(-dT_R/2).
$$

These are [RadialSharp.optimized](../Lean/RadialSharp.lean) and [RadialExponential.bound](../Lean/RadialExponential.lean). Here $D(0)$ is the negative logarithm of the integer Chebyshev constant. The estimates do not evaluate it.

**Single logarithm.** There are $A>0$ and $d_0\ge4$, depending only on the field, such that

$$
d\ge d_0,\qquad h_f(R)\le D(f)+e^{-\sqrt d}
\quad\Longrightarrow\quad T_R\le\frac{A}{\log d}.
$$

In particular the estimate applies to every orbit below the threshold, including orbits with arbitrarily small positive deficit. The proof uses neither a lower bound on the deficit nor uniform bounds on the roots. [RadialSingleLog.expanded](../Lean/RadialSingleLog.lean) states the inequality in terms of the discriminant, leading coefficient and average defect. No numerical value for $A$ or $d_0$ is asserted.

## 2. Accounting for the self test

For $0<r<1$ let $\rho_r$ be the average of the interval laws obtained by replacing each $u_z$ by $r u_z$ in the disk formula. Put $L(r)=\log4-2\log(1-r)$. For every normalized irreducible test $P$ different from $R$ the shifted log integral at allowance $H_R-\log r$ is nonnegative by the resultant inequality. For $P=R$ one obtains

$$
\int\log|R|\,d\rho_r+d(H_R-\log r)\ \ge\ d T_R-L(r).
$$

Indeed the omitted diagonal costs $L(r)$ after division by $d$. The off-diagonal sum is exactly $\log|\operatorname{disc} R|-(2d-2)\log a$. The two leading-coefficient terms and the product of disk defects give the two other contributions in $T_R$. Hence it suffices to raise the allowance from $H_R$ by

$$
c_r^*=\max\{0,L(r)/d-T_R\}-\log r .
$$

[RadialRefund.feasible](../Lean/RadialRefund.lean) verifies all polynomial tests at this allowance. The same file proves

$$
 \mathcal I(\rho_r)+2(H_R+c_r^*)\ \ge\
 |T_R-L(r)/d|+\frac{L(r)-L(r^2)}d .
$$

The second term is nonnegative. The absolute value accounts for the change of sign at the point where the added self-test allowance vanishes.

## 3. The linear field estimate and the radius choice

The coupled circle variables in [RadialField](../Lean/RadialField.lean) gave a square-root bound for Lipschitz data. For a twice continuously differentiable field, center the Taylor estimate at $m=(1+\Re(ru))/2$. Write $x,y$ for the uncontracted and contracted interval variables on the same circle, $v=|\phi_{ru}(\zeta)-ru|$ and $D=1-|ru|^2$, where $\phi_b(\zeta)=(b+\zeta)/(1+\bar b\zeta)$. Then

$$
 |y-m|\le v,\quad |y-x|\le \frac{1-r}{D}v\le v,\quad
 \mathbb E v^2=D,\quad |\mathbb E(y-x)|\le1-r.
$$

The first-order contribution is bounded by $\|f'\|_\infty(1-r)$. The error is bounded by a constant times $\mathbb E[(|y-m|+|y-x|)|y-x|]\le2(1-r)$. In particular the small denominator cancels even when $|u|=1$. See [RadialMean](../Lean/RadialMean.lean), [RadialSmooth](../Lean/RadialSmooth.lean) and [RadialLinear](../Lean/RadialLinear.lean). The corrected objective is therefore at most $h_f(R)+c_r^*+C(1-r)$.

For the degree bound take $r=d/(d+2)$. This minimizes the earlier uniform correction $L(r)/d-\log r$. For the exponential estimate take $\eta=2e^{-dT_R/2}$ and $r=1/(1+\eta)$. Then $L(r)=dT_R+2\log(1+\eta)$ and the combined error is at most $(1+2/d)\log(1+\eta)+C\eta/(1+\eta)$. See [RadialWeighted](../Lean/RadialWeighted.lean) and [RadialControl](../Lean/RadialControl.lean). For the second unweighted inequality one can take $r=1-\eta$ when $\eta<1$. The other case follows because the left side is less than one.

For the single logarithm take $r=1-e^{-\sqrt d}$. If $T_R<L(r)/d$, then already $T_R\le 3/\sqrt d$ for $d\ge4$. Otherwise the self-test correction above $-\log r$ vanishes. The objective exceeds the optimum by at most $(C+3)e^{-\sqrt d}$ in the stated window. Apply [interval stability](../Lean/ChebRate.lean) to the corrected probability. The denominator in that estimate is at least $(\log d)/4$ for large $d$ by [RadialWindow](../Lean/RadialWindow.lean). The energy inequality of Section 2 and [RadialDepth.charge](../Lean/RadialDepth.lean) finish the proof. The gain comes from selecting the radius after comparing the discriminant contribution with the diagonal cost.

## 4. Exact arithmetic constraints

Let $P$ range over the normalized irreducibles with $h_f(P)<D(f)$. There are positive weights $w_P$ with $\sum_{P\in S}w_P\deg P\le1$ for every finite selection $S$. Write $q(w)=1-|u_w|^2$. For any such $S$ excluding $R$,

$$
\sum_{P\in S} w_P\left(\frac{\log|\operatorname{Res}(R,P)|}{d}
+\frac{Q_R}{8}\sum_{P(w)=0}q(w)\right)
\le h_f(R)-D(f)+(6+2C)e^{-dT_R/2}.
$$

To see this, apply [the simultaneous slack bound](../Lean/SweepExceptional.lean) to $\rho_r$ with allowance $H_R+c_r^*$. Bound each slack from below by its resultant and defect contributions and use the adaptive radius from Section 3. This is [RadialUnit.finite](../Lean/RadialUnit.lean).

If $h_f(R)\le D(f)$ and $P\ne R$, the strict inequality $d(6+2C)e^{-dT_R/2}<w_P\log 2$ forces $|\operatorname{Res}(R,P)|=1$. A larger absolute value of this nonzero integer would be at least two.

For $f=0$ the three tests $X,X-1,2X-1$ all qualify. Thus [RadialAnchors.anchors](../Lean/RadialAnchors.lean) gives a constant $B>0$ such that for $d>1$,

$$
H_R\le D(0),\quad d e^{-dT_R/2}<B
\quad\Longrightarrow\quad
|R(0)|=|R(1)|=|\operatorname{Res}(R,2X-1)|=1.
$$

The constant $B$ is existential. In particular the theorem does not assert that every orbit below the threshold satisfies the three unit conditions.

## 5. Research status

The arithmetic uses classical resultants, discriminants and forced factors. For earlier work on factors and weighted potential theory see [Pritsker](https://arxiv.org/abs/math/0101166). For the essential minimum and realization problem see [Qu and Yang](https://arxiv.org/abs/2609.39505). The [literature discussion in the finite orbit note](FiniteSweep.md#5-scope-and-prior-work) explains the other comparisons and the scope of the search. The particular combination to check against prior work is the reduction of the self-test loss, its use to obtain the single logarithm and the exact unit criterion for low orbits. Formal verification provides no evidence of priority.
