# Rigidity at the weighted integer Chebyshev threshold on the unit interval

**Research note for independent review, 15 December 2026.** This note gives the unit interval proof and updates the formalization status in Sections 1–5 and 8 of [the broader draft](ChebyshevRigidity.md). Links below point to Lean declarations through their source files. The claims about realization by algebraic points in Section 6 use an external preprint. The [extension to unrestricted orbits](UnitSweep.md) is a separate paper argument.

## 1. The optimizing pair

Let $I=[0,1]$, let $F$ be entire and set $f(x)=\Re F(x)$. Write

$$
 D(f)=\sup_{P\in\mathbb Z[X],\ d_P>0}
 -d_P^{-1}\log\Vert e^{-d_P f}P\Vert_I,\qquad d_P=\deg P.
$$

The formal definition is the infimum of the corresponding feasible lower bounds on the norms, in negative logarithmic coordinates. Nonzero constant polynomials impose the automatic inequality $1\le |P|$. A pair $(\mu,H)$ is feasible if $\mu$ is a probability supported in $I$ and, for every nonzero integer polynomial $P$,

$$
 \mu(P=0)=0,\quad \log|P|\in L^1(\mu),\quad
 s_P(\mu,H):=\int\log|P|\,d\mu+H d_P\ge0 .
$$

Use positive logarithmic energy $I(\mu)=\iint\log|x-y|\,d\mu(x)d\mu(y)$ and put $E(\mu,H)=I(\mu)+2H$.

**Theorem 1.** The least value of $H+\mu f$ is $D(f)$. Exactly one pair $(\mu_f,H_f)$ attains it. The measure is atomless, the kernel is absolutely integrable and $I(\mu_f)=-2H_f$. For $0<\delta\le\delta_f$ and every feasible pair of objective at most $D(f)+\delta$,

$$
 0\le E(\mu,H)\le \frac{A_f}{\log\log(1/\delta)} .
$$

For any two such pairs the same estimate holds for $-I(\mu-\nu)$ after multiplying the upper bound by four. The constants are uniform in the pairs. The range of validity obtained here can be extremely small.

The main formal statements are [ChebUnit.rigidity and unweighted](../Lean/ChebRigidity.lean), [quantitative and pair_bound](../Lean/ChebRate.lean) and the [underlying definitions](../Lean/ChebUnit.lean). No algebraic approximation theorem is used for these statements. Existence follows by compact separation and logarithmic truncation as in [ChebMain](../Lean/ChebMain.lean). The weighted determinant inequality in [ChebEnergy](../Lean/ChebEnergy.lean) gives $E\ge0$ and absolute integrability. Every feasible $H$ exceeds $\log 2$ by [ChebValue.unit_strict](../Lean/ChebValue.lean), applied through the unweighted norm inequality. The two facts that need proof for rigidity are a uniform obstruction to almost constant logarithmic products and a bound on the number of degrees affordable at many scales.

## 2. A lower bound for approximation by logarithmic products

Here is a tool that applies beyond the optimizer. Fix a nondegenerate interval $J$, a bound $M$ and a non-atomic probability $\tau$ on $J$ with

$$
 \sup_{v\in\mathbb R}\int\log^-|x-v|\,d\tau(x)\le L.
$$

For a finite list of nonzero squarefree integer polynomials put $V_A=\sum_{i\in A}a_i\log|P_i|$, $a_i\ge0$, $\sum_A a_i d_i=1$, where $d_i=\deg P_i$. Suppose $V_A\le M$ off the roots on $J$. For any sublist $B$ of degree mass at least $1/2$ and any real $c$,

$$
 \int |V_B-c-f|\,d\tau >
 \exp[-K(1+\sum_{i\in B}d_i)],\qquad K=K(J,M,L,F).
 \tag{1}
$$

There is no bound on individual root moduli, no positive lower bound on individual weights, and no pairwise coprimality condition. See [ChebBarrier.interval](../Lean/ChebBarrier.lean).

**Finding one evaluation point.** Integrate $V_A$ against the interval equilibrium probability. The lower bound for its potential and its logarithmic growth control the weighted sum of $\log^+|w|$ over all roots. Thus some fixed open disk of radius $R\ge1$ contains $J$ and retained mass at least $1/4$ for every eligible $B$. See [ChebMass](../Lean/ChebMass.lean).

List the retained roots with their factor labels, denoting their weights by $a_w$ and their total number by $N$. There is a radius $r\in[R,2R]$ missing all pole moduli such that **every** point on that circle satisfies

$$
 \prod_w \frac{|z-w|}{\max(1,|w|)}\ge 16^{-N}.
$$

Indeed, replace the distance by $|r-|w||$. For $|w|\le4R$, integrate its logarithm against the arcsine probability of $[R,2R]$, whose minimum potential is $\log(R/4)$. For larger moduli the normalized distance exceeds $1/2$. The simultaneous bound follows by averaging the sum. This is [ChebRadius](../Lean/ChebRadius.lean).

For any entire function $G$, the circular mean of $z(\sum_w a_w/(z-w)-G(z))$ equals the mass inside the circle. Consequently the modulus of the expression in parentheses is at least $1/(8R)$ somewhere on the chosen circle. These are [ChebResidue](../Lean/ChebResidue.lean) and [ChebSample](../Lean/ChebSample.lean). Choosing the radius first removes the need for an area estimate.

**Polynomial fields.** For a real polynomial $Q$ let $g=V_B'-Q'$. Multiply its complex continuation by $\prod_w(z-w)$. The resulting polynomial has degree at most $N+\deg Q$ and is nonzero at the chosen point. Factor it there and on the interval. For any numerator root $v$, the positive part of the log ratio of the distance at the chosen point to the distance at $x$ is at most $1+3R+\log^-|x-\Re v|$. The denominator comparison costs at most $N(R+1+\log16)$ in total by the radius bound. The result is

$$
 \int\log^-|g|\,d\tau\le k(N+\deg Q+1),
 \qquad k=8R+(R+1+\log16)+(1+3R+L).
$$

In particular $k$ is independent of the coefficients of $Q$. See [ChebAnchor](../Lean/ChebAnchor.lean) and the [real rational presentation](../Lean/ChebSlope.lean).

If $\int|V_B-c-Q|\,d\tau\le e^{-s/2}/4$ and $s\ge8$, the [interval cover](../Lean/TraceCover.lean) gives $s\le40k(N+\deg Q+1)$. Indeed, outside mass $1/4$ the primitive has modulus at most $e^{-s/2}$. The mass where $|g|\le e^{-s/4}$ is controlled by the log integral after excluding finitely many zeros. Cutting at the poles and at $g=\pm e^{-s/4}$ leaves at most $3(N+\deg Q)+1$ intervals. On each relevant interval the good points have diameter at most $2e^{-s/4}$ by the mean value theorem. The potential bound controls their mass. See [ChebDegree.obstruction](../Lean/ChebDegree.lean).

**Passing to entire fields.** For any fixed $c_0>0$, all sufficiently large $n$ admit a polynomial of degree at most $n$ with uniform error at most $e^{-c_0 n}$ on $[-R,R]$. The [Taylor argument](../Lean/ChebEntire.lean) uses convergence at radius $2R e^{c_0}$. Choose $c_0=40k+8$, $n=n_0+N+1$ and $s=(80k+8)n$. If the error in (1) were at most $e^{-c_0 n}$, the primitive with this polynomial field would have norm at most $2e^{-c_0 n}\le e^{-s/2}/4$. This contradicts the polynomial bound because $N+n+1\le2n$. This proof uses approximation of the field itself and avoids counting the zeros of a general holomorphic function.

## 3. Regularizing a near-optimal certificate

Fix $b<D(f)$. A polynomial $P$ of some actual degree $d>0$ satisfies $|P(x)|\le e^{d(f(x)-b)}$ on $I$. Remove its constant content and divide factor multiplicities by $d$ to obtain distinct normalized irreducibles with positive weights and unit degree mass. Write

$$
 L_i^t(x)=\log|\operatorname{lc}P_i|+
   \sum_{w:P_i(w)=0}\log\max(t^2,|x-w|).
$$

One and the same list satisfies

$$
 V_A(x)\le f(x)-b,\qquad \sum_i a_i L_i^t(x)\le f(x)-b+Ct
 \quad(0<t\le1).
 \tag{2}
$$

The first inequality is used away from roots. The second holds everywhere, with $C$ independent of $P,b$. See [ChebWitness.approx](../Lean/ChebWitness.lean).

For the complex estimate use $J(u)=(2+u+u^{-1})/4$. For each $x\in I$ choose a supporting upper parabola $f(x)+d_x(y-x)+A(y-x)^2$ with $|d_x|\le A$ uniformly. This only needs two continuous derivatives. Put $Y=(1+u)/2$ and

$$
 Q_x(u)=f(x)+d_x(Y-x)+A((Y-x)^2+(1-u^2)/8).
$$

Its real part is the parabola at $\Re Y$ plus $A(1-|u|^2)/8$. On $|u|=1$ this majorizes $f(J(u))$. Apply the maximum modulus principle to $u^dP(J(u))e^{-dQ_x(u)}$, holomorphic through zero. If $z=J(u)$, $0<|u|\le1$ and $|z-x|\le t^2$, then

$$
 \tfrac12(|u|+|u|^{-1})=|z|+|z-1|\le1+2t^2 .
$$

Hence $-\log|u|\le2t$, $|\Re Y-x|\le3t$ and $\Re Q_x(u)\le f(x)+100At$. Average the logarithm on the circle of radius $t^2$ to obtain (2). The Lean proof goes through [ChebBernstein](../Lean/ChebBernstein.lean), [ChebTilt](../Lean/ChebTilt.lean), [ChebTaylor](../Lean/ChebTaylor.lean), [ChebQuadratic](../Lean/ChebQuadratic.lean), [ChebBlock](../Lean/ChebBlock.lean) and [ChebAverage](../Lean/ChebAverage.lean).

## 4. From the energy inequality to rigidity

Let $\epsilon\ge H+\mu f-b\ge0$. Every shifted integral $u_i(t)=\mu L_i^t+H d_i$ is nonnegative and every subsum $\sum_{i\in B}a_i u_i(t)$ is at most $\epsilon+Ct$. For nonnegative weights $w_i$ and potentially different $t_i>0$ put $m=\sum w_i d_i$. The circle measures with radius $t_i^2$ at each root, combined with the resultant and discriminant inequalities and equal-mass negative definiteness, give

$$
 m^2 E(\mu,H)\le 2m\sum_i w_i u_i(t_i)+
    \sum_i w_i^2 d_i\log(1/t_i^2).
 \tag{3}
$$

The degree shift contributes $2Hm^2$ on each side. This identity lets the argument use the same kernel below capacity one. See [ChebNegative](../Lean/ChebNegative.lean) and [ChebBudget](../Lean/ChebBudget.lean).

Write $v_i=\log(1/a_i)$, $B_s=\{i:v_i\le s\}$, $m_s=\sum_{i\notin B_s} a_i d_i$ and $E=E(\mu,H)$. Use (3) on deleted terms with $t_i=e^{-s}$, $w_i=a_i$. Separately use it on retained terms with $t_i=e^{-2v_i-1}$ and $w_i=(4v_i+2)^{-1}$. The latter choice pays exactly $m$ in diagonal costs. If $\epsilon\le e^{-2T}$ these give

$$
 m_s E\le 2(C+s)e^{-s}+2\epsilon,\qquad
 E\sum_{i\in B_T}\frac{d_i}{4v_i+2}\le 2(1+C)+1 .
$$

The second inequality uses $\epsilon\le a_i^2$ on $B_T$. From the integral bound and (2), using $L_i^t\ge2d_i\log t$ on the deleted list,

$$
 \int |V_{B_s}-(-b+Hm_s)-f|\,d\mu
       \le \epsilon+2Ce^{-s}+4s m_s .
$$

This step is [ChebCut.tail_L1](../Lean/ChebCut.lean). For near optimizers $H$ is bounded since $f$ is bounded on $I$. Restriction and normalization on a set of mass at least half yield a probability $\tau\le2\mu$ with uniformly bounded negative potential, by [ChebGood](../Lean/ChebGood.lean). At $s\ge\max(10^5,C)$, $sE\ge1$ and $\epsilon\le e^{-s}$, the deleted mass is at most $1/2$ and twice the displayed bound is at most $e^{-s/2}/4$. By (1), $s\le 2K(1+\sum_{B_s}d_i)$.

Sum on dyadic scales $s,2s,\ldots,2^{n-1}s$, with $T=2^ns$. The total contribution of index $i$ to the sum of degrees divided by scale is $O(d_i/(4v_i+2))$. The alternative $sE<1$ costs at most one in $nE$ for $n\le s$. The [finite inequality](../Lean/ChebStability.lean) gives

$$
 n E\le 1+288K\bigl(2(1+C)+1+E\bigr)
 \quad\text{if}\quad \epsilon\le \exp(-2s\,2^n).
$$

Taking $b$ arbitrarily close to $D(f)$ gives zero shifted energy for optimizers. [ChebModulus](../Lean/ChebModulus.lean) gives the double logarithmic estimate. Finally $4E$ at the midpoint pair equals $2E$ at each endpoint added together with $-I(\mu-\nu)$. Strictness gives uniqueness, by [ChebMidpoint](../Lean/ChebMidpoint.lean).


## 5. Low orbits and active constraints

For an irreducible integer polynomial $R$ of positive degree $d$, with positive leading coefficient $A$ and all roots in $I$, let $\nu_R$ denote the uniform root measure and put

$$
 q_f(R)=\frac{\log A}{d}+\nu_R f,\qquad \Delta_R=D(f)-q_f(R).
$$

Call the orbit low if $\Delta_R>0$. Fix one constant $C\ge1$ valid in (2) at every $b<D(f)$. Define, for each low orbit,

$$
 t_R=\min\{1/2,\Delta_R/(2C)\},\qquad
 c_R=2\log(1/t_R)-\frac{\log|\operatorname{disc}R|+2\log A}{d},
 \qquad \lambda_R=\frac{\Delta_R}{4c_R}.
$$

**Theorem 2.** Each $c_R$ is strictly positive. Every finite family $S$ of distinct low orbits satisfies both inequalities

$$
 \sum_{R\in S} d_R\lambda_R\le1,\qquad
 \sum_{R\in S}\lambda_R s_R(\mu,H)\le H+\mu f-D(f)
 \tag{4}
$$

for every feasible pair. Thus every low test is active at the optimizer, and its slack at near optimizers has a linear bound. The discriminant correction in $c_R$ increases the forced share in (4).

**Proof.** Average the truncated certificate over the roots of $R$. Each different irreducible contributes at least $-d_i\log A/d$ by integrality of the resultant. For $R$ itself, retain the diagonal $2\log t$ and use the exact discriminant formula off the diagonal. The coefficient $a_R$ is taken as zero if $R$ is absent. This gives

$$
 b-q_f(R)-Ct\le a_R\left(2\log(1/t)-
       \frac{\log|\operatorname{disc}R|+2\log A}{d}\right).
$$

At $t=t_R$ and $D(f)-b\le\Delta_R/4$, the left side is at least $\Delta_R/4$. This proves positivity and $a_R\ge\lambda_R$. For a finite $S$ take $b$ close enough for all its members. Sum using $\sum a_i d_i=1$ and $\sum a_i s_{P_i}\le H+\mu f-b$, then let $b$ increase to $D(f)$. The proof is in [ChebObstruction.forced_exact](../Lean/ChebObstruction.lean), [ChebExceptional.active](../Lean/ChebExceptional.lean) and [ChebExceptional.estimates](../Lean/ChebAggregate.lean).

For $f=0$, every such orbit with $A\le 2^d$ is low, including $X,X-1,2X-1$. See [ChebLow](../Lean/ChebLow.lean). In particular all three logarithmic integrals equal $-H_0$. Formula (4) also implies a counting bound. If $0<\eta\le C$, then the sum of degrees over $\Delta_R\ge\eta$ is at most $8\log(2C/\eta)/\eta$, since $c_R\le2\log(2C/\eta)$. This last reformulation follows immediately from the finite sum estimate.

## 6. Actual orbit limits and where existence enters

**Theorem 3.** Suppose $R_n$ are pairwise distinct normalized irreducibles with all roots in $I$ and $q_f(R_n)\to D(f)$. Then

$$
 \nu_{R_n}\Rightarrow\mu_f,\quad
 \frac{\log A_n}{d_n}\to H_f,\quad
 \frac{\log|\operatorname{disc}R_n|}{d_n^2}\to0 .
$$

For two such sequences $R_n,S_n$ with $R_n\ne S_n$ eventually, $\log|\operatorname{Res}(R_n,S_n)|/(d_{R_n}d_{S_n})\to0$. For each **fixed** low $R$, the resultant with $R_n$ is eventually nonzero and
$\log|\operatorname{Res}(R_n,R)|/d_n\to0$.

In fact [ChebUnit.convergence](../Lean/ChebLimit.lean) works for any probabilities on $I$ whose objectives tend to the minimum and for which each polynomial test holds eventually. The allowance is allowed to vary. On any weakly convergent subsequence it converges by subtraction of the continuous field integral. Truncation passes all the tests to the limit, and uniqueness identifies every subsequential limit. Apply this to the empirical probabilities by the resultant inequality, using [ChebEmpirical](../Lean/ChebEmpirical.lean). The upper limit of the off-diagonal pair sum is bounded by $I(\mu_f)$ using bounded continuous cutoffs that vanish at coincident points in the chordal loss kernel. The leading terms cancel by Theorem 1. See [ChebDiscriminant](../Lean/ChebDiscriminant.lean).

For the fixed test $R$, the upper bound by truncation and the eventual lower bound squeeze the log integral to $-d_R H_f$ by Theorem 2. This gives the fixed resultant assertion in [ChebFixedLimit](../Lean/ChebFixedLimit.lean). For $f=0$ it implies subexponential growth of $|R_n(0)|$, $|R_n(1)|$ and $2^{d_n}|R_n(1/2)|$ by evaluating the three linear resultants. All these conclusions concern the irreducible height problem. They do not assert that zeros of the integer norm minimizers converge to $\mu_f$.

**External realization argument, outside Lean.** [Qu and Yang, Theorem 9.1 and Remark 9.2](https://arxiv.org/pdf/2609.39505#page=73) supply the unweighted numerical identity and approximating orbits. Their more general results appear to give the following realization for the weighted application as well. For any feasible $(\mu,H)$ on the projective line over $\mathbb Q$, take $\mu$ at infinity and the Gauss point measure at each finite place. Set the divisor functional $m(\infty)=H$ and $m([P])=s_P(\mu,H)$ for a finite closed point represented by its primitive irreducible polynomial. Extend linearly. Positivity is feasibility, absolute logarithmic integrability follows by factorization, and the product formula holds on each primitive polynomial since all its finite Gauss norms are one. Rational constants satisfy the ordinary product formula. These verify the conditions of [Theorem 2.13 and formula (4)](https://arxiv.org/pdf/2609.39505#page=22).

Use [Theorem 7.8](https://arxiv.org/pdf/2609.39505#page=72) with the loose adelic set of their Section 9, allowing integrality to fail at a single chosen prime. The resulting points have all conjugates in $I$. Their Weil heights tend to $H$ by evaluation on the standard height divisor since all local $\log^+$ integrals vanish. For such points the height is $\log A/d$. Local convergence gives the required limit of the field integral. Taking a subsequence with distinct minimal polynomials is possible because each polynomial has finitely many roots. This argument depends on that preprint and on the stated interpretation of its hypotheses. None of the Lean declarations on orbit convergence assumes this existence result.

## 7. Perturbing the field

The first variation in any continuous direction $g$ is $\mu_f g$. More generally the error in $D(f+tg)-D(f)-t\mu_f g$ is $o(|t|)$ uniformly as the restrictions of $g$ range over a relatively compact family in $C(I)$. At a perturbed minimizer $\nu$ the increment lies between $t\nu g$ and $t\mu_f g$. Uniform boundedness makes $\nu$ near optimal for $f$. Theorem 3 in its general form gives weak convergence, and uniform compactness of the directions allows the test function to vary. See [ChebResponse](../Lean/ChebResponse.lean), [ChebFamily](../Lean/ChebFamily.lean) and [ChebUniform](../Lean/ChebUniform.lean).

In particular the bound holds for the unit Lipschitz ball with sup norm at most one by [Arzelà–Ascoli](../Lean/ChebLipschitz.lean). The declaration **ChebUnit.frechet** gives a Fréchet derivative at zero for every linear parametrization $v\mapsto Tv$ by continuous functions whose unit ball has relatively compact restrictions to $I$. The derivative sends $v$ to $\mu_f(Tv)$. This does not assert Fréchet differentiability for the sup norm on all continuous functions.

## 8. Comparisons and priorities

* [Pritsker, equation (2.1)](https://math.okstate.edu/people/igor/intcheb.pdf#page=8) defines the weighted integer Chebyshev constant with a degree budget. On $I$, multiplying by $X^{n-d}$ raises degree $d$ to $n$ without increasing the weighted norm for the same weight power $n$. Taking powers and using submultiplicativity gives $D(f)=-\log t_{\mathbb Z}(I,e^{-f})$. The identification here is in prose.
* [Qu and Yang](https://arxiv.org/pdf/2609.39505#page=11) already connect Green heights and integer Chebyshev constants. [Burgos Gil, Menares, Qu and Sombra](https://arxiv.org/pdf/2601.18978#page=24) discuss strong duality and nonuniqueness in a more general height problem. [Ballaÿ and Sombra, Proposition 6.6](https://arxiv.org/pdf/2407.14978#page=30) relate differentiability and equidistribution for adelic heights. The general correspondence is established background.
* The questions for priority review are the unit interval rigidity and energy identity for entire fields, the estimates (1) and (4), and their consequences for every near-extremal orbit sequence. Related numerical work includes [Niedbala Giraudin](https://arxiv.org/abs/2610.00386). We also checked public repositories on the neighboring trace problem, including [Tomar's Lean certificates](https://github.com/tejasvi-releases/schur-siegel-smyth-trace-bounds-v3) and [the C86 certificate](https://github.com/DennisKoshta/c86-sss-trace-certificate). Numerical bounds have a different scope from rigidity of the minimizing law.
* A search covering recent postings, including 12–15 December 2026, and older sources did not establish priority. Indexing of preprints, source code and very recent revisions can lag. This is a research draft. The [verification record](../Verification.md) concerns the exact formal statements and their dependencies.

