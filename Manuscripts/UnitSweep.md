# A direct kernel argument for unrestricted orbits

**Verification update.** [SweepLimit.global_orbits](../Lean/SweepLimit.lean) now proves the archimedean assertion for the explicit disk formula below, starting from [the unit interval theorem](UnitInterval.md). [SweepDisk](../Lean/SweepDisk.lean) constructs each probability and verifies the singular one-point identity at distinct points. [SweepPair](../Lean/SweepPair.lean) works with a finite row before taking limits, so it avoids a measurable selection on the sphere. The compactification argument written below is an alternative paper proof. The [finite-place note](FinitePlaces.md) proves the coordinate form of the local conclusion in Lean. Identification with conventional adelic metrics and realization of an approximating sequence remain external.

## The proposed assertion

Put $I=[0,1]$. Write $G$ for its Green function with pole at infinity and $\widehat f$ for the bounded harmonic extension from $I$ of $f=\Re F|_I$, with $F$ entire. Extend both continuously across $I$ using $0$ and $f$ there. For a primitive irreducible integer polynomial $R$ with positive leading coefficient $A$, degree $d>0$ and complex root probability $\tau_R$, put

$$
 H_R=\frac{\log A}{d}+\tau_R G,\qquad h_f(R)=H_R+\tau_R\widehat f.
$$

Every sequence of distinct such polynomials has $\liminf h_f(R)\ge D(f)$. If $h_f(R)\to D(f)$, then the archimedean root measures tend to $\mu_f$, $H_R\to H_f$, and at each finite place the orbit measures tend to the Gauss point. There is no restriction on the location of the complex roots here. Attainment of the limit along at least one sequence uses the external realization argument in [Section 6](UnitInterval.md#6-actual-orbit-limits-and-where-existence-enters). The argument below is qualitative.

## Explicit kernels

Let $z=J(u)=(2+u+u^{-1})/4$ with $|u|\le1$, where $J(0)=\infty$. Choose the interior inverse off $I$. The boundary ambiguity is conjugation, which leaves the following formulas unchanged. We have $G(z)=-\log|u|$. Write $\beta_z$ for the pushforward under $J$ of Poisson measure at $u$ on the unit circle and set $\beta_z=\delta_z$ for $z\in I$. Then $\widehat f(z)=\beta_z f$ is continuous even at infinity. For $w=J(v)$ define

$$
 K(z,w)=\log\frac{|u-v||1-uv|}{4},\qquad
 B(z,w)=\log\frac{|1-u\bar v||1-uv|}{4}.
$$

Both kernels have values in $[-\infty,0]$, and their lower truncations are continuous on the square of the sphere. For finite points $K=\log|z-w|-G(z)-G(w)$, by subtraction of the two rational expressions for $J$. Moreover

$$
 B(z,w)=\iint\log|x-y|\,d\beta_z(x)d\beta_w(y).
$$

Indeed the boundary factors are $\log|1-\zeta\bar\eta|$ and $\log|1-\zeta\eta|$ for unit $\zeta,\eta$. Successive Poisson integrations give the formula, first in the interior using integrability of the logarithm of the chord and then with point masses for boundary variables. At coincident boundary images both sides are $-\infty$.

The difference of the squared moduli $|1-u\bar v|^2-|u-v|^2$ is $(1-|u|^2)(1-|v|^2)$. Hence $K\le B$, with strict inequality whenever both points are outside $I$. In particular $K(\infty,\infty)=-\infty$. For finite $w$, the same one-variable integration gives

$$
 \int\log|x-w|\,d\beta_z(x)=G(w)+B(z,w).
$$

## Passing to a limit

Work along a subsequence of bounded $h_f$. Both $G-\log^+|z|$ and $\widehat f$ are bounded, so the ordinary Weil heights are bounded. The degrees tend to infinity by Northcott finiteness, or directly by bounding coefficients using the Mahler measure at bounded degree. Pass to limits $\tau_R\Rightarrow\nu$ on the sphere and $H_R\to H$. Define $\mu=\int\beta_z\,d\nu(z)$. Its objective is the subsequential limit of $h_f(R)$.

For a fixed nonzero integer polynomial $P$ with degree $m$, leading coefficient $a$ and roots $w_j$, the resultant inequality gives eventually

$$
 \log |a|+\sum_j G(w_j)+\sum_j\int K(z,w_j)\,d\tau_R(z)\ge -m H_R .
$$

Replace each $K$ by $\max(K,-N)$, pass to the limit and decrease to $K$. Replacing $K$ by $B$ increases the left side and gives $\int\log|P|\,d\mu\ge-mH$. All positive parts are bounded on $I$. Thus the lower bound also proves integrability and excludes mass at roots. The pair $(\mu,H)$ is feasible. This proves the claimed lower limit, and equality forces $(\mu,H)=(\mu_f,H_f)$.

For the discriminant use the normalized ordered sum over distinct roots

$$
 S_\infty(R)=d^{-2}\sum_{i\ne j}K(z_i,z_j)
 =\frac{\log|\operatorname{disc}R|}{d^2}-2(1-1/d)H_R .
$$

The kernel truncated below at $-N$ has double integral at least $S_\infty(R)-N/d$ under $\tau_R$. Letting first $d$ and then $N$ go to infinity gives

$$
 -2H\le\liminf S_\infty(R)\le\limsup S_\infty(R)
 \le \iint K\,d\nu^2\le\iint B\,d\nu^2=I(\mu).
$$

At equality in the height problem, energy saturation from Theorem 1 gives equality throughout this chain. If $\nu$ charged the complement of $I$, then both variables would lie outside $I$ on a product set of positive mass, contradicting the strict kernel comparison. Thus $\nu=\mu_f$. This also rules out an atom at infinity. All extracted limits are the same, which proves convergence of the full sequence. We also obtain $\log|\operatorname{disc}R|/d^2\to0$.

## Finite places

For a finite prime $p$ define the normalized off-diagonal sum $S_p$ using

$$
 \log\delta_p(z,w)=\log|z-w|_p-\log^+|z|_p-\log^+|w|_p .
$$

It is nonpositive. By Gauss multiplicativity and primitivity, the sum over finite places of the root averages of $\log^+|z|_p$ is $\log A/d$. The product formula for the discriminant and leading coefficient then gives

$$
 S_\infty(R)+\sum_{p<\infty} S_p(R)=-2(1-1/d)H_R .
$$

Consequently the total finite loss tends to zero. For fixed $p$ any non-Gauss point of the Berkovich projective line has an open neighborhood where all pairs of classical points satisfy $\log\delta_p\le-\epsilon$ for some $\epsilon>0$. One can use a sufficiently small closed subdisk inside its direction from the Gauss point, with inversion for the exterior direction. If a weak limit charged that neighborhood, the proportion of ordered distinct pairs there would be bounded below along a subnet, contradicting $S_p\to0$. Compactness and regularity give the Gauss point mass as the sole limit.

The novelty question is whether the energy identity supplies a new sufficient condition in this setting. General criteria for adelic equidistribution and differentiation already appear in [Ballaÿ and Sombra](https://arxiv.org/pdf/2407.14978#page=30). The relation between the unweighted Chebyshev threshold and the Green height is established by [Qu and Yang](https://arxiv.org/pdf/2609.39505#page=11).

