# From the discriminant to simultaneous finite-place bounds

Research note for independent review, 15 December 2026

Use the [weighted score and threshold](FiniteSweep.md#1-the-result) $h_f,D(f)$ on the unit interval. The external field is the real part of an entire function. Let $R$ be an irreducible integer polynomial with positive leading coefficient and degree $d>0$. Its complex roots are unrestricted. Put $L=\log|\operatorname{disc}R|$. No choice of matching between roots at different places is required.

## 1. A bound over all primes

Normalize $|p|_p=p^{-1}$. Write $m(z)=\max(1,|z|_p)$, $\delta(z,w)=|z-w|_p/(m(z)m(w))$ and $\delta(z,\infty)=1/m(z)$. For each prime let $S_p$ be the roots in $\mathbf C_p$. For independently chosen projective centres $b_p$, set $A_p=d^{-1}\sum_{z\in S_p}(1-\delta(z,b_p))$. Then

$$
\sum_p (A_p-1/d)_+^2 \ \le\ \sum_p E_p = L/d^2,\qquad
E_p = d^{-2}\sum_{z\ne w\in S_p}-\log\delta(z,w).
$$

The sum counts ordered pairs. For a fixed centre, the ultrametric inequality bounds the product of two weights $1-\delta$ by the kernel on distinct points. The diagonal costs at most the sum of the weights, which gives the correction above. At each place the Gauss norm of $R$ is one by primitivity. Its factorization cancels all $m(z)$ terms against the leading coefficient in the discriminant. The local cost is exactly $-d^{-2}\log|\operatorname{disc}R|_p$. See [LocalEnergy](../Lean/LocalEnergy.lean) and [LocalPlaces](../Lean/LocalPlaces.lean).

For two distinct irreducibles the same identity uses their resultant and the product of their degrees. There is no diagonal correction. If the resultant is a unit, every mixed chordal distance is one. In particular the [self-test criterion](SelfTest.md) forces $|P(z)|_p=m(z)^{\deg P}$ at every root $z$ of $R$, simultaneously at all primes, for each fixed exceptional $P$ once the criterion holds for $P$. See [LocalResultant](../Lean/LocalResultant.lean) and [LocalUnits](../Lean/LocalUnits.lean).

## 2. Polynomial tests and limits

For $P\in\mathbf C_p[X]$, let $G(P)$ be the maximum coefficient norm and put $u_z(P)=|P(z)|_p/m(z)^{\deg P}$. Factoring over $\mathbf C_p$ gives $u_z(P)=G(P)\prod_{P(w)=0}\delta(z,w)$ with multiplicities for nonzero $P$. Hence

$$
0\le G(P)-d^{-1}\sum_{z\in S_p}u_z(P)
\le G(P)\deg(P)(1/d+\sqrt{E_p}).
$$

Under $h_f(R)\le D(f)+\exp(-\sqrt d)$, the [single logarithm estimate](SelfTest.md) gives $\sum_p E_p\le C_f/\log d$ for sufficiently large degree. The inequality allows both the prime and the tests to vary.

For any injective sequence with scores tending to $D(f)$, [LocalLimit](../Lean/LocalLimit.lean) proves weak convergence of the distributions of the functions $b\mapsto\delta(z,b)$ to the point mass at the constant one function in the product topology. For the functions $u_z$ it proves convergence of averages against every bounded continuous test on the product to evaluation at $G$. One first controls the finitely many coordinates defining a basic neighbourhood, then uses the boundedness of the test on the complement. The comparison with the usual Berkovich projective line and the existence of an approximating sequence remain external to this formalization.

## 3. Partial splitting at several primes

Let $k_p$ count the roots belonging to $\mathbf Q_p$. Choose any finite set $S$ of primes and depths $N_p\ge0$. At level $n+1$ there are $m_{p,n}=(p+1)p^n$ projective residue classes. Two roots in the same class contribute at least $\log p$ for each level they share. With $a=\lfloor k/m\rfloor$, put $c(k,m)=2ak-a(a+1)m$. This is the minimum number of ordered distinct pairs in the same cell, obtained by balancing the occupancies. Thus

$$
\sum_{p\in S}(\log p)\sum_{0\le n<N_p}c(k_p,m_{p,n})\le L.
$$

Using $c(k,m)\ge k^2/m-k$ and summing geometrically gives

$$
\sum_{p\in S}(\log p)\left[\frac{p(1-p^{-N_p})}{p^2-1}k_p^2-N_pk_p\right]\le L .
$$

The two charts and the finite counts are in [LocalResidue](../Lean/LocalResidue.lean), [LocalPacking](../Lean/LocalPacking.lean) and [LocalLayers](../Lean/LocalLayers.lean). The integer minimum concerns a single partition. Simultaneous attainment by algebraic orbits is a separate question.

## 4. Context

The local energy method, the Gauss limit for classical small points and the projective splitting constant have substantial precedents. Compare [Baker and Rumely](https://arxiv.org/abs/math/0407426), [energy integrals for the Arakelov height](https://math.okstate.edu/people/fili/EIOLF-h6.pdf#page=3) and [quantitative height bounds under splitting conditions](https://arxiv.org/abs/1508.01498). The question here is what these local tests imply when combined with the weighted interval score and its discriminant-sensitive estimate. No priority claim is made for the local identities or counting constants.
