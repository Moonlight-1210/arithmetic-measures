# A weighted determinant proof of the arithmetic energy inequality

**Scope.** [Smith, Proposition 5.7](https://arxiv.org/pdf/2111.12660) proves the compactly supported case, with the opposite sign for energy, by passing from Hölder measures via smoothing and correction. Here a direct determinant argument also covers unbounded supports. The argument does not assume that an arithmetic probability is a limit of root measures. Its novelty relative to all other proofs has not been independently established.

**Theorem.** Let $\mu$ be a probability on $\mathbb R$. Suppose for every nonzero $P\in\mathbb Z[X]$ that $\mu(P^{-1}(0))=0$, that $\log|P|$ is integrable and that
\[
                    \int\log|P|\,d\mu\ge0 .
\]
Then $\mu$ is atomless, $\log|x-y|$ is absolutely integrable with respect to $\mu\otimes\mu$, and
\[
                    \iint\log|x-y|\,d\mu(x)d\mu(y)\ge0.
\]
There is no compactness, half-line or first-moment assumption. The logarithmic moment needed below is already supplied by $P=X^2+1$. The root convention is explicit because in Lean the total real logarithm has value zero at zero. Without excluding mass on roots, the point mass at zero would meet the other tests with that convention.

## 1. A finite kernel inequality

Let $a$ and $f=(f_1,\ldots,f_r)$ be integrable real functions on $\mathbb R$ with
\[
 2\log|x-y|\le a(x)+a(y)-f(x)\cdot f(y)\quad(x\ne y),\qquad
 |f(x)|^2\le2a(x)+B
\]
for a constant $B$. Write $m=\int f\,d\mu$ and $\bar a=\int a\,d\mu$. We claim
\[
                            |m|^2\le2\bar a.                    \tag{1}
\]
Put $q(x)=(a(x)-f(x)\cdot m-\bar a+|m|^2)/2$, so its mean is zero. For $n\ge1$ use the row vector $w(x)=e^{-nq(x)}(1,x,\ldots,x^{n-1})$ and let $D$ be the determinant with rows $w(x_i)$. For distinct $x_i$, the Vandermonde formula gives
\[
 \begin{aligned}
 4\log|D|
    &=-4n\sum_i q(x_i)+2\sum_{i\ne j}\log|x_i-x_j| \\
    &\le -4n\sum_i q(x_i)+2n\sum_i a(x_i)
                 -\left|\sum_i f(x_i)\right|^2+nB\\
    &=n^2(2\bar a-|m|^2)+nB-
                       \left|\sum_i f(x_i)-nm\right|^2 .
 \end{aligned}
\]
In particular $0<\sup|D|<\infty$, even for tuples ranging over the entire real line. Choose a tuple with determinant of absolute value greater than two thirds of this supremum, and call its matrix $A$.

Let $s=1/(2n)$. If $|\det A|<s^n$, the centrally symmetric convex set $A^{-1}[-s,s]^n$ has volume greater than $2^n$. Minkowski's convex body theorem gives a nonzero $z\in\mathbb Z^n$ with $\|Az\|_\infty\le s$. Expand $w(x)$ as a linear combination of the rows of $A$. By Cramer's rule, each coefficient has magnitude at most $3/2$, since its numerator replaces one row of $A$ by $w(x)$. Hence
\[
            e^{-nq(x)}|P(x)|\le 3ns/2=3/4,\qquad
            P(x)=\sum_{j=0}^{n-1} z_jx^j .
\]
Taking logarithms and integrating contradicts the arithmetic test. Thus $|\det A|\ge (2n)^{-n}$, whence
\[
               -4n\log(2n)\le n^2(2\bar a-|m|^2)+nB.
\]
Divide by $n^2$ and let $n\to\infty$ to obtain (1).

## 2. The logarithmic limit

Put $d(x)=1+x^2$, $a(x)=\log d(x)$, and $K(x,y)=1-(x-y)^2/(d(x)d(y))$. This is a nonnegative Gram kernel with unit diagonal, given by the unit vectors $v(x)=(1,x^2,x,x)/d(x)$. For $N\ge1$ let
\[
       T_N(x,y)=\sum_{k=1}^N K(x,y)^k/k .
\]
This is the Gram kernel of the finite vector $f_N(x)$ obtained by concatenating $v(x)^{\otimes k}/\sqrt k$. Its diagonal is at most $N$ and for $x\ne y$ it increases to
\[
                 a(x)+a(y)-2\log|x-y|.
\]
Thus the hypotheses of Section 1 hold with $B=N$, and
\[
          \iint T_N\,d\mu\,d\mu=\left|\int f_N\,d\mu\right|^2
                       \le 2\int a\,d\mu .
\]
By monotone convergence the limit is integrable. It is infinite on the diagonal, which consequently has zero product measure. This rules out all atoms. Off the diagonal the displayed limit identity gives absolute integrability of $\log|x-y|$, and integration proves its nonnegative mean.

## 3. Lean verification

All six source modules use Lean 4.33.1 and Mathlib. The compact proof uses an actual maximizing tuple on a compact set. The final module proves the stronger theorem above by taking a near-maximal tuple. The kernel uses the six real coordinates of **LogKernel.lean** specialized to real inputs, including two zero coordinates.

| Module | Main verified step |
|---|---|
| **SmithEnergyBox.lean** | Minkowski on the inverse image of a cube and Cramer's row replacement estimate |
| **SmithEnergyDet.lean** | Integral polynomial evaluation, maximizer and arithmetic lower bound for compact support |
| **SmithEnergyGram.lean** | Vandermonde logarithm, Gram inequality, finite kernel estimate |
| **SmithEnergyTrunc.lean** | Tensor feature decomposition and bound for each truncation |
| **SmithEnergy.lean** | Monotone passage, diffuseness and the exact proposition **TraceConsequences.SmithBound** |
| **SmithEnergyGlobal.lean** | Near-maximal tuples, **SmithEnergy.Global.log_energy_bound** without support or moment bounds, and **SmithEnergy.Global.gap** |

The energy theorem has only the stated tests. The trace applications use the additional hypotheses in their Lean statements. In particular **SmithEnergy.rigidity** requires **TraceRate.SharpAt** and attaining laws, **SmithEnergy.unique_minimum** requires that same dual hypothesis and existence of an admissible law at or below the target, and **SmithEnergy.Global.gap** requires the dual hypothesis, admissibility, the small-error range and the two near-minimal mean bounds. None of these three statements needs a separate energy theorem as an input.
