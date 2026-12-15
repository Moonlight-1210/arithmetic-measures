# Prescribing a finite set of places with one polynomial field

Research note for independent review. All constants in the estimates below are existential.

Fix a finite set $S$ of primes and an integer $m\ge1$. For a primitive irreducible integer polynomial $R$ with positive leading coefficient and degree $d>0$, write $k_{p,m}(R)$ for the number of its distinct roots in $\mathbf C_p$ of degree at most $m$ over $\mathbf Q_p$. A factor of degree $j\le m$ contributes $j$ roots. Use the [interval score](FiniteSweep.md#1-the-result), the [disk defects and discriminant correction](SelfTest.md) and set

$$
L_{S,m}(R)=\sum_{p\in S}\frac{\log p}{m}k_{p,m}(R),
\qquad U(R)=\sum_{R(z)=0}(1-|u(z)|^2).
$$

**Theorem.** There is a single real polynomial field $f(x)=-A(1-(x-a)^2)^j$ with $A>0$, $a\in[0,1]$, and constants $c,b>0$, $C\ge0$, such that for all sufficiently large $d$,

$$
c L_{S,m}(R)+b U(R)
\le d(h_f(R)-D(f))+
\min\{2\log(d+2)+2+2C,\ (6+2C)d\,e^{-dT_R/2}\}.
$$

The field is chosen after $S,m$ and before $R$. [LocalSieve.prescribe](../Lean/LocalSieve.lean) proves the inequality. For this same field [LocalSieveRate.rates](../Lean/LocalSieveRate.lean) proves both conclusions below.

* If $h_f(R)\le D(f)+\log(d+2)/d$, then $L_{S,m}(R)+U(R)=O_{S,m}(\log(d+2))$.
* For some $\eta>0$, if $h_f(R)\le D(f)+\eta/d$ and one root at one selected prime has local degree at most $m$, then $dT_R\le 2\log d-2\log\eta$.

In particular this controls complex roots with defect bounded below by any fixed positive number. No restriction on the locations of the complex roots is imposed. The theorem supplies no sequence attaining the indicated windows.

**Fixed field.** For $S=\{2\}$ and $m=2$, [LocalPenaltyFour](../Lean/LocalPenaltyFour.lean) gives the finite-place term and the logarithmic count for the **zero field**. It uses the four [interval tests](LocalPenalty.md) and gives no term in $U(R)$. The argument applies to all local extensions of degrees one and two, including ramified ones.

## Construction and proof

1. Take $M=\prod_{p\in S}p$, a prime $\ell\nmid M$, and $n\ge2$ with $p^i-1\mid n-1$ for all $p\in S$ and $1\le i\le m$. These choices are made in [LocalParameters](../Lean/LocalParameters.lean). Use the auxiliary polynomial
   $$P=M(\ell+1)X^{n+1}+\ell X^n-\ell X-M\ell.$$
   Its two highest coefficients are coprime. It is Eisenstein at $\ell$, and its values at zero and one have opposite signs. The coefficient of $X^n$ is positive, so the real parts of its roots have negative sum. Thus at least one root lies in the interval and at least one lies outside, giving $U(P)>0$ by [LocalLiftMixed](../Lean/LocalLiftMixed.lean).

2. Apply [LocalBump](../Lean/LocalBump.lean) at an interval root to obtain $h_f(P)<D(f)$. The degree and amplitude of the field can be large. In the theorem it suffices to take $d>\deg P$.

3. At each $p\in S$ and each root $z$ of local degree at most $m$, put $v=\max(1,|z|_p)$. Then
   $$\frac{|z^n-z|_p}{v^{n+1}}\le p^{-1/m},\qquad
   \frac{|P(z)|_p}{v^{n+1}}\le p^{-1/m}.$$
   For $|z|_p\le1$, normalize a polynomial of degree at most $m$ annihilating $z$ to have maximum coefficient norm one. Its reduction is nonzero. The residue of $z$ generates a finite field of size $p^i$, $i\le m$, so $|z^n-z|_p<1$. For an element $t\in\mathbf Q_p(z)$ of norm less than one, its minimal polynomial has constant term of norm $|t|_p^{\deg t}\le1/p$ if $t\ne0$. This gives the required exponent. For $|z|_p>1$, apply the same argument to $1/z$. The second estimate follows by substituting the displayed $P$. See [LocalResidueDegree](../Lean/LocalResidueDegree.lean), [LocalDiscrete](../Lean/LocalDiscrete.lean), [LocalPower](../Lean/LocalPower.lean) and [LocalLiftNorm](../Lean/LocalLiftNorm.lean).

4. The negative logarithm of the normalized evaluation is the sum of the mixed chordal kernels against the roots of $P$. They are nonnegative. Summation over roots and places gives $L_{S,m}(R)\le\log|\operatorname{Res}(R,P)|$ by [LocalCharge](../Lean/LocalCharge.lean). The [two choices of radius](../Lean/LocalSieve.lean) bound the weighted sum of this log resultant and $U(R)U(P)/8$ by the right hand side of the theorem. The absence of cancellation is why one test pays for all selected places simultaneously.

For background on splitting and local energy, see [quantitative height bounds under splitting conditions](https://arxiv.org/abs/1508.01498). The construction here changes a real external field to prescribe a finite list of local costs. The argument uses familiar tools from local field theory, polynomial approximation and the resultant. Its relation to other constructions of weighted heights remains under review.
