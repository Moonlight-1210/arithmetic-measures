# Arithmetic measures and logarithmic energy

Research drafts and Lean 4 proofs about extremal distributions of conjugates. These materials were developed with AI assistance and are open for independent verification. There is no claim of peer review or established priority.

## Arithmetic measures under logarithmic constraints

[Combined manuscript](ArithmeticMeasures.pdf) · [LaTeX source](Manuscripts/ArithmeticMeasures.tex) · [Zenodo v2 (doi:10.5281/zenodo.25295277)](https://doi.org/10.5281/zenodo.25295277) ([all versions](https://doi.org/10.5281/zenodo.25245082)) · [Lean supplement v6 and proof scope](Checks/Paper5-v6/README.md) · [Clean v6 build log](Checks/Paper5-v6/verify.log)

[Paper5Complete](Lean/Paper5Complete.lean) connects selected earlier results to 20 additional modules (7,837 lines, 177 `theorem`/`lemma` declarations, 139 explicit axiom checks). Theorem 4.2 derives circle-block pair energies directly from discrete separation axioms (1.3)–(1.4), closes the deleted-mass and signed Bochner `L¹` bounds (`step1_fs_L1_bound`) with explicit large-`T` non-vacuity (`exists_T0_thresholds`), and derives both dyadic bounds. The exposed-face chain (`Lemma61CauchyPompeiu` + `HolomorphicObstruction`) formalizes the 2D Cauchy–Pompeiu identity on rectangles and derives the finite logarithmic representation from `L¹` convergence with a.e. smoothing error bounds. The [v6 scope notes](Checks/Paper5-v6/README.md) list the remaining hypotheses and per-module SHA-256 hashes.

With the dependencies built, run `python3 verify.py Paper5Complete` to check this target and its 163 previously verified imports (183 transitive modules and 735 explicit axiom reports in total, including the 20 Paper 5 modules and their 139 reports).

## Exceptional polynomials on unimodular orbits

**[Read the main draft](Orbit.pdf) · [LaTeX source](Manuscripts/Orbit.tex) · [Zenodo (doi:10.5281/zenodo.25238183)](https://doi.org/10.5281/zenodo.25238183)**

For a primitive irreducible integer polynomial with no zero in $[0,1]$, the paper studies how large a deficit its swept root measure can have as the weight varies. Theorem A gives the best deficit and the approximation rate for fields of bounded degree. Proposition 3.1 gives a matrix criterion for simultaneous positive deficits and determines the limiting degree proportions in near-optimal products for the maximizing field.

Theorem B classifies the orbits by their number of real roots. In the one-real-root case, Theorems C and D reduce minima up to finitely many exceptions to consecutive continued fraction convergents and give the asymptotic constant for large partial quotients. Proposition 10.1 counts bounded values within one continued fraction step. The draft does not decide boundedness of the digits for any individual algebraic irrational of degree greater than two.

**Proof status.** The full theorems are for independent mathematical review. The Lean results below cover parts of the argument. In particular the optimization rate, simultaneous criterion, sharp infimum without real roots, uniform orbit asymptotics, minimizer reduction and counting law are paper proofs. The proof of the slope and the exclusion for a height cutoff use Roth's theorem.

## Weighted integer Chebyshev rigidity on [0,1]

For $f=\Re F$ on $[0,1]$ with $F$ entire, write $D(f)=\sup_P -\log\|e^{-d f}P\|_{[0,1]}/d$, using the actual positive degree $d$ of each integer polynomial. A probability $\mu$ supported on the interval is feasible at allowance $H$ if each nonzero integer polynomial has integrable log absolute value, zero mass at its roots and integral at least $-H\deg P$.

**[ChebUnit.rigidity](Lean/ChebRigidity.lean)** proves that exactly one feasible pair minimizes $H+\int f\,d\mu$. Its minimum is $D(f)$ and its logarithmic energy is $-2H$. The proof in [the unit interval note](Manuscripts/UnitInterval.md) uses a single circle to control both a rational derivative and its pole factors. The [resulting lower bound](Lean/ChebBarrier.lean) for approximation by weighted products is uniform in the retained factors.

* [ChebRate](Lean/ChebRate.lean) bounds shifted energy and pair energy distance by $O_f(1/\log\log(1/\delta))$ for feasible objectives within $\delta$ of the minimum.
* [ChebAggregate](Lean/ChebAggregate.lean) gives simultaneous bounds on the degrees and logarithmic slacks of low orbits, with weights depending on the individual deficits and discriminants. [ChebExceptional](Lean/ChebExceptional.lean) proves that every such constraint is active.
* [ChebLimit](Lean/ChebLimit.lean) proves convergence of every sequence of distinct normalized irreducibles with all conjugates in the interval and $\log A/d$ plus the orbit average of $f$ tending to $D(f)$, where $A$ is the leading coefficient. [ChebDiscriminant](Lean/ChebDiscriminant.lean) and [ChebFixedLimit](Lean/ChebFixedLimit.lean) give the associated log discriminant and resultant limits.
* [ChebResponse](Lean/ChebResponse.lean) gives the directional derivative for continuous perturbations. [ChebUniform](Lean/ChebUniform.lean) proves uniform first variation and a Fréchet derivative for linear parametrizations with relatively compact directions on the interval.

The algebraic sequence limits are implications. Existence of such sequences uses an [external approximation argument](Manuscripts/UnitInterval.md#6-actual-orbit-limits-and-where-existence-enters). The [finite-place proof](Manuscripts/FinitePlaces.md) uses chordal and polynomial coordinates. Identification with the usual Berkovich model remains external.

## Complex conjugates without a location hypothesis

Write $G(J(u))=-\log|u|$ for $0<|u|\le 1$, where $J(u)=(1+u)^2/(4u)$. Let $\beta_z$ be the real probability obtained from uniform circle measure by the disk map at $u$ followed by $J$. Write $H_R=(\log A+\sum_z G(z))/d$ for a positive-leading irreducible with leading coefficient $A$, degree $d>0$ and roots $z$. Its score is $h_f(R)=H_R+d^{-1}\sum_z\int f\,d\beta_z$.

* [SweepLimit.global_orbits](Lean/SweepLimit.lean) proves weak convergence of the original **complex** root probabilities for every injective sequence with $h_f(R)\to D(f)$. The Green and usual absolute logarithmic heights tend to the same allowance. The log absolute discriminant divided by $d^2$ tends to zero. A two-sequence theorem controls resultants. [SweepLimit.certificate](Lean/SweepLimit.lean) excludes every nondivisor of a single witness below any fixed subthreshold level.
* [SweepPair.finite](Lean/SweepPair.lean) retains a positive product of mean disk defects in the two-orbit comparison. [SweepTransport](Lean/SweepTransport.lean) converts vanishing defect into control of the original roots. [SweepExceptional](Lean/SweepExceptional.lean) proves simultaneous degree and slack bounds for exceptional orbits with arbitrary complex roots.
* [RadialRepair.feasible](Lean/RadialRepair.lean) constructs an interval probability satisfying every integer-polynomial test, including the self test, by contracting each inverse coordinate by $0<r<1$. The increase in allowance is $(\log 4-2\log(1-r))/d-\log r$. [RadialField](Lean/RadialField.lean) controls the effect on any Lipschitz field.

**[Finite degree estimates](Manuscripts/FiniteSweep.md).** Set $b_C(d)=(C+4+4\log(d+1))/d$. [RadialRate](Lean/RadialRate.lean) proves $D(f)\le h_f(R)+b_C(d)$. If the right side is at most $D(f)+\delta$ for sufficiently small positive $\delta$, the normalized log discriminant plus one eighth of the squared mean disk defect is at most $A/\log\log(1/\delta)$. [RadialUniform](Lean/RadialUniform.lean) gives a uniform bounded Lipschitz estimate for the original roots. [RadialHeights](Lean/RadialHeights.lean) gives finite errors for both heights. The constants depend on the field and have not been evaluated.

**[A single logarithm in the degree](Manuscripts/SelfTest.md).** Retaining the discriminant in the self test gives a smaller allowance in [RadialRefund](Lean/RadialRefund.lean). For $h_f(R)\le D(f)+\exp(-\sqrt d)$ and large $d$, [RadialMain.arithmetic](Lean/RadialMain.lean) bounds the normalized log discriminant and the squared mean defect by $O_f(1/\log d)$. It also proves a simultaneous inequality for resultants with exceptional factors. In the unweighted case [RadialSharp](Lean/RadialSharp.lean) gives a lower bound with explicit constants and [RadialAnchors](Lean/RadialAnchors.lean) gives a sufficient condition for three integer resultants to be units.

**[All finite places](Manuscripts/FinitePlaces.md).** [LocalPlaces](Lean/LocalPlaces.lean) controls concentrations around independently chosen centres at all primes by a single discriminant. [LocalLimit](Lean/LocalLimit.lean) proves weak convergence to the Gauss profile and bounds polynomial tests. [LocalLayers](Lean/LocalLayers.lean) counts rational conjugates across several primes and residue depths. [LocalUnits](Lean/LocalUnits.lean) turns exceptional factors into simultaneous local equalities.

**[The cost of local roots](Manuscripts/LocalPenalty.md).** In the unweighted case [LocalPenalty](Lean/LocalPenalty.lean) bounds the number of roots in $\mathbf Q_2$ by $O(\log(d+2))$ when $H_R\le D(0)+\log(d+2)/d$. In a narrower window, [a single linear or quadratic factor at 2](Lean/LocalForce.lean) gives $\log|\operatorname{disc} R|\le2d\log d+O(d)$. [LocalBump](Lean/LocalBump.lean) constructs polynomial fields forcing a chosen irreducible with one interval root to be exceptional.

**[Prescribing local degrees](Manuscripts/PrescribedPlaces.md).** For the zero field [LocalPenaltyFour](Lean/LocalPenaltyFour.lean) strengthens the count to all roots of degree at most two over $\mathbf Q_2$. Given any finite set of primes and degree cutoff, [LocalSieveRate](Lean/LocalSieveRate.lean) constructs a single polynomial field giving a logarithmic bound for the selected root counts and the total complex disk defect.

**[Which orbits can become exceptional?](Manuscripts/CubicFamily.md)** [LocalReconstruction](Lean/LocalReconstruction.lean) recovers the feasible pairs from the values on rational polynomial fields. For an orbit disjoint from the interval [CubicMain](Lean/CubicMain.lean) gives an exact sign test, proves that the least possible degree is three and verifies the example $83X^3+199X^2-274X+77$ of discriminant $-23$. The [infinite families and signature classification](Manuscripts/Signature.md) are paper arguments.

For the [earlier continued fraction note](Manuscripts/BoundedQuotients.md), [NeonCF](Lean/NeonCF.lean) proves the cutoff lattice estimate and [NeonDigitLower](Lean/NeonDigitLower.lean) proves the disk product lower bound and height comparisons from a specified root enumeration in the case of one real root. [NeonOrbitAction](Lean/NeonOrbitAction.lean) verifies the change of coordinates and the discriminant, field and root-count identities. These modules use separate representations. No formal composition into Theorems B to D is claimed.

## Trace minimum

Write $D$ for the supremum of constants $b$ in finite inequalities

$$
 b+\sum_i w_i\log |P_i(x)|\le x\qquad (x\ge0)
$$

with positive weights and nonzero integer polynomials. At zeros the inequality is interpreted by limits. The class of admissible probabilities on the nonnegative half-line has finite first moment and satisfies $\int\log |P|\,d\mu\ge0$ for every nonzero integer polynomial $P$. The code explicitly requires integrability and zero mass at roots because Lean defines the real logarithm at zero to be zero. We use $I(\mu)=\iint\log|x-y|\,d\mu(x)d\mu(y)$.

* [TraceMain](Lean/TraceMain.lean) proves that the least mean is $D$, that the probability minimizing it is unique and that its energy is zero. The proof also gives a uniform upper bound of order $1/\log\log(1/\delta)$ on energy for mean at most $D+\delta$. Existence, finite-certificate normalization and the required energy inequality are proved in Lean.
* [TraceAttainment](Lean/TraceAttainment.lean) gives a compact support bound strictly away from zero. [TraceLimit](Lean/TraceLimit.lean) proves convergence against continuous functions of at most linear growth for sequences passing each fixed polynomial test eventually and with mean tending to $D$. This includes the empirical conjugate distributions of pairwise distinct monic irreducibles with all roots nonnegative real and normalized traces tending to $D$.
* [TraceRepulsionMain](Lean/TraceRepulsionMain.lean) proves vanishing of the log absolute discriminant divided by degree squared in that regime. For two such sequences with distinct polynomials at each sufficiently late index it also proves vanishing of the log absolute resultant divided by the product of degrees. [TraceSparse](Lean/TraceSparse.lean) shows that a subset of ordered root pairs of density tending to zero contributes a vanishing normalized sum of absolute log distances, assigning zero to coincident pairs.

**Boundary of the formal result.** [TraceAlgebraic](Lean/TraceAlgebraic.lean) defines the cofinite algebraic trace liminf and proves the lower bound $D$. The reverse comparison is equivalent to there being infinitely many totally nonnegative algebraic integers of normalized trace below each $t>D$. This approximation assertion is an explicit hypothesis in the two declarations for [Conjectures 9.1 and 9.2 of Orloski and Talebizadeh Sardari](https://arxiv.org/pdf/2304.10021v2#page=39). The manuscript invokes [Smith's trace comparison](https://arxiv.org/pdf/2111.12660v2#page=39) for that step. No numerical evaluation of the trace constant is claimed.

## Other results

* [NeonIntervalCore](Lean/NeonIntervalCore.lean) verifies the rescaled arcsine competitor for interval systems of length greater than four and the complexity bound for finite logarithmic minorants. [NeonMixture](Lean/NeonMixture.lean) covers mixtures, [NeonDual](Lean/NeonDual.lean) gives the dual alternative and attainment under the stated hypotheses, and [NeonSmooth](Lean/NeonSmooth.lean) proves the smooth-field approximation result for its root configurations and minorant sequences. See the [analytic faces manuscript](Manuscripts/AnalyticFaces.tex).

* The [weighted determinant argument](Manuscripts/SmithEnergy.md) proves nonnegative energy on the full real line under the polynomial tests. [ChebEnergy](Lean/ChebEnergy.lean) allows a loss $H\deg P$ in each test for $H\ge0$ and proves $I(\mu)\ge-2H$ without a support or moment bound. [ChebSharp](Lean/ChebSharp.lean) proves that the coefficient 2 is optimal. [ChebEveryHeight](Lean/ChebEveryHeight.lean) constructs a reciprocal arcsine law attaining equality at every $H\ge0$.
* [ChebCertificate](Lean/ChebCertificate.lean) characterizes the inequalities $\|P\|_K\ge e^{-H\deg P}$ on compact real sets by a single probability satisfying the relaxed tests. [ChebValue](Lean/ChebValue.lean) proves attainment of the threshold on nondegenerate intervals. [ChebWeightedDual](Lean/ChebWeightedDual.lean) extends the minimax alternative to any continuous external field. [ChebMain](Lean/ChebMain.lean) proves attainment whenever a finite unweighted threshold is available. [ChebStrict](Lean/ChebStrict.lean) and [ChebFactors](Lean/ChebFactors.lean) exclude bounded degree and any fixed finite factor list along a norm-minimizing sequence on an interval. [ChebEscape](Lean/ChebEscape.lean) gives a positive proportion of the degree outside each prescribed finite list. The proportion can depend on the list. Compare [Pritsker's earlier theorem on infinitely many factors](https://arxiv.org/pdf/math/0101166#page=7).
* [ChebOrbit](Lean/ChebOrbit.lean) checks the full polynomial tests and discriminant lower bound for circular smoothing of a primitive irreducible polynomial with arbitrary complex roots. [ChebTransfer](Lean/ChebTransfer.lean) controls the sum of the energy distance and normalized log discriminant given the tests and a one-sided potential comparison for a real probability. [ChebPotTests](Lean/ChebPotTests.lean) derives the required tests and nonnegative allowance from a comparison at every logarithmic cutoff.
* [RootSplitOrdinary](Lean/RootSplitOrdinary.lean) studies the limiting root measures of sublists of auxiliary polynomials. [RootSplitTrace](Lean/RootSplitTrace.lean) extracts a common subsequence with the atomic and residual decomposition for ordinary trace certificates. [RootSplitGeneral](Lean/RootSplitGeneral.lean) proves the arbitrary-sublist decomposition for abstract separated configurations given a complexity budget and the regularized integral estimate. The general analytic-field classification in the manuscript remains a paper proof. Consult the hypotheses of each declaration for the precise scope.

## Manuscripts

| Draft | Focus |
|---|---|
| [Arithmetic measures under logarithmic constraints: rigidity, exposed faces and the trace problem](ArithmeticMeasures.pdf) · [TeX](Manuscripts/ArithmeticMeasures.tex) | Combined manuscript on the trace minimum, analytic exposed faces and weighted integer Chebyshev rigidity (41 pages) |
| [Exceptional polynomials on unimodular orbits and continued fractions](Orbit.pdf) · [TeX](Manuscripts/Orbit.tex) | Main draft on the sign criterion, joint deficits, real roots and continued fractions |
| [Quantitative rigidity at the Schur–Siegel–Smyth trace minimum](TraceRigidity.pdf) · [TeX](Manuscripts/TraceRigidity.tex) | Trace, stability, exceptional polynomials and conjugate statistics |
| [Exposed faces of measures under logarithmic constraints](AnalyticFaces.pdf) · [TeX](Manuscripts/AnalyticFaces.tex) | Analytic fields, finite active constraints and limiting dual configurations |
| [A variational approach to weighted integer Chebyshev polynomials](ChebyshevRigidity.pdf) · [TeX](Manuscripts/ChebyshevRigidity.tex) | Weighted duality and candidate quantitative equidistribution estimates over the complex and finite places. For updated scope see the notes below. |
| [Rigidity at the weighted integer Chebyshev threshold](Manuscripts/UnitInterval.md) | Unit interval proofs, formal coverage and comparison with the literature |
| [A direct kernel argument for unrestricted orbits](Manuscripts/UnitSweep.md) | Alternative compactification proof and the finite-place interpretation |
| [Finite orbit estimates at the weighted integer Chebyshev threshold](Manuscripts/FiniteSweep.md) | Radial repair, finite energy bounds, transport and moving exceptional lists |
| [Discriminant savings in the self test](Manuscripts/SelfTest.md) | Adaptive radius, single-logarithm estimate and an exact unit condition |
| [Simultaneous finite-place bounds](Manuscripts/FinitePlaces.md) | Chordal profiles, the Gauss limit and partial splitting |
| [A linear cost for local roots](Manuscripts/LocalPenalty.md) | Binary factor tests, height gaps and polynomial fields |
| [Prescribing a finite set of places](Manuscripts/PrescribedPlaces.md) | Degree cutoffs and simultaneous finite and complex estimates |
| [Exposing polynomials with no interval conjugates](Manuscripts/CubicFamily.md) | Sign criterion, sharp minimal degree and fixed-discriminant families |
| [Real roots and a lower bound](Manuscripts/Signature.md) | Classification by the number of real roots on a unimodular orbit |
| [Arithmetic moment bodies and extremal Frobenius distributions](Manuscripts/GeneralRigidity.md) | Further applications in prose |

## Reproducing the checks

The toolchain is Lean 4.33.1 and the pinned [mathlib revision](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) is recorded in the Lake configuration. With elan, Git and Python 3.10 or later installed, run the commands from the repository root.

~~~sh
lake update
lake exe cache get
python verify.py
~~~

For an existing checkout with built dependencies, use **python verify.py --packages PATH** where PATH contains mathlib and its sibling packages. Pass a module name such as **TraceMain** to check its dependency closure. Each run builds local modules in a fresh temporary directory. The [verification record](Verification.md) includes SHA-256 hashes and the exact declarations checked with Lean's axiom printer. Reviewing the statements and their mathematical interpretation remains essential.

## Copyright

Copyright © 2026 Zichen Huang. All rights reserved. This repository is made publicly available for academic reading, peer review, and independent verification only. No open-source license is granted for redistribution, modification, or commercial use without prior written permission from the author (except where an archival release on Zenodo explicitly specifies a separate license for that archived version).
