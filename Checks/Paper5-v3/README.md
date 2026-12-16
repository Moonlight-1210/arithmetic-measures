# Arithmetic measures · Lean supplement v3

[Manuscript](../../ArithmeticMeasures.pdf) · [Lean entry point](../../Lean/Paper5Complete.lean) · [Supplied verification log](verify.log) · [Earlier verification record](../../Verification.md)

This supplement adds 19 Lean modules. `Paper5Complete` imports the new modules and selected earlier developments. Its five bridge theorems use explicit assumptions. The name identifies a build target. The 41-page manuscript is only partially formalized.

## Reading the proofs

| Result | What the code derives | Inputs still needed for the manuscript |
| --- | --- | --- |
| Theorem 4.2 | [ConcreteMasterCircle](../../Lean/ConcreteMasterCircle.lean) uses weighted measure energy and the diagonal and off-diagonal bounds. [Paper5Chain](../../Lean/Paper5Chain.lean) derives the retained degree estimate and the interval split. [Theorem42](../../Lean/Theorem42.lean) derives both dyadic bounds and concludes an explicit constant divided by the number of scales. | The caller supplies the blocks, energy comparisons, Fubini identity, singleton regularization estimate and scale data. In particular, the small tail estimate for the discrepancy (`hfs_tail`), the level-set partition bound (`hP_card`) and regularity on the pieces (`hf_reg`) remain hypotheses. The caller must also choose the scale count in terms of the error. |
| Lemma 6.1 and Theorem C | [HolomorphicObstruction](../../Lean/HolomorphicObstruction.lean) proves estimates for the smoothed Cauchy kernel and derives a finite logarithmic representation from a derivative identity. The chain then characterizes equality on the resulting face. | The finite Cauchy identity (`hcauchy`), support separation and integral identities are inputs. The argument establishing the analytic obstruction and the full alternative in Theorem C are outside this chain. |
| Proposition 3.3 and Lemma 10.1 | The linear-rate chain gives a square-root estimate for the energy distance. The annulus chain converts a mass estimate and integral bounds into an area bound. | The Wasserstein comparison is a further step. The annulus chain takes the residue implication (`hresidue`) and integral comparisons as hypotheses. |
| Arithmetic applications | [Paper5Complete](../../Lean/Paper5Complete.lean) uses existing results on nonnegative energy, the trace minimizer and the unit-interval Chebyshev problem. | The abelian-variety inequalities require additional inputs such as `hAb` or `hPos`. The Chebyshev bridge treats the unit interval. |

### Source notes

The Lean files are preserved byte for byte to match the log. Two comments need clarification.

* The overview of `Theorem42.lean` mentions `step1_fs_L1_bound`. There is no declaration of that name in this release. The separate `step1_deleted_mass` estimate is proved, and the final bridge still takes `hfs_tail` as input.
* The Chebyshev result in the comment on bridge 4 of `Paper5Complete.lean` corresponds to Theorem **E** in the combined manuscript. Theorem D concerns dual root measures.

For the kernel in Lemma 6.1, [the definition of chi](../../Lean/HolomorphicObstruction.lean#L37) uses the reciprocal of the complex argument outside the disk. In the last line of page 24 of the combined manuscript, the numerator of the outer branch should be the complex conjugate of the argument.

## Reproducing the recorded run

After the [repository setup](../../README.md#reproducing-the-checks), run this command from the repository root.

~~~sh
python3 verify.py Paper5Complete
~~~

The supplied Lean 4.33.1 log records 182 modules and 697 explicit axiom reports for this target, including 19 new modules with 101 reports. The other 163 modules and 596 reports overlap the earlier record. The two totals should not be added. For each declaration printed in this run, the recorded axioms are limited to `propext`, `Classical.choice` and `Quot.sound`.

The source hashes for the 19 new modules were checked against the log. The 163 remaining hashes match the earlier verification record. This supplement preserves the original build log. No new compilation was performed during publication.

## New modules

| Source | Explicit axiom reports |
| --- | ---: |
| [AbelianEnergy](../../Lean/AbelianEnergy.lean) | 10 |
| [AnnulusResidue](../../Lean/AnnulusResidue.lean) | 4 |
| [AwayFiniteness](../../Lean/AwayFiniteness.lean) | 5 |
| [BlaschkeZeroCount](../../Lean/BlaschkeZeroCount.lean) | 5 |
| [ConcreteMasterCircle](../../Lean/ConcreteMasterCircle.lean) | 2 |
| [FiniteTransfer](../../Lean/FiniteTransfer.lean) | 6 |
| [FourierWasserstein](../../Lean/FourierWasserstein.lean) | 5 |
| [GlobalEquidistribution](../../Lean/GlobalEquidistribution.lean) | 3 |
| [GoodSubmeasure](../../Lean/GoodSubmeasure.lean) | 4 |
| [HolomorphicObstruction](../../Lean/HolomorphicObstruction.lean) | 10 |
| [LinearRate](../../Lean/LinearRate.lean) | 4 |
| [LocalFiniteness](../../Lean/LocalFiniteness.lean) | 3 |
| [MasterCircle](../../Lean/MasterCircle.lean) | 4 |
| [Paper5Chain](../../Lean/Paper5Chain.lean) | 5 |
| [Paper5Complete](../../Lean/Paper5Complete.lean) | 5 |
| [SharpnessExamples](../../Lean/SharpnessExamples.lean) | 7 |
| [Theorem42](../../Lean/Theorem42.lean) | 8 |
| [Theorem42IntervalSplit](../../Lean/Theorem42IntervalSplit.lean) | 6 |
| [UnifiedEngine](../../Lean/UnifiedEngine.lean) | 5 |
