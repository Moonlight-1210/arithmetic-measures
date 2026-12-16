# Arithmetic measures · Lean supplement v6

[Manuscript](../../ArithmeticMeasures.pdf) · [LaTeX source](../../Manuscripts/ArithmeticMeasures.tex) · [Lean entry point](../../Lean/Paper5Complete.lean) · [Clean v6 build log](verify.log) · [Earlier verification record](../../Verification.md)

This supplement updates the 19 modules from [Paper5-v3](../Paper5-v3/README.md) and adds [`Lemma61CauchyPompeiu.lean`](../../Lean/Lemma61CauchyPompeiu.lean), bringing the Paper 5 formalization to **20 modules** (7,837 lines, 177 `theorem`/`lemma` declarations, **139** explicit `#print axioms` checks). `Paper5Complete` imports all 20 modules together with 163 previously verified repository modules (**183** transitive modules and **735** explicit axiom checks in total). All 139 new axiom reports (and all 596 overlapping reports) depend exclusively on subsets of `propext`, `Classical.choice`, and `Quot.sound`.

The name `Paper5Complete` identifies the repository-wide build target. The 41-page manuscript remains partially formalized, with explicit analytic hypotheses clearly separated at the bridge interfaces below.

## Key upgrades from v3/v5 to v6

1. **End-to-end circle-block energy and discrete separation axioms (1.3)–(1.4)** ([`ConcreteMasterCircle.lean`](../../Lean/ConcreteMasterCircle.lean)): proved `blockCircleMeasure_pair_energy`, derived off-diagonal (`blockCircleMeasure_hoff_of_sep1`) and diagonal (`blockCircleMeasure_hdiag_of_sep2`, using explicit `Z.erase z`) energy bounds directly from (1.3)–(1.4), proved `regularizedConstraint_integrable` and `regularizedConstraint_lower`, and upgraded `concrete_circle_theorem_4_2_full` (and `Paper5Complete.bridge_concrete_circle_theorem_4_2_full`) to take the full dual index set `F_star`, closing `Theorem42.step1_deleted_mass` and `step1_fs_L1_bound` internally without intermediate `hoff`/`hdiag`/`hfs_tail`/`hP_card` assumptions.
2. **Non-vacuity of large-`T` coupling thresholds** ([`ConcreteMasterCircle.lean`](../../Lean/ConcreteMasterCircle.lean)): proved `exists_T0_thresholds`, constructing an explicit `T₀` above which `hT8`, `hT_large`, and `hT_step1` hold simultaneously for every `K > 0` with `2^k T ≤ T²` and `0 ≤ deltaT ≤ exp(-4 T²)`.
3. **Signed Bochner integral form of eq. (4.6)** ([`Theorem42IntervalSplit.lean`](../../Lean/Theorem42IntervalSplit.lean)): upgraded `step1_fs_L1_bound` and `step3a_derive_fully_from_raw_R1_R2` from nonnegative `lintegral` hypotheses to signed Bochner integral bounds (`∫ (Δ + S_s) ∂μ ≤ ε`, `∫ D_reg ∂μ ≤ intDreg`), matching eq. (4.6) of the manuscript.
4. **Full 2D Cauchy–Pompeiu & holomorphic obstruction chain** ([`Lemma61CauchyPompeiu.lean`](../../Lean/Lemma61CauchyPompeiu.lean), [`Paper5Chain.lean`](../../Lean/Paper5Chain.lean), [`Paper5Complete.lean`](../../Lean/Paper5Complete.lean)): formalized the 2D Green / Cauchy–Pompeiu identity on rectangles (`rect_pompeiu_outside_zero`, `rect_pompeiu_inside_eq`) and the `L¹` convergence step (`lemma_6_1_from_L1_convergence`, `bridge_lemma_6_1_full_exposed_face`), eliminating `hcauchy`, `hae_cauchy`, `hdisj`, `m = 0`, and `ρ(R°) = 0`, with almost-everywhere (`∀ᵐ z`) smoothing error bounds.
5. **Bridge 1 alignment & documentation cleanup** ([`Paper5Complete.lean`](../../Lean/Paper5Complete.lean), [`Theorem42.lean`](../../Lean/Theorem42.lean), [`AbelianEnergy.lean`](../../Lean/AbelianEnergy.lean)): aligned `bridge_smith_energy_to_abelian_q_gt_two` with Corollary 7.2(2) / eq. (7.1) (`TraceEmbedding.energy μ + 1 / 2 * Real.log (q - 1) ≤ Lμ → 0 < Lμ`), fixed the Bridge 4 comment (`Theorem E`), and synchronized equation numbering (`(4.5)/(4.6)/(4.7)` and `(7.1)`).

## Reading the proofs

| Result | What the code derives | Inputs still needed for the manuscript |
| --- | --- | --- |
| Theorem 4.2 (multiscale engine) | [`ConcreteMasterCircle`](../../Lean/ConcreteMasterCircle.lean), [`Theorem42`](../../Lean/Theorem42.lean), [`Theorem42IntervalSplit`](../../Lean/Theorem42IntervalSplit.lean), [`GoodSubmeasure`](../../Lean/GoodSubmeasure.lean), [`MasterCircle`](../../Lean/MasterCircle.lean), and [`UnifiedEngine`](../../Lean/UnifiedEngine.lean) derive circle-block pair energies from (1.3)–(1.4), the Fubini identity, Step 1 deleted mass, signed Bochner `L¹` tail bounds (`step1_fs_L1_bound`), the interval-split dyadic lower bound, large-`T` threshold non-vacuity (`exists_T0_thresholds`), and the final `O(1/K)` energy bound. | First-moment and log-integrability of `μ` (`hμ_first`, `hμ_tail`, `hμ_good`), uniform `(R1)` on subsets of `F_star`, signed step-1 discrepancy admissibility, potential-bounded submeasure `τ`, and scale-wise `(R2)` derivative/pole counts (`hR2_int`, `hpoles`, `hpos`, `hneg`, `hf_reg`), plus selecting `K` in terms of `δ`. |
| Lemma 6.1 and Theorem C(1) | [`Lemma61CauchyPompeiu`](../../Lean/Lemma61CauchyPompeiu.lean), [`HolomorphicObstruction`](../../Lean/HolomorphicObstruction.lean), [`BlaschkeZeroCount`](../../Lean/BlaschkeZeroCount.lean), [`AwayFiniteness`](../../Lean/AwayFiniteness.lean), and [`Paper5Chain`](../../Lean/Paper5Chain.lean) prove the 2D Cauchy–Pompeiu formula on rectangles, deduce `ρ(R°) = 0` and `m = 0` from `L¹` convergence with a.e. `χ_h` smoothing bounds, derive the finite logarithmic representation on `[a, b]`, and characterize equality on the exposed face. | Weak-* subsequence extraction yielding `L¹(rectSet)` convergence (`hchi_conv`, `hF_conv`), a.e. `χ_h` smoothing error inequalities (`hpt_ρ`, `hpt_seq`), and the remaining global alternative of Theorem C (constructing dual certificates on compact intervals). |
| Local finiteness & Fourier `W₁` | [`LocalFiniteness`](../../Lean/LocalFiniteness.lean), [`FourierWasserstein`](../../Lean/FourierWasserstein.lean), and [`LinearRate`](../../Lean/LinearRate.lean) prove automatic local finiteness / countability under (1.3), Fourier `W₁` estimates, and the square-root energy rate when `λ₀ < λ`. | Combining the abstract `W₁` estimate with the specific outer field bounds in Sections 7–10. |
| Arithmetic & Chebyshev applications | [`Paper5Complete`](../../Lean/Paper5Complete.lean), [`AbelianEnergy`](../../Lean/AbelianEnergy.lean), [`SharpnessExamples`](../../Lean/SharpnessExamples.lean), [`FiniteTransfer`](../../Lean/FiniteTransfer.lean), [`AnnulusResidue`](../../Lean/AnnulusResidue.lean), and [`GlobalEquidistribution`](../../Lean/GlobalEquidistribution.lean) link `SmithEnergyGlobal`, `TraceMain`, `ChebRigidity`, and `ChebEnergy` to the core algebraic/quantitative steps of Corollary 7.2, Section 7.3, Theorem 9.1, Lemma 10.1, and Proposition 10.4. | Existence of Smith's algebraic approximation certificates (`TraceAlgebraic`), dual certificates on general capacity-`< 1` compact sets, random-disk derivative lower bounds (Lemma 8.1), and residue hypotheses (`hresidue`). |

## Reproducing the recorded run

After the [repository setup](../../README.md#reproducing-the-checks), run this command from the repository root to verify the full 183-module transitive closure of `Paper5Complete` from an empty build directory:

~~~sh
python3 verify.py Paper5Complete
~~~

The attached [clean v6 build log](verify.log) records a clean from-scratch compilation of all **20** Paper 5 v6 modules with Lean 4.33.1 (`246.14s` wall time, 0 errors, 0 warnings, `sorryAx` absent, 139/139 explicit axiom checks in `{propext, Classical.choice, Quot.sound}`; one non-warning tactic suggestion `Try this: [apply] ring_nf` appears inside `Lemma61CauchyPompeiu.rect_pompeiu_inside_eq`, unchanged from v5). All **163** transitive base modules imported by `Paper5Complete` match their SHA-256 hashes in [Verification.md](../../Verification.md) byte for byte (596 explicit axiom checks), giving **183** transitive modules and **735** explicit axiom checks in total (**278** modules and **1,117** explicit axiom checks across the repository without double-counting).

## Paper 5 v6 modules (20 modules, 139 axiom checks)

| # | Source | Lines | Theorems/Lemmas | Axiom Checks | SHA-256 |
|---:|---|---:|---:|---:|---|
| 1 | [LocalFiniteness](../../Lean/LocalFiniteness.lean) | 199 | 3 | 3 | `88424e233b89368a033bfbbd19dcb8673d56ee9bb146e25f575983d0314f3bc1` |
| 2 | [FourierWasserstein](../../Lean/FourierWasserstein.lean) | 247 | 9 | 5 | `0e5793b80200c4116c244b3ebcb4aa2d9ab384e674cd0d35a37c1cdd6bdc34fa` |
| 3 | [MasterCircle](../../Lean/MasterCircle.lean) | 147 | 4 | 4 | `18bfc77ad4dc733d455f3e4e50ae01f632e4cadfda02171321d50dcd5a8e09df` |
| 4 | [LinearRate](../../Lean/LinearRate.lean) | 130 | 4 | 4 | `cd42b64cab77a75848282dcc432035c2ea5437d4be38f3ed2fd82bcd78f65c5b` |
| 5 | [GoodSubmeasure](../../Lean/GoodSubmeasure.lean) | 212 | 4 | 4 | `41da9dc4097c3c7a11afb12a708930108b77ee04cf4fc1cd7f83342401266bd7` |
| 6 | [UnifiedEngine](../../Lean/UnifiedEngine.lean) | 105 | 5 | 5 | `33f348eabce695d1d2aaec2872b2c503d9c7eda6558cf68779d98638b4af72c8` |
| 7 | [Theorem42](../../Lean/Theorem42.lean) | 666 | 8 | 8 | `102a7f19e3d3f3eb0754453df9a98c6026cc913037bc078d13f62c58d6f109b0` |
| 8 | [Theorem42IntervalSplit](../../Lean/Theorem42IntervalSplit.lean) | 593 | 10 | 10 | `f4554be9f455c4bf7df46d4ccfc8f2c815aad03cf7fa9cd0908ba8b75fa3faee` |
| 9 | [AwayFiniteness](../../Lean/AwayFiniteness.lean) | 167 | 5 | 5 | `b5e5525d72533a7eb4f44221cabcfafe9dcff8ebdfc2c79361753249b4441151` |
| 10 | [BlaschkeZeroCount](../../Lean/BlaschkeZeroCount.lean) | 158 | 6 | 5 | `1742eb41bb873747c0a5e4f784729979c5696de81db13a0069cbeae9a4e63251` |
| 11 | [HolomorphicObstruction](../../Lean/HolomorphicObstruction.lean) | 365 | 13 | 13 | `e37e1658fed8e5988e93ee64edeb5f1fe3a5077cef494ebd8662fe05c291948c` |
| 12 | [Lemma61CauchyPompeiu](../../Lean/Lemma61CauchyPompeiu.lean) | 2328 | 35 | 18 | `a69816a3cdf4c116d18fde4ee20b2e8ee1a248810c4a73997a10575b7bbd7df7` |
| 13 | [AbelianEnergy](../../Lean/AbelianEnergy.lean) | 210 | 11 | 10 | `4ef8001f4a722e93401f94cb2a54f0ad09e01639abc888ea2c4546dac72cb151` |
| 14 | [SharpnessExamples](../../Lean/SharpnessExamples.lean) | 125 | 7 | 7 | `2241eb6941f8384e58aa09b348518f5baff35c734b135aba77e7ba3d602134d6` |
| 15 | [FiniteTransfer](../../Lean/FiniteTransfer.lean) | 157 | 6 | 6 | `face9869e3bc3a46cd4867be372353d88cf51275a45dee2b5b2dfb8208ed367e` |
| 16 | [AnnulusResidue](../../Lean/AnnulusResidue.lean) | 138 | 4 | 4 | `179e063d17578cadcd5a3469accd06a29b2deeb3d147319949b51d353da0f273` |
| 17 | [GlobalEquidistribution](../../Lean/GlobalEquidistribution.lean) | 90 | 3 | 3 | `c332fee514b91663324df5dc009a2fb367f0068de0d7fa33fec0a0880125371d` |
| 18 | [Paper5Chain](../../Lean/Paper5Chain.lean) | 373 | 7 | 7 | `9576f777394eaab40d3c154e87172d9974f03e1800d2b4226e2f180596073c6b` |
| 19 | [ConcreteMasterCircle](../../Lean/ConcreteMasterCircle.lean) | 1084 | 26 | 11 | `e80806022384a3843675c33c9abd5a65cebd1de11af279ace71fb54acd5d2699` |
| 20 | [Paper5Complete](../../Lean/Paper5Complete.lean) | 343 | 7 | 7 | `dac6840e46eb71ca67ccaf3ed12ce080b06dc7be0c0cbd2db8be937c94afc293` |
