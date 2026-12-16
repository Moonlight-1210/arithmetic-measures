# Verification record

This record covers the earlier 258 modules. See the [Paper 5 v6 supplement](Checks/Paper5-v6/README.md) for the 20 additional modules (139 explicit axiom checks) and their [clean v6 verification log](Checks/Paper5-v6/verify.log) (preserving the earlier [v3 record](Checks/Paper5-v3/README.md)). The Paper 5 target shares 163 modules with the 258-module record.

Lean 4.33.1 with mathlib at 0df444a360eaa60ab8c11dca51a86af692955474. The build started in an empty directory. Further batches were added after checking existing source hashes. The record covers **258 modules and 978 explicit axiom reports**. Each report contains a subset of propext, Classical.choice and Quot.sound. These reports track dependencies of the stated declarations. They do not test whether a mathematical conjecture has been faithfully encoded.

Rebuild with the instructions in [README](README.md). Hashes cover the exact checked source bytes, including line endings.

### [ChebActiveLimit.lean](Lean/ChebActiveLimit.lean)

SHA-256 `255531dbe3505a89381da3beecb77d7999cb866f2af948a54e2fbf44b177b3b1`

`ChebActiveLimit.zero_of_active`, `ChebActiveLimit.zero`

### [ChebAggregate.lean](Lean/ChebAggregate.lean)

SHA-256 `15b29a9399f526e876d9ff42469e646b87fc9d89f0d6fb9440f977d8be347961`

`ChebExceptional.total_slack`, `ChebExceptional.estimates`

### [ChebAnchor.lean](Lean/ChebAnchor.lean)

SHA-256 `2caa2acf2137c76d44e558f1005537aa78588a7f5ef874850611f47d325d2dee`

`ChebAnchor.clear_poles`, `ChebAnchor.majorant`, `ChebAnchor.bound`

### [ChebAverage.lean](Lean/ChebAverage.lean)

SHA-256 `2f6e180355efb6ab431841057486bbee942accc239ab27c7b03d91c7a72f3bc2`

`ChebAverage.single`, `ChebAverage.weighted`, `ChebAverage.bound_complex`, `ChebAverage.bound`

### [ChebBarrier.lean](Lean/ChebBarrier.lean)

SHA-256 `2f6ab39ab5a043202d3cf8b790bfbd09449a0463853492b37df977abc867e951`

`ChebBarrier.polynomial`, `ChebBarrier.poly_transfer`, `ChebBarrier.entire`, `ChebBarrier.interval`

### [ChebBernstein.lean](Lean/ChebBernstein.lean)

SHA-256 `a41bc43c7f77802e71a3a760bfd2554ae5c5f3c872e3f339336a9b3b2d8d1bf0`

`ChebBernstein.disk`, `ChebBernstein.bernstein`

### [ChebBlock.lean](Lean/ChebBlock.lean)

SHA-256 `e1083b81319986f796005456e6a9d4a3597ef9811b320eff5bd2afdbd1d83b63`

`ChebBlock.decompose`, `ChebBlock.normalized`

### [ChebBudget.lean](Lean/ChebBudget.lean)

SHA-256 `7a9e980539ce8926398a0ea78b5c2cfd31f0131141eb50fe429e667e6d60b7ef`

`ChebBudget.weighted_mixed`, `ChebBudget.tail_energy`, `ChebBudget.retained_energy`

### [ChebCertificate.lean](Lean/ChebCertificate.lean)

SHA-256 `59b652c745463aabee009dc89bd97aff913201ba02b109ccbe00a5c1e601c838`

`ChebCertificate.push`, `ChebCertificate.lower`, `ChebCertificate.alternative`

### [ChebContact.lean](Lean/ChebContact.lean)

SHA-256 `94ceb66a49f6eac656384ecab3c40d78aa9dcd21a464bb1d52fe1dd9049bad35`

`ChebContact.total`, `ChebContact.single`

### [ChebCut.lean](Lean/ChebCut.lean)

SHA-256 `5daa2570675b9254e72870df89f7a9270a0ff284c20185984e13d7b6b7b6a7dc`

`ChebCut.mixed_le`, `ChebCut.tail_L1`

### [ChebDegree.lean](Lean/ChebDegree.lean)

SHA-256 `e7bbbd4d3e101dbaae5826d19d9953fc1a72547078eb959a083cadcfec444844`

`ChebDegree.field_int`, `ChebDegree.obstruction`

### [ChebDiscriminant.lean](Lean/ChebDiscriminant.lean)

SHA-256 `2580ce0f092eb8c7c628efb1a9c1956b73425c293acc269fbdcc4d624040f298`

`ChebUnit.pairs`, `ChebUnit.discriminants`, `ChebUnit.resultants`

### [ChebDual.lean](Lean/ChebDual.lean)

SHA-256 `722b59f5cd1190306ca5ce0ff6df5619b29e2789d30ef376568b8460843a9205`

`ChebDual.certificate`, `ChebDual.lower`, `ChebDual.alternative`

### [ChebDyadic.lean](Lean/ChebDyadic.lean)

SHA-256 `b9d2d841b80d3e4d6eab67fdef13c669cc6cae5e2477c457341350c53926a592`

`ChebDyadic.quantitative`, `ChebDyadic.unconditional`

### [ChebEmpirical.lean](Lean/ChebEmpirical.lean)

SHA-256 `176e26a5387a83440c98b6731c70b85a7d9e9c8250eb33f6ce2d34130ff2c41a`

`ChebEmpirical.law_integral`, `ChebEmpirical.support`, `ChebEmpirical.finite_factor_divisors`, `ChebEmpirical.eventual_test`, `ChebEmpirical.tests`

### [ChebEnergy.lean](Lean/ChebEnergy.lean)

SHA-256 `ff3212ffcf48d552cc7ef311dd8291a6021ce5ba0e7642b9efc0e743de47187f`

`ChebEnergy.ipoly_degree`, `ChebEnergy.det_lower_global`, `ChebEnergy.gram_mass_global`, `ChebEnergy.log_energy_bound`

### [ChebEntire.lean](Lean/ChebEntire.lean)

SHA-256 `0177dd7ceab2989f6b1e977dc06576ce56919b1c36c1ba8c535e887b1d6c0eb8`

`ChebEntire.approx_series`, `ChebEntire.approx`

### [ChebEnvelope.lean](Lean/ChebEnvelope.lean)

SHA-256 `057e15983a084fbfb1cad549d242ab5cc4a2599f8404399527e5fa556d362b13`

`ChebEnvelope.local_derivative`, `ChebEnvelope.derivative`

### [ChebEscape.lean](Lean/ChebEscape.lean)

SHA-256 `1efa62746d367890ea65bb51759cd091cbd0958ac8bb52a26b6ceda527e21a40`

`ChebEscape.proportion`, `ChebEscape.escape`

### [ChebEveryHeight.lean](Lean/ChebEveryHeight.lean)

SHA-256 `0f0ca943e5035d1a300bcc2be96fae2865db17d7785435bc2ec05da57e003478`

`ChebEnergy.Interval.translate_tests`, `ChebEnergy.Interval.translate_energy`, `ChebEnergy.Interval.translate_height`, `ChebEnergy.every_height`, `ChebEnergy.witness_bounds`

### [ChebExceptional.lean](Lean/ChebExceptional.lean)

SHA-256 `f4e14b1bc80f47ef89fb4349303ea2bf5dfcfa5f3e8aabd2ac3accc61a523204`

`ChebExceptional.coefficient`, `ChebExceptional.finite_budget`, `ChebExceptional.slack_bound`, `ChebExceptional.active`

### [ChebFactors.lean](Lean/ChebFactors.lean)

SHA-256 `de633355991b0ea817c67431594c19444969367281ca18e5afd6d6f67eb60727`

`ChebFactors.finite_critical`, `ChebFactors.strict`, `ChebFactors.uniform`, `ChebFactors.powers`, `ChebFactors.escape`

### [ChebFamily.lean](Lean/ChebFamily.lean)

SHA-256 `6c4e3539b9e2f3b07ae5923b08b8e7f970607235627178f9c08993d78039d348`

`ChebFamily.Compact.bounded`, `ChebFamily.bound`, `ChebFamily.moving`, `ChebFamily.convergence`

### [ChebFixed.lean](Lean/ChebFixed.lean)

SHA-256 `d31f9be59f34c67dee6b272c7ab8ef7ebe2d62ca472d35db62a2f1bac2bcde12`

`ChebFixed.resultant_at`, `ChebFixed.resultant_ne`, `ChebFixed.resultant`

### [ChebFixedLimit.lean](Lean/ChebFixedLimit.lean)

SHA-256 `e7c472334b11382cd5402f1019e492b4c3c94ea7349424c53f2c58aa5c42d827`

`ChebExceptional.fixed`, `ChebExceptional.fixed_unweighted`

### [ChebGood.lean](Lean/ChebGood.lean)

SHA-256 `3c09bb2d7111e38b880f83f26ef9b27290748f8e4f50c3f98baaac06c8ec6887`

`ChebGood.bound_nonneg`, `ChebGood.estimate`, `ChebGood.good`

### [ChebHeight.lean](Lean/ChebHeight.lean)

SHA-256 `f7675332baa619e50eb8bd368d25acac377abf3ba860e93806a65d9bb1b7c2d3`

`ChebHeight.weighted`, `ChebHeight.single`

### [ChebLimit.lean](Lean/ChebLimit.lean)

SHA-256 `818dccff38c3d433d32826bb50c2611fd7a883befb88d4799e1482c420c1085a`

`ChebUnit.convergence`, `ChebUnit.conjugates`, `ChebUnit.unit_conjugates`

### [ChebLipschitz.lean](Lean/ChebLipschitz.lean)

SHA-256 `97370ef3cc65355edc9a4f3ad5876bc14918763d2f88fdf6c7c48f002432ea85`

`ChebLipschitz.compact`

### [ChebLow.lean](Lean/ChebLow.lean)

SHA-256 `2c316184f15df508ee0024b945fdb5c3769ad1058f10d5c504acca78577a6bd6`

`ChebLow.of_lead`, `ChebLow.zero`, `ChebLow.one`, `ChebLow.half`

### [ChebMain.lean](Lean/ChebMain.lean)

SHA-256 `3b26446ad1c0adce9e538d9a24eab799808099a1ace8f96a02a2a8681e0307fe`

`ChebMain.weighted_iff`, `ChebMain.minimum`, `ChebMain.unit_minimum`

### [ChebMass.lean](Lean/ChebMass.lean)

SHA-256 `11e8c7f59d8e18ae9512049fc976352f688978f45c3b0597632c9067eca19f54`

`ChebMass.single_cost`, `ChebMass.block_cost`, `ChebMass.moment`, `ChebMass.local_mass`, `ChebMass.sample`

### [ChebMidpoint.lean](Lean/ChebMidpoint.lean)

SHA-256 `fc5974d642726f15daf44aaff47b2711e2742a6548d9117f230f8974e6c2e44a`

`ChebMidpoint.tests`, `ChebMidpoint.stability`, `ChebMidpoint.pair`

### [ChebModulus.lean](Lean/ChebModulus.lean)

SHA-256 `a945d04ce0c8f9998967e3481f9dbd79f7fd582f7658d6dbc8d5864b4a9f946f`

`ChebModulus.threshold_pos`, `ChebModulus.bound_pos`, `ChebModulus.loglog_pos`, `ChebModulus.parameters`, `ChebModulus.rate`

### [ChebNegative.lean](Lean/ChebNegative.lean)

SHA-256 `a2bcc58a246d89451e5eab477e39199e336aa8dd03e3cbaaa58fee82b2806013`

`ChebNegative.cut_integrable`, `ChebNegative.negative`, `ChebNegative.circle_bound`, `ChebNegative.circle_cost`

### [ChebObstruction.lean](Lean/ChebObstruction.lean)

SHA-256 `8073191ae331d8d4c4b3c9c43fe210d2e75fd53663d20e01a6bcbef96c127d3e`

`ChebObstruction.forced_exact`, `ChebObstruction.forced`

### [ChebOrbit.lean](Lean/ChebOrbit.lean)

SHA-256 `210ed1d3ab460f3966d7baa3465a9047fe12d7304370b5ecab9ec33a57dec9b1`

`ChebOrbit.discr_ne`, `ChebOrbit.energy_nn`, `ChebOrbit.log_moment`, `ChebOrbit.poly_average`, `ChebOrbit.tests`, `ChebOrbit.probability`, `ChebOrbit.diffuse`, `ChebOrbit.good`, `ChebOrbit.log_discr`, `ChebOrbit.energy`

### [ChebPair.lean](Lean/ChebPair.lean)

SHA-256 `7cfb7eb81d3e84187e0109301caae39962b8ba8bcbdd2b7e240174be17781ec9`

`ChebPair.discr_eq`, `ChebPair.discr`, `ChebPair.resultant_log`, `ChebPair.resultant`, `ChebPair.upper`

### [ChebPass.lean](Lean/ChebPass.lean)

SHA-256 `498b0ef9e3acc706b70813f664ad8e06cfb36625360555a495ae95b0c16095fd`

`ChebPass.Rows.subrows`, `ChebPass.Rows.subseq`, `ChebPass.Rows.integral`, `ChebPass.Rows.feasible`

### [ChebPerturb.lean](Lean/ChebPerturb.lean)

SHA-256 `6c17bc381b26b67c50435cd01ca97d0cb4b0c4fcbac42e8d74830c3d2b845538`

`ChebPerturb.bound`, `ChebPerturb.minimum`, `ChebPerturb.lower`, `ChebPerturb.compare`

### [ChebPotTests.lean](Lean/ChebPotTests.lean)

SHA-256 `3f167ef2d82212c733075632a47921b7d951aa57b85cf4d7adda79c6f3f7f487`

`ChebPotTests.remove`, `ChebPotTests.resolve`, `ChebPotTests.orbit_U`, `ChebPotTests.poly_comparison`, `ChebPotTests.tests`, `ChebPotTests.nonneg`, `ChebPotTests.transfer`

### [ChebProduct.lean](Lean/ChebProduct.lean)

SHA-256 `6977c39d3bdde78894b3404546914a5d46075c591e6d9ef4b272ad5254a1565d`

`ChebProduct.Lower.integer`, `ChebProduct.Lower.weighted`

### [ChebQuadratic.lean](Lean/ChebQuadratic.lean)

SHA-256 `23a8076498c6e8cc1c53bfabe58027112e9feb7e152913a222961431224ddd6d`

`ChebQuadratic.real_part`, `ChebQuadratic.coord_error`, `ChebQuadratic.upper`, `ChebQuadratic.majorant`

### [ChebRadius.lean](Lean/ChebRadius.lean)

SHA-256 `b2cb4e32a8b0de67592668bebe169c69593682958a408f2cafb450bbcd96e642`

`ChebRadius.exists_weighted`, `ChebRadius.circle`, `ChebRadius.exists_radius`, `ChebRadius.exists_circle`

### [ChebRate.lean](Lean/ChebRate.lean)

SHA-256 `db77d74c73f26b5e3a7205d42908a9e4b81868aa93e1854e41d82c80250589d0`

`ChebUnit.allowances`, `ChebUnit.quantitative`, `ChebUnit.pair_bound`

### [ChebResidue.lean](Lean/ChebResidue.lean)

SHA-256 `2a648ad89d02d6d5bc70feb3797bb8091763e44483092c07a40a18ab1338f811`

`ChebResidue.pole_average`, `ChebResidue.mean_sub`, `ChebResidue.anchor_sub`, `ChebResidue.anchor`

### [ChebResponse.lean](Lean/ChebResponse.lean)

SHA-256 `ab909df7d472fbf77090177c07989ae5fe46deb872a7eafe5369e9c17498973b`

`ChebUnit.perturb_limit`, `ChebUnit.directional`

### [ChebRigidity.lean](Lean/ChebRigidity.lean)

SHA-256 `ab4b83fd9ce5ae7dbac8396091591e5e28e9416808f1aab346ea37d3d5f33115`

`ChebUnit.extension`, `ChebUnit.zero`, `ChebUnit.unique`, `ChebUnit.rigidity`, `ChebUnit.unweighted`

### [ChebSample.lean](Lean/ChebSample.lean)

SHA-256 `03ed07ee538cef4869aff2dca79faaaf8db173361d6bb5f79e64a268a2609ddc`

`ChebSample.analytic`, `ChebSample.local_mass`, `ChebSample.mass_of_height`, `ChebSample.height`, `ChebSample.of_height`

### [ChebSharp.lean](Lean/ChebSharp.lean)

SHA-256 `9dc553cb7e0233365257cd623b2f1886a27bde1e6b5a764aad555393a01ea5d8`

`ChebEnergy.mob_iff`, `ChebEnergy.mob_energy`, `ChebEnergy.transform`, `ChebEnergy.sharp`, `ChebEnergy.optimal_constant`

### [ChebSlope.lean](Lean/ChebSlope.lean)

SHA-256 `5017a6dc3564a01286d8f6b8b62f4193cd130dd49a5c060208649022ce4e5160`

`ChebSlope.points_card`, `ChebSlope.actual`, `ChebSlope.rational`

### [ChebStability.lean](Lean/ChebStability.lean)

SHA-256 `b365fe392a1c378e0e1e5d7ca08e01694d8d1b1d2b2f3a64770e6878274e8fb7`

`ChebStability.degree_bound`, `ChebStability.finite`, `ChebStability.rate`, `ChebStability.vanishing`

### [ChebStrict.lean](Lean/ChebStrict.lean)

SHA-256 `dc9c576d51d3890678965b8ffc2747ce3f2a8a0a5030f8ead72c62d933acf15d`

`ChebStrict.degree_gap`, `ChebStrict.degree_tendsto`, `ChebStrict.strict`, `ChebStrict.finite_family`

### [ChebSweep.lean](Lean/ChebSweep.lean)

SHA-256 `b24c6973161372f8d582b7ce41746051adc0a65431cfaec279c209fed6733741`

`ChebSweep.comparison`, `ChebSweep.transfer`, `ChebSweep.rigidity`, `ChebSweep.limit`

### [ChebTaylor.lean](Lean/ChebTaylor.lean)

SHA-256 `5d6d4665e3dae11ba17346a938d0978a5584b7ead4e927fb98e0831ef0bbade6`

`ChebTaylor.real_majorant`, `ChebTaylor.majorant`

### [ChebTilt.lean](Lean/ChebTilt.lean)

SHA-256 `42ebab906b4cbdc3c026037d8226ceb21092d082c12b6defdb4eeb64a01aeac2`

`ChebTilt.radial`, `ChebTilt.weighted`

### [ChebTransfer.lean](Lean/ChebTransfer.lean)

SHA-256 `330a902d71c03081bcff3605a8210c912100d7a759f2d3fef79313c0bb6ecc00`

`ChebOrbit.transfer`

### [ChebUniform.lean](Lean/ChebUniform.lean)

SHA-256 `16e56b302be74d7cd337716565be411c95f70fd02e25cad15c3368460161ea8e`

`ChebUnit.uniform_variation`, `ChebUnit.lipschitz_variation`, `ChebUnit.frechet`

### [ChebUnit.lean](Lean/ChebUnit.lean)

SHA-256 `546a92ee8ac67031e9927b61220463dcaa83de0ff944d00f95966bb5a2ca6c39`

`ChebUnit.minimum`, `ChebUnit.lower`, `ChebUnit.sharp`

### [ChebValue.lean](Lean/ChebValue.lean)

SHA-256 `66830b8f72d88bd615816cd82e32e1853ab064f97adf6c8d566101bcaa66ed4b`

`ChebValue.unit_strict`, `ChebValue.affine_lower`, `ChebValue.interval_min`

### [ChebWeighted.lean](Lean/ChebWeighted.lean)

SHA-256 `10707511379f5e41305b45d67c57ac6aeed008cb4fcff39f60ac826a82faff07`

`ChebWeighted.Lower.integer`, `ChebWeighted.Lower.weighted`

### [ChebWeightedDual.lean](Lean/ChebWeightedDual.lean)

SHA-256 `fd24716fe2bcb600b87259981b50b08628bd350bde3e633cb7c3e534adf712fb`

`ChebWeighted.certificate`, `ChebWeighted.alternative`

### [ChebWitness.lean](Lean/ChebWitness.lean)

SHA-256 `43cf1a096898e78e62357959370d3be3460ea5bf18eb9342e685c083789ad393`

`ChebWitness.approx`

### [CompactDual.lean](Lean/CompactDual.lean)

SHA-256 `cc88d66cdd7dc8b4f03d8bcf6deca7dbf02f43d0efcf1b38f131d581c8fb9507`

`CompactDual.positive_weights`, `CompactDual.feasible`, `CompactDual.all_tests`

### [CompactLog.lean](Lean/CompactLog.lean)

SHA-256 `8fec314643c7323a506f788267132262c60d6da7007dfbedb40862da6f413f5b`

`CompactLog.remove`

### [CompactOpt.lean](Lean/CompactOpt.lean)

SHA-256 `7d4b5966ee6b4bfcf97589222375edb639f0ab033f0624e3dc82dc06ad90a8f5`

`CompactDual.weighted_nn`, `CompactDual.simultaneous`

### [CompactShift.lean](Lean/CompactShift.lean)

SHA-256 `98d3fbc5e58124c4d96749b37713ab62b52850136228a91290967a5947476032`

`CompactLog.shifted`

### [CubicDisk.lean](Lean/CubicDisk.lean)

SHA-256 `86b73ebe524069235359fb3baac5aff6b4b3aac070f624ddc61a6469220b11ac`

`CubicDisk.real`, `CubicDisk.lt`, `CubicDisk.unique`, `CubicDisk.conjugate`, `CubicDisk.radial`, `CubicDisk.bounds`

### [CubicHeight.lean](Lean/CubicHeight.lean)

SHA-256 `46c290efee89f879ba8931746b6be13ff7e4dcc762f39af3ac7f52af6aa6f030`

`CubicHeight.upper`, `CubicHeight.strict`

### [CubicKernel.lean](Lean/CubicKernel.lean)

SHA-256 `4f8430435f5f85107e8a05714c1573ab1082c1e9772c61b7d9332cb0c3a51949`

`CubicKernel.off`, `CubicKernel.point`, `CubicKernel.polynomial`, `CubicKernel.mixed`, `CubicKernel.formula`

### [CubicMain.lean](Lean/CubicMain.lean)

SHA-256 `e2540ab92aec54e7e3ae766cac327f07379ee4993f31b88f3edc3af23b44be94`

`CubicMain.criterion`, `CubicMain.threshold`, `CubicMain.small`, `CubicMain.minimal`, `CubicMain.negative`, `CubicMain.witness`

### [CubicPairs.lean](Lean/CubicPairs.lean)

SHA-256 `b5c4bbd801169b5354110a6ee943fed883f30a624603f625ba0f0275c6934a37`

`CubicPairs.symm`, `CubicPairs.reflect`, `CubicPairs.product`, `CubicPairs.diagonal`, `CubicPairs.upper`

### [CubicQuadratic.lean](Lean/CubicQuadratic.lean)

SHA-256 `703e780fae4efb7816bf542c335a3e95c4de3032a475225e0a169f9fcdb7e465`

`CubicQuadratic.reduction`, `CubicQuadratic.identity`, `CubicQuadratic.strong`, `CubicQuadratic.positive`, `CubicQuadratic.nonneg`

### [CubicReal.lean](Lean/CubicReal.lean)

SHA-256 `e7d7f8cdca5471cb623f619a6a9d31cb7dec1b3185b85c1f8e84473689c81c7b`

`CubicReal.not_low`, `CubicReal.line`, `CubicReal.endpoint`, `CubicReal.point`, `CubicReal.nonneg`

### [CubicRoots.lean](Lean/CubicRoots.lean)

SHA-256 `e8a025d024f6a20df6adc07b10865b3d09ebc836c75f4ef45e247b4d34489307`

`CubicRoots.roots`, `CubicRoots.avoid`, `CubicRoots.degree`, `CubicRoots.lead`, `CubicRoots.factor`

### [CubicSplit.lean](Lean/CubicSplit.lean)

SHA-256 `30245d6a7740078887158aefbf03c4d8537c0716f60f19d97e3250a0d48c08d8`

`CubicSplit.conjugate`, `CubicSplit.cases`, `CubicSplit.discr`

### [DigitBlocks.lean](Lean/DigitBlocks.lean)

SHA-256 `264e03a5e60d5c7b5528d9fab913cea71dc4bb8de30ebed8cfb57a9032922da7`

`DigitBlocks.difference`, `DigitBlocks.mixed_eq`, `DigitBlocks.mixed`, `DigitBlocks.pair_eq`, `DigitBlocks.pair`, `DigitBlocks.diagonal`, `DigitBlocks.real`

### [DualLimits.lean](Lean/DualLimits.lean)

SHA-256 `594017d7d18293419da592e7aaab8b169eac421347452f532cbfd07b76d6afd2`

`LogKernel.word_estimate`, `LogKernel.tests_of_weak`, `LogKernel.same_limit`, `LogKernel.diffuse_limit`

### [HatBase.lean](Lean/HatBase.lean)

SHA-256 `89e08588f865df61505c772c599c1473aa93b6ff4af82ef66c52c2a6de52b05a`

Definitions only. No explicit axiom report.

### [HatExpansion.lean](Lean/HatExpansion.lean)

SHA-256 `5e6a95ed15d5d892dc23f1d61ef6e864b904ac8b305a66b08794d55cc407890d`

`HatSeries.energy_series`, `HatSeries.gap_series`, `HatSeries.expansion`

### [HatField.lean](Lean/HatField.lean)

SHA-256 `60cb0017658036c0424f5b9c3970dff0cf7991a683312a0521173a7812f53593`

`HatField.unit`, `HatField.lipschitz`, `HatField.bound`

### [HatPositive.lean](Lean/HatPositive.lean)

SHA-256 `5d6e04641000087a6b1c0e078a93fe0297c9864203c85f88408329ac6b4625e7`

`HatPositive.recursion`, `HatPositive.diff_succ`, `HatPositive.nonneg`, `HatPositive.one`

### [HatSeries.lean](Lean/HatSeries.lean)

SHA-256 `8cccad9c856be2865f4537947d8d9550a2282fa1703912f2b4415c2becee2b87`

`HatSeries.first`, `HatSeries.cdf`

### [HatTest.lean](Lean/HatTest.lean)

SHA-256 `7858cfb4a8dca55c27a8d564d3e56eb49d585811fbf60c3e6121f982efe38856`

`HatTest.identity`, `HatTest.cdf_int`, `HatTest.bound`

### [IntervalRigidity.lean](Lean/IntervalRigidity.lean)

SHA-256 `6fba4d88e4911b8e666532aa89c712187e0d130a1673cd3be4f28a0ac8397416`

`IntervalRigidity.chart_lower`, `IntervalRigidity.folded_log`, `IntervalRigidity.inverted_log`, `IntervalRigidity.fold_rigidity`

### [LocalBinary.lean](Lean/LocalBinary.lean)

SHA-256 `39e0814e06d8758f8a09a1b00601588bf687fe1afdbd3bca49f54557656ecf9c`

`LocalBinary.nearby`, `LocalBinary.cover`

### [LocalBump.lean](Lean/LocalBump.lean)

SHA-256 `29e59e048f3bef385bd64f7295197e2abf66a6b847e8d390a2e760bc0db8ff54`

`LocalBump.lower`, `LocalBump.upper`, `LocalBump.force_bump`, `LocalBump.force`, `LocalBump.low`

### [LocalCharge.lean](Lean/LocalCharge.lean)

SHA-256 `28c7e20b78914c597df72baf7df059aa2a058a9c184d85f6f4a6435dc4cb9986`

`LocalCharge.row`, `LocalCharge.lower`, `LocalCharge.bound`, `LocalCharge.sum`

### [LocalChord.lean](Lean/LocalChord.lean)

SHA-256 `28183c39cb7edf828e6b82f7f5d7d083c3dd5e42a8629fbfbb0b6ede4355113a`

`LocalChord.triangle`, `LocalChord.kernel_nonneg`, `LocalChord.product`

### [LocalClusters.lean](Lean/LocalClusters.lean)

SHA-256 `52c21ec5c82252d96d1d747fd1498e1a87b5945d952020e83b2dcc8eb7320edf`

`LocalClusters.counting`, `LocalClusters.overlap`, `LocalClusters.tiers`, `LocalClusters.bound`, `LocalClusters.tree`

### [LocalConverse.lean](Lean/LocalConverse.lean)

SHA-256 `da6c0c8528734b7cd5570ac4f72a3ce05ee986feb83b7a4fae6dc2e57b788aae`

`LocalConverse.feasible`, `LocalConverse.feasible_iff`, `LocalConverse.bound`, `LocalConverse.bounded`, `LocalConverse.entire_iff`, `LocalConverse.poly_iff`

### [LocalCountFour.lean](Lean/LocalCountFour.lean)

SHA-256 `3ba7ce960b93b2d88f13c766647855bbe5549e7c16460583896655d164fae1b5`

`LocalCountFour.point`, `LocalCountFour.local_bound`, `LocalCountFour.bound`, `LocalCountFour.upper`, `LocalCountFour.gap`, `LocalCountFour.cover`

### [LocalCountTwo.lean](Lean/LocalCountTwo.lean)

SHA-256 `51d859a431db9aa4e98e8c81f0457068a2057a563dc211a311583895332896f3`

`LocalCountTwo.charge`, `LocalCountTwo.point`, `LocalCountTwo.local_bound`, `LocalCountTwo.bound`

### [LocalDefect.lean](Lean/LocalDefect.lean)

SHA-256 `9a6e52722fce7036a95778c11559f631eeeffe968da00d171cdb19bd9aafb8ce`

`LocalDefect.budget`, `LocalDefect.exponential`, `LocalDefect.total_bound`, `LocalDefect.outlier`

### [LocalDichotomy.lean](Lean/LocalDichotomy.lean)

SHA-256 `852f0ea14c4ac7ba8a6c4944b21f3f97311f67d9c962b6b73dfc755f1be4676b`

`LocalDichotomy.finite`, `LocalDichotomy.alternative`, `LocalDichotomy.binary`

### [LocalDiscr.lean](Lean/LocalDiscr.lean)

SHA-256 `7a409e27a96a052dae7b028308613d79fa7d9e64698cc28ca3fad64e882b75a1`

`LocalDiscr.log_deriv`, `LocalDiscr.discr_product`, `LocalDiscr.log_discr`

### [LocalDiscrete.lean](Lean/LocalDiscrete.lean)

SHA-256 `9158ecda08859794b8cf2d0ca7d83b8ace4ecd06b4123c1017c003345318d86a`

`LocalDiscrete.exact_power`, `LocalDiscrete.finite`, `LocalDiscrete.bound`, `LocalDiscrete.root`, `LocalDiscrete.inverse`, `LocalDiscrete.difference`

### [LocalDualTest.lean](Lean/LocalDualTest.lean)

SHA-256 `fbea1cd91eca16a4a2d4ab71a09cb9de19f6d6bc1fa8cf6f0408be844eb178e6`

`LocalDualTest.majorant`, `LocalDualTest.bound`

### [LocalEnergy.lean](Lean/LocalEnergy.lean)

SHA-256 `920ee4d2952af0d1097ddb28f14dec95827506a1e573cc1e0954bc84dad6ad94`

`LocalEnergy.exact_cost`, `LocalEnergy.square`, `LocalEnergy.excess`, `LocalEnergy.upper`

### [LocalExpose.lean](Lean/LocalExpose.lean)

SHA-256 `43385976a81bc017543686c3b44e733c16bc382c17bcc1ec9e1ab27420aff27f`

`LocalExpose.approx`, `LocalExpose.test`, `LocalExpose.poly`, `LocalExpose.lower`

### [LocalFactor.lean](Lean/LocalFactor.lean)

SHA-256 `df6b2ca1e811990b26cf201eee853d996667fd3ff11a2491ab0e7826e89da1f3`

`LocalFactor.degree`, `LocalFactor.k_zero`, `LocalFactor.residue_of_root`, `LocalFactor.splitting_field`

### [LocalFermat.lean](Lean/LocalFermat.lean)

SHA-256 `64bf4d0860f65ea642baa46db4a51b78944308f0433388b81e530b39909fe917`

`LocalFermat.integral`, `LocalFermat.exterior`, `LocalFermat.small`

### [LocalFive.lean](Lean/LocalFive.lean)

SHA-256 `b6517a22fc3a52d57a48c730571df23bc0465ba63027ba13f52b337e62c4569c`

`LocalFive.low`, `LocalFive.witness_bound`, `LocalFive.strict`, `LocalFive.of_lead`

### [LocalFiveRoots.lean](Lean/LocalFiveRoots.lean)

SHA-256 `79bab7b39979d8a5eea5afc1d4acfc2649d4614ab492785c1acaac1c8fbd644f`

`LocalFive.degree`, `LocalFive.lead`, `LocalFive.factor`, `LocalFive.inside`

### [LocalForce.lean](Lean/LocalForce.lean)

SHA-256 `073486b22be1578dc1f06e555c5cedc418d4116c696afc6165bb478688257a53`

`LocalForce.clear`, `LocalForce.force`, `LocalForce.consequences`

### [LocalFour.lean](Lean/LocalFour.lean)

SHA-256 `c7cccee71daee5fa3afbaefc0d83660a1aac328084086db7a2b553c648fb1c5d`

`LocalFour.unit`, `LocalFour.quadratic`, `LocalFour.avoid`

### [LocalGauss.lean](Lean/LocalGauss.lean)

SHA-256 `068fa12dd4e878e79c5023e08e00f1857d86b07e8fe82eb128010fa635431fdf`

`LocalGauss.primitive_norm`, `LocalGauss.gauss`

### [LocalLayers.lean](Lean/LocalLayers.lean)

SHA-256 `c03a0140f395c860d33f1e4b6510ce331e69c98a2fa4480bcbcbf0babfcaf725`

`LocalLayers.sharp`, `LocalLayers.bound`, `LocalLayers.k_le`, `LocalLayers.layers`

### [LocalLift.lean](Lean/LocalLift.lean)

SHA-256 `1eaadf265eed44142bab5168e34bc1f4b71260f8f04d3a171e433464faf7171c`

`LocalLift.degree`, `LocalLift.lead`

### [LocalLiftFactor.lean](Lean/LocalLiftFactor.lean)

SHA-256 `58bfc25b800e60d46b1ca9e790e180a4f55598ba2c618d6d2bf53aecf6a09e09`

`LocalLift.factor`, `LocalLift.root`

### [LocalLiftMixed.lean](Lean/LocalLiftMixed.lean)

SHA-256 `be080bd5363384d6fd671b3f90ea240a8fa86639a2b412e03729b840bc705297`

`LocalLiftMixed.positive_of_next`, `LocalLiftMixed.positive`, `LocalLiftMixed.explicit`, `LocalLiftMixed.window`

### [LocalLiftNorm.lean](Lean/LocalLiftNorm.lean)

SHA-256 `e9f95c32657cab85ffe9535a50b4e577e67fd7f1e7c156220f5ac9058bd205ea`

`LocalLiftNorm.multiple`, `LocalLiftNorm.bound`, `LocalLiftNorm.local_count`, `LocalLiftNorm.force`

### [LocalLimit.lean](Lean/LocalLimit.lean)

SHA-256 `97f622861dd24bdbfdbd66e5a49eb481a5587ef91939a3eccd11c759bbc3e495`

`LocalLimit.polynomial`, `LocalLimit.finite`, `LocalLimit.weak`, `LocalLimit.tests`

### [LocalLinear.lean](Lean/LocalLinear.lean)

SHA-256 `ee953f49635fa421cdc6591452907e11e3850ef34c170426a0bac09b0a20eefc`

`LocalLinear.finite`, `LocalLinear.explicit`, `LocalLinear.bound`, `LocalLinear.window`

### [LocalMixed.lean](Lean/LocalMixed.lean)

SHA-256 `376deed420663482b689dea25fe0413e4280718f44410e460678f41890e49189`

`LocalMixed.total_pos_iff`, `LocalMixed.total_pos`, `LocalMixed.factor`, `LocalMixed.positive`, `LocalMixed.witness`

### [LocalModTwo.lean](Lean/LocalModTwo.lean)

SHA-256 `e04862e2417b3c9da04529c90f58ca17ce6ebcfb27b6a6da8d7d7cbeef4a0890`

`LocalModTwo.degree_of_drop`, `LocalModTwo.integral`, `LocalModTwo.base_change`, `LocalModTwo.no_root`, `LocalModTwo.mod_two`, `LocalModTwo.reduction`

### [LocalPacking.lean](Lean/LocalPacking.lean)

SHA-256 `2f15ea8a9123a462dadbbf24ce5a701ec2f761a1de2df5baf54b029ec75fba5b`

`LocalPacking.card`, `LocalPacking.tier_cost`, `LocalPacking.layers`, `LocalPacking.collisions_ge`, `LocalPacking.collisions_nonneg`, `LocalPacking.sharp_layers`, `LocalPacking.trees`, `LocalPacking.packing`

### [LocalPadic.lean](Lean/LocalPadic.lean)

SHA-256 `6eff97926a96c5fc4fd67a7e16fb3bceaf646af306fe5fa7d4671d61c799bee3`

`PadicComplex.normedField`, `PadicComplex.charZero`, `PadicComplex.isAlgClosed`, `PadicComplex.isUltrametricDist`, `LocalPadic.formula`, `LocalPadic.product_formula`, `LocalPadic.sum_bound`, `LocalPadic.bound`

### [LocalParameters.lean](Lean/LocalParameters.lean)

SHA-256 `3313de555dae64dbcba715a390833cb98c114dfb2dc44bd6f701d84686b7f5bd`

`LocalParameters.choose`

### [LocalPenalty.lean](Lean/LocalPenalty.lean)

SHA-256 `e98cad0aa8858f1baf5a4191bba940ad8683f1656fba3ca8f888de8da9dca149`

`LocalPenalty.individual`, `LocalPenalty.penalty`, `LocalPenalty.logarithmic`

### [LocalPenaltyFour.lean](Lean/LocalPenaltyFour.lean)

SHA-256 `7fda322ec34d1959bf0c458a1b15367bc017436fb3fe466baf9d37d0eff3685d`

`LocalPenaltyFour.simultaneous`, `LocalPenaltyFour.penalty`, `LocalPenaltyFour.logarithmic`

### [LocalPlaces.lean](Lean/LocalPlaces.lean)

SHA-256 `69e0d27e7ba897808a22a678f36be7e309401db06e41bc7db4c432d48e28f4e6`

`LocalPlaces.total`, `LocalPlaces.simultaneous`, `LocalPlaces.uniform`, `LocalPlaces.limit`, `LocalPlaces.moving`

### [LocalPolyRate.lean](Lean/LocalPolyRate.lean)

SHA-256 `53bdb20afe1913b887634f73c487da49705951ffecf8e664bbb456a8c701a0f5`

`LocalPolyRate.point`, `LocalPolyRate.total`, `LocalPolyRate.average`, `LocalPolyRate.average_eval`

### [LocalPower.lean](Lean/LocalPower.lean)

SHA-256 `130cf5b6ed3f3f8722e0fc07f8b554a73f8a14b2b7853904c40540d35160a753`

`LocalPower.relax`, `LocalPower.power`, `LocalPower.bound`

### [LocalProfile.lean](Lean/LocalProfile.lean)

SHA-256 `1ae9824caedae0d7eeef8b0ddb11e343a249be119fef830112918082aeb6b93a`

`LocalProfile.continuous_extend`, `LocalProfile.at_one`, `LocalProfile.at_chord`

### [LocalRational.lean](Lean/LocalRational.lean)

SHA-256 `ded61cb56336117da1c4fb837451d49f6c530b72cfacdfb80dfb67df6f65d1c2`

`LocalRational.approx`, `LocalRational.integral_le`, `LocalRational.compare`, `LocalRational.real`

### [LocalReconstruction.lean](Lean/LocalReconstruction.lean)

SHA-256 `d9492b7812cdf52b596b4d2b9ad85f07f483fe6e90c5fa93aa35ac461a0fac53`

`LocalReconstruction.real`, `LocalReconstruction.rational`, `LocalReconstruction.recovered`, `LocalReconstruction.separation`, `LocalReconstruction.orbit`

### [LocalRemove.lean](Lean/LocalRemove.lean)

SHA-256 `fa11290482093360917a9055419377959f491998a6163ace5a9cdda33c272245`

`LocalRemove.continuous_test`, `LocalRemove.test`

### [LocalResidue.lean](Lean/LocalResidue.lean)

SHA-256 `6b6c67ff5c77dad9a476a8dd031ee135fd82f6f7258033eb176ef9b0b49c7d53`

`LocalResidue.close`, `LocalResidue.disjoint`, `LocalResidue.size`, `LocalResidue.count`, `LocalResidue.diam`

### [LocalResidueDegree.lean](Lean/LocalResidueDegree.lean)

SHA-256 `c8cf48adf18242bf996bc61815e1644a9ed1d8af415a2aa48fc10049a44467cf`

`LocalResidueDegree.small_le`, `LocalResidueDegree.small`, `LocalResidueDegree.normalized`, `LocalResidueDegree.finite_field`

### [LocalResultant.lean](Lean/LocalResultant.lean)

SHA-256 `5fc37f40f097a66c3889bacc6b3f651cae5cb35ee02884941aa4ef154b2042c3`

`LocalResultant.centers_limit`, `LocalResultant.exact_cost`, `LocalResultant.unit`, `LocalResultant.product_formula`, `LocalResultant.total`, `LocalResultant.sum_bound`, `LocalResultant.centers`, `LocalResultant.finite`, `LocalResultant.limit`

### [LocalRoots.lean](Lean/LocalRoots.lean)

SHA-256 `2e65682599536d9ae6cf0970c9d239ef1d8d647de50a254fba41fc6973dec6f9`

`LocalDiscr.simple`, `LocalDiscr.card`

### [LocalScarcity.lean](Lean/LocalScarcity.lean)

SHA-256 `10dee146f6ed1d8a40f3f1eed206bad27e3c84a549ab80fc9926b8ca2dd3a83b`

`LocalScarcity.square`, `LocalScarcity.bound`, `LocalScarcity.ratio`, `LocalScarcity.moving`, `LocalScarcity.limit`, `LocalScarcity.small`

### [LocalScreen.lean](Lean/LocalScreen.lean)

SHA-256 `fe55a0a1b668c18b95bd1ed1a7bf773afe702153ab18b038c6414c31b469df93`

`LocalScreen.avoid`, `LocalScreen.reduction`

### [LocalSieve.lean](Lean/LocalSieve.lean)

SHA-256 `f8738a1dd205c5d2f1869d7ca407ac27e73a1e529d305d7a0d92e41e46cb4a0e`

`LocalSieve.local_bound`, `LocalSieve.certificate`, `LocalSieve.joint`, `LocalSieve.prescribe`

### [LocalSieveRate.lean](Lean/LocalSieveRate.lean)

SHA-256 `edb513970eabac723472cc3e65c7fa73b1b300abff4374d873cd26e47b7791ca`

`LocalSieveRate.cost`, `LocalSieveRate.narrow`, `LocalSieveRate.rates`

### [LocalUnits.lean](Lean/LocalUnits.lean)

SHA-256 `3cb7b00f3e87a7aaae70367152211eccd2fe457348b4dcf1a3fa8907b85a6a59`

`LocalUnits.norm`, `LocalUnits.threshold`, `LocalUnits.all_places`

### [LocalUnramified.lean](Lean/LocalUnramified.lean)

SHA-256 `395d93fa68f4a0460146c48db4a792d9b45c88d6e6fc10f52ca195a46c62276d`

`LocalUnramified.isometry`, `LocalUnramified.quadratic`, `LocalUnramified.degree`, `LocalUnramified.extension`, `LocalUnramified.not_range`, `LocalUnramified.small`

### [LocalWeak.lean](Lean/LocalWeak.lean)

SHA-256 `f54a376f7d40914b124dde6d4b224d0f5d8b006b0162634284bbfb9eb8dd20c4`

`LocalWeak.control`, `LocalWeak.test`, `LocalWeak.law_integral`, `LocalWeak.weak`

### [LocalWindow.lean](Lean/LocalWindow.lean)

SHA-256 `16afc798aa4d19e92db0e8f8ba7ef781443cff9657fb3e3f3685e2c648888cdc`

`LocalWindow.unit_of_budget`, `LocalWindow.threshold`, `LocalWindow.nonunit_exact`, `LocalWindow.nonunit`

### [LogCross.lean](Lean/LogCross.lean)

SHA-256 `c2a436942362c3d54ef42c6d1a2fbb41645613a9fef8117f03b71293d2b5b354`

`LogKernel.cross_good`

### [LogKernel.lean](Lean/LogKernel.lean)

SHA-256 `c4c665eba5d8ff3d1bb3688297040e20e3d090cea923dc0e21a3505fc86c85d8`

`LogKernel.energy_expansion`, `LogKernel.conditional_negative`, `LogKernel.equality_moments`

### [LogMixture.lean](Lean/LogMixture.lean)

SHA-256 `ba3a17c06c2f2f4fc533805f0135751c9cbab9502bab9c0ebca9d95ec68ca4c6`

`LogMixture.right`, `LogMixture.left`

### [LogStrict.lean](Lean/LogStrict.lean)

SHA-256 `b01f295ba5934c48f28ede26fdb04cac3dd4d5c11c52117020ba7f052aa1a811`

`LogKernel.cube_ext`, `LogKernel.equality_iff`

### [NeonCF.lean](Lean/NeonCF.lean)

SHA-256 `54ff076ee44912ebd7a8036dd6216482989b2f7e567a16ecc10a1213bf6f492a`

`NeonCF.rem_irrational`, `NeonCF.det_eq`, `NeonCF.beta_eq_convergent_tau`, `NeonCF.q_mul_beta_sub_p`, `NeonCF.qPrev_mul_beta_sub_pPrev`, `NeonCF.cutoff_lattice_lower_with_index`, `NeonCF.cutoff_lattice_lower`, `NeonCF.cutoff_lattice_lower_abs`, `NeonCF.bddAbove_digits_iff_D_bdd`

### [NeonDigitLower.lean](Lean/NeonDigitLower.lean)

SHA-256 `9c9260878e87eb40e4dd83bb6aa2939999439e4bca897d26a973d3cf78622fb1`

`NeonDigitLower.rawTransform_map_eq`, `NeonDigitLower.rawTransform_irred`, `NeonDigitLower.polyTransform_factor`, `NeonDigitLower.M_val_eq_L_add_sqrt`, `NeonDigitLower.M_val_beta_eq`, `NeonDigitLower.one_le_Q_mul_A_add_B`, `NeonDigitLower.M_val_nonreal_bounds`, `NeonDigitLower.Y_val_eq_prod`, `NeonDigitLower.E_val_eq_disk_prod`, `NeonDigitLower.E_val_exact_ratio`, `NeonDigitLower.E_val_lower`, `NeonDigitLower.Y_val_equiv`, `NeonDigitLower.Y_val_lower_Q_N`

### [NeonDual.lean](Lean/NeonDual.lean)

SHA-256 `44681d5e1d4a0caa45284860bb5808fca5d6e4c8ff08f5156f64d98780c4d7a9`

`NeonInterval.dual_alternative`, `NeonInterval.strong_duality`, `NeonInterval.attains_P`, `NeonInterval.weak_limit_mem_K`, `NeonInterval.attains_K`

### [NeonIntervalCore.lean](Lean/NeonIntervalCore.lean)

SHA-256 `6dbe0c4304ac180989b0c6a30f025fa82fa5d30dfd81854ad21ab653667e4e91`

`NeonInterval.arcsine_mem_K`, `NeonInterval.complexity_budget`

### [NeonMixture.lean](Lean/NeonMixture.lean)

SHA-256 `9821e51a552ccda791d27b8b4b9a8e29328d745d84b5a46f77fc129f007af815`

`NeonInterval.mix_feasibleP`, `NeonInterval.convex_energy`, `NeonInterval.mix_feasibleK`

### [NeonOrbitAction.lean](Lean/NeonOrbitAction.lean)

SHA-256 `5f0fd922316696ba90f7b331bcc0a2b505af5176d5efa907044c8ef6608fcd36`

`NeonOrbitAction.disk_product_log`, `NeonOrbitAction.disk_product`, `NeonOrbitAction.orbitPoly_natDegree`, `NeonOrbitAction.orbitPoly_leadingCoeff_pos`, `NeonOrbitAction.orbitPoly_irreducible`, `NeonOrbitAction.orbitPoly_isPrimitive`, `NeonOrbitAction.orbitPoly_factor`, `NeonOrbitAction.orbitPoly_roots`, `NeonOrbitAction.orbitPoly_leadingCoeff_prod`, `NeonOrbitAction.orbitPoly_discr`, `NeonOrbitAction.orbitPoly_adjoin_root`, `NeonOrbitAction.orbitPoly_splittingField_eq`, `NeonOrbitAction.orbitPoly_splittingField_equiv`, `NeonOrbitAction.orbitPoly_realRootCount`, `NeonOrbitAction.avoid_I_iff`, `NeonOrbitAction.avoid_I_iff_complex`, `NeonOrbitAction.exists_admissible`

### [NeonSmooth.lean](Lean/NeonSmooth.lean)

SHA-256 `1619a019f24393e9dbfeabc76a9bc9194e73f965095e1bc0d728186a9c680b5e`

`NeonSmooth.smooth_potential_lower`, `NeonSmooth.smooth_field_bound`, `NeonSmooth.regularized_minorant`, `NeonSmooth.linear_rate_of_gap`, `NeonSmooth.theorem_2`

### [RadialAnchors.lean](Lean/RadialAnchors.lean)

SHA-256 `7a9a7933b5661f9c561f3f058ff3053444881237c3c26c4fd52a829a2ca516d9`

`RadialAnchors.threshold`, `RadialAnchors.anchors`

### [RadialBase.lean](Lean/RadialBase.lean)

SHA-256 `9a7de518b16394e0494259d3b20aec9a345d3a42b888002fcc560028f3aaf189`

`RadialBase.probability`, `RadialBase.support`

### [RadialControl.lean](Lean/RadialControl.lean)

SHA-256 `8aa684b2c6843d026353d4085af02be4edce4bcbaba0204b749c109d3ed073d9`

`RadialControl.average`, `RadialControl.strong`, `RadialControl.Strong.control`, `RadialControl.Strong.bounds`, `RadialControl.bound`

### [RadialCross.lean](Lean/RadialCross.lean)

SHA-256 `09e76066986b2925134f8ede0baf239a45c05eaffc45e4719792e668272ce622`

`RadialCross.midpoint_clip`, `RadialCross.remove`, `RadialCross.cross`

### [RadialDepth.lean](Lean/RadialDepth.lean)

SHA-256 `c7fc68ae7624c4ba5b6ee715bd6575119aa4f2eef31a0e21a0ddef3afc65e09e`

`RadialDepth.radius`, `RadialDepth.price`, `RadialDepth.sqrt_charge`, `RadialDepth.charge`, `RadialDepth.difference`

### [RadialEnergy.lean](Lean/RadialEnergy.lean)

SHA-256 `c24d6f82ed8a05be42cb688d3c4a7b929d18e6cbff16bb0b9bc2a9e64c1c443b`

`RadialEnergy.finite`, `RadialEnergy.gain_exact`, `RadialEnergy.gain`

### [RadialExact.lean](Lean/RadialExact.lean)

SHA-256 `739316264390f76046a03d33ee91be3ea214952ac444a574d6193ec7f8a45d9c`

`RadialBase.disk_exact`, `RadialBase.exact`

### [RadialExponential.lean](Lean/RadialExponential.lean)

SHA-256 `5fc67af090f7904feb9fdfa6464428bac9cadd9ee42218b7f11ed0c9109aee1e`

`RadialExponential.bound`, `RadialExponential.below`, `RadialExponential.additive`

### [RadialField.lean](Lean/RadialField.lean)

SHA-256 `61cdb2f6e73d6531d576375f39a230766ff869c9086955e87075471f6e4fda4f`

`RadialField.square`, `RadialField.mean`, `RadialField.lipschitz`, `RadialField.bound`

### [RadialHeights.lean](Lean/RadialHeights.lean)

SHA-256 `f8f891112ad07871e50d9b2f06ad6ee0d22ec819bfcfe12dff4ac0c0354b6478`

`RadialHeights.positive_control`, `RadialHeights.height_diff`, `RadialHeights.uniform`, `RadialHeights.bound`

### [RadialKernel.lean](Lean/RadialKernel.lean)

SHA-256 `7e5669543feb9842c54c4c20ded739455ff93326b0658b1eabfb09c292eca65a`

`RadialKernel.bound`

### [RadialLinear.lean](Lean/RadialLinear.lean)

SHA-256 `b9a4e4775d431ed4e1f929091195b063f97b570d6ca0ad4b1d1e8fbdfd9f3b6c`

`RadialLinear.smooth`, `RadialLinear.bound`

### [RadialMain.lean](Lean/RadialMain.lean)

SHA-256 `355e3a56f325d5d277e8897d486c8a42fcfa32f58e5a9c2664bb5cda21b615df`

`RadialMain.arithmetic`

### [RadialMean.lean](Lean/RadialMean.lean)

SHA-256 `e9ce0639929c22205a773aed74fd1010e3374002cafffd9f264c9fef3612fb51`

`RadialMean.mem`, `RadialMean.integrable`, `RadialMean.mean`, `RadialMean.chord`, `RadialMean.move`

### [RadialObjective.lean](Lean/RadialObjective.lean)

SHA-256 `466c4283c950ec56c35f6be061eb8aba71aac4a05e35c6619598340e867ca979`

`RadialObjective.control`, `RadialObjective.lower_bound`, `RadialObjective.fixed`

### [RadialPair.lean](Lean/RadialPair.lean)

SHA-256 `9457682429db7306882a27dad0421bbd49bb46a81282902e8204495c490b8d79`

`RadialBase.pair_exact`, `RadialBase.pair`

### [RadialRate.lean](Lean/RadialRate.lean)

SHA-256 `5d9cdca28058034993413504093e6843786256e94ef945c7f3d23f762c215d18`

`RadialRate.approx`, `RadialRate.finite`, `RadialRate.cross`, `RadialRate.fixed`

### [RadialRefund.lean](Lean/RadialRefund.lean)

SHA-256 `f7cd2b2e06eec7799454a9b40e8cab3d071aec5d4910f8b38bf224c52418bf17`

`RadialRefund.self_raw`, `RadialRefund.self`, `RadialRefund.other`, `RadialRefund.feasible`, `RadialRefund.cost_le`, `RadialRefund.gain`

### [RadialRepair.lean](Lean/RadialRepair.lean)

SHA-256 `1979aacade0fa3c52461e31dd2aa70221cb5726a9ea435647ad8c80e64e08edb`

`RadialRepair.all_tests`, `RadialRepair.factor_test`, `RadialRepair.potential`, `RadialRepair.feasible`

### [RadialScale.lean](Lean/RadialScale.lean)

SHA-256 `8daaff1f0d9edb4ac6c81053f050b03761689ab6aa1281e080a4fca790b1abd2`

`RadialScale.budget`, `RadialScale.tendsto_zero`, `RadialScale.tendsto_zero_nat`

### [RadialSharp.lean](Lean/RadialSharp.lean)

SHA-256 `f837c64519f032cd1383e6ab89982eb3fb240cd137c2ff18dd153fa01527d882`

`RadialSharp.control`, `RadialSharp.sharp`, `RadialSharp.optimal`, `RadialSharp.optimized`, `RadialSharp.bound`

### [RadialSingleLog.lean](Lean/RadialSingleLog.lean)

SHA-256 `682ddb7f3fab86fb13be5230a8705bac494b6ecc1b805c1820965b3084787468`

`RadialSingleLog.paid`, `RadialSingleLog.bound`, `RadialSingleLog.expanded`

### [RadialSmooth.lean](Lean/RadialSmooth.lean)

SHA-256 `7e75e0b8d00a0afb767130bc3e15cb88c370df75a31ea8d8b1bf8f267c841b4f`

`RadialSmooth.linearize`, `RadialSmooth.estimate`

### [RadialTransport.lean](Lean/RadialTransport.lean)

SHA-256 `cc0db69f98a323f578f038e1c1413a549221684532bead2c91d8de1392ced409`

`RadialTransport.swept`, `RadialTransport.radial`, `RadialTransport.bound`

### [RadialUniform.lean](Lean/RadialUniform.lean)

SHA-256 `6235d87b1c84ac0c70f8a5a0a25dc4b5c5d0154809308e75bfe9d9fb8f19a9b2`

`RadialUniform.integral_gap`, `RadialUniform.finite`

### [RadialUnit.lean](Lean/RadialUnit.lean)

SHA-256 `0dc1bfe791f7793409ab13852e339a9bce0a7bdb13580b115a125a16bab365cd`

`RadialUnit.finite`, `RadialUnit.bound`, `RadialUnit.unit`

### [RadialWeighted.lean](Lean/RadialWeighted.lean)

SHA-256 `77ac5ed7c265cb25030133708d71ea77f1e33d55e3ed615a37357e98b1081757`

`RadialWeighted.adaptive`, `RadialWeighted.strong`, `RadialWeighted.exponential`, `RadialWeighted.degree`

### [RadialWindow.lean](Lean/RadialWindow.lean)

SHA-256 `855dbc2bc837b0bc3fac06509d6839d235bad445e664edb39b1448f282191cfc`

`RadialWindow.window`, `RadialWindow.rate`

### [RootSplit.lean](Lean/RootSplit.lean)

SHA-256 `6041029fe14ccfa2618fd7f216157edace30badddbd804d40530e57b44bf6dd5`

`RootSplit.Budget.limits_summable`, `RootSplit.Budget.atomic_variation`, `RootSplit.Budget.peak_limit`

### [RootSplitCircle.lean](Lean/RootSplitCircle.lean)

SHA-256 `a94a8746c1bcff7f55e928ed24ba44ac2861f29509144f07938838e9fe29ca8b`

`RootSplit.Circle.mon_lip`, `RootSplit.Circle.block_test`, `RootSplit.Circle.blur_real_circles`, `RootSplit.Circle.smoothed_atomless`, `RootSplit.Circle.decomposition_circles`

### [RootSplitCompact.lean](Lean/RootSplitCompact.lean)

SHA-256 `ffe8af3cb54454ad68c7f227ea8efcf1ff0f0267bdd1d82ce1b92325dcc74035`

`RootSplit.Circle.weak_subsequence`, `RootSplit.Circle.extract_coefficients`, `RootSplit.Circle.center_tail`, `RootSplit.Circle.roots_tight`, `RootSplit.Circle.roots_subsequence`, `RootSplit.Circle.extract`

### [RootSplitEnergy.lean](Lean/RootSplitEnergy.lean)

SHA-256 `d55fa860167deafe2086541c0bf18c28ece5dd59c27312ad1fca8e863745fc00`

`RootSplit.Circle.finite_energy`, `RootSplit.Circle.finite_dual`, `RootSplit.Circle.avg_nonnegative`, `RootSplit.Circle.residual_finite_energy`, `RootSplit.Circle.selected_decomposition`, `RootSplit.Circle.regularized_decomposition`

### [RootSplitFinite.lean](Lean/RootSplitFinite.lean)

SHA-256 `d41555ce1077a2806c7379ec34d52a10f9ae12b66e9fa11a9a9535f7f5c37fc1`

`RootSplit.Circle.Config.distance_product`, `RootSplit.Circle.Config.distance_lower`, `RootSplit.Circle.Config.finite`, `RootSplit.Circle.Config.countable`

### [RootSplitGeneral.lean](Lean/RootSplitGeneral.lean)

SHA-256 `3bcc7ccfa38c4ba8fe6fecb8681d3198e128ddf1c7c25dad675dda9ecc4a0a61`

`RootSplit.Circle.Config.identify`, `RootSplit.Circle.Config.limits`, `RootSplit.Circle.Target.of_pointwise`

### [RootSplitLimit.lean](Lean/RootSplitLimit.lean)

SHA-256 `28748bf23b70907c4ad69be90e2efcec61e4777ffc31eac4096376b7c897fa9c`

`RootSplit.Budget.massAt_limit`, `RootSplit.Budget.cutoff_limit`, `RootSplit.Budget.weighted_diagonal_bound`, `RootSplit.Budget.identify_remainder`, `RootSplit.Budget.root_decomposition`, `RootSplit.Budget.unique_target`, `RootSplit.Budget.saturation`

### [RootSplitMeasure.lean](Lean/RootSplitMeasure.lean)

SHA-256 `ba0b76f86b89d773755eed1ef5f91fdac2b5b62e10e91b9aa006744ad07bdf5c`

`RootSplit.Budget.atoms_setwise`, `RootSplit.Budget.atoms_weak`, `RootSplit.Budget.limit_split`, `RootSplit.Budget.remainder_weak`

### [RootSplitOrdinary.lean](Lean/RootSplitOrdinary.lean)

SHA-256 `52bffcc65d10ddb00a95706b7f8686dcb9c21bf3dd6b26d81ee9b2b069dd31ee`

`RootSplit.Circle.ordinary_decomposition`, `RootSplit.Circle.ordinary_saturation`, `RootSplit.Circle.split_unique`, `RootSplit.Circle.ordinary_unique`

### [RootSplitTrace.lean](Lean/RootSplitTrace.lean)

SHA-256 `10e04b0f9e28aad6c9f400cb487f83a3c749904b79101d0243d3137ac403a7ac`

`RootSplit.Circle.height_log`, `RootSplit.Circle.finite_height`, `RootSplit.Circle.sublist_budget`, `RootSplit.Circle.ordinary_extract`, `RootSplit.Circle.ordinary_limits`

### [SmithEnergy.lean](Lean/SmithEnergy.lean)

SHA-256 `998e9c9053939917a3916edc464fbe166d1f7d8c0572266f3ce69530b3af1f82`

`SmithEnergy.unique_minimum`, `SmithEnergy.compact_gap`, `SmithEnergy.G_bound`, `SmithEnergy.infinite_diag`, `SmithEnergy.diffuse`, `SmithEnergy.L_bound`, `SmithEnergy.smithBound`, `SmithEnergy.rigidity`

### [SmithEnergyBox.lean](Lean/SmithEnergyBox.lean)

SHA-256 `f1bd9e2de8a067f7b58f3ae5105b68b138af3e0c54dff4632115e44e3e9c703a`

`SmithEnergy.box`, `SmithEnergy.replacement`

### [SmithEnergyDet.lean](Lean/SmithEnergyDet.lean)

SHA-256 `a5f3da6900fc688784efdb0aa1b4b6412d3d618b373a3d06128881dbfc72b853`

`SmithEnergy.max_tuple`, `SmithEnergy.det_lower`

### [SmithEnergyGlobal.lean](Lean/SmithEnergyGlobal.lean)

SHA-256 `13fbb792453cbe160545e58dee70f0f8eb478ea386f20adda9c5fd42a1ff58e7`

`SmithEnergy.Global.near_max`, `SmithEnergy.Global.det_lower_global`, `SmithEnergy.Global.gram_mass_global`, `SmithEnergy.Global.log_energy_bound`, `SmithEnergy.Global.energy_bound`, `SmithEnergy.Global.gap`

### [SmithEnergyGram.lean](Lean/SmithEnergyGram.lean)

SHA-256 `ae95a860cc7cdb5316d5d960c978cf0b8557e8cc3ea7c52d0a1c51b5a8a933fd`

`SmithEnergy.log_vdm`, `SmithEnergy.gram_bound`, `SmithEnergy.upper`, `SmithEnergy.gram_mass`

### [SmithEnergyTrunc.lean](Lean/SmithEnergyTrunc.lean)

SHA-256 `3853466626ac85d102f800eed6901fd7cc869310fb5b8c75adeb9750fd3fd68f`

`SmithEnergy.feature_eq`, `SmithEnergy.trunc_le`

### [SweepBase.lean](Lean/SweepBase.lean)

SHA-256 `a9e0430e42d32f6a3449edc10ed1c99db29270f967e825abbfd328bcf753e654`

`SweepBase.max_log`, `SweepBase.defect_le_G`

### [SweepClassical.lean](Lean/SweepClassical.lean)

SHA-256 `90da44d5f4eaf61230c2b71d021abba3f796264b14c69cc994bdbfaa38ff5859`

`SweepClassical.exp_G`, `SweepClassical.continuous_G`, `SweepClassical.formula`, `SweepClassical.restriction`, `SweepClassical.eventual`, `SweepClassical.global_orbits`, `SweepClassical.resultants`

### [SweepConjugates.lean](Lean/SweepConjugates.lean)

SHA-256 `25c08bc65782f17e8c1adfcecb195f597ed624b62c72941808e88202d60e3a79`

`SweepConjugates.orbit_integral`, `SweepConjugates.integral`, `SweepConjugates.compare`, `SweepConjugates.transfer`

### [SweepDiagonal.lean](Lean/SweepDiagonal.lean)

SHA-256 `ca4c5dbc8f3b6d075c0efa75934809f1e101bcd495c2820cf5edb95ee5a151d2`

`SweepDiagonal.kernel`, `SweepDiagonal.point`, `SweepDiagonal.bound`

### [SweepDisk.lean](Lean/SweepDisk.lean)

SHA-256 `891483d0c80470c5d403fb7f9b7188c5088c1b48c1ede97fe01bff486110d1d8`

`SweepDisk.probability`, `SweepDisk.support`, `SweepDisk.potential`, `SweepDisk.strengthened`, `SweepDisk.unclipped`, `SweepDisk.truncated`

### [SweepDouble.lean](Lean/SweepDouble.lean)

SHA-256 `e7afdaa40c2faff6aa806311efc632fddb059bf8739f978a3d67b0292fff5cba`

`SweepDouble.continuous_clip`, `SweepDouble.self`, `SweepDouble.weak`, `SweepDouble.pair`

### [SweepExceptional.lean](Lean/SweepExceptional.lean)

SHA-256 `7bd693a371ba23601e8f565e7c1ecec0508adca5c9cc71dd19dccf829fbad696`

`SweepExceptional.coefficient`, `SweepExceptional.finite_budget`, `SweepExceptional.slack_bound`, `SweepExceptional.active`, `SweepExceptional.total_slack`, `SweepExceptional.estimates`

### [SweepFixed.lean](Lean/SweepFixed.lean)

SHA-256 `15f928d95e7045c9552e691d54caeffaa7460d31f7e4971f07fa76bce7587e14`

`SweepFixed.finite`, `SweepFixed.radial`, `SweepFixed.repaired`, `SweepFixed.limit`, `SweepFixed.low`

### [SweepForced.lean](Lean/SweepForced.lean)

SHA-256 `6b1f5974cc6294d94c11471af6205fdb1e2d7b68bd464d28c370ddc51df5dc46`

`SweepForced.forced`, `SweepForced.basic`

### [SweepHeight.lean](Lean/SweepHeight.lean)

SHA-256 `63076e74d9c019c381be10e652fa22c6f733f0005c4f7c98c61826329079f332`

`SweepHeight.eval_bound`, `SweepHeight.degree`

### [SweepInterval.lean](Lean/SweepInterval.lean)

SHA-256 `efe83809c913ccbfbdabe8b4c2f4e28e5d9c0b97e55f971615bfe339e2762d9a`

`SweepInterval.support`, `SweepInterval.boundary_dirac`, `SweepInterval.potential`, `SweepInterval.truncated`

### [SweepKernel.lean](Lean/SweepKernel.lean)

SHA-256 `5884b638b84c3beff057456b0d904c2695697304a1da8a45ca128c89c7258340`

`SweepKernel.mobius`, `SweepKernel.main`, `SweepKernel.boundary`

### [SweepLimit.lean](Lean/SweepLimit.lean)

SHA-256 `74bb1f4e2e3dfe7ed2f2b8567ab4fac419006596eeb3e66a35037130a2cba6a9`

`SweepLimit.certificate`, `SweepLimit.eventual`, `SweepLimit.joint`, `SweepLimit.defects`, `SweepLimit.discriminants`, `SweepLimit.resultants`, `SweepLimit.global_orbits`

### [SweepMetric.lean](Lean/SweepMetric.lean)

SHA-256 `049e3a1183c161130be315d69f11f07b7a7485b128b78533b2676729235a57ea`

`SweepMetric.norm_u`, `SweepMetric.beta_eq`, `SweepMetric.compare`, `SweepMetric.weil_limit`, `SweepMetric.proportion`

### [SweepMix.lean](Lean/SweepMix.lean)

SHA-256 `c9dcf00b59f0981f1bfeec434a2cd0e52e5a01daeffec6303ef40ceb76808835`

`SweepMix.probability`, `SweepMix.ae`, `SweepMix.support`, `SweepMix.integrable`, `SweepMix.integral`, `SweepMix.prod_integral`

### [SweepMobius.lean](Lean/SweepMobius.lean)

SHA-256 `8ea51b807509a80c3e22ac5ecab8642579f3c1af0133fbb81aef068a72ee944a`

`SweepMobius.first`, `SweepMobius.second`

### [SweepMoment.lean](Lean/SweepMoment.lean)

SHA-256 `1a1b0cd5bc6a2cd83241413154fbf2d8a71e85c28c8f87e11405e1504600fe56`

`SweepMoment.moment`, `SweepMoment.variance_int`, `SweepMoment.variance`

### [SweepPair.lean](Lean/SweepPair.lean)

SHA-256 `feede0802cb41ecc579423664c196e19acbd870bfb2419e2964f75423c0ed903`

`SweepPair.kernel`, `SweepPair.finite`, `SweepPair.diagonal`

### [SweepTests.lean](Lean/SweepTests.lean)

SHA-256 `6c83dbb207af530d138fbb33edb39732af0cec033aa6d8a0aa881117f0043315`

`SweepTests.point`, `SweepTests.test`, `SweepTests.rows`

### [SweepTransport.lean](Lean/SweepTransport.lean)

SHA-256 `6f7333c720419453e9589680b9b3280e37216b497552833bd79df2bb311429ae`

`SweepTransport.estimate`, `SweepTransport.bound`, `SweepTransport.pointwise`, `SweepTransport.test`

### [SweepWeak.lean](Lean/SweepWeak.lean)

SHA-256 `d7d065d8611cb859d5ecebb5f1cd74e133ff16963b3badcfd46eba17e15ce209`

`SweepWeak.weak`, `SweepWeak.remove`, `SweepWeak.limit`

### [Trace.lean](Lean/Trace.lean)

SHA-256 `9ab79022958b49f10776e898448fff12edd7df82c995baef8951e6ba3b28fbc8`

`TraceBarrier.no_ae_log_contact`

### [TraceAlgebraic.lean](Lean/TraceAlgebraic.lean)

SHA-256 `39bfcfbe7be27cae9682effac63eb031a7e86f9e911909fcd18c5f54b1545c30`

`TraceAlgebraic.finite_iff`, `TraceAlgebraic.finite_numbers`, `TraceAlgebraic.dual_le_trace`, `TraceAlgebraic.equality_iff_approximation`

### [TraceArcsine.lean](Lean/TraceArcsine.lean)

SHA-256 `e8d784d2856e6d0e38ea27c1011fac781819f9d24ca5689f59d00cc64723210d`

`TraceArcsine.series_bound`, `TraceArcsine.major`, `TraceArcsine.budget`, `TraceArcsine.degree_bound`

### [TraceArcsineFour.lean](Lean/TraceArcsineFour.lean)

SHA-256 `16168a27bb899be939f3eba9dd3caca016588652d73947f707d42eea68efccaf`

`TraceArcsineFour.zero_mem`, `TraceArcsineFour.arithmetic`, `TraceArcsineFour.dual_lt_two`

### [TraceAttainDual.lean](Lean/TraceAttainDual.lean)

SHA-256 `996c1b87a49ab2ebc63ed7447de632f054dd5050efc7a368dabab31b411a2382`

`TraceAttainDual.noGap`, `TraceAttainDual.simultaneous`

### [TraceAttainment.lean](Lean/TraceAttainment.lean)

SHA-256 `0dfa085c44d69ba383747d17fbe6b1e26e3237cea4b7c5d21dd5b66d6455cbf1`

`TraceAttainment.unclip`, `TraceAttainment.push`, `TraceAttainment.attainment`, `TraceAttainment.unique_minimum`, `TraceAttainment.existsUnique`

### [TraceBridge.lean](Lean/TraceBridge.lean)

SHA-256 `a2af830740f1b5cca9a773399d2fc27c53033245abb5730597ac2d419317ab4d`

`TraceBridge.tail_energy`, `TraceBridge.tail_L1`, `TraceBridge.retained_energy`, `TraceBridge.mixed_le`

### [TraceBudget.lean](Lean/TraceBudget.lean)

SHA-256 `1eda64c73244b0a9eb075c4e2d0ca48b882e6e866fc2146340e34ed9587054d1`

`LogBudget.cover_cost`, `LogBudget.energy_cost`, `LogBudget.slot`, `LogBudget.quantitative`, `LogBudget.vanishing`

### [TraceChain.lean](Lean/TraceChain.lean)

SHA-256 `61a69d65ebf32c1bbd47fddadef9b4fa154105147c137fb9b666333c4db930c3`

`TraceChain.vanishing`, `TraceChain.quantitative`, `TraceChain.scale_cost`, `TraceChain.rational`

### [TraceCircleMeasure.lean](Lean/TraceCircleMeasure.lean)

SHA-256 `172a913b3a5f377145ca8ca86fcb56c3c2aad88b81ac80ad99b3bbfa257b33b2`

`TraceCircleMeasure.mixed_good`, `TraceCircleMeasure.mixed_energy`, `TraceCircleMeasure.circle_good`, `TraceCircleMeasure.circle_energy`, `TraceCircleMeasure.no_atom`

### [TraceClosure.lean](Lean/TraceClosure.lean)

SHA-256 `475dd464d27c4687d3d7f3dbadca007ab24af4746922115e041692a2ee62d73a`

`TraceClosure.block`, `TraceClosure.energy_input`, `TraceClosure.vanishing`

### [TraceConsequences.lean](Lean/TraceConsequences.lean)

SHA-256 `53d7410f441e0e524125617c6b93042db7fb79047dbc3aec9aa3c30118db777c`

`TraceConsequences.root_convention`, `TraceConsequences.rigidity`, `TraceConsequences.unique_minimum`, `TraceConsequences.compact_gap`

### [TraceCover.lean](Lean/TraceCover.lean)

SHA-256 `7822185d9568141096d5d81fff3a1d77c58441103d3ff03714e0ffedbb0f4fd7`

`TraceCover.cover`, `TraceCover.degree_cost`, `TraceCover.small_ball`

### [TraceEmbedding.lean](Lean/TraceEmbedding.lean)

SHA-256 `2201688f16ac8db65612b177dd9c64c5ff3642130b962b3ab60f17bcb99fd3eb`

`TraceEmbedding.mixed_sum`, `TraceEmbedding.emb_good`, `TraceEmbedding.emb_energy`, `TraceEmbedding.tail_int`

### [TraceEmpirical.lean](Lean/TraceEmpirical.lean)

SHA-256 `437dc59b4c225d32e7a46042fdbe98cf73c7e1a0f08be655f70fb7ef457c3245`

`TraceEmpirical.law`, `TraceEmpirical.law_integral`, `TraceEmpirical.mean_eq`, `TraceEmpirical.ae_nonneg`, `TraceEmpirical.first`, `TraceEmpirical.test`, `TraceEmpirical.finite_target_divisors`, `TraceEmpirical.eventually_not_dvd`, `TraceEmpirical.eventual_test`

### [TraceEnergy.lean](Lean/TraceEnergy.lean)

SHA-256 `98b12c1979c7f676a77818ccb4f8973707a49b2f3737474ec272ecb9f1670cf3`

`TraceBarrier.kernel_cont`, `TraceBarrier.kernel_bounds`, `TraceBarrier.weighted_block_bound`

### [TraceEventual.lean](Lean/TraceEventual.lean)

SHA-256 `d9d77470d17f3cd75c3caa8af9e03673e9f615fb6760af7c57c07d37328d77e6`

`TraceEventual.Rows.finite_tail`, `TraceEventual.Rows.tail`

### [TraceFull.lean](Lean/TraceFull.lean)

SHA-256 `748a96cdd7cd63f4b10dd700f4fc2fa6f876e5d6d2de578f2df14d69da893704`

`TracePoisson.circle_energy`, `TracePoisson.pair_lower`, `TracePoisson.pair_self`, `TracePoisson.circle_potential`, `TracePoisson.paired_truncation`, `TraceRoots.finite_regularization`, `TraceRoots.finite_cayley`, `TraceRoots.algebraic_circle_energy`, `TraceRoots.resultant_bound`, `TraceRoots.log_deriv`, `TraceExceptions.eval_prod`, `TraceExceptions.log_nonneg`, `TraceExceptions.target_bound`, `TraceExceptions.exceptional_sum`, `TraceExceptions.minorant_of_truncation`, `TraceExceptions.exceptional_from_cayley`

### [TraceGood.lean](Lean/TraceGood.lean)

SHA-256 `82ac9d98dc66725f7e5c7eaf5ccb880780193af59f240088d1d9c247e1403b89`

`TraceGood.good`, `TraceGood.vanishing`

### [TraceLimit.lean](Lean/TraceLimit.lean)

SHA-256 `eaf317597ceec54daa88ed68544b73ab6e4cdcd81009e54a771a1c60396c6d83`

`TraceLimit.identify`, `TraceLimit.pass_test`, `TraceLimit.projected`, `TraceLimit.convergence`, `TraceLimit.arithmetic`, `TraceLimit.empirical`

### [TraceLimitTests.lean](Lean/TraceLimitTests.lean)

SHA-256 `b1d5c12f53656462eda0cbd82d255d764ddc827d426dda485b686b776306878e`

`TraceLimit.growth`, `TraceLimit.rows`

### [TraceLinear.lean](Lean/TraceLinear.lean)

SHA-256 `0a9d5e1afc60afa492b86bcd00e236b05583501f085d325828b5a18d860d61be`

`TraceLinear.integrable`, `TraceLinear.error`, `TraceLinear.linear`, `TraceLinear.weak`

### [TraceLocal.lean](Lean/TraceLocal.lean)

SHA-256 `2f5fc6c1c05f9a05ea0a90cddde1cf4639512981b0df695903805421d1913c80`

`TraceNormalize.Raw.globalize`, `TraceNormalize.smithDual_iff_local`

### [TraceMain.lean](Lean/TraceMain.lean)

SHA-256 `e74ba93aa61b2de2ae37b145c57f435ee92d6d06f3900ed5250f9f4c956e6557`

`TraceMain.value_range`, `TraceMain.variational`, `TraceMain.minimizer`, `TraceMain.zero_energy`, `TraceMain.quantitative`, `TraceMain.conjecture_9_1`, `TraceMain.conjecture_9_2`

### [TraceNormalize.lean](Lean/TraceNormalize.lean)

SHA-256 `b032d2cc6c85162a8273cb029d244367f1ef0cd6fa58bac4155e82173673e405`

`TraceNormalize.decompose`, `TraceNormalize.decompose_sum`, `TraceNormalize.Raw.to_ordinary`, `TraceNormalize.Raw.to_SmithDual`, `TraceNormalize.SmithSup.sharp`, `TraceNormalize.SmithSup.approximates`, `TraceNormalize.SmithSup.unique_minimum`

### [TraceNormalizeValue.lean](Lean/TraceNormalizeValue.lean)

SHA-256 `2b594638302734170c3173dceb86230610b32c1f7d22878dbd5fe163b92ce97c`

`TraceNormalize.dual_sup`, `TraceNormalize.below_dual`, `TraceNormalize.weak_dual`, `TraceNormalize.unique_at_dual`

### [TraceOsc.lean](Lean/TraceOsc.lean)

SHA-256 `520680978a47a713c789979ee70e7081c887b8859186c905f8c34abb6aa876d6`

`TraceOsc.sample`, `TraceOsc.derivative_bound`, `TraceOsc.quantitative`, `TraceOsc.vanishing`

### [TracePlane.lean](Lean/TracePlane.lean)

SHA-256 `d05cc5ffda266afa25bf830104c9fc71c166b069f26c3bbb755ef173182b1bbc`

`TracePlane.plane`, `TracePlane.basepoint`

### [TracePoissonUpper.lean](Lean/TracePoissonUpper.lean)

SHA-256 `b23cdb634f6b42c5543e66d5401f17d60b3c669e1f18715fa400e208c39858bf`

`TraceMajorant.pointwise`, `TraceMajorant.exceptions`, `TraceMajorant.sym_growth`, `TraceMajorant.avg_le`, `TraceMajorant.ae_dual`, `TraceMajorant.mean_model`, `TraceMajorant.ae_cayley`, `TraceMajorant.shift_real`

### [TraceRate.lean](Lean/TraceRate.lean)

SHA-256 `5881621ee90508ea14327dcaa002bec1c046b8349506cee396441a209ab1e4f7`

`TraceRate.loss_le`, `TraceRate.finite_rate`, `TraceRate.near_minimum`, `TraceRate.uniform_rate`

### [TraceRepulsion.lean](Lean/TraceRepulsion.lean)

SHA-256 `0a0e97307ebd82d8e0413acfc7f4310e1e64ce7668529cda0cf87376de6284c9`

`TraceRepulsion.pair_upper`, `TraceRepulsion.pair_tendsto`, `TraceRepulsion.discr_tendsto`, `TraceRepulsion.resultant_tendsto`

### [TraceRepulsionFinite.lean](Lean/TraceRepulsionFinite.lean)

SHA-256 `0c375e0f806aee18e4ee32210df84ed39d71283a469b6094734bd276500f796a`

`TraceRepulsion.pair_nn`, `TraceRepulsion.pair_resultant`, `TraceRepulsion.pair_discr`, `TraceRepulsion.pair_integral`, `TraceRepulsion.pair_cut`

### [TraceRepulsionKernel.lean](Lean/TraceRepulsionKernel.lean)

SHA-256 `81724f6527562b33d8ce363f97d363591fb35cb9770a3d36d4664e54908c6796`

`TraceRepulsion.weak_cut`, `TraceRepulsion.cut_integral_limit`

### [TraceRepulsionMain.lean](Lean/TraceRepulsionMain.lean)

SHA-256 `e958bb75b1c1472c18b4cf03eac6cd5a4da8a1fd3eb8257a160a17e0bff64af3`

`TraceRepulsion.extremal_pair`, `TraceRepulsion.extremal_discr`, `TraceRepulsion.extremal_resultant`

### [TraceSparse.lean](Lean/TraceSparse.lean)

SHA-256 `06abc2b320a54cf63fee2af59142a97ab81b2c2117ec677f27b8af1d1c9c6e3d`

`TraceRepulsion.Sparse.weighted_tendsto`, `TraceRepulsion.Sparse.subset_tendsto`

### [TraceSparseFinite.lean](Lean/TraceSparseFinite.lean)

SHA-256 `208bdea447d66dc8ff9107df9a050261a8a94e8b61eec3e791e83d6b5f7b4859`

`TraceRepulsion.Sparse.finite_bound`

### [TraceStability.lean](Lean/TraceStability.lean)

SHA-256 `e8521c34705f2d18ed5272bbe92a1fd11f019f09e2cc9d89ddec1fc81e8e6825`

`TraceStability.gap_bound`, `TraceStability.statistic_bound`, `TraceStability.rigidity`, `TraceStability.unique_of_exists`

### [TraceSupport.lean](Lean/TraceSupport.lean)

SHA-256 `fe28e2f940bf5ff05cd143139d0fcb2c5b21c54e4c49f4d059a4474cc77d27fd`

`TraceSupport.support_gap`, `TraceSupport.near_root_mass`, `TraceSupport.forced_coefficient`

### [TraceTail.lean](Lean/TraceTail.lean)

SHA-256 `3044cdef4dc68e8dbdf7f42b3787d010a226ea9f9a84be702846dcf022bb4234`

`TraceTail.tail`, `TraceTail.weak_duality`, `TraceTail.compact`

### [TraceUniqueness.lean](Lean/TraceUniqueness.lean)

SHA-256 `7204b0e0e772ce0ff26d65bc05cffcb512f652d44c0331bb6073a2790214c52a`

`TraceUniqueness.midpoint_energy`, `TraceUniqueness.uniqueness`

### [WeightedEnergy.lean](Lean/WeightedEnergy.lean)

SHA-256 `bf21aaeee92eea432fd838d79a3114ac078fa6c2f43138c36ba9f018ed398b6d`

`LogMixture.self`, `LogMixture.weighted`
