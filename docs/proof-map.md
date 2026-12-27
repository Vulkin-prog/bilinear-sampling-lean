# Proof map for sampling

[Independent comparison](statements.md) · [Overview](../README.md)

The table follows the section order and source labels of [the published article](https://doi.org/10.5281/zenodo.25668080).
Results quoted for bibliographic comparison are outside the claim of verification.

| Section | Subject | Article labels | Status |
| --- | --- | --- | --- |
| 1 | How many of the sampled progressions can have a large error? | `th:primes`, `th:main`, `cor:bilinear` | All three results proved |
| 2 | Comparison with dispersion estimates | Literature comparison | Context |
| 3 | Why a second average is needed | Proof overview | Implemented in §§4–14 |
| 4 | Two measures on the array | `lem:basic`, `lem:point` | Proved |
| 5 | A reciprocal phase on an interval | `lem:inverse` | Proved, all orders k ≥ 2 |
| 6 | Sampling products of shifted functions | `lem:sample`, `cor:sample`, `lem:color` | Proved |
| 7 | A local variance with its diagonal removed | `lem:gradient`, `prop:regular` | Both statements proved |
| 8 | A mixed fourth moment | `lem:cap`, `lem:G2` | Both lemmas proved |
| 9 | The second comparison | `lem:cost` | Lemma and two-colour estimate proved |
| 10 | Observing one colour from the other two | `lem:incidence`, `lem:local` | Both lemmas proved |
| 11 | A sixth moment from a spectral projection | `lem:four`, `lem:removed` | Both lemmas proved |
| 12 | Returning to Dirichlet characters | `lem:short` | Proved including the interval maximum |
| 13 | Reducing the conductor cutoff | `prop:reduce` | Proved for logarithmic and principal cutoffs |
| 14 | Passing to every smaller modulus | `lem:lift` | Proved including both applications |

## Preliminary verifications

[Seed.lean](../BilinearSampling/Seed.lean) keeps the original namespace `Sampling`.

* §§4, 7 and 8 · `kernel_pairing` through `norm_variation` include adjoints, removal of diagonal terms and the algebra of the penalty. The full minimizer argument is verified in §7.
* §§8–11 · `absorb_sqrt` through `different_slopes` include some scalar inequalities, a kernel restriction and identities for the directions. The full two-colour bound is now proved below.
* §§1 and 14 · `full_length_range` through `splitting_example` verify power comparisons and sample parameters. The analytic arguments appear below in §§13–14.

[Hexagon v1](https://hexagonmath.org/2612.08650v1) has the same article text as the archived GitHub copy after removing its cover information and whitespace.

## Lemma 14.1

* [WeightedCharacters.lean](../BilinearSampling/WeightedCharacters.lean) · `character_gram`, `transform_kernel` and `fibre_kernel` give the finite Fourier identity.
* [ConductorLift.lean](../BilinearSampling/ConductorLift.lean) · `fibre_weight`, `lift_weight` and `delta_kernel` imply `Sampling.lemma_14_1` for the literal discrepancy `delta` of §1.

## Lemma 12.1

* `IntervalExpansion`, `UnitDensity` and `ShortCharacters` prove the expansion, the exact principal density and the conductor estimate `char_error`.
* `SamplingGram` and `SamplingPrice` give `pointwise_prices` for each pair of characters and `uniform_prices` for a common cutoff.
* [InverseWave.lean](../BilinearSampling/InverseWave.lean) · `translated` gives the interval version. `dyadic_strong` gives the sharper normalized estimate and `Sampling.lemma_12_1` gives the original estimate with constant 4.

All 21 numbered statements of the paper are proved, including Theorems 1.1 and 1.2 and Corollary 1.3.

## §12. Removing the small denominators

* [UnitProjection.lean](../BilinearSampling/UnitProjection.lean) · `remove_rows` works for every finite sum of pullbacks from small divisors of the modulus.
* [RowDiscrepancy.lean](../BilinearSampling/RowDiscrepancy.lean) · `discrepancy_inverse` identifies the evaluation at a/m. The other short indices give zero by `discrepancy_nonunit`.
* [ShortCount.lean](../BilinearSampling/ShortCount.lean) and [ProjectionEnergy.lean](../BilinearSampling/ProjectionEnergy.lean) · the count by conductor, inversion and Bessel on the units.
* [LowSamples.lean](../BilinearSampling/LowSamples.lean) · `low_relative`, `low_scaled` and `low_four` compare the sampled low projection with the uniform energy of the entire row.
* [ProjectionTransfer.lean](../BilinearSampling/ProjectionTransfer.lean) · `Centered.transfer` bounds the mean square of the discrepancy in one class using any row with the same high-conductor projection. The global and sampled estimates for the particular additive row are separate tasks.

## §5. Complete reciprocal phases

* [CubeMean](../BilinearSampling/CubeMean.lean), [CubeDerivatives](../BilinearSampling/CubeDerivatives.lean), [CubeNorm](../BilinearSampling/CubeNorm.lean) and [CubeTransport](../BilinearSampling/CubeTransport.lean) · finite uniformity moments and interval embeddings, adapted from the sources in [NOTICE](../NOTICE). The order is literal. For example, `gowersMoment 3` is the eighth power of the usual U³ norm.
* [CubeFunctor](../BilinearSampling/CubeFunctor.lean) · moments commute with surjective pullback and multiply on direct products.
* [PolePolynomial](../BilinearSampling/PolePolynomial.lean) and [CubeCollision](../BilinearSampling/CubeCollision.lean) · the numerator is nonzero if just the base pole is isolated. The average proportion of roots away from poles is bounded by 2·2ᵏ divided by the field size.
* [ReciprocalPhase](../BilinearSampling/ReciprocalPhase.lean) and [CubeScalar](../BilinearSampling/CubeScalar.lean) · complete moments over a finite field are equal for all nonzero numerators, so orthogonality and the root count suffice.
* [ReciprocalProduct](../BilinearSampling/ReciprocalProduct.lean) and [SimplePrimes](../BilinearSampling/SimplePrimes.lean) · `Sampling.Poles.composite_bound` gives the saving in the complete moment at every positive order.

## §5. From a complete period to the interval in Lemma 5.1

* [ArcCost](../BilinearSampling/ArcCost.lean) and [ArcSupport](../BilinearSampling/ArcSupport.lean) · `Arc.inversion`, `Arc.mass`, `Arc.lift_eq` and `Arc.cut_norm` allow any translated integer arc.
* [CubeLinear](../BilinearSampling/CubeLinear.lean) · `Poles.twist_support` cancels the real linear phase on supported cubes before the change of group.
* [ArcComparison](../BilinearSampling/ArcComparison.lean) · `Arc.periodic_patch` embeds the same interval in the prescribed group and a group of order divisible by q.
* [CubeSaving](../BilinearSampling/CubeSaving.lean) · `Poles.interval_bound` gives a closed finite bound on every interval of length at most half the ambient order. The numerator may be multiplied by any unit.
* [ShortInterval](../BilinearSampling/ShortInterval.lean), [Overhead](../BilinearSampling/Overhead.lean) and [ReciprocalInterval](../BilinearSampling/ReciprocalInterval.lean) · `Arc.Window.K_value` and `Arc.K_off` check the exact zero extension. `Sampling.lemma_5_1` gives the uniform bound in the paper with arbitrary positive power loss.

## Sampling shifted products, §6

* [SquarePart](../BilinearSampling/SquarePart.lean) and [MeanSquarePart](../BilinearSampling/MeanSquarePart.lean) · `Poles.saving_lower` bounds the lost primes by the powerful part and a gcd. `Poles.mean_heavy` proves the last assertion of Lemma 6.1 for the whole interval of exponents from 0 to 1/4.
* [HarmonicFrequency](../BilinearSampling/HarmonicFrequency.lean) · `Arc.weighted_mass` sums the gcd-weighted Fourier coefficients without a restriction on the length of the sampling interval.
* [SampleSelection](../BilinearSampling/SampleSelection.lean), [SelectionModes](../BilinearSampling/SelectionModes.lean) and [ModePrice](../BilinearSampling/ModePrice.lean) · `Selection.center_fourier` removes the constant term exactly. `Selection.vn_bound` transfers a uniformity estimate on the nonprincipal responses to the sampling discrepancy.

* [LineSquare](../BilinearSampling/LineSquare.lean), [LineProduct](../BilinearSampling/LineProduct.lean), [LineControl](../BilinearSampling/LineControl.lean) and [LineChain](../BilinearSampling/LineChain.lean) · `Directions.step` and `Directions.twice` give Cauchy–Schwarz along a direction, keeping earlier steps fixed. The remaining factors may occupy an arbitrary number of further directions.
* [SlopePair](../BilinearSampling/SlopePair.lean) and [ThreeArguments](../BilinearSampling/ThreeArguments.lean) · `Directions.pair_bound` and `Directions.coupled_bound` verify both second-moment savings over any finite field.

* [PackedLines](../BilinearSampling/PackedLines.lean), [SlopeWindow](../BilinearSampling/SlopeWindow.lean), [LocalRates](../BilinearSampling/LocalRates.lean) and [BlockTail](../BilinearSampling/BlockTail.lean) · `Shift.Tail.lift` represents all remaining factors on the field. The terminal weight is arbitrary on the integer interval Q < r ≤ 2Q.
* [IntegerBlock](../BilinearSampling/IntegerBlock.lean), [BlockPresentation](../BilinearSampling/BlockPresentation.lean) and [BlockControl](../BilinearSampling/BlockControl.lean) · `Shift.Admits` and `Shift.Price` encode the choices of k, factors, and costs in §6. The first position in each block permits either second norm or supremum. The second positions permit both suprema, or the second norm in the first block and a geometric mean in the second.
* [BlockResponse](../BilinearSampling/BlockResponse.lean), [ComparisonCost](../BilinearSampling/ComparisonCost.lean) and [ShiftComparison](../BilinearSampling/ShiftComparison.lean) · `Shift.compare` gives a closed finite bound and `Sampling.lemma_6_1` proves both assertions of Lemma 6.1. Use k = 0, 1, 3 in the Lean theorem for orders 3, 4, 6 in the paper.

## The two array measures, §4

* [RowFrequencies](../BilinearSampling/RowFrequencies.lean), [WindowSieve](../BilinearSampling/WindowSieve.lean) and [SmallDenominators](../BilinearSampling/SmallDenominators.lean) · `Spectrum.lone` gives the coefficient bound with constant 6. `Spectrum.dual_bound` is the transpose estimate on any translated support.
* [HarmonicSieve](../BilinearSampling/HarmonicSieve.lean) · `Spectrum.partial_price` and `Spectrum.weighted_sieve` remove the logarithmic loss from summing dyadic estimates.
* [RowParseval](../BilinearSampling/RowParseval.lean), [RamanujanMatrix](../BilinearSampling/RamanujanMatrix.lean) and [RowBands](../BilinearSampling/RowBands.lean) · `Spectrum.band_self` proves self-adjointness on any band, identified by its reduced denominators.
* [RowContraction](../BilinearSampling/RowContraction.lean), [RowProjector](../BilinearSampling/RowProjector.lean) and [CenteredBands](../BilinearSampling/CenteredBands.lean) · `Spectrum.band_estimate`, `Spectrum.band_idempotent` and `Spectrum.centered` identify the energy, prove that the matrix is a projection and check its compatibility with the conductor truncation in §12.

* [SampleArray](../BilinearSampling/SampleArray.lean), [DivisorAverage](../BilinearSampling/DivisorAverage.lean) and [ArrayEnergy](../BilinearSampling/ArrayEnergy.lean) · `GridRows.raw_eq` gives the exact normalization. `GridRows.global` proves the bound 88/J times the original power.
* [ClassCount](../BilinearSampling/ClassCount.lean), [ClassEnergy](../BilinearSampling/ClassEnergy.lean) and [RamanujanVariation](../BilinearSampling/RamanujanVariation.lean) · counting classes on a translated set and controlling Ramanujan sums along a map that reflects congruences.
* [ProjectionSize](../BilinearSampling/ProjectionSize.lean), [InverseSpacing](../BilinearSampling/InverseSpacing.lean) and [ProjectedSample](../BilinearSampling/ProjectedSample.lean) · `Spectrum.target_separates` verifies this property for the actual inverse map. `Spectrum.projected_power` is the resulting weighted Cauchy bound.
* [ArrayRange](../BilinearSampling/ArrayRange.lean), [ArrayBounds](../BilinearSampling/ArrayBounds.lean) and [ArrayLemma](../BilinearSampling/ArrayLemma.lean) · `Sampling.lemma_4_1` proves all seven estimates and `Sampling.basic_cost` absorbs the two subpower factors.

* [Punctured](../BilinearSampling/Punctured.lean) and [OtherPoints](../BilinearSampling/OtherPoints.lean) · `Spectrum.Span.others` only counts divisors of nonzero differences. `GridRows.L_eq` checks the diagonal subtraction exactly.
* [LowPoint](../BilinearSampling/LowPoint.lean), [PointPower](../BilinearSampling/PointPower.lean) and [MeanSpread](../BilinearSampling/MeanSpread.lean) · `Sampling.lemma_4_2` proves all three assertions with the pointwise and averaged estimates kept separate.

### Applying the sampling comparison to an array, §6

* [RepeatedRows](../BilinearSampling/RepeatedRows.lean) and [ReadingPower](../BilinearSampling/ReadingPower.lean) · `Repeated.copies` and `Repeated.read_floor` use exactly ⌊J⌋ copies of each residue. The main term is removed after summing all terms.
* [CostedSum](../BilinearSampling/CostedSum.lean) and [CostTransfer](../BilinearSampling/CostTransfer.lean) · `Repeated.Expression` allows finite sums, complex scaling and equality restricted to the window. `Repeated.Expression.cost_le` transfers the estimates with separate costs at each order.
* [CostMean](../BilinearSampling/CostMean.lean), [CostArray](../BilinearSampling/CostArray.lean) and [ArrayComparison](../BilinearSampling/ArrayComparison.lean) · `Repeated.compare` controls the sample power of any such array. `Repeated.usable` is the finite bound for T and `Sampling.corollary_6_2` absorbs subpower costs.

### Affine colours, §6

* [RandomMultipliers](../BilinearSampling/RandomMultipliers.lean) and [AffineDraw](../BilinearSampling/AffineDraw.lean) · `Colour.Orthogonal.square` is the exact diagonal identity. `Colour.independent` verifies pairwise independence over any finite field.
* [BalancedColours](../BilinearSampling/BalancedColours.lean), [IntervalColours](../BilinearSampling/IntervalColours.lean) and [ColourPhases](../BilinearSampling/ColourPhases.lean) · `Colour.covered`, `Colour.bias_square` and `Colour.expansion` prove the partition, the variance and a logarithmic Fourier price even for constant maps.
* [RandomRows](../BilinearSampling/RandomRows.lean), [RandomSample](../BilinearSampling/RandomSample.lean) and [RandomArray](../BilinearSampling/RandomArray.lean) · `Colour.Orthogonal.sample` controls the mean of the variance over all colourings.
* [SimultaneousColours](../BilinearSampling/SimultaneousColours.lean) and [Partition](../BilinearSampling/Partition.lean) · `Sampling.lemma_6_3` makes one choice that works for every colour. The second input quantity `Colour.exposure` is the sampled mean of U applied to the squared absolute values.

### Weighted projections in §8

`ArrayAdjoint` and `FiniteProducts` prove the three adjoint identities and the corresponding finite Cauchy inequalities. `RowWeights` proves the projected energy estimate for any nonnegative array with the row caps. `CapProjection` proves `Sampling.lemma_8_1` and the adjoint estimate `Dual.star_energy`.

### Sample multiplicity in §10

`DensityModes` and `DensityBound` separate the frequencies at reduced denominator √Q. `Incidence.peaks` in `FreeIncidence` uses the unrestricted numerator theorem for the translated dyad. `UniformLoss` controls every fixed power of the auxiliary scale uniformly for all N ≥ 2. `Incidence` proves the decomposition, both bounds and `Sampling.lemma_10_1`.

### Variational identities in §§7 and 10

* `RealAverage` and `QuadraticCorrection` prove the weighted transposition and the identity (DG) as `Variation.diagonal_removed`.
* `HuberPenalty`, `LineVariation`, `Objective`, `Minimizer` and `Stationarity` prove the scalar derivative at both joins, existence of a global minimizer and its first variation.
* `Gradient` proves (grad), including the colour restriction, as `Variation.Minimum.formula`.

### Quantitative conclusions of Lemma 7.1

`Pressure`, `Exceptional`, `ProjectedProduct`, `GradientBounds` and `GradientLemma` prove all the bounds in `Variation.Regular`. The construction `Sampling.lemma_7_1` works for disjoint sets with no covering condition. `Variation.part_data` checks the hypotheses for either part of a bounded input, and `Variation.Minimum.regular` covers every minimizer.

### Weighted testing in §8

`WeightedTest` proves (split) in its general form and the exact energy identity. `LiftControl`, `LeadingBound` and `TestNorm` isolate the input needed from an exceptional set or from a weighted bound. `RowDamping` applies Lemma 7.1 to this criterion. `FourthMoment` proves (D) and `Sampling.lemma_8_2`.

### Translated rows and the product rule for §9

* `LocalTest` proves (DG) with the diagonal estimated and the bound (gtestnorm) of §10 for any trial weight.
* `CostPlan`, `ReflectBlock`, `SingleBlock` and `PairBlocks` convert a pair of finite linear combinations to a squared expansion. The two summation variables remain independent.
* `IntegerTranslate`, `ClassTranslate`, `TranslatedCosts`, `WindowPhase`, `ProjectedPhase` and `OuterCosts` give the cost of the outside translations, colour indicator and low projection.

### Factors of the one-block expression

`InnerProjection` proves the absolute phase budget for a projected product. `SingleFactor`, `MovingNorm` and `LowFactor` expand each punctured row into a finite combination of translated zero extensions and phases. `BlockSlots`, `PackedTail`, `CostedColumn`, `Reprice` and `MultiplyBundles` track both designated positions and every further factor. The multiplication lemmas account for all tuples in products of two, three or five sums.

### Proposition 7.2

The statement is `Sampling.proposition_7_2` in `FirstComparison`. It applies to every minimizer of the indicated objective. `RegularFactors` supplies the translated factors, `ScaleBill` evaluates their cost, and `SampleBounds` compares the two sampled arrays. The comparison with a colour uses Lemma 6.3.

### Lemma 9.1

`PairedSlopes` handles coincident and distinct shifts and the terms with at least one phase. `CapMass` and `MixedPrice` check the projection and the exact masked product identity. `Sampling.lemma_9_1` in `MixedExpansion` gives the squared expansion of the second test. `Mixed.test_sample` applies the repeated-shift estimate for Q ≥ J²²⁴.

### End of §9

* `DiskProjection` and `Pullback` implement the disk projection and the exact adjoint identity. `RowCharge` controls the inverse weight on the sample.
* `PullControl`, `ProbeWeight` and `ProbeTarget` give the adjoint bounds, the lower bound for the weighted product and the return to the original sample.
* `FourthScale`, `FourthClosure`, `RescaledTest` and `TwoColours` prove the estimate (additive) as `Sampling.additive`. The bound is Λ⁸⁸ (H/J²)^(1/3), with Λ chosen by `Height.absorb`.

### End of §10

* `Exposure`, `CleanSupport` and `NormalizedRows` estimate the normalized adjoint on the part left after removing high incidence.
* `NormalizedTruncation`, `ColourAdjoint` and `ThreeParts` use the incidence estimate and the partition lemma. `Three.has_trio` supplies the three parts, their comparison with the same reference array and the return inequality.
* `PartEstimates`, `TrialBounds`, `TrialPrice` and `TrialClosure` apply the test to a bounded nonnegative trial weight. `LocalVariance` proves `Sampling.lemma_10_2`.

### First two images in §11

`OffColour` applies Lemma 10.2 to the first image. `FourthBudget` and `FourthTest` estimate the diagonal and the second norm on the other colour. `FourthPrice` pays for three factors. `TwoImages` proves `Sampling.lemma_11_1`.

### Spectral construction

`SpectralCoordinates` and `SpectralSplit` give the orthogonal spectral cut and the inverse on the large subspace of a finite-dimensional Hermitian operator. `SpectralWindow` identifies supported sequences with their restriction to the chosen colour. `WindowOperator` identifies the operator and proves its symmetry. `WindowSplit` proves (large) for the actual spectral projection in §11.

### Large spectral subspace

`OperatorPrice` bounds the operator on an arbitrary input by its second norm. `DoubleWeight` and `InverseImage` specialize to the third colour and the spectral preimage. `FiveFactors` places that preimage first in each block. The original expansion is retained in `RemovedPrice`. `GradedPrice`, `GradedFactors` and `GradedCases` separate the two orders according to which terms contain a projected factor. `GradedBill`, `GradedSource` and `GradedVisible` track the gain from the spectral norm. `RemovedPrice` and `RemovedPart` prove `Sampling.lemma_11_2` for the large spectral subspace.

### End of §11

`RemovedWeight` and `SixthMoment` prove (six) after multiplication by the original sampled energy. `TripleMinimum` and `TripleComparison` compare the three images by two Cauchy inequalities. `SeventhRoot` and `ThreeColours` establish (additive3) as `Sampling.additive_three`.

### §12 and Theorem 1.2

* `IntervalMaximum`, `Width`, `MaximalFourier` and `KernelMaximum` · the Fourier coefficients of any interval contained in the support admit a common summable majorant. The supremum over intervals is taken inside the average over m. The outer maximum over units remains independent for each q.
* `MeanTransfer`, `Sizes` and `MainEstimate` · `Maximal.maximal_eq` unfolds the discrepancy, `Maximal.Sizes.bounded_maximum` proves both estimates before absorbing losses, `Maximal.extended` allows larger conductor cutoffs, and `Sampling.theorem_1_2` uses the real lengths and endpoints of the paper.

### §13 · Changing the conductor cutoff

* `FlexibleSieve` · the additive sieve applies to the residual band above D at unchanged normalization J, with upper bound 88/D times the mean square.
* `LogarithmicMaximum` · interval completion costs at most (11 log N)² for log N ≥ 1 and preserves pointwise absolute values.
* `ChangeCutoff` and `MiddleBand` · `Reduction.middle_band` controls the maximal conductor correction for arbitrary coefficients. The exact length condition is R⁴ τ(q)² ≤ M throughout the dyad.

* `DivisorMoments` and `ScaleCosts` prove all divisor moments and the logarithmic mean square bound for real exponents by rounding upwards.
* `Pieces`, `Scaling`, `PieceMean`, `PieceScales` and `HighBand` prove the power saving above the local conductor scale. No condition on twisted sums is used on the individual pieces.
* `FullInterval`, `CostAbsorption` and `LogarithmicCutoff` · `Reduction.full_interval` gives a simultaneous bound for every D in [1,J₀]. `Reduction.logarithmic` is the first assertion of Proposition 13.1 with constant one for sufficiently large N.

* `SmallTwists`, `SmallProjection`, `SmallMean` and `PrincipalCutoff` · the small characters are induced from nonprincipal primitive characters with the extra coprimality restriction in (sw). The supremum over intervals is retained. `Sampling.proposition_13_1` proves both conclusions for arbitrary real divisor exponents.

### §14 · Descent

* `ClassLifts`, `LiftedRows`, `AbsoluteRow` · the absolute row sum is bounded without a totient loss, and the masked square is controlled by the maximal square at the multiple.
* `LogPrimes`, `LostTerms`, `PrimeTransfer` · the excluded terms are charged by the logarithms of the prime divisors of mn, at fixed maximizing class. The auxiliary primes are supplied by Mathlib's prime number theorem for the Chebyshev function.
* `SingleDyad`, `InitialEnergy` · `Descent.descend` controls the entire initial segment by a single high dyad. The logarithm of each prime divisor pays for its multiplicity in the lift.

* `AuxiliaryLoss`, `InitialBound`, `BilinearForm`, `BilinearCauchy` and `DyadTransfer` · the two Cauchy inequalities use the actual weights at each q and a. The general estimate applies whenever one admissible subdivision is available above the initial segment.
* `AdmissibleExponents`, `IntegerPieces`, `PlanRealization`, `PowerLengths` and `BilinearCorollary` · `Sampling.corollary_1_3` covers both regions and both cutoffs, with real exponents and the requested log X saving.

### Theorem 1.1

* `PrimeMask` and `PrimeInput` · `PrimeApplication.prime_siegel` verifies the conditional input of Corollary 1.3 for the prime indicator, using the proved prime character bound in the pinned PrimeResidues dependency.
* `PrimeCounting` and `PrimeDiscrepancy` · `PrimeApplication.exact_count` and `PrimeApplication.prime_error_eq` give the precise counting expression, including the coprimality test on the short factor.
* `PrimeTheorem` · `Sampling.theorem_1_1`, `Sampling.example_900` and `Sampling.example_4000` give the full two-region theorem and the numerical applications with no arithmetic assumptions left.

### Consequences for two primes

* `PairCount` and `PrimeProducts` · `Sampling.prime_products` permits both a moving hyperbola and any subset of the short primes. `example_3000` is the case requiring a subdivision in the original range.
* `DivisorWeights`, `WeightedPrimes` and `WeightedPairs` · `weighted_primes` and `weighted_900` give the weighted counting statement. `weighted_products` allows arbitrary complex weights subject to the divisor bound in the main term and the progression count simultaneously.

### Extended three-colour range

`Incidence.range_power` covers the full family of powers used for the truncation. `Sampling.removed_with_room` and `Three.available_room` give the stronger version of §11 used for the new threshold. `Descent.OriginalRegion.subset` checks the inclusion of the complete original hypothesis in the new one. `Descent.second_range` and `Descent.second_strict` give the projected open interval and a point outside the original union.

### Extended two-colour range

`FourArguments`, `ActualPrice`, `TripleCarrier` and `TripleControl` keep the energy of the third factors in both columns. The cost of the companion permits a collision of its slopes. `ThreeCollisions`, `ThreeShort` and `ThreePhases` check all combinations of shifted and projected terms before squaring. `ThreePrice` and `ThreeSaving` give the strengthened comparison used for the probe. `Mixed.probe_energy_sharp` supplies the needed second moment. The proof of the original Lemma 9.1 is still available for the coarser input.

`Descent.first_range` proves the exact projection of the improved first range and `Descent.first_strict` supplies its new example. Both `Sampling.example_800` and `Sampling.example_2100` are estimates for the actual prime counts.
