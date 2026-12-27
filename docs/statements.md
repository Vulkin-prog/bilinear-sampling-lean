# Independent comparison of the statements

[Article and library map](proof-map.md) · [Proof changes](changes.md) · [Configuration](../comparator.json)

Each comparison name starts with `SampledPrimes`. Its library counterpart
starts with `Sampling` and has the same suffix. The first column leads to
the standalone statement, the third to the application of the proof and
the fourth to the theorem in the library. Every numbered result in the
first edition has its own comparison target.

For the two numerical improvements, the source of the first estimate
is the order-four comparison in §9 and that of the second is the
comparison in §11. Lemma 11.2 standing alone needs level 1216 in
the present proof. The final estimate at level 1024 uses the extra
information on the sampled energy available in the large-value case.

| Statement | Result | Derivation | Library |
| --- | --- | --- | --- |
| [SampledPrimes.theorem_1_1](../SamplingChallenge.lean#L737) | Prime estimate beyond the square-root level in either region. | [proof](../SamplingSolution.lean#L516) | [PrimeTheorem](../BilinearSampling/PrimeTheorem.lean#L32) |
| [SampledPrimes.theorem_1_2](../SamplingChallenge.lean#L740) | Maximal mean square for arbitrary long coefficients with the conductor cutoff. | [proof](../SamplingSolution.lean#L520) | [MainEstimate](../BilinearSampling/MainEstimate.lean#L69) |
| [SampledPrimes.corollary_1_3](../SamplingChallenge.lean#L749) | Bilinear estimate with a logarithmic cutoff or, under Siegel–Walfisz, the principal cutoff. | [proof](../SamplingSolution.lean#L530) | [BilinearCorollary](../BilinearSampling/BilinearCorollary.lean#L27) |
| [SampledPrimes.prime_products](../SamplingChallenge.lean#L755) | Prime pairs with a variable product constraint and a choice of short primes. | [proof](../SamplingSolution.lean#L537) | [PrimeProducts](../BilinearSampling/PrimeProducts.lean#L74) |
| [SampledPrimes.weighted_products](../SamplingChallenge.lean#L759) | The same estimate for complex short weights with a divisor bound. | [proof](../SamplingSolution.lean#L542) | [WeightedPairs](../BilinearSampling/WeightedPairs.lean#L89) |
| [SampledPrimes.weighted_primes](../SamplingChallenge.lean#L764) | Maximal prime estimate with absolute short weights. | [proof](../SamplingSolution.lean#L548) | [WeightedPrimes](../BilinearSampling/WeightedPrimes.lean#L28) |
| [SampledPrimes.example_900](../SamplingChallenge.lean#L768) | First example of the paper, with β = 1/299. | [proof](../SamplingSolution.lean#L553) | [PrimeTheorem](../BilinearSampling/PrimeTheorem.lean#L47) |
| [SampledPrimes.example_4000](../SamplingChallenge.lean#L772) | Second example, with β = 1/1800. | [proof](../SamplingSolution.lean#L558) | [PrimeTheorem](../BilinearSampling/PrimeTheorem.lean#L52) |
| [SampledPrimes.example_3000](../SamplingChallenge.lean#L776) | Prime bound with β = 1/250 and θ = 1/3000. | [proof](../SamplingSolution.lean#L563) | [PrimeProducts](../BilinearSampling/PrimeProducts.lean#L83) |
| [SampledPrimes.example_800](../SamplingChallenge.lean#L780) | Prime estimate at level 1/2 + 1/800, with β = 1/266. | [proof](../SamplingSolution.lean#L568) | [PrimeTheorem](../BilinearSampling/PrimeTheorem.lean#L58) |
| [SampledPrimes.example_2100](../SamplingChallenge.lean#L784) | Prime estimate at level 1/2 + 1/2100, with β = 1/1030. | [proof](../SamplingSolution.lean#L573) | [PrimeTheorem](../BilinearSampling/PrimeTheorem.lean#L64) |
| [SampledPrimes.Descent.OriginalRegion.subset](../SamplingChallenge.lean#L789) | Inclusion of the two published regions. | [proof](../SamplingSolution.lean#L579) | [AdmissibleExponents](../BilinearSampling/AdmissibleExponents.lean#L96) |
| [SampledPrimes.Descent.first_strict](../SamplingChallenge.lean#L791) | The new pair (1/266, 1/800) was outside both published ranges. | [proof](../SamplingSolution.lean#L582) | [AdmissibleExponents](../BilinearSampling/AdmissibleExponents.lean#L133) |
| [SampledPrimes.Descent.second_strict](../SamplingChallenge.lean#L793) | The new pair (1/1030, 1/2100) was outside both published ranges. | [proof](../SamplingSolution.lean#L585) | [AdmissibleExponents](../BilinearSampling/AdmissibleExponents.lean#L115) |
| [SampledPrimes.Descent.first_range](../SamplingChallenge.lean#L795) | Exact range of θ allowing some β in the two-colour region. | [proof](../SamplingSolution.lean#L588) | [AdmissibleExponents](../BilinearSampling/AdmissibleExponents.lean#L122) |
| [SampledPrimes.Descent.second_range](../SamplingChallenge.lean#L799) | Exact range of θ allowing 2θ < β < 3θ in the three-colour region. | [proof](../SamplingSolution.lean#L593) | [AdmissibleExponents](../BilinearSampling/AdmissibleExponents.lean#L103) |
| [SampledPrimes.Maximal.extended](../SamplingChallenge.lean#L805) | Theorem 1.2 with J ≤ D ≤ M^(1/4) and an arbitrary translated interval for two colours. | [proof](../SamplingSolution.lean#L600) | [MainEstimate](../BilinearSampling/MainEstimate.lean#L50) |
| [SampledPrimes.lemma_4_1](../SamplingChallenge.lean#L817) | Global, row, projection and sample bounds. | [proof](../SamplingSolution.lean#L613) | [ArrayLemma](../BilinearSampling/ArrayLemma.lean#L28) |
| [SampledPrimes.lemma_4_2](../SamplingChallenge.lean#L829) | Off-diagonal pointwise and mean estimates. | [proof](../SamplingSolution.lean#L626) | [MeanSpread](../BilinearSampling/MeanSpread.lean#L64) |
| [SampledPrimes.lemma_5_1](../SamplingChallenge.lean#L836) | Reciprocal phases on intervals, simultaneously for all orders at least two. | [proof](../SamplingSolution.lean#L634) | [ReciprocalInterval](../BilinearSampling/ReciprocalInterval.lean#L51) |
| [SampledPrimes.lemma_6_1](../SamplingChallenge.lean#L842) | Sample discrepancy for two columns and the mean cost of the heavy factors. | [proof](../SamplingSolution.lean#L710) | [ShiftComparison](../BilinearSampling/ShiftComparison.lean#L58) |
| [SampledPrimes.corollary_6_2](../SamplingChallenge.lean#L852) | Sampling a full array with row energies given by costed expansions. | [proof](../SamplingSolution.lean#L724) | [ArrayComparison](../BilinearSampling/ArrayComparison.lean#L33) |
| [SampledPrimes.lemma_6_3](../SamplingChallenge.lean#L860) | A normalized partition controlling every colour simultaneously. | [proof](../SamplingSolution.lean#L734) | [Partition](../BilinearSampling/Partition.lean#L80) |
| [SampledPrimes.lemma_7_1](../SamplingChallenge.lean#L867) | Existence of a minimizer with the gradient identity and local bounds. | [proof](../SamplingSolution.lean#L743) | [GradientLemma](../BilinearSampling/GradientLemma.lean#L100) |
| [SampledPrimes.proposition_7_2](../SamplingChallenge.lean#L871) | Two-colour approximation and sample error for every minimizer. | [proof](../SamplingSolution.lean#L749) | [FirstComparison](../BilinearSampling/FirstComparison.lean#L101) |
| [SampledPrimes.lemma_8_1](../SamplingChallenge.lean#L880) | Weighted low-frequency bound with a cap on each row mean. | [proof](../SamplingSolution.lean#L763) | [CapProjection](../BilinearSampling/CapProjection.lean#L77) |
| [SampledPrimes.lemma_8_2](../SamplingChallenge.lean#L885) | Second moment of the mixed test after the diagonal subtraction. | [proof](../SamplingSolution.lean#L769) | [FourthMoment](../BilinearSampling/FourthMoment.lean#L82) |
| [SampledPrimes.lemma_9_1](../SamplingChallenge.lean#L893) | Order-three and order-four representation for the second comparison. | [proof](../SamplingSolution.lean#L778) | [MixedExpansion](../BilinearSampling/MixedExpansion.lean#L95) |
| [SampledPrimes.additive](../SamplingChallenge.lean#L903) | The two-colour estimate on every interval of diameter at most N at level 200. | [proof](../SamplingSolution.lean#L790) | [TwoColours](../BilinearSampling/TwoColours.lean#L60) |
| [SampledPrimes.lemma_10_1](../SamplingChallenge.lean#L908) | Incidence decomposition with a power saving for the nonuniform part. | [proof](../SamplingSolution.lean#L796) | [Incidence](../BilinearSampling/Incidence.lean#L166) |
| [SampledPrimes.lemma_10_2](../SamplingChallenge.lean#L916) | Local estimate against any bounded sequence vanishing on the selected colour. | [proof](../SamplingSolution.lean#L805) | [LocalVariance](../BilinearSampling/LocalVariance.lean#L84) |
| [SampledPrimes.lemma_11_1](../SamplingChallenge.lean#L924) | Cross moment for every ordered pair of distinct colours. | [proof](../SamplingSolution.lean#L814) | [TwoImages](../BilinearSampling/TwoImages.lean#L74) |
| [SampledPrimes.Spectral.symmetry](../SamplingChallenge.lean#L934) | Symmetry of the actual weighted action on the colour subspace. | [proof](../SamplingSolution.lean#L825) | [WindowOperator](../BilinearSampling/WindowOperator.lean#L50) |
| [SampledPrimes.lemma_11_2](../SamplingChallenge.lean#L953) | Energy and sample bounds for the projected part at level 1216. | [proof](../SamplingSolution.lean#L845) | [RemovedPart](../BilinearSampling/RemovedPart.lean#L128) |
| [SampledPrimes.additive_three](../SamplingChallenge.lean#L961) | The three-colour estimate at level 1024. | [proof](../SamplingSolution.lean#L854) | [ThreeColours](../BilinearSampling/ThreeColours.lean#L97) |
| [SampledPrimes.lemma_12_1](../SamplingChallenge.lean#L969) | Short-interval quasi-orthogonality with direct or inverse argument. | [proof](../SamplingSolution.lean#L863) | [InverseWave](../BilinearSampling/InverseWave.lean#L77) |
| [SampledPrimes.translated](../SamplingChallenge.lean#L976) | Uniform translated version with error proportional to 2J(1+2 log J). | [proof](../SamplingSolution.lean#L871) | [InverseWave](../BilinearSampling/InverseWave.lean#L47) |
| [SampledPrimes.proposition_13_1](../SamplingChallenge.lean#L982) | Dyadic conductor reduction for both cutoffs. | [proof](../SamplingSolution.lean#L878) | [PrincipalCutoff](../BilinearSampling/PrincipalCutoff.lean#L96) |
| [SampledPrimes.lemma_14_1](../SamplingChallenge.lean#L988) | Lifting the character discrepancy to an arbitrary multiple. | [proof](../SamplingSolution.lean#L885) | [ConductorLift](../BilinearSampling/ConductorLift.lean#L68) |
| [SampledPrimes.lift_weight](../SamplingChallenge.lean#L992) | Lifting with an arbitrary complex function of the conductor. | [proof](../SamplingSolution.lean#L890) | [ConductorLift](../BilinearSampling/ConductorLift.lean#L40) |
