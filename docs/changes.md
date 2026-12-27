# Mathematical and implementation changes

[Independent comparison](statements.md) · [Overview](../README.md)

## Source and scope

## §14. Lifting a discrepancy through arbitrary multiples

Use finite Fourier inversion on the group of units. Summing a kernel over
the lifts of a class restricts its multiplier to the characters induced
from the smaller modulus. This first statement allows an arbitrary
complex function of the character. For a weight depending only on the
conductor, induction leaves the weight unchanged. A sharp cutoff is one
special case. This proves the identity of the paper for every real D,
including all repeated prime factors shared by the two moduli. The
nonunit case is dealt with before imposing the cutoff. The passage to all smaller
moduli is verified below by a single weighted lift.

## §12. Short character sums with a smaller uniform error

Lemma 12.1 holds with `2 J (1 + 2 log J)` in place of the implicit
multiple of J², with no change in the main term or in the other factors.
It holds for both arguments m and a/m, at every unit a. There is also
an unnormalised version over an arbitrary interval (u,v] with 0 ≤ u ≤ v.

Expand the square and retain the actual conductor c of each quotient
of characters. For the principal term, inclusion-exclusion and the
exact totient identity bound the endpoint error by τ(q). Otherwise
each divisor in the inclusion-exclusion sum contributes at most
`2 √c (1 + log c)` by the primitive Pólya–Vinogradov inequality,
applied at the two real endpoints after division and taking floors.
This input is imported from `PrimeVariance.PrimitivePrefix`. The
conductor divides the least common multiple of the two individual
conductors, so c ≤ J². Keeping c for each pair may further improve
the error. For inverse arguments conjugate the coefficients after
multiplication by the respective unit phases.

This sharper character bound is local. The extensions of the ranges
proved below come from the additive comparisons in §§9 and 11.

All 21 numbered statements of the paper are proved, including Theorems 1.1 and 1.2 and Corollary 1.3.

Each class may be chosen separately for its modulus. In Theorem 1.2 the subinterval may also depend on the short variable. The long sequence is common to all these choices. Retain the small conductors for general coefficients and both precise ranges of the exponents. The paper concerns unequal lengths and makes no assertion for individual primes.

The author's [Lean 4.35.0 checks](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/d5f127450a43ca814b7a0ffdbad072c9989d72ce/recherche/sampling/Sampling.lean) are now compiled as an exposed module under Lean 4.37.1. All 32 declarations were checked individually for axioms. The verification commands have been separated from the library. There is no change to the original proofs or their hypotheses.

The port leaves the published claims unchanged. No revised manuscript is hosted here.

## §12. Transfer with an energy bound

Write B for the mean of |V|² over all classes of a row and D for the
conductor cutoff. For any one short interval (M,2M] with M > 0 and
any target unit the sampled mean square of the low projection is at most

    (1 + τ(q) cost(D) L(q,D) q / (M φ(q))) B,

where L(q,D) is the number of characters of conductor at most D and
cost(D) = 2D(1+2 log D) for D ≥ 1. In fact L(q,D) is at most the sum
of φ(d) over d dividing q with d ≤ D, hence at most D².
Apply Cauchy to the sum of absolute coefficients in the error term of
Lemma 12.1, then use Bessel on the units in both terms. The inclusion
of the units among all classes gives the factor q/φ(q).

This replaces the absolute error O(τ(q) J⁶/M) in the paper with a
multiple of B, even when the entries are unbounded. For M ≥ D⁴ one
can take (1 + 4τ(q)²) B for the whole estimate. More generally the
constant is 1 + Cτ(q)² if cost(D) D² ≤ CM. The two separate additive
estimates are verified in §§9 and 11. This
improvement alone gives no new distribution exponent.

## §5. An elementary estimate for the complete cube

Keep all k steps and the base point in the complete average. Over a
finite field of size p, simultaneous dilation of the variables identifies
all the moments with nonzero numerator. The moments are nonnegative for
k ≥ 1. Inserting the zero numerator and averaging all p numerators therefore
costs at most p/(p−1). Additive orthogonality leaves just the zeros of

    ∑ω (−1)^|ω| / (x + ω·u),

with poles excluded. If no nonempty subset of the steps sums to zero,
clearing denominators gives a polynomial nonzero at x = 0. Its degree
is at most 2ᵏ−1. For a fixed nonempty subset the exceptional proportion
of steps is exactly 1/p, since any one of its coordinates is free.
Counting the roots and summing the exceptional proportions gives an
upper bound 2^(k+2)/p for the original complete moment. No restriction
on the characteristic is needed. The bound also holds when p is small.

Moments multiply under the Chinese remainder isomorphism. The factors
of an injective additive character are still injective. For a numerator
b and modulus q, retain each p ∥ q with p not dividing b, and use the
unit bound for the rest. The result is at most τ(q)^(k+2)/d, where d is
the product of those retained primes. This estimates the full cube and
does not assert square-root cancellation in each slice with steps fixed.

## §5. Changing the ambient cyclic group

Let an integer interval have l points, let 2l ≤ P and assume q ≤ P. In
the cube sum, any equality of pair sums of points of this interval
modulo P is an equality over the integers. This gives a bijection of
supported cubes with integer cubes. On each such cube the linear real
phase cancels at every order k ≥ 2, whether or not its frequency is
rational. Embed the interval also in the cyclic group of order

    R = q (⌊P/q⌋ + 1).

Thus P < R ≤ 2P. The two unnormalized cube sums agree, so switching
groups costs (R/P)^((k+1)/2ᵏ) ≤ 2 in the norm. The periodic part on
the new group is the pullback of a function modulo q. The indicator
of the interval has Fourier mass at most 3 + 2 log R. Expand just
this indicator and use the triangle inequality and invariance under
characters. This proves the finite bound

    ‖K‖_{Uᵏ} ≤ 2 (3 + 2 log(2P)) τ(q) d^(−1/2ᵏ).

Here d is the product of p ∥ q not dividing the frequency h. The unit
in the numerator has no effect on d. The bound also covers the empty
interval and a zero numerator. In the scale of Lemma 5.1 the whole
prefactor is at most N^ε for all sufficiently large N, uniformly in k.

This argument avoids the rational-function Weil bound in §5. It
does not remove the need for the separate estimates about Kloosterman
fractions used elsewhere in the paper. Primality of P may still be
needed for the invertible slopes in the subsequent sampling argument.

## §6. The loss from the modulus

Write v for the largest integer with v² dividing q. The powerful part
of q divides v³, since e ≤ 3⌊e/2⌋ for e ≥ 2. When 0 ≤ σ ≤ 1/4, the sum
of its σ-th powers over Q < q ≤ 2Q is therefore at most
2Q times the sum of n^(−5/4) over positive integers n. This one-variable
count suffices for all three exponents of Lemma 6.1.

The principal mode is removed with its actual interval cardinality.
Representatives in a unit class are automatically units. For the other
modes the estimate retains the gcd loss before summing Fourier
coefficients. The resulting factor is at most twice the divisor count
of q times 1 + log q. No rounding of the first average is needed.

## §6. The second-moment costs

An inert coordinate keeps every previous translation in both copies of
the remaining product. The proof of the directional inequality works
on finite abelian groups. It uses no estimate for the mean square of
a second factor conditional on the first step. The estimate is made
over the full product with that step included.

Over any finite field, the first two arguments are independent by
separate changes of variables. At the second step, bounding the fourth
factor uniformly leaves an exact product of three second moments. One
needs distinct slopes only in the first block. The second block may
use the same slope twice.

## §6. Uniformity in the number of slopes

Lemma 6.1 now holds with any integer order K ≥ 3 and at most K−1
factors in each block. This includes all the rates from the paper.
A shorter product is padded by constant functions of slope 1.
An absent block has width 0, so its independent averaging variable
costs no factor J. Padding a block containing a single factor uses the
first position for that factor. Reordering the blocks or factors
does not affect the scalar product.

Only the arguments in [−12N,12N] are used. Reducing the whole
interval in an auxiliary field of prime order between 60N and 120N
is sufficient. The two designated slopes stay nonzero and distinct
whenever the corresponding integers are distinct. The finite estimate
works for N ≥ 10, Q,J ≥ 1, QJ = N, M > 0 and every modulus q ≤ 2N.
The factor multiplying (Q/M) J^t C (q₂/q)^(1/2^K) is at most
2 · 120³ · overhead(N)^4, uniformly in K. The proof does not
improve the exponent in the main theorems by itself.

## §4. Summing the additive large sieve

Write S(n) for the total squared Fourier mass through denominator n.
If S(n) ≤ A + Bn², then for integers 0 ≤ a < l the sum of the increments
(S(d)−S(d−1))/d over a < d ≤ l is at most A/(a+1) + 2Bl.
Induction uses the potential (S(n)−A)/n. Its contribution to the change
of the weight at the next step is at most B.

For the translated interval, the large sieve gives A = 28NE and B = 4E,
where E is the unnormalized squared sequence norm. Taking a = ⌊J⌋ and l = ⌊2Q⌋ gives 44Q times the
same norm. The use of a+1 avoids a loss when J is not integral.

The two transforms are compared on their actual domains. The additive
matrix is an orthogonal projection on each row including the trivial
frequency of denominator 1. Each of its components factors through a
divisor no larger than J. This proves the compatibility with the
multiplicative cutoff for any threshold at least J.

## §4. Explicit array estimates

The energy of the residual array is bounded by 88/J times the input
power. The coefficient sum costs at most 6J times the input norm.
Each individual row has power at most twice the input power. The other
estimates keep the divisor count explicit until the end. In fact for
any row V the sampled power of its projection is at most 4τ(q)⁴ times
the full row power whenever J ≤ M. The proof uses the spacing modulo
each divisor shared by the inverse image and the original interval.

The bounds in Lemma 4.1 hold for arbitrary supports of diameter at
most N. The conditions used in the combined result are N ≥ 2, QJ = N,
J² ≤ N and 1 ≤ J ≤ M ≤ Q. Several individual bounds need less.

## §4. Removing the diagonal

At a fixed point, the first inequality of Lemma 4.2 holds with the
absolute values inside the average. For the pointwise variance one
factor of the common overhead suffices. For its mean the bound is
356/J times the original power. This last estimate has an absolute
constant because the global estimate does.

## §6. Linear combinations and repeated periods

Corollary 6.2 works for any finite set of orders at least 3. There
is no constant depending on the cardinality of that set. On the right
hand side the term from the full array costs at most 176/J times the
power of the input. The subpower factor is confined to the error
from sampling the shifted products.

The proof first evaluates the discrepancy of the complete square.
Every residue occurs exactly ⌊J⌋ times. Positivity on the unit classes
can be used at this point, even when individual terms of the expansion
have arbitrary complex coefficients.

## §6. The projected variance of a colour

A pointwise bound on a projection coefficient and an average bound on
its absolute value can be used together. In the diagonal identity for
the random multipliers, take out just one copy of the largest coefficient.
Apply the sampled variation estimate of §4 to the other copy. The
projected variance now costs J/N times a divisor factor, compared with
J²/N using the pointwise bound twice. Thus N ≥ J² suffices here.

For any positive integer k ≤ 60N, one affine map gives k colours at
a simultaneous cost of 16k² times overhead(N)³/J times the sum of
the two input powers. The inverse proportion is at most 2k. Each
indicator, even off the original interval, has a Fourier expansion of
total absolute cost at most 3 + 2 log(120N). This strengthens the local
lemma. The more restrictive size conditions of the main theorems
have other uses.

### §8, Lemma 8.1

The uniform bound on the low projection from §4 allows a short proof. Sum it against the nonnegative weights on each row, use the cap and average over the moduli. Test the resulting inequality at the projected average of the weighted input itself. The projection identity, a weighted Cauchy inequality and cancellation give the bound with explicit coefficient `128 * overhead N / J`. Cancellation includes the zero energy case. The ordinary adjoint of the high projection has coefficient `88 / J` by Lemma 4.1.

### §10, Lemma 10.1

The normalized error estimate holds on any subset of the dyad (X, 2X] for N ≤ X ≤ NJ². The proof tests against the error on the whole dyad. No partition of the subset into intervals is needed. The unrestricted numerator bound comes from `FreeNumerator.free_bound`, the finite-scale proof of Theorem 2.1 of *Numerators*. The weighted frequency estimate in §6 treats all smaller denominators at once.

For H ≤ J³, the last local bound with J⁻¹⁴ already follows from Q ≥ J¹⁴⁴⁰. This numerical saving concerns the incidence estimate alone. Other steps in the three-colour argument have their own scale requirements.

### The first variation in §§7 and 10

On a complementary colour, write the local variance using the periodic row itself since the input vanishes at the point being tested. Subtract the smoothed square divided by J. Polarization and transposition give one self-adjoint weighted operator. Its diagonal term cancels pointwise before we expand the translated rows. This proves (DG) for an arbitrary real weight and recovers (grad) with the multiplier at a minimizer.

The minimization uses closed disks centred at the data. Their common radius is the unnormalized second norm of the data. The comparison with zero puts every relevant competitor in this compact product after restriction to the finite interval. The penalty is a difference of two squared positive parts. Its derivative is proved directly, including both endpoints of the transition. No uniqueness is required.

### §7, multiplier and exceptional set

For data bounded by 4 and of normalized squared norm at most 32, the mean of the multiplier is at most 64J. The exceptional set has normalized size at most 64/J⁶ and its total normalized variance is at most 16384 times the overhead divided by J⁷. The proof uses no geometry of the two colours beyond disjointness. The pointwise estimate for the projected term alone improves the power J^(5/2) to J^(3/2), up to subpower factors, by counting only denominators dividing the row modulus and applying Cauchy to the weighted product. The J⁴ estimate for the full gradient is unchanged.

### §8, Lemma 8.2

The same test works for any nonnegative row weight with the stated cap and dominated by the squared first array. The proof bounds the lifted weight by its action on arbitrary bounded nonnegative test sequences. This formulation includes the exceptional set in §7 and the weighted inequality of §10. The projection estimate has also been generalized to an arbitrary row budget, with Lemma 8.1 retained as a specialization.

### §9, accounting for coincident shifts

The order-three and order-four estimates are stored separately until the square is formed. A block which can always be used second may admit several representations. For an order-three comparison it can combine equal slopes. For an order-four comparison it can keep them separate when the other block supplies the first pair of distinct slopes. The outside translation is centred at the integer part of the interval origin divided by the modulus. This gives a uniform count even for intervals far from zero.

### Projection price

The absolute phase budget for the projected average of any row array is at most J times the overhead times its normalized first norm. The proof sums only the reduced fractions whose denominators divide the modulus. Applied to the product in Lemma 7.1, this gives the same saving for the full phase expansion as for the pointwise estimate.

### §7. Local scale in Proposition 7.2

The proof of `Regularization.Split.minimizer_comparison` charges a block of the translated gradient at most a subpower factor times J⁸. Its square costs J¹⁶. Including H J² with H ≤ J² gives J²⁰ Q^(−1/8), at most 1/J as soon as Q ≥ J¹⁶⁸. Thus the local comparison needs the exponent 168 instead of 224. Other tests have separate costs. This calculation alone gives no reduction of the exponent in the main theorems.

### §9. Cost of the second test

The proof of Lemma 9.1 only requires the second norm of f to be bounded by a subpower factor times J, instead of the square root of J. It uses the two shifted copies of F in the first two positions whenever their slopes differ, even if the remaining slope coincides with one of them. The estimates for the two orders give J² J²⁰ Q^(−1/8) and J² J⁶ Q^(−1/16). Both are at most J^(−6) for Q ≥ J²²⁴.

### Two-colour sampling

The proof takes the disk radius Λ³, which is uniform over bounded inputs. For arrays V and Z approximating W on the sample, let c be the disk truncation of V and assume W lies in the disk. Polarization and contraction give

    Eν |W|² ≤ 4 |Eν Z conj(c)| + 6 Eν |Z−W|² + 4 Eν |V−W|².

This obtains (targetS) directly, without a square root of the original sample energy on the right. Multiplying the mixed moment by J² before closing the inequalities gives the explicit loss in `Sampling.additive`. No restriction on the location of the interval is needed for this part. The three-colour incidence bound has a separate dyadic hypothesis.

### §10. Weighted form of Lemma 10.2

The statement `Three.Part.local_weight` accepts every bounded nonnegative function vanishing on the first colour inside the given interval. Taking the square of the norm recovers Lemma 10.2. The projection in the test costs at most J times a subpower factor by Cauchy applied to the weighted first norm on the full array. The test only uses the values of the weight on the interval.

### §11. Lemma 11.1

The damped fourth moment estimate holds for every ordered pair of distinct colours. The same row cap bounds the projection by the normalized first norm and avoids the larger supremum price. The order-four error is taken with the full price J⁶ for the square, giving more than the J^(−4) needed here. The kernel estimates and the construction of the three parts impose their own scales.

### Spectral cut in §11

The cut uses the eigenvalues of the self-adjoint operator restricted to the intersection of the third colour with the interval. Equality at the threshold 1/J³ belongs to the small subspace. The large subspace supplies a preimage by division by the nonzero eigenvalues. The norm, inner product and orthogonality equalities are transferred back to the sequences with the factor 1/N. The construction includes an empty intersection with the third colour.

### §11. Improvement of (Ksup)

Write C for the supremum of the row weight. The leading term squared is bounded pointwise by twice C² times the local variance of g. For the projection the squared normalized first norm of the weighted array is at most 4 C² times the full energy of Tg. Applying the global energy estimate before summing the projection coefficients gives

    |Kg(n)|² ≤ 2048 overhead(N)² C² J ‖g‖₂².

For the product of the first two images, C is at most J² up to subpower factors. The operator bound is therefore J^(5/2) instead of J⁴. The large spectral component has supremum bounded by J^(11/2) instead of J⁷. The present sixth-order comparison continues to use the price J⁸ per block. The local improvements alone do not lower its threshold.

### End of §11

Two applications of Cauchy's inequality suffice in place of fractional powers in Hölder's inequality. Write L for the minimum of the three squared moduli, r for the reciprocal of the damping factor and E for integration against the sample. Then

    (E L)² ≤ (E r) E(L²/r),     E(L²/r)² ≤ (E L) E(L³/r²).

Using r ≥ 1 and the product bound for L³ gives (E L)³ bounded by (E r)² times H times the sixth moment. The case E L = 0 is included. This keeps all intermediate powers integral until the final seventh root.

### Maxima and the conductor parameter

Theorem 1.2 holds with the same right hand side when the normalization stays J = N/Q and the conductor cutoff is any D with J ≤ D and D⁴ ≤ M. Increasing D need not reduce the discrepancy at a particular observation. The argument removes additive frequencies up to J, projects onto multiplicative conductors above D, and controls the entire low-conductor complement using the short-character sampling bound. Its cost is uniform on this larger range.

For the two-colour case the support may be any translated interval of diameter at most N in the natural numbers. The dyadic condition on its location is needed only for the three-colour incidence estimate. In particular the interval completion uses its length alone.

### §13 · One additive projection for the entire correction

Write J = N/Q. Take 1 ≤ D ≤ R, D ≤ J, and suppose R⁴ τ(q)² ≤ M throughout the dyad. With normalization 1/J, the maximal mean square of the difference of the two discrepancies is at most

    (11 log N)² (1760/D) (∑ |A(n)|² / N),      log N ≥ 1.

This holds on any support of diameter at most N in the natural numbers. The proof does not need a divisor bound on the coefficients. To recover q/N in the paper the right hand side can be multiplied by four.

Remove the additive frequencies of reduced denominator at most D from the row to obtain V. The high-conductor projections at D and at R are both unchanged on the units. Their difference is the difference of the two low projections of **the same** V in reverse order. The short sampling estimate bounds each low projection by five times the full mean square of V. The additive large sieve from §8 now pays 88/D for V by extending its upper summation limit to 2N/D. Fourier completion preserves the coefficient energy and costs the displayed logarithm squared.

This replaces the Möbius expansion over divisors of q, the dyadic sum over primitive conductors and the multiplicative large sieve in the proof of (mls). A separate input is still needed for the characters below a logarithmic cutoff in the Siegel–Walfisz case.

### §13 · Explicit threshold for the logarithmic cutoff

For an integral upper bound K on the divisor exponent let e = 1 + 2·2^(2K) + 4K. On the full interval and for sufficiently large N the mean with normalization q/N is at most

    8 [N^(−η/14) + (11 log N)² (1760/D) (log N)^e]     (1 ≤ D ≤ J₀).

In particular the bound (log N)^(−B) is valid uniformly between (log N)^(B+3+e) and J₀. The threshold is chosen for convenience. For the divisor moments put Fₖ(Y) = ∑_{n≤Y} τ(n)^k/n. Opening one divisor and using submultiplicativity gives Fₖ₊₁(Y) ≤ Fₖ(Y)². Starting with the harmonic sum avoids a separate construction of the higher divisor functions.

### §13 · Principal cutoff

The inequality q/φ(q) ≤ τ(q) suffices here. Its extra divisor weight is paid by the same moment estimate used for the Siegel–Walfisz loss. The proof uses only the primitive-character hypothesis as stated, on the full dyad and every subinterval. In particular it never assumes cancellation for the additive twists used in the other half of the proof.

### §14 · A single high dyad

For each q ≤ Y take R = Q/q and weight the primes R < p ≤ 2R by log p. This puts **every** product qp in the same interval (Q, 2Q]. Fix the maximizing class before taking this average. Write U for a common bound on the full absolute normalized row sums. For T ≥ max(1,4MN), provided each such prime weight sum is at least R/2, the following inequality holds.

    ∑_{q≤Y} E_D(q)/q ≤ 4 log(2Q) (∑_{Q<l≤2Q} E_D(l)/Q) + 8(Y/Q) U² log T.

A term excluded because p divides mn is charged at most log(mn) in total. For the lifted part, all representations of l by qp carry total weight at most log l by precisely the same argument. The only prime-counting input is the lower bound on the Chebyshev sum. A pointwise estimate U ≤ 4D² sup |A| follows by complete periods on the long variable for q ≤ N. Vanishing on nonunits cancels the totient in the sum of absolute values.

This removes the second application of Proposition 13.1 and the dyadic subdivision of the initial segment. It also avoids estimating the number of large prime factors separately at each scale.

### Corollary 1.3

Cauchy in m followed by Cauchy in q with reciprocal weight 1/q suffices on the full initial segment. The only sums left in the latter inequality are the harmonic series and the harmonic energy just estimated. To realize the exponents we choose two strictly interior values j₀ < j and round up X^(β−θ′−j). For sufficiently large X the rounded value is bounded by X^(β−θ′−j₀), so all comparisons of powers are exact. The proof covers all real divisor exponents with one integer rounding, and gives a threshold for C independent of β and θ.

### Siegel–Walfisz for the prime indicator

For a positive integer s ≤ 2N, any prime p > N dividing s must equal s. Thus the extra coprimality condition in (sw) removes **at most one** prime from each subinterval. This improves the logarithmic loss in the observation after Corollary 1.3 and gives κ = 0. The proved nonprincipal prime character bound from PrimeResidues absorbs this term, even for an interval with only one point.

The prime theorem is derived from the principal-cutoff conclusion of the corollary. Every prime of the long interval is a unit at the moduli in question, so the main term uses the full count of primes. The supremum over intervals is taken before the short sum and the maximum over residue classes after that sum.

### The products in the abstract

The full pairing formula takes a subset of short primes, a product limit and a complex divisor-bounded weight, all allowed to vary simultaneously with the modulus and class. The main term is the weighted count of selected pairs with product coprime to q, divided by φ(q). The normalized discrepancy identity also handles a short prime dividing q. The formal application keeps this condition before summing, so no additional correction for those primes is needed.

### The three-colour level

The proof in §§10–11 now works at Q ≥ J¹⁰²⁴ for the additive inequality. Its consequence in Theorem 1.1 and Corollary 1.3 is the open region 0 < 2θ < β and 1024β + 1021θ < 3/2. One can choose β between 2θ and 3θ exactly when 0 < θ < 1/2046. For example (β, θ) = (1/1030, 1/2100) falls outside both original ranges. The following calculations explain the improvement.

* At H = Q/M ≤ J³, the incidence estimate gives a bound of order J⁻ᵉ at Q ≥ J^(80(e+4)), up to subpower factors. The truncation needs only e = 2. Squaring the discarded norm after normalization and using 1/ρ ≤ J leaves an error of order J⁻². Here ρ² is the original sampled energy.
* In the expansion of the large component B = K g, keep the factor U = (‖B‖₂² + 1/J)^(1/2). Then ‖g‖₂ ≤ J³U. A term with a moving factor and a projected factor can always be placed in four shifted positions at cost at most J⁷U. When g moves, use its second norm and charge each other position J. When g is projected, pay J⁴U, take one moving colour first at unit second norm, and pay J for each of the other three factors. With five projected factors the average over the inner modulus is a scalar times a single phase. Its cost J⁸U saves J on passing to the ambient group because this averaging variable is absent. Subpower factors are suppressed throughout.
* Only the fully shifted products can require order six. Take g first and pay 1/ρ for each of the four other factors. This costs J³U/ρ⁴, bounded also by J⁷U. The two orders in the square therefore have costs J¹⁴U² at order five and J¹⁰U²/ρ⁴ at order six, including mixed products.
* At level 1024 the two error terms, including H J², are bounded by Λ⁹⁵ U² times H/J¹⁶ and H/(J⁴ρ⁴), respectively. If the desired estimate with Λ¹⁷⁶ already holds there is nothing to prove. Otherwise Λ⁹⁵ H/ρ⁴ ≤ J³ follows by squaring the reverse inequality and using H/J³ ≤ 1. Thus the second error is at most U²/J. The first is absorbed in Λ¹⁰²/J². This gives the bound 177‖B‖₂²/J + Λ¹⁰²/J² for the sampled energy of TB. Testing against the third colour closes the argument with the same final exponents of Λ.
* For Lemma 11.2 on its own, without using the reverse inequality, Q ≥ J¹²¹⁶ suffices since 1/ρ⁴ ≤ J². The change to 1024 is for the final estimate. The two levels are deliberately distinguished in Lean.

### The two-colour level

The proof of §9 now gives Q ≥ J²⁰⁰ in place of J²²⁴. The first open region in Theorem 1.1 and Corollary 1.3 becomes 0 < 3θ < β and 200β + 198θ < 1. An admissible β exists exactly for 0 < θ < 1/798. In particular (β, θ) = (1/266, 1/800) is allowed, and no β at θ = 1/800 was allowed by either original region. The previous proof of Lemma 9.1 is retained.

At the third step of Cauchy's inequality, there are four occurrences of each of the two remaining moving factors. For a first column with three distinct slopes, the arguments at the base and the two adjacent vertices are independent. In fact they are x + sr, x + sr + (1 − s/a)h and x + sr + (1 − s/b)k. Conditional on x the transformation of (r,h,k) is invertible. A fourth independent argument x + tv comes from the second column, whatever the coincidences there. The other four occurrences cost their supremum. This proves an eighth-power bound with exponents (6,2) on the first factor's second and supremum norms, and (2,6) on the other factor's norms.

The probe costs √J in second norm and J² in supremum norm, up to subpower factors. The third step therefore costs J^(7/8) on the first side and J^(13/8) on the other. The first two steps together cost at most J². This gives J^(9/2) for the full comparison at order four. A companion with at most two shifts can instead be charged J^(7/2) for its whole column against J^(7/8) on the first side. A phase in the probe costs at most J√J. The outer projection and colour truncation are included.

If neither block has three distinct shifts, two positions per block suffice. For two copies of the minimizer at the same slope, use one second norm and one supremum on their product. If the probe shares a slope with the minimizer, put the other copy first. Either way the cost is at most J⁶ per block. The order-three bound is thus J¹². At level 200 the larger of the two errors is bounded by H J² J^(9/2) Q^(-1/16) ≤ H/J⁶. The earlier order-three comparison in §7 already works at level 168.
