# Mathematical and implementation changes

## Source and scope

## §14. Lifting a discrepancy through arbitrary multiples

Use finite Fourier inversion on the group of units. Summing a kernel over
the lifts of a class restricts its multiplier to the characters induced
from the smaller modulus. This first statement allows an arbitrary
complex function of the character. For a weight depending only on the
conductor, induction leaves the weight unchanged. A sharp cutoff is one
special case. This proves the identity of the paper for every real D,
including all repeated prime factors shared by the two moduli. The
nonunit case is dealt with before imposing the cutoff. The analytic
passage to small moduli in Corollary 1.3 remains open.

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

This is a local improvement. Its effect on the ranges of Theorems 1.1
and 1.2 has not been established.

Lemmas 12.1 and 14.1 are proved. Nineteen of the 21 numbered statements remain open, including Theorems 1.1 and 1.2.

Each class may be chosen separately for its modulus. In Theorem 1.2 the subinterval may also depend on the short variable. The long sequence is common to all these choices. Retain the small conductors for general coefficients and both precise ranges of the exponents. The paper concerns unequal lengths and makes no assertion for individual primes.

The author's [Lean 4.35.0 checks](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/d5f127450a43ca814b7a0ffdbad072c9989d72ce/recherche/sampling/Sampling.lean) are now compiled as an exposed module under Lean 4.37.1. All 32 declarations were checked individually for axioms. The verification commands have been separated from the library. There is no change to the original proofs or their hypotheses.

The port leaves the published claims unchanged. No revised manuscript is hosted here.
