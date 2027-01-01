# Bilinear sums in arbitrary residue classes beyond the square-root level

[Zenodo v1](https://doi.org/10.5281/zenodo.25668080) · [Hexagon v1](https://hexagonmath.org/2612.08650v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/d5f127450a43ca814b7a0ffdbad072c9989d72ce/publications/sources/sampling-sources.zip)

PDF SHA-256 · `a6e0041a2513ba544683a2f300fd3d464404d04e74d3dd0069ed71752d0e1288`

## Lean formalization

[Theorem 1.1](BilinearSampling/PrimeTheorem.lean) gives a prime estimate up to level 1/2 + 1/800, with the original example 1/2 + 1/900 retained. [Theorem 1.2](BilinearSampling/MainEstimate.lean) gives the underlying maximal mean square bound for arbitrary long coefficients with a conductor cutoff. [Corollary 1.3](BilinearSampling/BilinearCorollary.lean) allows variable short weights and every smaller modulus.

All 21 numbered statements of the paper are proved, including Theorems 1.1 and 1.2 and Corollary 1.3.

`Sampling.additive` proves the two-colour additive sampling bound of §9 for every interval of diameter at most N, independently of its position. [`Sampling.additive_three`](BilinearSampling/ThreeColours.lean#L97) proves the three-colour estimate of §11 for an interval of diameter at most $N$ contained in $(X,2X]$, with $N\le X\le NJ^2$. A sparse support in such an interval is allowed by setting the missing coefficients to zero. `Sampling.theorem_1_2` transfers both estimates to the maximal character discrepancy, including a separate choice of interval for each observation.

The first range of Theorem 1.1 and Corollary 1.3 extends to 0 < 3θ < β and 200β + 198θ < 1, allowing some β for every 0 < θ < 1/798. This follows by [keeping four independent arguments of the third pair of factors](docs/changes.md#the-two-colour-level).

The second range extends to 0 < 2θ < β and 1024β + 1021θ < 3/2. For every 0 < θ < 1/2046, this allows some β below 3θ. See [the verified region](BilinearSampling/AdmissibleExponents.lean) and [the comparison of orders five and six](docs/changes.md#the-three-colour-level).

[Lemma 5.1](BilinearSampling/ReciprocalInterval.lean) is verified by an elementary argument based on simultaneous dilations and embedding an interval in two cyclic groups. The estimate holds uniformly for all orders k ≥ 2.

In Lemma 12.1 the error factor J² can be replaced by `2 J (1 + 2 log J)`. Lemma 14.1 extends to arbitrary complex weights on the conductor. The projection in §12 now has an error controlled by the full row energy, with no row supremum.

[Proof map](docs/proof-map.md) · [Changes and limitations](docs/changes.md) · [Credits and licensing](NOTICE)

## Independent comparison

[All 40 statements](docs/statements.md) · [Challenge](SamplingChallenge.lean) · [Solution](SamplingSolution.lean) · [Configuration](comparator.json) · [Metadata](formalization.yaml)

The [three principal assertions](SamplingChallenge.lean#L737) use the
enlarged ranges. The comparison includes all 21 numbered results, the
products of two primes in the abstract, the original examples, the
inclusion of the original regions and the new examples. The estimates
apply to a sum of errors with an independent residue for each modulus.
The equal-length case beyond the square root is open.

`SamplingChallenge.lean` imports only Mathlib. Each deliberate placeholder
states one result for comparison. `SamplingSolution.lean` supplies the
proofs using the library in [BilinearSampling](BilinearSampling).
The two modules are built separately. This project has a single
Palomar configuration at the repository root.

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. Run the following in a fresh checkout.

```sh
lake exe cache get
lake build
```

For the comparison, run `bash scripts/check.sh` with Python 3 available.
It checks the statement texts and the compiled definitions, prints
the axioms of every proof and traverses the proof dependencies.
The comparison build emits warnings for the deliberate placeholders
in the Challenge. The pinned Windows dependency can also emit
deprecation notices when Lake replays its builds.

## Credits and dependencies

The preliminary checks retain the author's CC BY 4.0 license. New code is licensed under Apache-2.0. OpenAI Codex (GPT-6) assisted with the port and verification.

The pinned dependency [PrimeVariance](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) supplies character orthogonality, conductor identities, the Möbius formula and the primitive Pólya–Vinogradov inequality. These proofs are independent of the zero results in that repository.

The pinned dependency [KloostermanNumerators](https://github.com/Vulkin-prog/kloosterman-numerators-lean/tree/10eb0438cc093ea16e70c6c03ead90046f72bcfa) supplies the chord estimate, additive character identities and the uniform numerator estimate used for the third colour.

[PrimeResidues](https://github.com/Vulkin-prog/two-prime-residues-lean/blob/d10c6c135cae8eb9598592ce1e4bd730a51b7ca0/PrimeResidues/SmallTwists.lean) supplies the Siegel–Walfisz estimate on prime subintervals for the application in Theorem 1.1. It uses the [EHWindows port of GoldbachLean](https://github.com/Vulkin-prog/elliott-halberstam-windows-lean/tree/4efb3b705af54850a096b06076dcd656c5898155/LeanLab/PNTPort/PsiChi/Final.lean). The constant may be ineffective.
