# Bilinear sums in arbitrary residue classes beyond the square-root level

[Zenodo v1](https://doi.org/10.5281/zenodo.25668080) · [Hexagon v1](https://hexagonmath.org/2612.08650v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/d5f127450a43ca814b7a0ffdbad072c9989d72ce/publications/sources/sampling-sources.zip)

PDF SHA-256 · `a6e0041a2513ba544683a2f300fd3d464404d04e74d3dd0069ed71752d0e1288`

## Lean formalization in progress

The main targets are the prime estimate of level 1/2 + 1/900, the maximal mean square for arbitrary long coefficients with a conductor cutoff, and descent to all smaller moduli.

Lemmas 12.1 and 14.1 are proved. Nineteen of the 21 numbered statements remain open, including Theorems 1.1 and 1.2. No Palomar submission has been made for this work.

In Lemma 12.1 the error factor J² can be replaced by `2 J (1 + 2 log J)`. Lemma 14.1 extends to arbitrary complex weights on the conductor. The projection in §12 now has an error controlled by the full row energy, with no row supremum.

[Proof map](docs/proof-map.md) · [Changes and limitations](docs/changes.md) · [Credits and licensing](NOTICE)

## Build

Lean 4.37.1 and Mathlib v4.37.1 are pinned. Run the following in a fresh checkout.

```sh
lake exe cache get
lake build
```

The preliminary checks retain the author's CC BY 4.0 license. New code is licensed under Apache-2.0. OpenAI Codex (GPT-6) assisted with the port and verification.

The pinned dependency [PrimeVariance](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce) supplies character orthogonality, conductor identities, the Möbius formula and the primitive Pólya–Vinogradov inequality. These proofs are independent of the zero results in that repository.
