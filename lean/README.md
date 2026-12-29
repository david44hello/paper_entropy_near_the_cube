<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved. Two statements are unconditional, and four take cited results from the literature as explicit hypotheses (listed below). There are no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean checked the proofs of all six statements. | Passed |
| nanoda | An independent proof checker verified the exported proofs. | Passed |
| Comparator | The six proved theorems match the separately stated Lean declarations in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_entropy_near_the_cube/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Even Isotropic Log-Concave Laws Near the Cube Have Nearly the Cube's Entropy per Dimension, with Sharp Exponents

Dave Goel · [Paper](https://doi.org/10.5281/zenodo.25670097) · [Repository](https://github.com/david44hello/paper_entropy_near_the_cube) · [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv)

## Results and assumptions

The formalization proves all three numbered main theorems of version 1 (`Theorem 1.1`, `Theorem 1.2`, and `Theorem 1.3`), together with standalone comparison exports for the three principal parts of `Theorem 1.1` (the upper entropy modulus, optimality of both exponents, and the stronger one-sided entropy shortfall bound).

* `theorem_1_1_upper` and `theorem_1_1_optimality` are proved unconditionally with no external literature hypotheses.
* `theorem_1_3`, `theorem_1_2`, `theorem_1_1_shortfall`, and `theorem_1_1` each take one or more of the six literature hypotheses listed below. These inputs are not proved in this repository. The interpolation, speed and divergence estimates are also argued in the paper (§§4 and 10). Lean takes these estimates as hypotheses. There are no custom Lean axioms.

| Paper result | Lean declaration | Scope |
| --- | --- | --- |
| Theorem 1.1 (upper modulus) | `EntropyNearCube.Paper.theorem_1_1_upper` | Unconditional |
| Theorem 1.1 (optimality of exponents) | `EntropyNearCube.Paper.theorem_1_1_optimality` | Unconditional |
| Theorem 1.1 (one-sided shortfall, (1.2)) | `EntropyNearCube.Paper.theorem_1_1_shortfall` | Given `KippMilmanInputs`, `GaussianSobolevInputs`, `VillaniW2Convergence` |
| Theorem 1.1 (full theorem) | `EntropyNearCube.Paper.theorem_1_1` | Given all six explicit hypotheses below |
| Theorem 1.2 (cube-factor splitting) | `EntropyNearCube.Paper.theorem_1_2` | Given `VillaniBrenier`, `SongZhangThm61`, `VillaniW2Convergence`, `VillaniSectionInputs` |
| Theorem 1.3 (product replacement) | `EntropyNearCube.Paper.theorem_1_3` | Given `VillaniBrenier` |

### Explicit literature hypotheses

Each hypothesis is an ordinary Lean proposition passed as an explicit parameter to the statements that use it, defined in [Inputs.lean](EntropyNearCube/Inputs.lean) and inlined identically in [RegistryChallenge.lean](RegistryChallenge.lean).

| Hypothesis | Precisely what is used |
| --- | --- |
| `VillaniBrenier` | An optimal quadratic coupling and a proper lower semicontinuous convex potential with `b ∈ ∂φ(a)` almost surely. See [Villani 2009, Theorem 4.1](https://doi.org/10.1007/978-3-540-71050-9) and [Villani 2003, Theorem 2.12(i)](https://doi.org/10.1090/gsm/058). |
| `SongZhangThm61` | Dimension-free Poincaré inequality for isotropic log-concave probability densities on `ℝⁿ` ([Song and Zhang, *An O(1) bound for the KLS constant*, v3](https://arxiv.org/abs/2610.01447v3), Theorem 6.1). |
| `VillaniW2Convergence` | Weak convergence plus convergence of second moments implies convergence in `W_2` (Villani 2009, Theorem 6.9). |
| `VillaniSectionInputs` | Uniqueness of the optimal plan induced by a map for a source with a density, the interpolation density and dynamic speed bounds, distributional elliptic regularity, compactness with dominated second moments and jointly measurable density selection. [Sources for the six fields](WHAT_TO_READ.md#the-remaining-fields-of-villanisectioninputs). |
| `KippMilmanInputs` | Smooth Gaussian Brenier transport regularity, uniform spectral Jacobian bounds, Monge–Ampère identity, third-derivative symmetry, and the compactly supported weighted transport identity ([Kipp and Milman, *A simple proof of the Slicing Theorem via Gaussian transport*](https://arxiv.org/abs/2611.41211), Lemma 2.2 / (2.6)–(2.9) and Appendix A.1; Caffarelli's contraction theorem). |
| `GaussianSobolevInputs` | Gaussian integration by parts, ordinary and even Poincaré inequalities (factors 1 and 1/2) and the divergence pairing estimate for matrix fields. [Sources and specialization](WHAT_TO_READ.md#gaussiansobolevinputs). |

The [claim map](CLAIM_MAP.tsv) pairs each paper result with its Lean declaration, and the [reading guide](WHAT_TO_READ.md) describes the definitions, non-vacuity witness, and proof architecture. Section 6 of the paper (the rotated-square sharpness example illustrating Theorem 1.3) and separate standalone exports of the internal lemmas (Lemmas 3.1, 4.1, 7.1, 8.1, 9.1, and 10.1, which are proved internally inside `EntropyNearCube/Proofs/`) lie outside the six compared statements.

## How to verify

Use the Lean toolchain pinned in `lean-toolchain` (v4.37.1) and the dependencies pinned in `lake-manifest.json` (Mathlib v4.37.1). With `elan` installed, run from this directory:

```sh
./scripts/check.sh
```

This builds `RegistrySolution`, prints the axioms of all six declarations via `PrintAxioms.lean` (confirming only Lean’s three standard axioms), and runs Lake Comparator against `RegistryChallenge.lean`. A successful run ends with `Your solution is okay!`. The independent check with `nanoda` 0.4.32 ran separately via Comparator on the same solution export.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE) and [THIRD_PARTY.md](THIRD_PARTY.md).
