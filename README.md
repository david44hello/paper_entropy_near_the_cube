# Even Isotropic Log-Concave Laws Near the Cube Have Nearly the Cube's Entropy per Dimension, with Sharp Exponents

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/MRLLQ.PVPNL  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25744081  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25670096

## Abstract

Let X be a random vector in ℝⁿ with an even log-concave law μ and covariance matrix I, and let U_n be the uniform law on the cube [−√3, √3]ⁿ, which has covariance matrix I as well. The entropy form of the sharp slicing conjecture for symmetric convex bodies states that the differential entropy h(μ) is never below h(U_n) = (n/2) log 12. We do not prove this conjecture. We prove that laws close to the cube have entropy close to that of the cube, with sharp exponents and with an absolute constant C in every dimension: |h(μ)/n − (1/2) log 12| ≤ C min{ (W₂²(μ, U_n)/n)^(1/3), ((1/n) ∑_{i=1}^n E[X_i⁴] − 9/5)^(1/2) }. Here W₂ is the quadratic Wasserstein distance, and 9/5 is the fourth moment of each coordinate of the cube. Both exponents are optimal already in dimension one, where our examples have larger entropy than the uniform law. A possible entropy shortfall h(μ) < h(U_n) obeys a stronger bound, in which the transport exponent 1/3 improves to 2/3 up to a logarithmic factor. In the fourth moment bound, the lower estimate for h(μ) rests on a second theorem, which does not need evenness. If k coordinates of an isotropic log-concave random vector have nearly uniform marginal densities p_i, then its law is close to the product of the law of the other coordinates and k uniform laws on [−√3, √3]. The squared transport cost is at most an absolute constant times the sum of the deficits 1 − 1/(12 ‖p_i‖_∞²). A third theorem holds for all laws with finite second moments on a product of Euclidean spaces. The squared Wasserstein distance to a product law is at most 289 times the sum of the squared distances to the laws obtained by replacing one block at a time by an independent draw from its target marginal.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_entropy_near_the_cube/tree/main/lean

The Lean 4 (`v4.37.1`, Mathlib `v4.37.1`) formalization in `lean/` proves all three numbered main theorems (`Theorem 1.1`, `Theorem 1.2`, and `Theorem 1.3`) across `6` compared declarations checked with Lean 4, `lake comparator` against `RegistryChallenge.lean`, and `nanoda` (`0.4.32`). Two statements (`theorem_1_1_upper` and `theorem_1_1_optimality`) are proved unconditionally. The remaining four (`theorem_1_3`, `theorem_1_2`, `theorem_1_1_shortfall`, and `theorem_1_1`) are proved given six cited results from the literature passed as explicit theorem hypotheses (`VillaniBrenier`, `SongZhangThm61` [Song and Zhang's KLS bound], `VillaniW2Convergence`, `VillaniSectionInputs`, `KippMilmanInputs`, and `GaussianSobolevInputs`); these external inputs are not proved in this repository. There are no custom Lean axioms. See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, hypotheses, and verification instructions.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_entropy_near_the_cube/

## Contents

- `paper/entropy_near_the_cube_v2.pdf`: the paper (v2, 17 pages).
- `paper/entropy_near_the_cube_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_entropy_near_the_cube/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_entropy_near_the_cube/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 23:25:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981756** (`2026-12-26 23:49:34 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_entropy_near_the_cube/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_entropy_near_the_cube/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 07:35:48 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982127** (`2026-12-29 07:43:17 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_entropy_near_the_cube/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_entropy_near_the_cube/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (39 files: Lean 4 formalization) | RFC 3161 (DigiCert): `2026-12-29 07:14:54 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 07:14 UTC`)
- **`lean_v1.02`** — [`timestamps/lean_v1.02/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_entropy_near_the_cube/blob/main/timestamps/lean_v1.02/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1.02/SHA256SUMS.txt`](https://github.com/david44hello/paper_entropy_near_the_cube/blob/main/timestamps/lean_v1.02/SHA256SUMS.txt) (39 files: Lean 4 formalization) | RFC 3161 (DigiCert): `2026-12-29 08:53:18 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 08:53 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
