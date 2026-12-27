# Even Isotropic Log-Concave Laws Near the Cube Have Nearly the Cube's Entropy per Dimension, with Sharp Exponents

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/MRLLQ.PVPNL  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25670097  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25670096

## Abstract

Let X be a random vector in ℝⁿ with an even log-concave law μ and covariance matrix I, and let U_n be the uniform law on the cube [−√3, √3]ⁿ, which has covariance matrix I as well. The entropy form of the sharp slicing conjecture for symmetric convex bodies states that the differential entropy h(μ) is never below h(U_n) = (n/2) log 12. We do not prove this conjecture. We prove that laws close to the cube have entropy close to that of the cube, with sharp exponents and with an absolute constant C in every dimension: |h(μ)/n − (1/2) log 12| ≤ C min{ (W₂²(μ, U_n)/n)^(1/3), ((1/n) ∑_{i=1}^n E[X_i⁴] − 9/5)^(1/2) }. Here W₂ is the quadratic Wasserstein distance, and 9/5 is the fourth moment of each coordinate of the cube. Both exponents are optimal already in dimension one, where our examples have larger entropy than the uniform law. A possible entropy shortfall h(μ) < h(U_n) obeys a stronger bound, in which the transport exponent 1/3 improves to 2/3 up to a logarithmic factor. In the fourth moment bound, the lower estimate for h(μ) rests on a second theorem, which does not need evenness. If k coordinates of an isotropic log-concave random vector have nearly uniform marginal densities p_i, then its law is close to the product of the law of the other coordinates and k uniform laws on [−√3, √3]. The squared transport cost is at most an absolute constant times the sum of the deficits 1 − 1/(12 ‖p_i‖_∞²). A third theorem holds for all laws with finite second moments on a product of Euclidean spaces. The squared Wasserstein distance to a product law is at most 289 times the sum of the squared distances to the laws obtained by replacing one block at a time by an independent draw from its target marginal.

## Contents

- `paper/entropy_near_the_cube_v1.pdf`: the paper (v1, 17 pages).
- `paper/entropy_near_the_cube_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 23:25:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981756** (`2026-12-26 23:49:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
