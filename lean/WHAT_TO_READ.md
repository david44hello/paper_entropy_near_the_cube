# Reading the proofs

Theorem numbers follow version 1 of *Even Isotropic Log-Concave Laws Near the Cube Have Nearly the Cube's Entropy per Dimension, with Sharp Exponents* by Dave Goel ([doi:10.5281/zenodo.25670097](https://doi.org/10.5281/zenodo.25670097)). Start with [the standalone comparison statements](RegistryChallenge.lean) or [the statement assembly file](EntropyNearCube/Paper/Statements.lean). The [claim map](CLAIM_MAP.tsv) pairs each paper claim with its Lean declaration.

The comments above the compared theorems identify their numbers in the paper. The hypotheses are in the statements and their definitions. Other library comments, including file introductions, are short descriptions and may omit hypotheses. What is proved is the Lean statement below the comment.

## Definitions, non-vacuity, and scope

All core mathematical definitions live in [Defs.lean](EntropyNearCube/Defs.lean) and are inlined identically in [RegistryChallenge.lean](RegistryChallenge.lean):

* `Vec n := Fin n → ℝ` with explicit Euclidean inner product `eucInner` and squared Euclidean norm `eucSqNorm`.
* `LogConcaveDensity f` requires pointwise nonnegativity, Lebesgue integrability, total mass `1`, and pointwise log-concavity `f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)` for `0 < t < 1`. This avoids null-set pathologies and guarantees continuity of `marginalDensity f i` at `0` as well as `densitySup p = ‖p‖_∞`.
* `IsotropicLogConcave f` extends `LogConcaveDensity f` with zero coordinate means and identity covariance matrix; `EvenIsotropicLogConcave f` adds `f (-x) = f x`.
* [Witnesses.lean](EntropyNearCube/Witnesses.lean) proves `uniformCubeDensity 1` satisfies `EvenIsotropicLogConcave` with `avgFourthGap = 0`, `avgZeroDeficit = 0`, and `diffEntropy = (1/2) * Real.log 12`, confirming non-vacuity of the core classes.
* `w2Sq` and `w2SqBlock` define squared quadratic Wasserstein distance as the infimum of expected squared Euclidean displacement over finite-second-moment couplings.

Two compared declarations (`theorem_1_1_upper` and `theorem_1_1_optimality`) are completely unconditional. The other four (`theorem_1_3`, `theorem_1_2`, `theorem_1_1_shortfall`, and `theorem_1_1`) take explicit `Prop`-valued literature hypotheses defined in [Inputs.lean](EntropyNearCube/Inputs.lean):

1. `VillaniBrenier` (Villani 2009, Theorems 2.12 and 5.10): optimal quadratic coupling with proper lower semicontinuous convex Brenier potential on `BlockSpace d`. Used in `theorem_1_3`, `theorem_1_2`, and `theorem_1_1`.
2. `SongZhangThm61` (Song and Zhang, arXiv:2610.01447v3, Theorem 6.1): dimension-free Poincaré inequality for isotropic log-concave densities on `ℝⁿ`. Used in `theorem_1_2` and `theorem_1_1`.
3. `VillaniW2Convergence` (Villani 2009, Theorem 6.9): weak convergence plus second-moment convergence implies `W_2` convergence. Used in `theorem_1_2`, `theorem_1_1_shortfall`, and `theorem_1_1`.
4. `VillaniSectionInputs`: Brenier map uniqueness (Villani Thm. 2.12), McCann displacement interpolation density bound (Villani Thm. 7.28), Benamou–Brenier dynamic speed bound (Villani Ch. 5 and 7), interior elliptic regularity for `div(e^{-V} ∇h) = 0`, Prokhorov sequential compactness on dominated sets, and measurable Radon–Nikodym disintegration density for weakly continuous dominated curves. Used in `theorem_1_2` and `theorem_1_1`.
5. `KippMilmanInputs` (Kipp and Milman, arXiv:2611.41211, Lemma 2.2 / (2.6)–(2.9) and Appendix A.1; Caffarelli's contraction theorem): smooth Gaussian optimal transport map `T` with uniform spectral bounds on `J = DT`, Monge–Ampère pushforward identity, symmetry of third derivatives, and the compactly supported weighted transport identity. Used in `theorem_1_1_shortfall` and `theorem_1_1`.
6. `GaussianSobolevInputs`: standard Gaussian integration by parts, Gaussian Poincaré inequality, even Gaussian Poincaré inequality (factor `1/2`), and Gaussian divergence pairing bound. Used in `theorem_1_1_shortfall` and `theorem_1_1`.

## Proof organization

All proof files live under `EntropyNearCube/Proofs/`:

* `Common.lean`: shared measure-theoretic, Euclidean, moment, and log-concave helpers (importing `Witnesses.lean`).
* `Optimality.lean` (Section 11): constructs the one-dimensional uniform-plus-exponential family `f_t(y) = exp(-(|y|-1)_+/t)/(2(1+t))`, whitens to variance `1`, takes independent `n`-fold products, and proves `theorem_1_1_optimality` (sharpness of `1/3` for `q` and `1/2` for `ε` and `η` in every dimension `n ≥ 1`).
* `ProdReplacement.lean` (Section 2): proves `theorem_1_3` via the Brenier resolvent `J = (I + ∂φ)⁻¹`, smoothed convex conjugate `f`, Efron–Stein / subset-orthogonal decomposition `h_i`, Bessel's inequality, and quadratic Taylor bounds, giving the constant `289 = 17²`.
* `ScalarMarginal.lean` (Section 3): proves the scalar variance-deficit identity, fourth-moment comparison `d(Z) ≤ C(E[Z⁴] - 9/5)` (Lemma 3.1), and marginal exponential tails.
* `EntropyUpper.lean` (Section 7, upper bounds): proves `theorem_1_1_upper` unconditionally from scalar marginals, tail bounds, and the cube-entropy comparison without any external inputs.
* `SectionTransportVelocity.lean` and `SectionTransport.lean` (Sections 4–5): prove the horizontal-section velocity bound (Lemma 4.1), interior and tail slice transport bounds, constrained optimal transport with midpoint halving, vertical quantile redistribution, horizontal Poincaré transport, shear removal, and Gaussian smoothing/whitening approximation to establish `theorem_1_2`.
* `GaussianGap.lean` (Section 8): proves the scalar/spectral entropy-gap comparison (Lemma 8.1) on the Gaussian source space.
* `Kinetic.lean` (Section 7.1): builds radial smooth cutoffs, spectral functional calculus, divided-difference algebra, and polynomial matrix calculus to extend the compactly supported Kipp–Milman identity to bounded `C¹` fields and prove the kinetic energy and tail fourth-moment bounds (Lemma 7.1).
* `TwoTestsScalar.lean` and `TwoTests.lean` (Section 9): prove the scalar calculus estimates and the two matrix tests of the transport equation (Lemma 9.1).
* `Shortfall.lean` (Section 10): proves the small-rank mean bound (Lemma 10.1), closes the energy loop via even Gaussian Poincaré and divergence pairing, passes from smooth strongly log-concave laws to general even isotropic log-concave laws, proves `theorem_1_1_shortfall`, and assembles `theorem_1_1`.

## Verification

Lean 4.37.1 compiled the library against Mathlib 4.37.1. Lake Comparator verified all six declarations in `RegistrySolution` against `RegistryChallenge.lean` using Lean's default kernel. An independent Comparator run with `nanoda` 0.4.32 verified the same solution export with only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) permitted. The script [scripts/check.sh](scripts/check.sh) runs the build, axiom report, and standard Comparator check.

Copyright (C) Dave Goel 2026–now. See [LICENSE](../LICENSE).
