-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Defs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff BigOperators

namespace EntropyNearCube

/-- **Textbook Input 1 (Villani 2009, Theorems 2.12 & 5.10 — Brenier–Knott–Smith–Rüschendorf).**
For any finite-second-moment probability laws `P, M` on `BlockSpace d`, there exist an optimal
quadratic coupling `π` achieving `w2SqBlock P M` and a proper lower semicontinuous convex
function `φ : BlockSpace d → EReal` such that `b ∈ ∂φ(a)` for `π`-a.e. `(a, b)`.
Used directly in Theorem 1.3 (§2). -/
def VillaniBrenier : Prop :=
  ∀ (k : ℕ) (d : Fin (k + 1) → ℕ) (P M : Measure (BlockSpace d)),
    IsProbabilityMeasure P → IsProbabilityMeasure M →
    Integrable (fun x => blockSqNorm x) P → Integrable (fun x => blockSqNorm x) M →
    ∃ (π : Measure (BlockSpace d × BlockSpace d)) (φ : BlockSpace d → EReal),
      IsProbabilityMeasure π ∧
      π.map Prod.fst = P ∧
      π.map Prod.snd = M ∧
      Integrable (fun z => blockSqNorm (z.1 - z.2)) π ∧
      (∫ z, blockSqNorm (z.1 - z.2) ∂π) = w2SqBlock P M ∧
      (∀ x, φ x ≠ ⊥) ∧
      (∃ x₀, φ x₀ ≠ ⊤) ∧
      LowerSemicontinuous φ ∧
      Convex ℝ {p : BlockSpace d × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧
      ∀ᵐ z ∂π, φ z.1 ≠ ⊤ ∧
        ∀ y : BlockSpace d, ((φ z.1).toReal + blockInner z.2 (y - z.1) : EReal) ≤ φ y

/-- **Cited Preprint Input 2 (Song & Zhang v3, arXiv:2610.01447v3, Theorem 6.1, p. 63).**
Dimension-free Poincaré inequality for isotropic log-concave probability densities on `ℝⁿ`.
Used in Theorem 1.2 (§§4–5) and the square-root lower bounds of Theorem 1.1. -/
def SongZhangThm61 : Prop :=
  ∃ C_SZ : ℝ, 0 < C_SZ ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ (f : Vec n → ℝ),
      IsotropicLogConcave f →
      ∀ (b : Vec n → ℝ), ContDiff ℝ ∞ b →
        (∃ B : ℝ, ∀ x, |b x| ≤ B ∧ eucSqNorm (gradVec b x) ≤ B) →
        (∫ x, (b x - ∫ y, b y * f y) ^ 2 * f x) ≤
          C_SZ * ∫ x, eucSqNorm (gradVec b x) * f x

/-- **Textbook Input 3a (Villani 2009, Theorem 6.9 — `W_2` convergence criterion).**
Weak convergence plus convergence of second moments implies convergence in `W_2`.
Used in both §5 (Theorem 1.2) and §10 (Theorem 1.1 shortfall approximation). -/
def VillaniW2Convergence : Prop :=
  ∀ {n : ℕ} (μ_seq : ℕ → Measure (Vec n)) (μ : Measure (Vec n)),
    (∀ m, IsProbabilityMeasure (μ_seq m) ∧ Integrable (fun x => eucSqNorm x) (μ_seq m)) →
    IsProbabilityMeasure μ → Integrable (fun x => eucSqNorm x) μ →
    (∀ (φ : BoundedContinuousFunction (Vec n) ℝ),
      Tendsto (fun m => ∫ x, φ x ∂(μ_seq m)) atTop (𝓝 (∫ x, φ x ∂μ))) →
    Tendsto (fun m => ∫ x, eucSqNorm x ∂(μ_seq m)) atTop (𝓝 (∫ x, eucSqNorm x ∂μ)) →
    Tendsto (fun m => w2Sq (μ_seq m) μ) atTop (𝓝 0)

/-- **Textbook Input 3b (Villani 2009, Ch. 5–7; Prokhorov; Gilbarg–Trudinger; Dellacherie–Meyer).**
Standard optimal-transport, elliptic-PDE, and measure-theoretic background cited in §§4–5:
(a) Brenier uniqueness (Villani Thm 2.12),
(b) McCann displacement interpolation density bound (Villani Thm 7.28),
(c) Benamou–Brenier dynamic speed bound via Hamilton–Jacobi duality (Villani Ch. 5 & 7),
(d) interior elliptic regularity for `div(e^{-V} ∇h) = 0` (Gilbarg–Trudinger / Evans),
(e) Prokhorov sequential compactness of dominated probability laws `{ν ≤ M μ₀}`,
(f) standard Borel Radon–Nikodym disintegration density for a weakly continuous curve of dominated laws. -/
structure VillaniSectionInputs : Prop where
  /-- Brenier optimal map existence and uniqueness when the source has a density (Villani Thm 2.12). -/
  brenier_map :
    ∀ {n : ℕ} (f₀ : Vec n → ℝ) (Q : Measure (Vec n)),
      (∀ x, 0 ≤ f₀ x) → Integrable f₀ volume → (∫ x, f₀ x) = 1 →
      Integrable (fun x => eucSqNorm x * f₀ x) volume →
      IsProbabilityMeasure Q → Integrable (fun x => eucSqNorm x) Q →
      ∃ T : Vec n → Vec n, Measurable T ∧
        (lawOfDensity f₀).map T = Q ∧
        Integrable (fun x => eucSqNorm (x - T x) * f₀ x) volume ∧
        (∫ x, eucSqNorm (x - T x) * f₀ x) = w2Sq (lawOfDensity f₀) Q ∧
        ∀ π : Measure (Vec n × Vec n),
          IsProbabilityMeasure π → π.map Prod.fst = lawOfDensity f₀ → π.map Prod.snd = Q →
          Integrable (fun z => eucSqNorm (z.1 - z.2)) π →
          (∫ z, eucSqNorm (z.1 - z.2) ∂π) = w2Sq (lawOfDensity f₀) Q →
          π = (lawOfDensity f₀).map (fun x => (x, T x))
  /-- McCann displacement interpolation density bound (Villani Thm 7.28, paper eq. (4.1)). -/
  mccann_interp :
    ∀ {n : ℕ} (f₀ f₁ : Vec n → ℝ) (s : ℝ),
      0 < s → s < 1 →
      (∀ x, 0 ≤ f₀ x) → Integrable f₀ volume → (∫ x, f₀ x) = 1 →
      Integrable (fun x => eucSqNorm x * f₀ x) volume →
      (∀ x, 0 ≤ f₁ x) → Integrable f₁ volume → (∫ x, f₁ x) = 1 →
      Integrable (fun x => eucSqNorm x * f₁ x) volume →
      ∃ (π : Measure (Vec n × Vec n)) (f_s : Vec n → ℝ),
        IsProbabilityMeasure π ∧
        π.map Prod.fst = lawOfDensity f₀ ∧ π.map Prod.snd = lawOfDensity f₁ ∧
        Integrable (fun z => eucSqNorm (z.1 - z.2)) π ∧
        (∫ z, eucSqNorm (z.1 - z.2) ∂π) = w2Sq (lawOfDensity f₀) (lawOfDensity f₁) ∧
        (∀ x, 0 ≤ f_s x) ∧ Integrable f_s volume ∧ (∫ x, f_s x) = 1 ∧
        π.map (fun z => (1 - s) • z.1 + s • z.2) = lawOfDensity f_s ∧
        ∀ᵐ z ∂π, f_s ((1 - s) • z.1 + s • z.2) ≤ f₀ z.1 ^ (1 - s) * f₁ z.2 ^ s
  /-- Benamou–Brenier / Otto–Villani dynamic speed bound (Villani Ch. 5–7, paper eq. (4.2)). -/
  speed_bound :
    ∀ {n : ℕ} (ν : ℝ → Measure (Vec n)) (v : ℝ → ℝ) (l b : ℝ),
      l ≤ b → ContinuousOn v (Icc l b) → (∀ t ∈ Icc l b, 0 ≤ v t) →
      (∀ t ∈ Icc l b, IsProbabilityMeasure (ν t) ∧ Integrable (fun x => eucSqNorm x) (ν t)) →
      (∀ (ψ : ℝ × Vec n → ℝ), ContDiff ℝ ∞ ψ →
        (∃ B : ℝ, ∀ t x, |ψ (t, x)| ≤ B ∧
          |deriv (fun s => ψ (s, x)) t| ≤ B ∧
          eucSqNorm (gradVec (fun y => ψ (t, y)) x) ≤ B) →
        Integrable (fun t => deriv (fun s => ∫ x, ψ (s, x) ∂(ν s)) t) (volume.restrict (Icc l b)) ∧
        (∫ x, ψ (b, x) ∂(ν b)) - (∫ x, ψ (l, x) ∂(ν l)) =
          ∫ t in l..b, deriv (fun s => ∫ x, ψ (s, x) ∂(ν s)) t ∧
        ∀ᵐ t ∂(volume.restrict (Icc l b)),
          deriv (fun s => ∫ x, ψ (s, x) ∂(ν s)) t ≤
            (∫ x, deriv (fun s => ψ (s, x)) t ∂(ν t)) +
            v t * Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂(ν t))) →
      Real.sqrt (w2Sq (ν l) (ν b)) ≤ ∫ t in l..b, v t
  /-- Interior elliptic regularity for `div(e^{-V} ∇h) = 0` (Gilbarg–Trudinger / Evans). -/
  elliptic_reg :
    ∀ {n : ℕ} (V : Vec n → ℝ) (α β : ℝ),
      SmoothStrongPotential V α β →
      ∀ (h : Vec n → ℝ), AEStronglyMeasurable h volume →
        Integrable (fun x => (h x) ^ 2 * Real.exp (-V x)) volume →
        (∀ (g : Vec n → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
          (∫ x, h x * (-(∑ i : Fin n, partialDeriv (partialDeriv g i) i x) +
            eucInner (gradVec V x) (gradVec g x)) * Real.exp (-V x)) = 0) →
        ∃ h_sm : Vec n → ℝ, ContDiff ℝ ∞ h_sm ∧
          (∀ᵐ x, h_sm x = h x) ∧
          ∀ (φ : Vec n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            (∫ x, eucInner (gradVec h_sm x) (gradVec φ x) * Real.exp (-V x)) = 0
  /-- Prokhorov sequential compactness on dominated sets `{ν ≤ M μ₀}` (Billingsley / Villani Ch. 6):
  any sequence of probability measures dominated by `M • μ₀` (where `μ₀` has finite second moment)
  admits a subsequence converging weakly and in second moment to a probability measure `ν ≤ M • μ₀`. -/
  prokhorov_dominated_compact :
    ∀ {n : ℕ} (μ₀ : Measure (Vec n)) (M : ℝ) (ν_seq : ℕ → Measure (Vec n)),
      IsProbabilityMeasure μ₀ → Integrable (fun x => eucSqNorm x) μ₀ → 1 ≤ M →
      (∀ m, IsProbabilityMeasure (ν_seq m) ∧ ν_seq m ≤ ENNReal.ofReal M • μ₀) →
      ∃ (ν : Measure (Vec n)) (sub : ℕ → ℕ),
        StrictMono sub ∧ IsProbabilityMeasure ν ∧ ν ≤ ENNReal.ofReal M • μ₀ ∧
        (∀ (φ : BoundedContinuousFunction (Vec n) ℝ),
          Tendsto (fun m => ∫ x, φ x ∂(ν_seq (sub m))) atTop (𝓝 (∫ x, φ x ∂ν))) ∧
        Tendsto (fun m => ∫ x, eucSqNorm x ∂(ν_seq (sub m))) atTop
          (𝓝 (∫ x, eucSqNorm x ∂ν))
  /-- Jointly measurable Radon–Nikodym density for a weakly continuous curve of dominated laws
  (standard Borel disintegration / Radon–Nikodym with parameter, Dellacherie–Meyer). -/
  dominated_density_disint :
    ∀ {n : ℕ} (μ₀ : Measure (Vec n)) (ν : ℝ → Measure (Vec n)) (M : ℝ → ℝ),
      IsProbabilityMeasure μ₀ →
      (∀ z ∈ Icc (-2 : ℝ) 2, IsProbabilityMeasure (ν z) ∧ ν z ≤ ENNReal.ofReal (M z) • μ₀) →
      (∀ z ∈ Icc (-2 : ℝ) 2, ∀ (φ : BoundedContinuousFunction (Vec n) ℝ),
        ContinuousWithinAt (fun w => ∫ x, φ x ∂(ν w)) (Icc (-2 : ℝ) 2) z) →
      ∃ f : ℝ → Vec n → ℝ, Measurable (Function.uncurry f) ∧
        ∀ z ∈ Icc (-2 : ℝ) 2,
          (∀ x, 0 ≤ f z x ∧ f z x ≤ M z) ∧
          ν z = μ₀.withDensity (fun x => ENNReal.ofReal (f z x))

/-- **Cited Preprint Input 4 (Kipp & Milman, arXiv:2611.41211, §2, (2.2), Lemma 2.2 / (2.6)–(2.9),
Appendix A.1; Caffarelli's contraction theorem).**
Gaussian optimal transport regularity, uniform Jacobian bounds, Monge–Ampère pushforward,
and the integrated weighted transport identity for smooth even strongly log-concave isotropic laws.
Used in §§7.1–10 (Lemma 7.1, Lemma 8.1, Lemma 9.1, Lemma 10.1, eq. (1.2)). -/
def KippMilmanInputs : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (V : Vec n → ℝ) (α α' : ℝ),
    SmoothStrongPotential V α α' →
    EvenIsotropicLogConcave (fun x => Real.exp (-V x)) →
    ∃ (T : Vec n → Vec n) (c_min c_max : ℝ),
      0 < c_min ∧ c_min ≤ c_max ∧
      ContDiff ℝ ∞ T ∧
      (∀ x, T (-x) = -T x) ∧
      (stdGaussianMeasure n).map T = lawOfDensity (fun x => Real.exp (-V x)) ∧
      -- Brenier optimality: T maximizes Gaussian correlation over couplings with μ
      (∀ (π : Measure (Vec n × Vec n)),
        IsProbabilityMeasure π →
        π.map Prod.fst = stdGaussianMeasure n →
        π.map Prod.snd = lawOfDensity (fun x => Real.exp (-V x)) →
        Integrable (fun z => eucInner z.1 z.2) π →
        (∫ z, eucInner z.1 z.2 ∂π) ≤ ∫ x, eucInner x (T x) ∂(stdGaussianMeasure n)) ∧
      -- J = DT is symmetric positive definite with uniform spectral bounds c_min I ⪯ J ⪯ c_max I
      (∀ x, (jacobianMat T x).IsHermitian ∧
        matLE (c_min • (1 : Matrix (Fin n) (Fin n) ℝ)) (jacobianMat T x) ∧
        matLE (jacobianMat T x) (c_max • (1 : Matrix (Fin n) (Fin n) ℝ))) ∧
      -- Monge-Ampère / entropy change of variables:
      -- f(T(x)) * det(J(x)) = stdGaussianDensity n x
      (∀ x, Real.exp (-V (T x)) * (jacobianMat T x).det = stdGaussianDensity n x) ∧
      -- Fully symmetric third-derivative tensor Θ_{ijk} = ∂_k J_{ij}
      (∀ x i j k,
        matPartialDeriv (jacobianMat T) k x i j = matPartialDeriv (jacobianMat T) j x i k) ∧
      -- Weak / compactly-supported Kipp-Milman transport identity (KM Lemma 2.2 / (2.6)-(2.9)):
      -- for any smooth compactly supported symmetric matrix field A,
      -- E[tr(A)] = E[tr(A J D²V(T) J)] + E[tr(A Q_KM)] + E[∑_{i,j,k,l} (∂_k A_{ij}) (J⁻¹)_{kl} (∂_l J_{ij})]
      -- where Q_KM_{ij} = tr(J⁻¹ ∂_i J J⁻¹ ∂_j J) and J⁻¹ acts on the derivative index in ∇*(J⁻¹ ∇J).
      -- (Lemma 7.1 proves ∇J ∈ L²(γ_n) and extends to bounded C¹ fields by smooth cutoff.)
      ∀ (A : Vec n → Matrix (Fin n) (Fin n) ℝ),
        (∀ i j, ContDiff ℝ ∞ (fun x => A x i j) ∧ HasCompactSupport (fun x => A x i j)) →
        (∀ x, (A x).IsHermitian) →
        (∫ x, (A x).trace ∂(stdGaussianMeasure n)) =
          (∫ x, (A x * jacobianMat T x * hessMat V (T x) * jacobianMat T x).trace
            ∂(stdGaussianMeasure n)) +
          (∫ x, ∑ i : Fin n, ∑ j : Fin n, A x i j *
            ((jacobianMat T x)⁻¹ * matPartialDeriv (jacobianMat T) i x *
             (jacobianMat T x)⁻¹ * matPartialDeriv (jacobianMat T) j x).trace
            ∂(stdGaussianMeasure n)) +
          (∫ x, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            matPartialDeriv A k x i j * (jacobianMat T x)⁻¹ k l *
              matPartialDeriv (jacobianMat T) l x i j
            ∂(stdGaussianMeasure n))

/-- **Textbook Input 5 (Standard Gaussian Sobolev / Hermite inequalities: Bogachev / Bakry–Gentil–Ledoux).**
Standard Gaussian Poincaré, even Gaussian Poincaré (factor 1/2 from Hermite degree ≥ 2),
and Gaussian integration by parts / divergence control `‖∇*D‖² ≤ ‖D‖² + ‖∇D‖²`. -/
structure GaussianSobolevInputs : Prop where
  /-- Standard Gaussian integration by parts `E[x_i g(x)] = E[∂_i g(x)]`. -/
  ibp :
    ∀ {n : ℕ} (g : Vec n → ℝ) (i : Fin n),
      ContDiff ℝ 1 g →
      Integrable (fun x => |g x| ^ 2) (stdGaussianMeasure n) →
      Integrable (fun x => eucSqNorm (gradVec g x)) (stdGaussianMeasure n) →
      (∫ x, x i * g x ∂(stdGaussianMeasure n)) =
        ∫ x, partialDeriv g i x ∂(stdGaussianMeasure n)
  /-- Standard Gaussian Poincaré inequality `Var(g) ≤ E[|∇g|²]`. -/
  poincare :
    ∀ {n : ℕ} (g : Vec n → ℝ),
      ContDiff ℝ 1 g →
      Integrable (fun x => (g x) ^ 2) (stdGaussianMeasure n) →
      Integrable (fun x => eucSqNorm (gradVec g x)) (stdGaussianMeasure n) →
      (∫ x, (g x - ∫ y, g y ∂(stdGaussianMeasure n)) ^ 2 ∂(stdGaussianMeasure n)) ≤
        ∫ x, eucSqNorm (gradVec g x) ∂(stdGaussianMeasure n)
  /-- Even Gaussian Poincaré inequality `Var(g) ≤ (1/2) E[|∇g|²]` for even `g`. -/
  even_poincare :
    ∀ {n : ℕ} (g : Vec n → ℝ),
      ContDiff ℝ 1 g → (∀ x, g (-x) = g x) →
      Integrable (fun x => (g x) ^ 2) (stdGaussianMeasure n) →
      Integrable (fun x => eucSqNorm (gradVec g x)) (stdGaussianMeasure n) →
      (∫ x, (g x - ∫ y, g y ∂(stdGaussianMeasure n)) ^ 2 ∂(stdGaussianMeasure n)) ≤
        (1 / 2) * ∫ x, eucSqNorm (gradVec g x) ∂(stdGaussianMeasure n)
  /-- Gaussian divergence bound for a matrix field `D : Vec n → Mat_n` paired with `∇W`:
  `|E[tr(Dᵀ ∇W)]| ≤ √(‖D‖² + ‖∇D‖²) · ‖W‖` (Hermite truncation / Gaussian IBP, §10). -/
  divergence_pairing :
    ∀ {n : ℕ} (D : Vec n → Matrix (Fin n) (Fin n) ℝ) (W : Vec n → Vec n),
      (∀ i j, ContDiff ℝ 1 (fun x => D x i j)) → ContDiff ℝ 1 W →
      Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n, (D x i j) ^ 2) (stdGaussianMeasure n) →
      Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (matPartialDeriv D k x i j) ^ 2) (stdGaussianMeasure n) →
      Integrable (fun x => eucSqNorm (W x)) (stdGaussianMeasure n) →
      Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n,
        (partialDeriv (fun y => W y i) j x) ^ 2) (stdGaussianMeasure n) →
      |∫ x, ∑ i : Fin n, ∑ j : Fin n, D x i j * partialDeriv (fun y => W y i) j x
          ∂(stdGaussianMeasure n)| ≤
        Real.sqrt ((∫ x, ∑ i : Fin n, ∑ j : Fin n, (D x i j) ^ 2 ∂(stdGaussianMeasure n)) +
          (∫ x, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (matPartialDeriv D k x i j) ^ 2 ∂(stdGaussianMeasure n))) *
        Real.sqrt (∫ x, eucSqNorm (W x) ∂(stdGaussianMeasure n))

end EntropyNearCube
