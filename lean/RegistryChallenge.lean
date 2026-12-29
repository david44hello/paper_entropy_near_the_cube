-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff BigOperators

namespace EntropyNearCube

/-- Ambient `n`-dimensional Euclidean coordinate space `ℝⁿ`.
All Euclidean norms and inner products below use `eucInner` and `eucSqNorm` explicitly. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Standard Euclidean inner product on `Vec n`. -/
def eucInner {n : ℕ} (x y : Vec n) : ℝ := ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm `|x|² = ∑ i, (x i)²` on `Vec n`. -/
def eucSqNorm {n : ℕ} (x : Vec n) : ℝ := ∑ i : Fin n, (x i) ^ 2

/-- Standard basis vector `e_i` in `Vec n`. -/
def stdBasis {n : ℕ} (i : Fin n) : Vec n := Pi.single i 1

/-- Partial derivative `∂_i g(x)` along coordinate `i` on `Vec n`. -/
def partialDeriv {n : ℕ} (g : Vec n → ℝ) (i : Fin n) (x : Vec n) : ℝ :=
  fderiv ℝ g x (stdBasis i)

/-- Coordinate gradient `∇g(x) ∈ Vec n` of a real-valued function on `Vec n`. -/
def gradVec {n : ℕ} (g : Vec n → ℝ) (x : Vec n) : Vec n :=
  fun i => partialDeriv g i x

/-- Hessian matrix `D²g(x)` of a real-valued function on `Vec n`. -/
def hessMat {n : ℕ} (g : Vec n → ℝ) (x : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => partialDeriv (partialDeriv g i) j x

/-- Jacobian matrix `DT(x)` of a map `T : Vec n → Vec n`, entry `(i, j) = ∂_j T_i(x)`. -/
def jacobianMat {n : ℕ} (T : Vec n → Vec n) (x : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => partialDeriv (fun y => T y i) j x

/-- Coordinatewise partial derivative `∂_k A(x)` of a matrix field `A : Vec n → Matrix (Fin n) (Fin n) ℝ`. -/
def matPartialDeriv {n : ℕ} (A : Vec n → Matrix (Fin n) (Fin n) ℝ) (k : Fin n) (x : Vec n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => partialDeriv (fun y => A y i j) k x

/-- Loewner positive semidefinite order `A ⪯ B` on `n × n` real matrices:
`vᵀ A v ≤ vᵀ B v` for all `v ∈ Vec n`. -/
def matLE {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ v : Vec n, ∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j ≤
    ∑ i : Fin n, ∑ j : Fin n, v i * B i j * v j

/-- Probability law on `Vec n` with Lebesgue density `f`. -/
def lawOfDensity {n : ℕ} (f : Vec n → ℝ) : Measure (Vec n) :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

/-- Differential entropy `h(f) = -∫ f(x) log f(x) dx` in nats (with `0 * log 0 = 0`). -/
def diffEntropy {n : ℕ} (f : Vec n → ℝ) : ℝ :=
  -(∫ x, f x * Real.log (f x))

/-- Uniform probability density on `[-√3, √3]` (mean 0, variance 1). -/
def uniformIntervalDensity (t : ℝ) : ℝ :=
  if |t| ≤ Real.sqrt 3 then 1 / (2 * Real.sqrt 3) else 0

/-- Uniform probability law `U` on `[-√3, √3]`. -/
def uniformIntervalMeasure : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (uniformIntervalDensity t))

/-- Uniform probability density on the variance-one cube `[-√3, √3]ⁿ`. -/
def uniformCubeDensity (n : ℕ) (x : Vec n) : ℝ :=
  ∏ i : Fin n, uniformIntervalDensity (x i)

/-- Uniform probability law `U_n = U^{⊗ n}` on `[-√3, √3]ⁿ`. -/
def uniformCubeMeasure (n : ℕ) : Measure (Vec n) :=
  Measure.pi (fun _ : Fin n => uniformIntervalMeasure)

/-- Standard Gaussian density on `Vec n`: `(2π)^{-n/2} exp(-|x|² / 2)`. -/
def stdGaussianDensity (n : ℕ) (x : Vec n) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-eucSqNorm x / 2)

/-- Standard Gaussian probability measure `γ_n` on `Vec n`. -/
def stdGaussianMeasure (n : ℕ) : Measure (Vec n) :=
  lawOfDensity (stdGaussianDensity n)

/-- Squared quadratic Wasserstein distance `W_2²(P, Q) = inf E[sqDist(A, B)]`
over couplings `π` of `P` and `Q` with integrable `sqDist`. -/
def w2SqWith {X : Type*} [MeasurableSpace X] (sqDist : X → X → ℝ)
    (P Q : Measure X) : ℝ :=
  sInf { c : ℝ | ∃ π : Measure (X × X),
    IsProbabilityMeasure π ∧
    π.map Prod.fst = P ∧
    π.map Prod.snd = Q ∧
    Integrable (fun z : X × X => sqDist z.1 z.2) π ∧
    c = ∫ z, sqDist z.1 z.2 ∂π }

/-- Squared Euclidean 2-Wasserstein distance `W_2²(P, Q)` on `Vec n`. -/
def w2Sq {n : ℕ} (P Q : Measure (Vec n)) : ℝ :=
  w2SqWith (fun x y => eucSqNorm (x - y)) P Q

/-- A log-concave probability density `f : Vec n → ℝ` (equivalently `f = exp(-V)` with
`V : ℝⁿ → (-∞, +∞]` convex). -/
structure LogConcaveDensity {n : ℕ} (f : Vec n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f volume
  mass : (∫ x, f x) = 1
  logConcave : ∀ x y : Vec n, ∀ t : ℝ, 0 < t → t < 1 →
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)

/-- An isotropic (mean zero, identity covariance) log-concave probability density on `Vec n`. -/
structure IsotropicLogConcave {n : ℕ} (f : Vec n → ℝ) : Prop extends LogConcaveDensity f where
  mean_zero : ∀ i : Fin n, (∫ x, x i * f x) = 0
  cov_eq_id : ∀ i j : Fin n, (∫ x, x i * x j * f x) = if i = j then 1 else 0

/-- An even isotropic log-concave probability density on `Vec n`. -/
structure EvenIsotropicLogConcave {n : ℕ} (f : Vec n → ℝ) : Prop extends IsotropicLogConcave f where
  even : ∀ x : Vec n, f (-x) = f x

/-- Insert scalar `t` at coordinate `i` into a vector of the remaining `n - 1` coordinates. -/
def insertCoord {n : ℕ} (i : Fin n) (t : ℝ) (y : {j : Fin n // j ≠ i} → ℝ) : Vec n :=
  fun j => if h : j = i then t else y ⟨j, h⟩

/-- Canonical `i`-th coordinate marginal density `p_i(t) = ∫_{ℝ^{n-1}} f(insertCoord i t y) dy`. -/
def marginalDensity {n : ℕ} (f : Vec n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  ∫ y : {j : Fin n // j ≠ i} → ℝ, f (insertCoord i t y)

/-- Pointwise supremum `‖p‖_∞ = sup_t p(t)` of a real density `p` (equals `essSup` for
log-concave densities). -/
def densitySup (p : ℝ → ℝ) : ℝ := sSup (Set.range p)

/-- Scalar density-peak deficit `d(Z) = 1 - 1 / (12 ‖p‖_∞²)` from (1.3). -/
def scalarDeficit (p : ℝ → ℝ) : ℝ := 1 - 1 / (12 * (densitySup p) ^ 2)

/-- Fourth-moment gap `E[X_i⁴] - 9/5` of coordinate `i`. -/
def fourthGap {n : ℕ} (f : Vec n → ℝ) (i : Fin n) : ℝ :=
  (∫ x, (x i) ^ 4 * f x) - 9 / 5

/-- Average fourth-moment gap `ε = (1/n) ∑_i (E[X_i⁴] - 9/5)`. -/
def avgFourthGap {n : ℕ} (f : Vec n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, fourthGap f i

/-- Average zero-density deficit `η = (1/n) ∑_i (1 - 1 / (12 p_i(0)²))`. -/
def avgZeroDeficit {n : ℕ} (f : Vec n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (1 - 1 / (12 * (marginalDensity f i 0) ^ 2))

/-- Shortfall rate function `q^{2/3} log^{3/2}(e + 1/q)` for `q > 0`, and `0` at `q = 0`. -/
def shortfallRate (q : ℝ) : ℝ :=
  if q = 0 then 0 else q ^ ((2 : ℝ) / 3) * (Real.log (Real.exp 1 + 1 / q)) ^ ((3 : ℝ) / 2)

/-- Split projection onto the first `n` coordinates of `Vec (n + k)`. -/
def splitLeft {n k : ℕ} (x : Vec (n + k)) : Vec n :=
  fun i => x (Fin.castAdd k i)

/-- Split projection onto the last `k` coordinates of `Vec (n + k)`. -/
def splitRight {n k : ℕ} (x : Vec (n + k)) : Vec k :=
  fun j => x (Fin.natAdd n j)

/-- Concatenate `x : Vec n` and `z : Vec k` into `Vec (n + k)`. -/
def joinVec {n k : ℕ} (x : Vec n) (z : Vec k) : Vec (n + k) :=
  Fin.append x z

/-- Target product law `Law(X) ⊗ U^{⊗ k}` on `Vec (n + k)` for Theorem 1.2. -/
def splitTargetLaw {n k : ℕ} (μ : Measure (Vec (n + k))) : Measure (Vec (n + k)) :=
  ((μ.map splitLeft).prod (uniformCubeMeasure k)).map (fun z => joinVec z.1 z.2)

/-- Orthogonal sum `E_0 ⊕ E_1 ⊕ ⋯ ⊕ E_k` of finite-dimensional Euclidean spaces
`E_j = ℝ^{d j}` (`d 0` may be `0`) for Theorem 1.3. -/
abbrev BlockSpace {k : ℕ} (d : Fin (k + 1) → ℕ) :=
  (j : Fin (k + 1)) → Vec (d j)

/-- Euclidean inner product on `BlockSpace d`. -/
def blockInner {k : ℕ} {d : Fin (k + 1) → ℕ} (x y : BlockSpace d) : ℝ :=
  ∑ j : Fin (k + 1), eucInner (x j) (y j)

/-- Squared Euclidean norm `∑_{j=0}^k |x_j|²` on `BlockSpace d`. -/
def blockSqNorm {k : ℕ} {d : Fin (k + 1) → ℕ} (x : BlockSpace d) : ℝ :=
  ∑ j : Fin (k + 1), eucSqNorm (x j)

/-- Squared Euclidean 2-Wasserstein distance `W_2²(P, Q)` on `BlockSpace d`. -/
def w2SqBlock {k : ℕ} {d : Fin (k + 1) → ℕ}
    (P Q : Measure (BlockSpace d)) : ℝ :=
  w2SqWith (fun x y => blockSqNorm (x - y)) P Q

/-- Marginal of `P` on block `j` (`j = 0` gives `P_0`). -/
def blockMargin {k : ℕ} {d : Fin (k + 1) → ℕ}
    (P : Measure (BlockSpace d)) (j : Fin (k + 1)) : Measure (Vec (d j)) :=
  P.map (fun x => x j)

/-- Product target law `M = P_0 ⊗ ⨂_{i=1}^k M_i` on `BlockSpace d`. -/
def targetProdLaw {k : ℕ} {d : Fin (k + 1) → ℕ}
    (P : Measure (BlockSpace d)) (M_fac : (i : Fin k) → Measure (Vec (d i.succ))) :
    Measure (BlockSpace d) :=
  Measure.pi (Fin.cons (blockMargin P 0) M_fac)

/-- One-block replacement law `R_i P = P_{-i} ⊗ M_i` on `BlockSpace d`,
retaining all blocks other than `i.succ` jointly with law `P_{-i}` and replacing
block `i.succ` by an independent draw from `M_i`. -/
def replaceBlockLaw {k : ℕ} {d : Fin (k + 1) → ℕ}
    (P : Measure (BlockSpace d)) (M_fac : (i : Fin k) → Measure (Vec (d i.succ)))
    (i : Fin k) : Measure (BlockSpace d) :=
  (P.prod (M_fac i)).map (fun z => Function.update z.1 i.succ z.2)

/-- Smooth strongly log-concave potential `V : Vec n → ℝ` with two-sided Hessian bounds
`0 < α I ⪯ D²V(x) ⪯ β I` everywhere. -/
structure SmoothStrongPotential {n : ℕ} (V : Vec n → ℝ) (α β : ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_le_beta : α ≤ β
  smooth : ContDiff ℝ ∞ V
  hess_lower : ∀ x, matLE (α • (1 : Matrix (Fin n) (Fin n) ℝ)) (hessMat V x)
  hess_upper : ∀ x, matLE (hessMat V x) (β • (1 : Matrix (Fin n) (Fin n) ℝ))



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

namespace EntropyNearCube.Paper

theorem theorem_1_3
    (hBrenier : VillaniBrenier)
    {k : ℕ} (hk : 1 ≤ k) (d : Fin (k + 1) → ℕ)
    (P : Measure (BlockSpace d))
    (M_fac : (i : Fin k) → Measure (Vec (d i.succ)))
    (hP : IsProbabilityMeasure P)
    (hP2 : Integrable (fun x => blockSqNorm x) P)
    (hM : ∀ i, IsProbabilityMeasure (M_fac i))
    (hM2 : ∀ i, Integrable (fun y => eucSqNorm y) (M_fac i)) :
    w2SqBlock P (targetProdLaw P M_fac) ≤
      289 * ∑ i : Fin k, w2SqBlock P (replaceBlockLaw P M_fac i) := by
  sorry

theorem theorem_1_2
    (hBrenier : VillaniBrenier)
    (hSZ : SongZhangThm61)
    (hW2Conv : VillaniW2Convergence)
    (hVillani : VillaniSectionInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n k : ℕ) (hk : 1 ≤ k) (f : Vec (n + k) → ℝ),
        IsotropicLogConcave f →
        w2Sq (lawOfDensity f) (splitTargetLaw (lawOfDensity f)) ≤
          C * ∑ i : Fin k, scalarDeficit (marginalDensity f (Fin.natAdd n i)) ∧
        ((∀ i : Fin k, ∀ t : ℝ,
            marginalDensity f (Fin.natAdd n i) (-t) =
              marginalDensity f (Fin.natAdd n i) t) →
          w2Sq (lawOfDensity f) (splitTargetLaw (lawOfDensity f)) ≤
            C * ∑ i : Fin k, fourthGap f (Fin.natAdd n i)) := by
  sorry

theorem theorem_1_1_upper :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (f : Vec n → ℝ),
        EvenIsotropicLogConcave f →
        0 ≤ avgFourthGap f ∧
        0 ≤ avgZeroDeficit f ∧
        diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12 ≤
          C * (w2Sq (lawOfDensity f) (uniformCubeMeasure n) / (n : ℝ)) ^ ((1 : ℝ) / 3) ∧
        diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12 ≤
          C * Real.sqrt (avgZeroDeficit f) ∧
        diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12 ≤
          C * Real.sqrt (avgFourthGap f) := by
  sorry

theorem theorem_1_1_optimality :
    ∀ (n : ℕ) (hn : 1 ≤ n),
      (∀ (α C : ℝ), (1 : ℝ) / 3 < α → 0 < C →
        ∃ f : Vec n → ℝ, EvenIsotropicLogConcave f ∧
          0 < diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12 ∧
          C * (w2Sq (lawOfDensity f) (uniformCubeMeasure n) / (n : ℝ)) ^ α <
            |diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12|) ∧
      (∀ (β C : ℝ), (1 : ℝ) / 2 < β → 0 < C →
        ∃ f : Vec n → ℝ, EvenIsotropicLogConcave f ∧
          0 < diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12 ∧
          C * (avgFourthGap f) ^ β <
            |diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12| ∧
          C * (avgZeroDeficit f) ^ β <
            |diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12|) := by
  sorry

theorem theorem_1_1_shortfall
    (hKM : KippMilmanInputs)
    (hGauss : GaussianSobolevInputs)
    (hW2Conv : VillaniW2Convergence) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (f : Vec n → ℝ),
        EvenIsotropicLogConcave f →
        (1 / 2) * Real.log 12 - diffEntropy f / (n : ℝ) ≤
          C * shortfallRate (w2Sq (lawOfDensity f) (uniformCubeMeasure n) / (n : ℝ)) := by
  sorry

theorem theorem_1_1
    (hBrenier : VillaniBrenier)
    (hSZ : SongZhangThm61)
    (hW2Conv : VillaniW2Convergence)
    (hVillani : VillaniSectionInputs)
    (hKM : KippMilmanInputs)
    (hGauss : GaussianSobolevInputs) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ) (hn : 1 ≤ n) (f : Vec n → ℝ),
        EvenIsotropicLogConcave f →
        let q := w2Sq (lawOfDensity f) (uniformCubeMeasure n) / (n : ℝ)
        0 ≤ avgFourthGap f ∧
        0 ≤ avgZeroDeficit f ∧
        |diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12| ≤
          C * min (q ^ ((1 : ℝ) / 3)) (Real.sqrt (avgFourthGap f)) ∧
        |diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12| ≤
          C * min (q ^ ((1 : ℝ) / 3)) (Real.sqrt (avgZeroDeficit f)) ∧
        (1 / 2) * Real.log 12 - diffEntropy f / (n : ℝ) ≤ C * shortfallRate q) ∧
      (∀ (n : ℕ) (hn : 1 ≤ n),
        (∀ (α C' : ℝ), (1 : ℝ) / 3 < α → 0 < C' →
          ∃ f : Vec n → ℝ, EvenIsotropicLogConcave f ∧
            0 < diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12 ∧
            C' * (w2Sq (lawOfDensity f) (uniformCubeMeasure n) / (n : ℝ)) ^ α <
              |diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12|) ∧
        (∀ (β C' : ℝ), (1 : ℝ) / 2 < β → 0 < C' →
          ∃ f : Vec n → ℝ, EvenIsotropicLogConcave f ∧
            0 < diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12 ∧
            C' * (avgFourthGap f) ^ β <
              |diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12| ∧
            C' * (avgZeroDeficit f) ^ β <
              |diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12|)) := by
  sorry

end EntropyNearCube.Paper
