-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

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

/-- Quadratic form comparison `A ⪯ B`, the Loewner order when both matrices are symmetric.
`vᵀ A v ≤ vᵀ B v` for all `v ∈ Vec n`. -/
def matLE {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ v : Vec n, ∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j ≤
    ∑ i : Fin n, ∑ j : Fin n, v i * B i j * v j

/-- Measure with density `ENNReal.ofReal ∘ f`. A nonnegative integrable `f` of mass one gives a probability law. -/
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

end EntropyNearCube
