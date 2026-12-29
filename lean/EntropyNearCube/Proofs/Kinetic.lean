-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Defs
public import EntropyNearCube.Inputs
public import EntropyNearCube.Proofs.Common
public import EntropyNearCube.Proofs.GaussianGap

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff BigOperators

namespace EntropyNearCube.Proofs

/-- Scalar map `j(s) = c₀ exp(-s)`. -/
def jFun (s : ℝ) : ℝ := c0Const * Real.exp (-s)

/-- Diagonal matrix `Q(x) = diag(x_i² / 2)` on `Vec n`. -/
def QMat (n : ℕ) (x : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => (x i) ^ 2 / 2

/-- Reference cube transport Jacobian `J₀(x) = diag(j(x_i² / 2))`. -/
def J0Mat (n : ℕ) (x : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => jFun ((x i) ^ 2 / 2)

/-- Spectral functional calculus `φ(A)` for a symmetric real matrix `A`:
uses the real spectral decomposition `A = U diag(λ) Uᵀ`. -/
def symMatFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (φ : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  hA.eigenvectorUnitary.val * (Matrix.diagonal (fun i => φ (hA.eigenvalues i))) *
    (Matrix.transpose hA.eigenvectorUnitary.val)

/-- Apply `y ↦ log c₀ - Real.log y` to the eigenvalues. For positive definite `J(x)` this gives `(log c₀) I - log J(x)`. -/
def SMat {n : ℕ} (J : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hJ : ∀ x, (J x).IsHermitian) (x : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  symMatFun (J x) (hJ x) (fun y => Real.log c0Const - Real.log y)

/-- Normalized Frobenius squared norm `‖A‖₂² = (1/n) E[tr(Aᵀ A)]` of a random matrix field. -/
def matL2Sq {n : ℕ} (A : Vec n → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∫ x, ∑ i : Fin n, ∑ j : Fin n, (A x i j) ^ 2 ∂(stdGaussianMeasure n)

/-- Normalized gradient Frobenius squared norm `‖∇A‖₂² = (1/n) E[∑_{i,j,k} (∂_k A_{ij})²]`. -/
def matGradL2Sq {n : ℕ} (A : Vec n → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∫ x, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    (matPartialDeriv A k x i j) ^ 2 ∂(stdGaussianMeasure n)

/-- `symMatFun A hA φ` is always Hermitian (symmetric for real matrices). -/
theorem symMatFun_isHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (φ : ℝ → ℝ) : (symMatFun A hA φ).IsHermitian := by
  unfold symMatFun Matrix.IsHermitian
  simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]

/-- `SMat J hJ x` is symmetric at every `x`. -/
theorem SMat_isHermitian {n : ℕ} (J : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hJ : ∀ x, (J x).IsHermitian) (x : Vec n) : (SMat J hJ x).IsHermitian :=
  symMatFun_isHermitian (J x) (hJ x) _

/-- Bundled Kipp–Milman transport map properties extracted from `KippMilmanInputs`
so that `divided_difference_energy_bound`, `lemma_7_1`, `lemma_9_1`, and `lemma_10_1`
all act on the same optimal transport map `T`. -/
structure KippMilmanTransport {n : ℕ} (V : Vec n → ℝ) (T : Vec n → Vec n)
    (c_min c_max : ℝ) : Prop where
  c_min_pos : 0 < c_min
  c_min_le_max : c_min ≤ c_max
  smooth : ContDiff ℝ ∞ T
  odd : ∀ x, T (-x) = -T x
  pushforward : (stdGaussianMeasure n).map T = lawOfDensity (fun x => Real.exp (-V x))
  brenier_opt : ∀ (π : Measure (Vec n × Vec n)),
    IsProbabilityMeasure π →
    π.map Prod.fst = stdGaussianMeasure n →
    π.map Prod.snd = lawOfDensity (fun x => Real.exp (-V x)) →
    Integrable (fun z => eucInner z.1 z.2) π →
    (∫ z, eucInner z.1 z.2 ∂π) ≤ ∫ x, eucInner x (T x) ∂(stdGaussianMeasure n)
  jac_bounds : ∀ x, (jacobianMat T x).IsHermitian ∧
    matLE (c_min • (1 : Matrix (Fin n) (Fin n) ℝ)) (jacobianMat T x) ∧
    matLE (jacobianMat T x) (c_max • (1 : Matrix (Fin n) (Fin n) ℝ))
  monge_ampere : ∀ x, Real.exp (-V (T x)) * (jacobianMat T x).det = stdGaussianDensity n x
  third_deriv_symm : ∀ x i j k,
    matPartialDeriv (jacobianMat T) k x i j = matPartialDeriv (jacobianMat T) j x i k
  km_identity : ∀ (A : Vec n → Matrix (Fin n) (Fin n) ℝ),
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

theorem exists_kippMilmanTransport (hKM : KippMilmanInputs)
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x))) :
    ∃ (T : Vec n → Vec n) (c_min c_max : ℝ), KippMilmanTransport V T c_min c_max := by
  rcases hKM n hn V α α' hV hf with
    ⟨T, c_min, c_max, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨T, c_min, c_max, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-! ### Smooth radial compactly-supported cutoff `radialBump` -/

private abbrev KMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private def unitBump : ContDiffBump (0 : ℝ) := ⟨1, 4, by norm_num, by norm_num⟩

private def radialBump (n : ℕ) (N : ℝ) (x : Vec n) : ℝ :=
  unitBump (eucSqNorm x / N ^ 2)

private lemma contDiff_eucSqNorm {n : ℕ} : ContDiff ℝ ∞ (eucSqNorm (n := n)) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).pow 2

private lemma radialBump_contDiff {n : ℕ} (N : ℝ) : ContDiff ℝ ∞ (radialBump n N) :=
  unitBump.contDiff.comp (contDiff_eucSqNorm.div_const (N ^ 2))

private lemma radialBump_nonneg {n : ℕ} (N : ℝ) (x : Vec n) : 0 ≤ radialBump n N x :=
  unitBump.nonneg' _

private lemma radialBump_le_one {n : ℕ} (N : ℝ) (x : Vec n) : radialBump n N x ≤ 1 :=
  unitBump.le_one

private lemma radialBump_eq_one {n : ℕ} {N : ℝ} (hN : 0 < N) {x : Vec n}
    (hx : eucSqNorm x ≤ N ^ 2) : radialBump n N x = 1 := by
  unfold radialBump
  apply unitBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (eucSqNorm_nonneg x) (sq_nonneg N))]
  exact (div_le_one (sq_pos_of_pos hN)).mpr hx

private lemma radialBump_eq_zero {n : ℕ} {N : ℝ} (hN : 0 < N) {x : Vec n}
    (hx : 4 * N ^ 2 ≤ eucSqNorm x) : radialBump n N x = 0 := by
  unfold radialBump
  apply unitBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (eucSqNorm_nonneg x) (sq_nonneg N))]
  exact (le_div_iff₀ (sq_pos_of_pos hN)).mpr (by dsimp only [unitBump]; linarith)

private lemma radialBump_hasCompactSupport {n : ℕ} {N : ℝ} (hN : 0 < N) :
    HasCompactSupport (radialBump n N) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec n) (2 * N)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  have hsq : 4 * N ^ 2 ≤ eucSqNorm x := by
    have hpi : ∃ i : Fin n, 2 * N < |x i| := by
      by_contra hall; push Not at hall
      have : ‖x‖ ≤ 2 * N := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => hall i
      linarith
    rcases hpi with ⟨i, hi⟩
    have h1 : (2 * N) ^ 2 ≤ (x i) ^ 2 := by rw [← sq_abs (x i)]; nlinarith [abs_nonneg (x i)]
    have h2 : (x i) ^ 2 ≤ eucSqNorm x :=
      Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  exact hx (radialBump_eq_zero hN hsq)

private lemma radialBump_partialDeriv {n : ℕ} {N : ℝ} (hN : 0 < N) (k : Fin n) (x : Vec n) :
    partialDeriv (radialBump n N) k x =
      deriv unitBump (eucSqNorm x / N ^ 2) * (2 * x k / N ^ 2) := by
  unfold partialDeriv radialBump
  have hline : HasDerivAt (fun t : ℝ => unitBump (eucSqNorm (x + t • stdBasis k) / N ^ 2))
      (deriv unitBump (eucSqNorm x / N ^ 2) * (2 * x k / N ^ 2)) 0 := by
    have hq : HasDerivAt (fun t : ℝ => eucSqNorm (x + t • stdBasis k) / N ^ 2) (2 * x k / N ^ 2) 0 := by
      have hpoly : (fun t : ℝ => eucSqNorm (x + t • stdBasis k) / N ^ 2) =
          fun t => (eucSqNorm x + 2 * x k * t + t ^ 2) / N ^ 2 := by
        ext t; congr 1
        have h1 : eucSqNorm (x + t • stdBasis k) =
            eucSqNorm x + 2 * eucInner x (t • stdBasis k) + eucSqNorm (t • stdBasis k) :=
          eucSqNorm_add x (t • stdBasis k)
        have h2 : eucInner x (t • stdBasis k) = x k * t := by
          unfold eucInner stdBasis; simp [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        have h3 : eucSqNorm (t • stdBasis k) = t ^ 2 := by
          rw [eucSqNorm_smul]; unfold eucSqNorm stdBasis; simp [Pi.single_apply]
        rw [h1, h2, h3]; ring
      rw [hpoly]
      have hd1 : HasDerivAt (fun t : ℝ => eucSqNorm x + 2 * x k * t + t ^ 2) (2 * x k) 0 := by
        have ha : HasDerivAt (fun t : ℝ => 2 * x k * t) (2 * x k) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 * x k)
        have hb : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
        have hsum : HasDerivAt (fun t : ℝ => (eucSqNorm x + 2 * x k * t) + t ^ 2) (0 + 2 * x k + 0) 0 :=
          ((hasDerivAt_const (0 : ℝ) (eucSqNorm x)).add ha).add hb
        simpa using hsum
      exact hd1.div_const (N ^ 2)
    have h2 : HasDerivAt (fun r : ℝ => (unitBump : ℝ → ℝ) r) (deriv unitBump (eucSqNorm x / N ^ 2))
        (eucSqNorm x / N ^ 2) :=
      ((unitBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
    have h0 : eucSqNorm (x + (0 : ℝ) • stdBasis k) / N ^ 2 = eucSqNorm x / N ^ 2 := by simp
    have h2' : HasDerivAt (fun r : ℝ => (unitBump : ℝ → ℝ) r) (deriv unitBump (eucSqNorm x / N ^ 2))
        (eucSqNorm (x + (0 : ℝ) • stdBasis k) / N ^ 2) := by rwa [h0]
    exact HasDerivAt.comp (h := fun t : ℝ => eucSqNorm (x + t • stdBasis k) / N ^ 2)
      (h₂ := fun r : ℝ => (unitBump : ℝ → ℝ) r) 0 h2' hq
  have hfd : HasFDerivAt (fun y : Vec n => unitBump (eucSqNorm y / N ^ 2))
      (fderiv ℝ (fun y : Vec n => unitBump (eucSqNorm y / N ^ 2)) x) x :=
    ((radialBump_contDiff N).differentiable (by simp) x).hasFDerivAt
  have hdir : HasDerivAt (fun t : ℝ => unitBump (eucSqNorm (x + t • stdBasis k) / N ^ 2))
      (fderiv ℝ (fun y : Vec n => unitBump (eucSqNorm y / N ^ 2)) x (stdBasis k)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => x + t • stdBasis k) (stdBasis k) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (stdBasis k) |>.const_add x
    have hx0 : x + (0 : ℝ) • stdBasis k = x := by simp
    have hfd' : HasFDerivAt (fun y : Vec n => unitBump (eucSqNorm y / N ^ 2))
        (fderiv ℝ (fun y : Vec n => unitBump (eucSqNorm y / N ^ 2)) x) (x + (0 : ℝ) • stdBasis k) := by
      rwa [hx0]
    exact hfd'.comp_hasDerivAt 0 hl
  exact hdir.unique hline

private lemma radialBump_grad_bound {n : ℕ} :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℝ), 1 ≤ N → ∀ x : Vec n,
      eucSqNorm (gradVec (radialBump n N) x) ≤ B / N ^ 2 := by
  have hcont : Continuous (deriv unitBump) :=
    (unitBump.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  have hsupp : HasCompactSupport (deriv unitBump) := unitBump.hasCompactSupport.deriv
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hsupp
  refine ⟨16 * (max M 1) ^ 2, by positivity, fun N hN x => ?_⟩
  have hN_pos : 0 < N := by linarith
  by_cases hx : 4 * N ^ 2 ≤ eucSqNorm x
  · have hzero : ∀ k : Fin n, partialDeriv (radialBump n N) k x = 0 := fun k => by
      rw [radialBump_partialDeriv hN_pos k x]
      have hd0 : deriv unitBump (eucSqNorm x / N ^ 2) = 0 := by
        have hge4 : (4 : ℝ) ≤ eucSqNorm x / N ^ 2 := (le_div_iff₀ (sq_pos_of_pos hN_pos)).mpr (by linarith)
        have h0_right : ∀ t : ℝ, 4 ≤ t → unitBump t = 0 := fun t ht => by
          apply unitBump.zero_of_le_dist
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
          exact ht
        have h0_gt : ∀ t : ℝ, 4 < t → deriv unitBump t = 0 := fun t ht => by
          have hev : (unitBump : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => 0 := by
            filter_upwards [eventually_gt_nhds ht] with u hu
            exact h0_right u hu.le
          exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).deriv
        have hseq : Tendsto (fun m : ℕ => eucSqNorm x / N ^ 2 + 1 / ((m : ℝ) + 1)) atTop
            (𝓝 (eucSqNorm x / N ^ 2)) := by
          have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add h0
        have ht1 : Tendsto (fun m : ℕ => deriv unitBump (eucSqNorm x / N ^ 2 + 1 / ((m : ℝ) + 1))) atTop
            (𝓝 (deriv unitBump (eucSqNorm x / N ^ 2))) := hcont.continuousAt.tendsto.comp hseq
        have ht2 : Tendsto (fun m : ℕ => deriv unitBump (eucSqNorm x / N ^ 2 + 1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
          refine tendsto_const_nhds.congr fun m => (h0_gt _ ?_).symm
          linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
        exact tendsto_nhds_unique ht1 ht2
      rw [hd0, zero_mul]
    unfold eucSqNorm gradVec
    simp only [hzero, sq, mul_zero, Finset.sum_const_zero]
    positivity
  · push Not at hx
    unfold eucSqNorm gradVec
    have hrew : ∀ k : Fin n, (partialDeriv (radialBump n N) k x) ^ 2 =
        (deriv unitBump (eucSqNorm x / N ^ 2)) ^ 2 * (4 / N ^ 4) * (x k) ^ 2 := fun k => by
      rw [radialBump_partialDeriv hN_pos k x]; ring
    simp_rw [hrew, ← Finset.mul_sum]
    change (deriv unitBump (eucSqNorm x / N ^ 2)) ^ 2 * (4 / N ^ 4) * eucSqNorm x ≤ _
    have hd_le : |deriv unitBump (eucSqNorm x / N ^ 2)| ≤ max M 1 :=
      (hM _).trans (le_max_left M 1)
    have hd2 : (deriv unitBump (eucSqNorm x / N ^ 2)) ^ 2 ≤ (max M 1) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (deriv unitBump (eucSqNorm x / N ^ 2)), le_max_right M 1]) hd_le
    have h1 : (deriv unitBump (eucSqNorm x / N ^ 2)) ^ 2 * (4 / N ^ 4) * eucSqNorm x ≤
        (max M 1) ^ 2 * (4 / N ^ 4) * (4 * N ^ 2) := by
      have hmul1 : (deriv unitBump (eucSqNorm x / N ^ 2)) ^ 2 * (4 / N ^ 4) ≤ (max M 1) ^ 2 * (4 / N ^ 4) :=
        mul_le_mul_of_nonneg_right hd2 (by positivity)
      exact mul_le_mul hmul1 hx.le (eucSqNorm_nonneg x) (by positivity)
    have h2 : (max M 1) ^ 2 * (4 / N ^ 4) * (4 * N ^ 2) = 16 * (max M 1) ^ 2 / N ^ 2 := by
      field_simp [hN_pos.ne']; ring
    linarith

/-! ### Real Spectral Functional Calculus & Divided-Difference Algebra -/

private def kDot {n : ℕ} (A B : KMat n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

private def kEnergy {n : ℕ} (A : Vec n → KMat n) (x : Vec n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv A k x i j) ^ 2

def kDD (g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a = b then deriv g a else (g b - g a) / (b - a)

private lemma kDD_self (g : ℝ → ℝ) (a : ℝ) :
    kDD g a a = deriv g a := by
  simp [kDD]

private lemma kDD_mul (g : ℝ → ℝ) (a b : ℝ) :
    kDD g a b * (b - a) = g b - g a := by
  by_cases h : a = b
  · subst b; simp
  · rw [kDD, if_neg h, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]

private lemma kDD_comm (g : ℝ → ℝ) (a b : ℝ) :
    kDD g a b = kDD g b a := by
  by_cases h : a = b
  · subst b; rfl
  · rw [kDD, kDD, if_neg h, if_neg (Ne.symm h),
      ← neg_sub (g b) (g a), ← neg_sub b a, neg_div_neg_eq]

private lemma kDifferentiable {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ g x :=
  (hg.differentiableOn (by simp) x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)

private lemma kSupport {g : ℝ → ℝ}
    (hc : ConvexOn ℝ (Ioi 0) g) (hd : ContDiffOn ℝ 1 g (Ioi 0))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    g x + deriv g x * (y - x) ≤ g y := by
  let F : ℝ → ℝ := fun t => g (x + t * (y - x))
  have hlin : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (y - x)).const_add x)
  have hF : HasDerivAt F (deriv g x * (y - x)) 0 := by
    have hg : HasDerivAt g (deriv g x) (x + 0 * (y - x)) := by
      simpa using (kDifferentiable hd hx).hasDerivAt
    exact hg.comp 0 hlin
  have ht : Tendsto (slope F 0) (𝓝[>] (0 : ℝ)) (𝓝 (deriv g x * (y - x))) :=
    (hasDerivAt_iff_tendsto_slope.mp hF).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hle : deriv g x * (y - x) ≤ g y - g x := by
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))]
      with t ht0 ht1
    have hp : 0 < t := ht0
    have h := hc.2 (show x ∈ Ioi (0 : ℝ) from hx)
      (show y ∈ Ioi (0 : ℝ) from hy) (sub_nonneg.mpr ht1.le) hp.le
      (show 1 - t + t = 1 by ring)
    simp only [smul_eq_mul] at h
    rw [show (1 - t) * x + t * y = x + t * (y - x) by ring] at h
    rw [slope_def_field]
    simp only [F, zero_mul, add_zero, sub_zero]
    exact (div_le_iff₀ hp).2 (by linarith)
  linarith

private lemma kDD_mono {g : ℝ → ℝ}
    (hc : ConvexOn ℝ (Ioi 0) g) (hd : ContDiffOn ℝ 1 g (Ioi 0))
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc₀ : 0 < c) (hca : c ≤ a) :
    kDD g c b ≤ kDD g a b := by
  rcases hca.eq_or_lt with h | h
  · subst c; exact le_rfl
  have hcb := kDD_mul g c b
  have hab := kDD_mul g a b
  by_cases hbc : b ≤ c
  · have hq : kDD g c b ≤ deriv g c := by
      rcases hbc.eq_or_lt with he | he
      · subst b; rw [kDD_self]
      · apply le_of_mul_le_mul_right _ (sub_pos.mpr he)
        nlinarith [kSupport hc hd hc₀ hb]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr (hbc.trans_lt h))
    nlinarith [kSupport hc hd hc₀ ha, mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr h.le)]
  · have hcb' : c < b := lt_of_not_ge hbc
    by_cases hba : a ≤ b
    · have hp : deriv g a ≤ kDD g a b := by
        rcases hba.eq_or_lt with he | he
        · subst b; rw [kDD_self]
        · apply le_of_mul_le_mul_right _ (sub_pos.mpr he)
          nlinarith [kSupport hc hd ha hb]
      apply le_of_mul_le_mul_right _ (sub_pos.mpr hcb')
      nlinarith [kSupport hc hd ha hc₀, mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h.le)]
    · have hba' : b < a := lt_of_not_ge hba
      apply le_trans (b := deriv g b)
      · apply le_of_mul_le_mul_right _ (sub_pos.mpr hcb')
        nlinarith [kSupport hc hd hb hc₀]
      · apply le_of_mul_le_mul_right _ (sub_pos.mpr hba')
        nlinarith [kSupport hc hd hb ha]

private lemma kDD_product (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Ioi 0))
    {a b : ℝ} (ha : 0 < a) :
    kDD (fun y => y * f y) a b = f a + b * kDD f a b := by
  by_cases h : a = b
  · subst b
    rw [kDD_self, kDD_self]
    have h' : HasDerivAt (fun y : ℝ => y * f y) (1 * f a + a * deriv f a) a :=
      (hasDerivAt_id' a).mul (kDifferentiable hf ha).hasDerivAt
    rw [h'.deriv]; ring
  · apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
    rw [kDD_mul, add_mul, mul_assoc, kDD_mul]; ring

private lemma kDD_dom_ordered
    {g p q : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ioi 0))
    (hp : ContDiffOn ℝ 1 p (Ioi 0))
    (hq : ContDiffOn ℝ 1 q (Ioi 0))
    (hdom : ∀ y > 0, (deriv p y) ^ 2 + (deriv q y) ^ 2 ≤ deriv g y / y ^ 2)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    kDD p a b ^ 2 + kDD q a b ^ 2 ≤ kDD g a b / (a * b) := by
  have hb := ha.trans hab
  let u := a * b * kDD p a b
  let v := a * b * kDD q a b
  let F : ℝ → ℝ := fun x => g x - 2 * u * p x - 2 * v * q x - (u ^ 2 + v ^ 2) / x
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt F
        (deriv g x - 2 * u * deriv p x - 2 * v * deriv q x -
          (0 * x - (u ^ 2 + v ^ 2) * 1) / x ^ 2) x :=
    (((kDifferentiable hg hx).hasDerivAt.sub
      ((kDifferentiable hp hx).hasDerivAt.const_mul (2 * u))).sub
      ((kDifferentiable hq hx).hasDerivAt.const_mul (2 * v))).sub
      ((hasDerivAt_const x (u ^ 2 + v ^ 2)).div (hasDerivAt_id' x) hx.ne')
  have hn (x : ℝ) (hx : 0 < x) : 0 ≤ deriv F x := by
    rw [(hd x hx).deriv]
    have hd₀ := (le_div_iff₀ (sq_pos_of_pos hx)).mp (hdom x hx)
    have hd₁ := mul_le_mul_of_nonneg_right hd₀ (sq_nonneg x)
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos hx)
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hx))]
    nlinarith only [hd₁, sq_nonneg (x ^ 2 * deriv p x - u), sq_nonneg (x ^ 2 * deriv q x - v)]
  have hm : MonotoneOn F (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => hn x (interior_subset hx))
  have hF := hm (show a ∈ Ioi (0 : ℝ) from ha) (show b ∈ Ioi (0 : ℝ) from hb) hab.le
  have haux :
      0 ≤ (g b - g a) - 2 * u * (p b - p a) - 2 * v * (q b - q a) +
        (u ^ 2 + v ^ 2) * ((b - a) / (a * b)) := by
    rw [show (b - a) / (a * b) = 1 / a - 1 / b by field_simp]
    dsimp [F] at hF; simp only [mul_sub, mul_one_div]; linarith
  rw [← kDD_mul g a b, ← kDD_mul p a b, ← kDD_mul q a b] at haux
  have he :
      (u ^ 2 + v ^ 2) * ((b - a) / (a * b)) =
        (a * b * (kDD p a b ^ 2 + kDD q a b ^ 2)) * (b - a) := by
    dsimp [u, v]; field_simp
  rw [he] at haux; dsimp [u, v] at haux
  apply (le_div_iff₀ (mul_pos ha hb)).2
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hab)
  nlinarith only [haux]

private lemma kDD_dom
    {g p q : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ioi 0))
    (hp : ContDiffOn ℝ 1 p (Ioi 0))
    (hq : ContDiffOn ℝ 1 q (Ioi 0))
    (hdom : ∀ y > 0, (deriv p y) ^ 2 + (deriv q y) ^ 2 ≤ deriv g y / y ^ 2)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    kDD p a b ^ 2 + kDD q a b ^ 2 ≤ kDD g a b / (a * b) := by
  rcases lt_trichotomy a b with h | h | h
  · exact kDD_dom_ordered hg hp hq hdom ha h
  · subst b; simpa only [kDD_self, pow_two] using hdom a ha
  · rw [kDD_comm p a b, kDD_comm q a b, kDD_comm g a b, mul_comm a b]
    exact kDD_dom_ordered hg hp hq hdom hb h

private lemma kDD_swap
    {g : ℝ → ℝ} (hc : ConvexOn ℝ (Ioi 0) g)
    (hd : ContDiffOn ℝ 1 g (Ioi 0))
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc₀ : 0 < c) :
    kDD g a b / (a * b) + kDD g c b / (c * b) ≤
      kDD g a b / (b * c) + kDD g c b / (b * a) := by
  have hm : 0 ≤ (a - c) * (kDD g a b - kDD g c b) := by
    rcases le_total c a with h | h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (kDD_mono hc hd ha hb hc₀ h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (kDD_mono hc hd hc₀ hb ha h))
  field_simp; nlinarith only [hm]

private lemma kSum_reverse {n : ℕ} (F : Fin n → Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, F i j k) = ∑ i, ∑ j, ∑ k, F k j i := by
  calc
    (∑ i, ∑ j, ∑ k, F i j k) = ∑ i, ∑ k, ∑ j, F i j k :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, F i j k := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, F i j k := Finset.sum_congr rfl fun k _ => Finset.sum_comm

private lemma kSum_compare {n : ℕ}
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (D : Fin n → Fin n → Fin n → ℝ)
    (hD : ∀ i j k, D i j k = D k j i)
    {g p q : ℝ → ℝ}
    (hc : ConvexOn ℝ (Ioi 0) g)
    (hg : ContDiffOn ℝ 1 g (Ioi 0))
    (hp : ContDiffOn ℝ 1 p (Ioi 0))
    (hq : ContDiffOn ℝ 1 q (Ioi 0))
    (hdom : ∀ y > 0, (deriv p y) ^ 2 + (deriv q y) ^ 2 ≤ deriv g y / y ^ 2) :
    (∑ i, ∑ j, ∑ k, kDD p (a i) (a j) ^ 2 * D i j k ^ 2) +
      (∑ i, ∑ j, ∑ k, kDD q (a i) (a j) ^ 2 * D i j k ^ 2) ≤
      ∑ i, ∑ j, ∑ k, kDD g (a i) (a j) / (a j * a k) * D i j k ^ 2 := by
  let L := fun i j k => kDD g (a i) (a j) / (a i * a j) * D i j k ^ 2
  let R := fun i j k => kDD g (a i) (a j) / (a j * a k) * D i j k ^ 2
  apply le_trans (b := ∑ i, ∑ j, ∑ k, L i j k)
  · simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    dsimp [L]; rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (kDD_dom hg hp hq hdom (ha i) (ha j)) (sq_nonneg _)
  · have hpair : ∀ i j k, L i j k + L k j i ≤ R i j k + R k j i := by
      intro i j k; dsimp [L, R]
      rw [← hD i j k, ← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (kDD_swap hc hg (ha i) (ha j) (ha k)) (sq_nonneg _)
    have hs :
        (∑ i, ∑ j, ∑ k, (L i j k + L k j i)) ≤ ∑ i, ∑ j, ∑ k, (R i j k + R k j i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpair i j k
    simp only [Finset.sum_add_distrib] at hs
    rw [← kSum_reverse L, ← kSum_reverse R] at hs
    change (∑ i, ∑ j, ∑ k, L i j k) ≤ ∑ i, ∑ j, ∑ k, R i j k
    linarith

private lemma kGaussian_probability {n : ℕ} {V : Vec n → ℝ}
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    (hT : KippMilmanTransport V T c_min c_max) :
    IsProbabilityMeasure (stdGaussianMeasure n) := by
  have hp := isProbabilityMeasure_lawOfDensity hf.nonneg hf.integrable hf.mass
  constructor
  have hmap : ((stdGaussianMeasure n).map T) Set.univ = 1 := by
    rw [hT.pushforward]; exact hp.measure_univ
  rw [Measure.map_apply hT.smooth.continuous.measurable MeasurableSet.univ, Set.preimage_univ] at hmap
  exact hmap

private lemma kUnitary_left {n : ℕ} {A : KMat n} (hA : A.IsHermitian) :
    (Matrix.transpose hA.eigenvectorUnitary.val) * hA.eigenvectorUnitary.val = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.eigenvectorUnitary.property.1

private lemma kUnitary_right {n : ℕ} {A : KMat n} (hA : A.IsHermitian) :
    hA.eigenvectorUnitary.val * (Matrix.transpose hA.eigenvectorUnitary.val) = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.eigenvectorUnitary.property.2

private lemma kSym_one {n : ℕ} (A : KMat n) (hA : A.IsHermitian) :
    symMatFun A hA (fun _ => 1) = 1 := by
  unfold symMatFun
  have hd : Matrix.diagonal (fun _ : Fin n => (1 : ℝ)) = 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hd, Matrix.mul_one]; exact kUnitary_right hA

private lemma kSym_const {n : ℕ} (A : KMat n) (hA : A.IsHermitian) (c : ℝ) :
    symMatFun A hA (fun _ => c) = c • (1 : KMat n) := by
  unfold symMatFun
  have hd : Matrix.diagonal (fun _ : Fin n => c) = c • (1 : KMat n) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, kUnitary_right hA]

private lemma kSym_add {n : ℕ} (A : KMat n) (hA : A.IsHermitian) (φ ψ : ℝ → ℝ) :
    symMatFun A hA (fun y => φ y + ψ y) = symMatFun A hA φ + symMatFun A hA ψ := by
  unfold symMatFun
  have hd : Matrix.diagonal (fun i => φ (hA.eigenvalues i) + ψ (hA.eigenvalues i)) =
      Matrix.diagonal (fun i => φ (hA.eigenvalues i)) + Matrix.diagonal (fun i => ψ (hA.eigenvalues i)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hd, Matrix.mul_add, Matrix.add_mul]

private lemma kSym_smul {n : ℕ} (A : KMat n) (hA : A.IsHermitian) (c : ℝ) (φ : ℝ → ℝ) :
    symMatFun A hA (fun y => c * φ y) = c • symMatFun A hA φ := by
  unfold symMatFun
  have hd : Matrix.diagonal (fun i => c * φ (hA.eigenvalues i)) =
      c • Matrix.diagonal (fun i => φ (hA.eigenvalues i)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hd, Matrix.mul_smul, Matrix.smul_mul]

private lemma kSym_mul_fun {n : ℕ} (A : KMat n) (hA : A.IsHermitian) (φ ψ : ℝ → ℝ) :
    symMatFun A hA (fun y => φ y * ψ y) = symMatFun A hA φ * symMatFun A hA ψ := by
  unfold symMatFun
  calc hA.eigenvectorUnitary.val * Matrix.diagonal (fun i => φ (hA.eigenvalues i) * ψ (hA.eigenvalues i)) *
        Matrix.transpose hA.eigenvectorUnitary.val
      = hA.eigenvectorUnitary.val *
          (Matrix.diagonal (fun i => φ (hA.eigenvalues i)) *
            (Matrix.transpose hA.eigenvectorUnitary.val * hA.eigenvectorUnitary.val) *
            Matrix.diagonal (fun i => ψ (hA.eigenvalues i))) *
          Matrix.transpose hA.eigenvectorUnitary.val := by
        rw [kUnitary_left hA, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    _ = (hA.eigenvectorUnitary.val * Matrix.diagonal (fun i => φ (hA.eigenvalues i)) *
          Matrix.transpose hA.eigenvectorUnitary.val) *
        (hA.eigenvectorUnitary.val * Matrix.diagonal (fun i => ψ (hA.eigenvalues i)) *
          Matrix.transpose hA.eigenvectorUnitary.val) := by
        simp only [Matrix.mul_assoc]

private lemma kSym_id {n : ℕ} (A : KMat n) (hA : A.IsHermitian) :
    symMatFun A hA (fun y => y) = A := by
  unfold symMatFun
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.spectral_theorem.symm

private lemma kSym_pow {n : ℕ} (A : KMat n) (hA : A.IsHermitian) (m : ℕ) :
    symMatFun A hA (fun y => y ^ m) = A ^ m := by
  induction m with
  | zero => simpa using kSym_one A hA
  | succ m ih =>
    simp_rw [pow_succ]
    rw [kSym_mul_fun, ih, kSym_id]

private lemma kSym_poly {n : ℕ} (A : KMat n) (hA : A.IsHermitian) (P : Polynomial ℝ) :
    symMatFun A hA (fun y => P.eval y) = Polynomial.aeval A P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add, map_add, kSym_add, hp, hq]
  | monomial m a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, kSym_smul, kSym_pow]

private lemma kSym_trace {n : ℕ} (A : KMat n) (hA : A.IsHermitian) (φ : ℝ → ℝ) :
    (symMatFun A hA φ).trace = ∑ i : Fin n, φ (hA.eigenvalues i) := by
  unfold symMatFun
  rw [Matrix.trace_mul_cycle, kUnitary_left hA, Matrix.one_mul, Matrix.trace_diagonal]

private lemma kSym_mul {n : ℕ} (A : KMat n) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    symMatFun A hA f * hA.eigenvectorUnitary.val =
      hA.eigenvectorUnitary.val * Matrix.diagonal (fun i => f (hA.eigenvalues i)) := by
  unfold symMatFun
  rw [Matrix.mul_assoc, kUnitary_left hA, Matrix.mul_one]

private lemma kEigen_mul {n : ℕ} (A : KMat n) (hA : A.IsHermitian) :
    A * hA.eigenvectorUnitary.val =
      hA.eigenvectorUnitary.val * Matrix.diagonal hA.eigenvalues := by
  have h := kSym_mul A hA (fun y => y)
  rw [kSym_id] at h; exact h

private lemma kEigen_bounds {n : ℕ} (A : KMat n) (hA : A.IsHermitian)
    {c_min c_max : ℝ} (hl : matLE (c_min • (1 : KMat n)) A)
    (hu : matLE A (c_max • (1 : KMat n))) (j : Fin n) :
    c_min ≤ hA.eigenvalues j ∧ hA.eigenvalues j ≤ c_max := by
  let U := hA.eigenvectorUnitary.val
  let v : Vec n := fun i => U i j
  have hv : (∑ i, v i * v i) = 1 := by
    have h := congrArg (fun B : KMat n => B j j) (kUnitary_left hA)
    simpa [Matrix.mul_apply, v, U] using h
  have he (i : Fin n) : (∑ k, A i k * v k) = v i * hA.eigenvalues j := by
    have h := congrArg (fun B : KMat n => B i j) (kEigen_mul A hA)
    simpa [Matrix.mul_apply, Matrix.diagonal_apply, v, U] using h
  have hr : (∑ i, ∑ k, v i * A i k * v k) = hA.eigenvalues j := by
    calc _ = ∑ i, v i * (∑ k, A i k * v k) := by simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ i, v i * v i * hA.eigenvalues j := by simp only [he, mul_assoc]
      _ = _ := by rw [← Finset.sum_mul, hv, one_mul]
  have hscale (c : ℝ) : (∑ i, ∑ k, v i * (c • (1 : KMat n)) i k * v k) = c := by
    calc _ = ∑ i, c * (v i * v i) := Finset.sum_congr rfl fun i _ => by
            simp [Matrix.one_apply, mul_comm, mul_left_comm, mul_assoc]
      _ = _ := by rw [← Finset.mul_sum, hv, mul_one]
  have h1 := hl v; rw [hscale c_min, hr] at h1
  have h2 := hu v; rw [hscale c_max, hr] at h2
  exact ⟨h1, h2⟩

private lemma kSym_inv {n : ℕ} (A : KMat n) (hA : A.IsHermitian)
    (hpos : ∀ i : Fin n, 0 < hA.eigenvalues i) :
    A⁻¹ = symMatFun A hA (fun y => y⁻¹) := by
  have hmul : A * symMatFun A hA (fun y => y⁻¹) = 1 := by
    conv_lhs => lhs; rw [← kSym_id A hA]
    rw [← kSym_mul_fun]
    have h1 : symMatFun A hA (fun y => y * y⁻¹) = symMatFun A hA (fun _ => 1) := by
      unfold symMatFun; congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [(hpos i).ne']
      · simp [hij]
    rw [h1, kSym_one]
  exact Matrix.inv_eq_right_inv hmul

private lemma kDot_trace {n : ℕ} (A B : KMat n) :
    kDot A B = (A * Matrix.transpose B).trace := by
  simp [kDot, Matrix.trace, Matrix.mul_apply]

private lemma kDot_one {n : ℕ} (A : KMat n) :
    kDot A 1 = A.trace := by
  rw [kDot_trace, Matrix.transpose_one, Matrix.mul_one]

private lemma kDot_rot {n : ℕ} (A B U : KMat n)
    (hU : U * Matrix.transpose U = 1) :
    kDot (A * U) (B * U) = kDot A B := by
  rw [kDot_trace, kDot_trace, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U, hU, Matrix.one_mul]

private lemma kDot_rot_left {n : ℕ} (A B U : KMat n)
    (hU : Matrix.transpose U * U = 1) :
    kDot (U * A) (U * B) = kDot A B := by
  rw [kDot_trace, kDot_trace, Matrix.transpose_mul, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.transpose U), hU, Matrix.one_mul]
  exact Matrix.trace_mul_comm _ _

private lemma kSym_frobSq {n : ℕ} (A : KMat n) (hA : A.IsHermitian) (φ : ℝ → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (symMatFun A hA φ i j) ^ 2 =
      ∑ i : Fin n, (φ (hA.eigenvalues i)) ^ 2 := by
  have h1 : (∑ i : Fin n, ∑ j : Fin n, (symMatFun A hA φ i j) ^ 2) =
      kDot (symMatFun A hA φ) (symMatFun A hA φ) := by simp [kDot, sq]
  rw [h1, ← kDot_rot _ _ hA.eigenvectorUnitary.val (kUnitary_right hA), kSym_mul,
    kDot_rot_left _ _ hA.eigenvectorUnitary.val (kUnitary_left hA)]
  unfold kDot
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.diagonal_apply, sq]

private lemma kTrace_square_third {n : ℕ} (A : KMat n) (hA : A.IsHermitian) :
    (symMatFun A hA (fun y => y ^ 2 / 3)).trace =
      (1 / 3 : ℝ) * ∑ i, ∑ j, (A i j) ^ 2 := by
  let U := hA.eigenvectorUnitary.val
  have hu : U * Matrix.transpose U = 1 := kUnitary_right hA
  have hsq : (∑ i, ∑ j, (A i j) ^ 2) = kDot A A := by simp only [kDot, pow_two]
  rw [hsq, ← kDot_one, ← kDot_rot _ _ U hu, ← kDot_rot A A U hu]
  dsimp [U]; rw [kSym_mul, Matrix.one_mul, kEigen_mul]
  simp only [kDot, Matrix.mul_diagonal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private def kSpec {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max)
    (f : ℝ → ℝ) (x : Vec n) : KMat n :=
  symMatFun (jacobianMat T x) (hT.jac_bounds x).1 f

private def kLambda {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max)
    (x : Vec n) : Fin n → ℝ :=
  (hT.jac_bounds x).1.eigenvalues

private lemma kLambda_bounds {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max)
    (x : Vec n) (i : Fin n) :
    c_min ≤ kLambda hT x i ∧ kLambda hT x i ≤ c_max :=
  kEigen_bounds _ (hT.jac_bounds x).1 (hT.jac_bounds x).2.1 (hT.jac_bounds x).2.2 i

private lemma kLambda_pos {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max)
    (x : Vec n) (i : Fin n) : 0 < kLambda hT x i :=
  hT.c_min_pos.trans_le (kLambda_bounds hT x i).1

private def kTheta {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max)
    (x : Vec n) (i j k : Fin n) : ℝ :=
  let U := (hT.jac_bounds x).1.eigenvectorUnitary.val
  ∑ r, ∑ s, ∑ t, U r i * U s j * U t k *
    matPartialDeriv (jacobianMat T) t x s r

private lemma kTheta_swap {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max)
    (x : Vec n) (i j k : Fin n) :
    kTheta hT x i j k = kTheta hT x k j i := by
  unfold kTheta; dsimp only; rw [kSum_reverse]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [hT.third_deriv_symm x s t r]; ring

private lemma kTheta_sq_sum {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max) (x : Vec n) :
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kTheta hT x i j k ^ 2 =
      kEnergy (jacobianMat T) x := by
  let U := (hT.jac_bounds x).1.eigenvectorUnitary.val
  have hUl : Matrix.transpose U * U = 1 := kUnitary_left (hT.jac_bounds x).1
  have hUr : U * Matrix.transpose U = 1 := kUnitary_right (hT.jac_bounds x).1
  -- Define `B t := Uᵀ * (∂_t J) * U`, so `kTheta i j k = ∑ t, U t k * B t j i` (since `∂_t J` is symmetric!).
  -- Actually `kTheta i j k = ∑ t, U t k * (∑ r, ∑ s, U r i * U s j * (∂_t J) s r) = ∑ t, U t k * (Uᵀ * ∂_t J * U) j i`!
  let M : Fin n → KMat n := fun t => Matrix.transpose U * matPartialDeriv (jacobianMat T) t x * U
  have hth : ∀ i j k : Fin n, kTheta hT x i j k = ∑ t : Fin n, U t k * M t j i := by
    intro i j k; unfold kTheta; dsimp only [U, M]
    calc ∑ r, ∑ s, ∑ t, U r i * U s j * U t k * matPartialDeriv (jacobianMat T) t x s r
        = ∑ r, ∑ t, ∑ s, U r i * U s j * U t k * matPartialDeriv (jacobianMat T) t x s r :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t, ∑ r, ∑ s, U r i * U s j * U t k * matPartialDeriv (jacobianMat T) t x s r :=
          Finset.sum_comm
      _ = ∑ t, U t k * (Matrix.transpose U * matPartialDeriv (jacobianMat T) t x * U) j i := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
            simp only [Matrix.transpose_apply]; ring
  have hstep1 : ∀ i j : Fin n, ∑ k : Fin n, kTheta hT x i j k ^ 2 = ∑ t : Fin n, M t j i ^ 2 := by
    intro i j
    simp_rw [hth i j, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ t₁, ∑ k, ∑ t₂, U t₁ k * M t₁ j i * (U t₂ k * M t₂ j i)
        = ∑ t₁, ∑ t₂, ∑ k, U t₁ k * M t₁ j i * (U t₂ k * M t₂ j i) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t₁, ∑ t₂, (M t₁ j i * M t₂ j i) * (U * Matrix.transpose U) t₁ t₂ := by
          refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by simp only [Matrix.transpose_apply]; ring
      _ = ∑ t₁, M t₁ j i * M t₁ j i := by
          refine Finset.sum_congr rfl fun t₁ _ => ?_
          simp [hUr, Matrix.one_apply]
  calc ∑ i, ∑ j, ∑ k, kTheta hT x i j k ^ 2
      = ∑ i, ∑ j, ∑ t, M t j i ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hstep1 i j
    _ = ∑ t, ∑ j, ∑ i, M t j i ^ 2 := by
        calc ∑ i, ∑ j, ∑ t, M t j i ^ 2
            = ∑ i, ∑ t, ∑ j, M t j i ^ 2 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ t, ∑ i, ∑ j, M t j i ^ 2 := Finset.sum_comm
          _ = ∑ t, ∑ j, ∑ i, M t j i ^ 2 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ t, ∑ j, ∑ i, (matPartialDeriv (jacobianMat T) t x j i) ^ 2 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have hdot : (∑ j, ∑ i, M t j i ^ 2) = kDot (M t) (M t) := by simp [kDot, sq]
        have hdot2 : (∑ j, ∑ i, matPartialDeriv (jacobianMat T) t x j i ^ 2) =
            kDot (matPartialDeriv (jacobianMat T) t x) (matPartialDeriv (jacobianMat T) t x) := by
          simp [kDot, sq]
        rw [hdot, hdot2]; dsimp only [M]
        rw [kDot_rot _ _ U hUr, kDot_rot_left _ _ (Matrix.transpose U) (by rw [Matrix.transpose_transpose]; exact hUr)]
    _ = kEnergy (jacobianMat T) x := by
        unfold kEnergy
        calc ∑ t, ∑ j, ∑ i, matPartialDeriv (jacobianMat T) t x j i ^ 2
            = ∑ j, ∑ t, ∑ i, matPartialDeriv (jacobianMat T) t x j i ^ 2 := Finset.sum_comm
          _ = ∑ j, ∑ i, ∑ t, matPartialDeriv (jacobianMat T) t x j i ^ 2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private def kTestDensity {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max)
    (f : ℝ → ℝ) (x : Vec n) : ℝ :=
  ∑ i, ∑ j, ∑ k,
    kDD (fun y => y * f y) (kLambda hT x i) (kLambda hT x j) /
      (kLambda hT x j * kLambda hT x k) * kTheta hT x i j k ^ 2

private def kRegular {n : ℕ} (A : Vec n → KMat n) : Prop :=
  ∀ i j, ContDiff ℝ 1 (fun x => A x i j) ∧
    Integrable (fun x => (A x i j) ^ 2) (stdGaussianMeasure n) ∧
    Integrable (fun x => eucSqNorm (gradVec (fun z => A z i j) x))
      (stdGaussianMeasure n)

private lemma kRegular_energy {n : ℕ} {A : Vec n → KMat n} (h : kRegular A) :
    Integrable (kEnergy A) (stdGaussianMeasure n) := by
  unfold kEnergy
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).2.2

private lemma kRegular_sq {n : ℕ} {A : Vec n → KMat n} (h : kRegular A) :
    Integrable (fun x => ∑ i, ∑ j, (A x i j) ^ 2) (stdGaussianMeasure n) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).2.1

/-! ### Weierstrass `C¹` Polynomial Approximation & Polynomial Matrix Calculus -/

private def polyAntideriv (Q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ m ∈ Q.support, Polynomial.monomial (m + 1) (Q.coeff m / ((m : ℝ) + 1))

private lemma polyAntideriv_hasDerivAt (Q : Polynomial ℝ) (y : ℝ) :
    HasDerivAt (fun t => (polyAntideriv Q).eval t) (Q.eval y) y := by
  have heval : (fun t => (polyAntideriv Q).eval t) =
      fun t => ∑ m ∈ Q.support, (Q.coeff m / ((m : ℝ) + 1)) * t ^ (m + 1) := by
    ext t
    change Polynomial.evalRingHom t (∑ m ∈ Q.support, Polynomial.monomial (m + 1) (Q.coeff m / ((m : ℝ) + 1))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact Polynomial.eval_monomial
  rw [heval]
  have hsum : HasDerivAt (fun t => ∑ m ∈ Q.support, (Q.coeff m / ((m : ℝ) + 1)) * t ^ (m + 1))
      (∑ m ∈ Q.support, (Q.coeff m / ((m : ℝ) + 1)) * (((m + 1 : ℕ) : ℝ) * y ^ m)) y := by
    exact HasDerivAt.fun_sum fun m _ => ((hasDerivAt_pow (m + 1) y).const_mul (Q.coeff m / ((m : ℝ) + 1)))
  convert hsum using 1
  rw [Polynomial.eval_eq_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  field_simp [show ((m : ℝ) + 1) ≠ 0 by positivity]

private lemma exists_poly_approx_c1 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioi 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ,
      (∀ y ∈ Icc a b, |P.eval y - φ y| ≤ ε) ∧
      (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |kDD P.eval u v - kDD φ u v| ≤ ε) := by
  let δ : ℝ := ε / max (b - a) 1
  have hM_pos : 0 < max (b - a) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ_pos : 0 < δ := div_pos hε hM_pos
  have hδ_le : δ ≤ ε := div_le_self hε.le (le_max_right _ _)
  have hδ_len : δ * (b - a) ≤ ε := by
    dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
  have hcont_d : ContinuousOn (deriv φ) (Icc a b) := by
    have h1 := hφ.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn le_rfl
    refine (h1.mono (fun y (hy : y ∈ Icc a b) => ha.trans_le hy.1)).congr fun y (hy : y ∈ Icc a b) => ?_
    exact (derivWithin_of_isOpen isOpen_Ioi (ha.trans_le hy.1)).symm
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn a b (deriv φ) hcont_d δ hδ_pos
  let P : Polynomial ℝ := polyAntideriv Q + Polynomial.C (φ a - (polyAntideriv Q).eval a)
  have hPa : P.eval a = φ a := by simp [P]
  have hPd : ∀ y, HasDerivAt (fun t => P.eval t) (Q.eval y) y := fun y => by
    have h1 : (fun t => P.eval t) = fun t => (polyAntideriv Q).eval t + (φ a - (polyAntideriv Q).eval a) := by
      ext t; simp [P]
    rw [h1]; simpa using (polyAntideriv_hasDerivAt Q y).add_const (φ a - (polyAntideriv Q).eval a)
  have hmvt : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |(P.eval v - φ v) - (P.eval u - φ u)| ≤ δ * |v - u| := by
    have hord : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → |(P.eval v - φ v) - (P.eval u - φ u)| ≤ δ * (v - u) := by
      intro u hu v hv huv
      have hsub : Icc u v ⊆ Icc a b := fun t ht => ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
      have hd_uv : ∀ t ∈ uIcc u v, HasDerivAt (fun s => P.eval s - φ s) (Q.eval t - deriv φ t) t := fun t ht => by
        rw [uIcc_of_le huv] at ht
        exact (hPd t).sub (kDifferentiable hφ (ha.trans_le (hsub ht).1)).hasDerivAt
      have hcont_uv : ContinuousOn (fun t => Q.eval t - deriv φ t) (uIcc u v) := by
        rw [uIcc_of_le huv]; exact (Q.continuous.continuousOn.sub hcont_d).mono hsub
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd_uv (hcont_uv.intervalIntegrable (μ := volume))]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := δ)
        (f := fun t => Q.eval t - deriv φ t) fun t ht => by
          rw [uIoc_of_le huv] at ht
          rw [Real.norm_eq_abs]
          exact (hQ t (hsub ⟨ht.1.le, ht.2⟩)).le
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] using hnorm
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]; exact hord u hu v hv huv
    · rw [abs_sub_comm (P.eval v - φ v), abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hord v hv u hu hvu
  refine ⟨P, ?_, ?_⟩
  · intro y hy
    have h := hmvt a ⟨le_rfl, hab⟩ y hy
    rw [hPa, sub_self, sub_zero, abs_of_nonneg (sub_nonneg.mpr hy.1)] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 a) hδ_pos.le).trans hδ_len)
  · intro u hu v hv
    by_cases huv : u = v
    · subst huv
      rw [kDD_self, kDD_self, (hPd u).deriv]
      exact (hQ u hu).le.trans hδ_le
    · rw [kDD, kDD, if_neg huv, if_neg huv]
      have hdiff : (P.eval v - P.eval u) / (v - u) - (φ v - φ u) / (v - u) =
          ((P.eval v - φ v) - (P.eval u - φ u)) / (v - u) := by ring
      rw [hdiff, abs_div]
      have hpos : 0 < |v - u| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm huv))
      exact ((div_le_iff₀ hpos).mpr (hmvt u hu v hv)).trans hδ_le

private lemma contDiff_mat_mul {n : ℕ} {A B : Vec n → KMat n} {m : WithTop ℕ∞}
    (hA : ∀ i j, ContDiff ℝ m (fun x => A x i j))
    (hB : ∀ i j, ContDiff ℝ m (fun x => B x i j)) (i j : Fin n) :
    ContDiff ℝ m (fun x => (A x * B x) i j) := by
  have heq : (fun x => (A x * B x) i j) = fun x => ∑ l : Fin n, A x i l * B x l j := by
    ext x; simp [Matrix.mul_apply]
  rw [heq]; exact ContDiff.sum fun l _ => (hA i l).mul (hB l j)

private lemma contDiff_mat_pow {n : ℕ} {A : Vec n → KMat n} {r : WithTop ℕ∞}
    (hA : ∀ i j, ContDiff ℝ r (fun x => A x i j)) (m : ℕ) (i j : Fin n) :
    ContDiff ℝ r (fun x => (A x ^ m) i j) := by
  induction m generalizing i j with
  | zero => simp only [pow_zero]; exact contDiff_const
  | succ m ih =>
    simp_rw [pow_succ]
    exact contDiff_mat_mul ih hA i j

private lemma contDiff_mat_aeval {n : ℕ} {A : Vec n → KMat n} {r : WithTop ℕ∞}
    (hA : ∀ i j, ContDiff ℝ r (fun x => A x i j)) (P : Polynomial ℝ) (i j : Fin n) :
    ContDiff ℝ r (fun x => Polynomial.aeval (A x) P i j) := by
  induction P using Polynomial.induction_on' generalizing i j with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_apply]; exact (hp i j).add (hq i j)
  | monomial m a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    exact contDiff_const.mul (contDiff_mat_pow hA m i j)

private lemma partialDeriv_eq_deriv_line {n : ℕ} {g : Vec n → ℝ} (hg : ContDiff ℝ 1 g)
    (k : Fin n) (x : Vec n) :
    HasDerivAt (fun t : ℝ => g (x + t • stdBasis k)) (partialDeriv g k x) 0 := by
  have hfd := (hg.differentiable (by simp) x).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x + t • stdBasis k) (stdBasis k) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (stdBasis k)).const_add x
  have hx0 : x + (0 : ℝ) • stdBasis k = x := by simp
  have hfd' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • stdBasis k) := by rwa [hx0]
  exact hfd'.comp_hasDerivAt 0 hl

private lemma matPartialDeriv_add {n : ℕ} {A B : Vec n → KMat n}
    (hA : ∀ i j, ContDiff ℝ 1 (fun x => A x i j))
    (hB : ∀ i j, ContDiff ℝ 1 (fun x => B x i j)) (k : Fin n) (x : Vec n) :
    matPartialDeriv (fun y => A y + B y) k x = matPartialDeriv A k x + matPartialDeriv B k x := by
  ext i j
  have h1 := partialDeriv_eq_deriv_line ((hA i j).add (hB i j)) k x
  have h2 := (partialDeriv_eq_deriv_line (hA i j) k x).add (partialDeriv_eq_deriv_line (hB i j) k x)
  exact h1.unique h2

private lemma matPartialDeriv_smul_const {n : ℕ} {A : Vec n → KMat n}
    (hA : ∀ i j, ContDiff ℝ 1 (fun x => A x i j)) (c : ℝ) (k : Fin n) (x : Vec n) :
    matPartialDeriv (fun y => c • A y) k x = c • matPartialDeriv A k x := by
  ext i j
  have h1 := partialDeriv_eq_deriv_line ((contDiff_const (c := c)).mul (hA i j)) k x
  have h2 := (partialDeriv_eq_deriv_line (hA i j) k x).const_mul c
  exact h1.unique h2

private lemma matPartialDeriv_mul {n : ℕ} {A B : Vec n → KMat n}
    (hA : ∀ i j, ContDiff ℝ 1 (fun x => A x i j))
    (hB : ∀ i j, ContDiff ℝ 1 (fun x => B x i j)) (k : Fin n) (x : Vec n) :
    matPartialDeriv (fun y => A y * B y) k x =
      matPartialDeriv A k x * B x + A x * matPartialDeriv B k x := by
  ext i j
  have h1 := partialDeriv_eq_deriv_line (contDiff_mat_mul hA hB i j) k x
  have h2 : HasDerivAt (fun t : ℝ => ∑ l : Fin n, A (x + t • stdBasis k) i l * B (x + t • stdBasis k) l j)
      (∑ l : Fin n, (matPartialDeriv A k x i l * B x l j + A x i l * matPartialDeriv B k x l j)) 0 := by
    refine HasDerivAt.fun_sum fun l _ => ?_
    have ha := partialDeriv_eq_deriv_line (hA i l) k x
    have hb := partialDeriv_eq_deriv_line (hB l j) k x
    have hab : HasDerivAt (fun t : ℝ => A (x + t • stdBasis k) i l * B (x + t • stdBasis k) l j)
        (partialDeriv (fun y => A y i l) k x * B (x + (0 : ℝ) • stdBasis k) l j +
          A (x + (0 : ℝ) • stdBasis k) i l * partialDeriv (fun y => B y l j) k x) 0 := ha.mul hb
    simpa [zero_smul, add_zero, matPartialDeriv] using hab
  have heq : (fun t : ℝ => (A (x + t • stdBasis k) * B (x + t • stdBasis k)) i j) =
      fun t => ∑ l : Fin n, A (x + t • stdBasis k) i l * B (x + t • stdBasis k) l j := by
    ext t; simp [Matrix.mul_apply]
  rw [heq] at h1
  have hu := h1.unique h2
  change partialDeriv (fun y => (A y * B y) i j) k x = _
  rw [hu]
  simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma matPartialDeriv_pow {n : ℕ} {A : Vec n → KMat n}
    (hA : ∀ i j, ContDiff ℝ 1 (fun x => A x i j)) (m : ℕ) (k : Fin n) (x : Vec n) :
    matPartialDeriv (fun y => A y ^ m) k x =
      ∑ p ∈ Finset.range m, A x ^ p * matPartialDeriv A k x * A x ^ (m - 1 - p) := by
  induction m with
  | zero =>
    ext i j
    have h1 := partialDeriv_eq_deriv_line (contDiff_const (c := (1 : KMat n) i j)) k x
    have h2 := hasDerivAt_const (0 : ℝ) ((1 : KMat n) i j)
    change partialDeriv (fun _ : Vec n => (1 : KMat n) i j) k x = 0
    exact h1.unique h2
  | succ m ih =>
    have hmul := matPartialDeriv_mul (contDiff_mat_pow hA m) hA k x
    have hrew : (fun y => A y ^ (m + 1)) = fun y => A y ^ m * A y := by ext y i j; rw [pow_succ]
    rw [hrew, hmul, ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpm : p < m := Finset.mem_range.mp hp
    have hexp : m - p = (m - 1 - p) + 1 := by omega
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← pow_succ, ← hexp, ← Matrix.mul_assoc]

private lemma matPartialDeriv_poly_eigenbasis {n : ℕ} {A : Vec n → KMat n}
    (hA : ∀ i j, ContDiff ℝ 1 (fun x => A x i j)) (x : Vec n) (hAx : (A x).IsHermitian)
    (P : Polynomial ℝ) (k i j : Fin n) :
    let U := hAx.eigenvectorUnitary.val
    let lam := hAx.eigenvalues
    (Matrix.transpose U * matPartialDeriv (fun y => Polynomial.aeval (A y) P) k x * U) i j =
      kDD P.eval (lam i) (lam j) * (Matrix.transpose U * matPartialDeriv A k x * U) i j := by
  dsimp only
  let U := hAx.eigenvectorUnitary.val
  let lam := hAx.eigenvalues
  have hdiag_pow : ∀ m : ℕ, Matrix.transpose U * A x ^ m * U = Matrix.diagonal (fun r => lam r ^ m) := fun m => by
    have h1 := kSym_pow (A x) hAx m
    rw [← h1]; unfold symMatFun
    calc Matrix.transpose U * (U * Matrix.diagonal (fun r => lam r ^ m) * Matrix.transpose U) * U
        = (Matrix.transpose U * U) * Matrix.diagonal (fun r => lam r ^ m) * (Matrix.transpose U * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun r => lam r ^ m) := by rw [kUnitary_left hAx, Matrix.one_mul, Matrix.mul_one]
  have hterm : ∀ (p q : ℕ) (B : KMat n),
      (Matrix.transpose U * (A x ^ p * B * A x ^ q) * U) i j =
        lam i ^ p * lam j ^ q * (Matrix.transpose U * B * U) i j := fun p q B => by
    have h1 : Matrix.transpose U * (A x ^ p * B * A x ^ q) * U =
        (Matrix.transpose U * A x ^ p * U) * (Matrix.transpose U * B * U) * (Matrix.transpose U * A x ^ q * U) := by
      have hUr := kUnitary_right hAx
      calc Matrix.transpose U * (A x ^ p * B * A x ^ q) * U
          = Matrix.transpose U * A x ^ p * (1 * B) * (1 * A x ^ q) * U := by
            simp only [Matrix.one_mul, Matrix.mul_assoc]
        _ = Matrix.transpose U * A x ^ p * ((U * Matrix.transpose U) * B) * ((U * Matrix.transpose U) * A x ^ q) * U := by
            rw [hUr]
        _ = (Matrix.transpose U * A x ^ p * U) * (Matrix.transpose U * B * U) * (Matrix.transpose U * A x ^ q * U) := by
            simp only [Matrix.mul_assoc]
    rw [h1, hdiag_pow p, hdiag_pow q]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun y => Polynomial.aeval (A y) (p + q)) =
        fun y => Polynomial.aeval (A y) p + Polynomial.aeval (A y) q := by ext y r s; simp
    rw [heq, matPartialDeriv_add (contDiff_mat_aeval hA p) (contDiff_mat_aeval hA q),
      Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hp, hq]
    have hdd_add : kDD (p + q).eval (lam i) (lam j) = kDD p.eval (lam i) (lam j) + kDD q.eval (lam i) (lam j) := by
      by_cases hij : lam i = lam j
      · rw [hij, kDD_self, kDD_self, kDD_self]
        have h1 : HasDerivAt (fun y => (p + q).eval y) (deriv p.eval (lam j) + deriv q.eval (lam j)) (lam j) := by
          simpa [Polynomial.eval_add] using
            (p.differentiableAt (x := lam j)).hasDerivAt.fun_add (q.differentiableAt (x := lam j)).hasDerivAt
        exact h1.deriv
      · simp only [kDD, if_neg hij, Polynomial.eval_add]; ring
    rw [hdd_add, add_mul]
  | monomial m a =>
    have heq : (fun y => Polynomial.aeval (A y) (Polynomial.monomial m a)) =
        fun y => a • (A y ^ m) := by
      ext y r s; simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [heq, matPartialDeriv_smul_const (contDiff_mat_pow hA m), matPartialDeriv_pow hA m,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    have hsum : ∑ p ∈ Finset.range m,
          (Matrix.transpose U * (A x ^ p * matPartialDeriv A k x * A x ^ (m - 1 - p)) * U) i j =
        (∑ p ∈ Finset.range m, lam i ^ p * lam j ^ (m - 1 - p)) *
          (Matrix.transpose U * matPartialDeriv A k x * U) i j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => hterm p (m - 1 - p) (matPartialDeriv A k x)
    rw [hsum, ← mul_assoc]
    congr 1
    have hdd_m : kDD (Polynomial.monomial m a).eval (lam i) (lam j) =
        a * ∑ p ∈ Finset.range m, lam i ^ p * lam j ^ (m - 1 - p) := by
      have hfn : (Polynomial.monomial m a).eval = fun y => a * y ^ m := by
        ext y; simp [Polynomial.eval_monomial]
      rw [hfn]
      by_cases hij : lam i = lam j
      · rw [hij, kDD_self]
        have hd := (hasDerivAt_pow m (lam j)).const_mul a
        rw [hd.deriv]
        have hcs : ∑ p ∈ Finset.range m, lam j ^ p * lam j ^ (m - 1 - p) = (m : ℝ) * lam j ^ (m - 1) := by
          cases m with
          | zero => simp
          | succ m' =>
            have h1 : ∀ p ∈ Finset.range (m' + 1), lam j ^ p * lam j ^ (m' + 1 - 1 - p) = lam j ^ m' := by
              intro p hp
              rw [← pow_add]; congr 1
              have : p ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp); omega
            rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp
        rw [hcs]
      · rw [kDD, if_neg hij]
        have hgeom : (∑ p ∈ Finset.range m, lam i ^ p * lam j ^ (m - 1 - p)) * (lam j - lam i) =
            lam j ^ m - lam i ^ m := by
          have h1 := geom_sum₂_mul (lam j) (lam i) m
          have hswap : ∑ p ∈ Finset.range m, lam i ^ p * lam j ^ (m - 1 - p) =
              ∑ p ∈ Finset.range m, lam j ^ p * lam i ^ (m - 1 - p) := by
            cases m with
            | zero => simp
            | succ m' =>
              rw [← Finset.sum_range_reflect]
              refine Finset.sum_congr rfl fun p hp => ?_
              have hle : p ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
              have h1' : m' + 1 - 1 - p = m' - p := by omega
              have h2' : m' + 1 - 1 - (m' - p) = p := by omega
              rw [h1', h2', mul_comm]
          rw [hswap]; exact h1
        have hne : lam j - lam i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
        rw [div_eq_iff hne]
        rw [← mul_sub, ← hgeom]; ring
    rw [hdd_m]

/-! ### `∇J ∈ L²(γ_n)`, Spectral `C¹` Regularity, and Kipp–Milman Cutoff Limit -/

private lemma jacobianMat_contDiff {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max) (i j : Fin n) :
    ContDiff ℝ ∞ (fun x => jacobianMat T x i j) := by
  have hTi : ContDiff ℝ ∞ (fun x => T x i) :=
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp hT.smooth
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (fun x => T x i)) :=
    hTi.fderiv_right (by simp)
  exact hfd.clm_apply contDiff_const

private lemma kHasCompactSupport_sq {n : ℕ} {f : Vec n → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => f x ^ 2) := by
  have h : (fun x => f x ^ 2) = f * f := by ext x; simp [sq]
  rw [h]; exact hf.mul_right

private lemma kHasCompactSupport_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Vec n → ℝ)
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma kHasCompactSupport_matPartialDeriv {n : ℕ} {A : Vec n → KMat n}
    (i j k : Fin n) (hA : HasCompactSupport (fun x => A x i j)) :
    HasCompactSupport (fun x => matPartialDeriv A k x i j) := by
  have h1 : HasCompactSupport (fun x => fderiv ℝ (fun y => A y i j) x) := hA.fderiv ℝ
  exact h1.comp_left (g := fun L : Vec n →L[ℝ] ℝ => L (stdBasis k)) (by simp)

private lemma kInv_continuous {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max) :
    Continuous (fun x => (jacobianMat T x)⁻¹) := by
  have hJ_cont : Continuous (jacobianMat T) :=
    continuous_pi fun a => continuous_pi fun b => (jacobianMat_contDiff hT a b).continuous
  have hdet_ne : ∀ x, (jacobianMat T x).det ≠ 0 := fun x => by
    have hpos : 0 < (jacobianMat T x).det := by
      have hprod : (jacobianMat T x).det = ∏ i : Fin n, kLambda hT x i := by
        have h1 := kSym_id (jacobianMat T x) (hT.jac_bounds x).1
        conv_lhs => rw [← h1]
        unfold symMatFun
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, ← Matrix.det_mul,
          kUnitary_right (hT.jac_bounds x).1, Matrix.det_one, one_mul]
        rfl
      rw [hprod]; exact Finset.prod_pos fun i _ => kLambda_pos hT x i
    exact hpos.ne'
  have heq : (fun x => (jacobianMat T x)⁻¹) = fun x => (jacobianMat T x).det⁻¹ • (jacobianMat T x).adjugate := by
    ext x i j; rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv']
  rw [heq]
  exact ((hJ_cont.matrix_det).inv₀ hdet_ne).smul hJ_cont.matrix_adjugate

private lemma kInv_bilin_bound {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max) (x u v : Vec n) :
    |∑ k : Fin n, ∑ l : Fin n, u k * (jacobianMat T x)⁻¹ k l * v l| ≤
      c_min⁻¹ * Real.sqrt (eucSqNorm u) * Real.sqrt (eucSqNorm v) := by
  let hJx := (hT.jac_bounds x).1
  let U := hJx.eigenvectorUnitary.val
  let lam := hJx.eigenvalues
  have hinv := kSym_inv (jacobianMat T x) hJx (kLambda_pos hT x)
  let u' : Vec n := fun a => ∑ k : Fin n, U k a * u k
  let v' : Vec n := fun a => ∑ l : Fin n, U l a * v l
  have hform : (∑ k, ∑ l, u k * (jacobianMat T x)⁻¹ k l * v l) = ∑ a : Fin n, (lam a)⁻¹ * u' a * v' a := by
    rw [hinv]; unfold symMatFun
    change (∑ k, ∑ l, u k * (U * Matrix.diagonal (fun a => (lam a)⁻¹) * Matrix.transpose U) k l * v l) = _
    have hmul : ∀ k l, (U * Matrix.diagonal (fun a => (lam a)⁻¹) * Matrix.transpose U) k l =
        ∑ a : Fin n, U k a * (lam a)⁻¹ * U l a := fun k l => by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp_rw [hmul, Finset.mul_sum, Finset.sum_mul]
    calc ∑ k, ∑ l, ∑ a, u k * (U k a * (lam a)⁻¹ * U l a) * v l
        = ∑ k, ∑ a, ∑ l, u k * (U k a * (lam a)⁻¹ * U l a) * v l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ k, ∑ l, u k * (U k a * (lam a)⁻¹ * U l a) * v l := Finset.sum_comm
      _ = ∑ a, (lam a)⁻¹ * u' a * v' a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp only [u', v']; simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hnorm : ∀ w : Vec n, eucSqNorm (fun a => ∑ k : Fin n, U k a * w k) = eucSqNorm w := fun w => by
    unfold eucSqNorm
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    calc ∑ a, ∑ k₁, ∑ k₂, U k₁ a * w k₁ * (U k₂ a * w k₂)
        = ∑ k₁, ∑ a, ∑ k₂, U k₁ a * w k₁ * (U k₂ a * w k₂) := Finset.sum_comm
      _ = ∑ k₁, ∑ k₂, ∑ a, U k₁ a * w k₁ * (U k₂ a * w k₂) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k₁, ∑ k₂, (w k₁ * w k₂) * (U * Matrix.transpose U) k₁ k₂ := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by simp only [Matrix.transpose_apply]; ring
      _ = ∑ k₁, w k₁ * w k₁ := Finset.sum_congr rfl fun k₁ _ => by
          rw [kUnitary_right hJx]; simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hform]
  have hcmin_pos : 0 < c_min := hT.c_min_pos
  calc |∑ a, (lam a)⁻¹ * u' a * v' a|
      ≤ ∑ a, |(lam a)⁻¹ * u' a * v' a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, c_min⁻¹ * (|u' a| * |v' a|) := Finset.sum_le_sum fun a _ => by
        have hla_pos : 0 < lam a := kLambda_pos hT x a
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hla_pos), mul_assoc]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hcmin_pos (kLambda_bounds hT x a).1) (by positivity)
    _ = c_min⁻¹ * ∑ a, |u' a| * |v' a| := (Finset.mul_sum _ _ _).symm
    _ ≤ c_min⁻¹ * (Real.sqrt (eucSqNorm u') * Real.sqrt (eucSqNorm v')) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := fun a => |u' a|) (g := fun a => |v' a|)
        have hsq1 : (∑ a : Fin n, |u' a| ^ 2) = eucSqNorm u' := by simp [eucSqNorm, sq_abs]
        have hsq2 : (∑ a : Fin n, |v' a| ^ 2) = eucSqNorm v' := by simp [eucSqNorm, sq_abs]
        rw [hsq1, hsq2] at hcs
        have hrt := Real.le_sqrt_of_sq_le hcs
        rwa [Real.sqrt_mul (eucSqNorm_nonneg u')] at hrt
    _ = c_min⁻¹ * Real.sqrt (eucSqNorm u) * Real.sqrt (eucSqNorm v) := by
        rw [hnorm u, hnorm v, mul_assoc]

private lemma kTrace_conj_inv_deriv {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max) (x : Vec n) (r s : Fin n) :
    let hJx := (hT.jac_bounds x).1
    let U := hJx.eigenvectorUnitary.val
    let lam := hJx.eigenvalues
    let M : Fin n → KMat n := fun t => Matrix.transpose U * matPartialDeriv (jacobianMat T) t x * U
    ((jacobianMat T x)⁻¹ * matPartialDeriv (jacobianMat T) r x * (jacobianMat T x)⁻¹ *
      matPartialDeriv (jacobianMat T) s x).trace =
      ∑ a : Fin n, ∑ b : Fin n, (lam a)⁻¹ * (lam b)⁻¹ * M r a b * M s a b := by
  dsimp only
  let J := jacobianMat T
  let hJx := (hT.jac_bounds x).1
  let U := hJx.eigenvectorUnitary.val
  let lam := hJx.eigenvalues
  let M : Fin n → KMat n := fun t => Matrix.transpose U * matPartialDeriv J t x * U
  have hinv := kSym_inv (J x) hJx (kLambda_pos hT x)
  have hsym_t : ∀ t, Matrix.transpose (matPartialDeriv J t x) = matPartialDeriv J t x := fun t => by
    ext a b; simp only [Matrix.transpose_apply]
    have hJsym : (fun y => J y b a) = fun y => J y a b := by
      ext y; have := congrFun (congrFun (hT.jac_bounds y).1 a) b
      simpa [Matrix.conjTranspose_apply] using this
    exact congrFun (congrArg (fun f => partialDeriv f t) hJsym) x
  have hsymM : ∀ t, Matrix.transpose (M t) = M t := fun t => by
    dsimp only [M]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym_t t, Matrix.mul_assoc]
  have hinv_u : Matrix.transpose U * (J x)⁻¹ * U = Matrix.diagonal (fun a => (lam a)⁻¹) := by
    rw [hinv]; unfold symMatFun
    calc Matrix.transpose U * (U * Matrix.diagonal (fun a => (lam a)⁻¹) * Matrix.transpose U) * U
        = (Matrix.transpose U * U) * Matrix.diagonal (fun a => (lam a)⁻¹) * (Matrix.transpose U * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a => (lam a)⁻¹) := by rw [kUnitary_left hJx, Matrix.one_mul, Matrix.mul_one]
  have hconj : Matrix.transpose U * ((J x)⁻¹ * matPartialDeriv J r x * (J x)⁻¹ * matPartialDeriv J s x) * U =
      Matrix.diagonal (fun a => (lam a)⁻¹) * M r * Matrix.diagonal (fun a => (lam a)⁻¹) * M s := by
    rw [← hinv_u]; dsimp only [M]
    have hUr := kUnitary_right hJx
    calc Matrix.transpose U * ((J x)⁻¹ * matPartialDeriv J r x * (J x)⁻¹ * matPartialDeriv J s x) * U
        = Matrix.transpose U * (J x)⁻¹ * (1 * matPartialDeriv J r x) * (1 * (J x)⁻¹) * (1 * matPartialDeriv J s x) * U := by
          simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = Matrix.transpose U * (J x)⁻¹ * ((U * Matrix.transpose U) * matPartialDeriv J r x) *
            ((U * Matrix.transpose U) * (J x)⁻¹) * ((U * Matrix.transpose U) * matPartialDeriv J s x) * U := by
          rw [hUr]
      _ = _ := by simp only [Matrix.mul_assoc]
  have htr1 : ((J x)⁻¹ * matPartialDeriv J r x * (J x)⁻¹ * matPartialDeriv J s x).trace =
      (Matrix.transpose U * ((J x)⁻¹ * matPartialDeriv J r x * (J x)⁻¹ * matPartialDeriv J s x) * U).trace := by
    symm
    rw [Matrix.trace_mul_cycle, kUnitary_right hJx, Matrix.one_mul]
  rw [htr1, hconj, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hba : M s b a = M s a b := by
    have := congrFun (congrFun (hsymM s) a) b; simpa [Matrix.transpose_apply] using this
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hba]; ring

private lemma kPoly_contDiff (Q : Polynomial ℝ) : ContDiff ℝ 1 Q.eval := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have : (p + q).eval = fun y => p.eval y + q.eval y := by ext y; simp
    rw [this]; exact hp.add hq
  | monomial d a =>
    have : (Polynomial.monomial d a).eval = fun y => a * y ^ d := by ext y; simp [Polynomial.eval_monomial]
    rw [this]; exact contDiff_const.mul (contDiff_id.pow d)

set_option maxHeartbeats 800000 in
private lemma nablaJ_cutoff_bound
    {n : ℕ} {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    {B : ℝ} (hB_pos : 0 < B)
    (hB_grad : ∀ N : ℝ, 1 ≤ N → ∀ x : Vec n, eucSqNorm (gradVec (radialBump n N) x) ≤ B / N ^ 2)
    (N : ℝ) (hN : 1 ≤ N) :
    (∫ x, (radialBump n N x) ^ 2 * kEnergy (jacobianMat T) x ∂(stdGaussianMeasure n)) ≤
      2 * c_max ^ 2 * ((n : ℝ) + 2 * (n : ℝ) * c_max ^ 2 / c_min ^ 2 * B) := by
  letI := kGaussian_probability hf hT
  let μ := stdGaussianMeasure n
  let J := jacobianMat T
  have hJ_cd : ∀ i j, ContDiff ℝ ∞ (fun x => J x i j) := jacobianMat_contDiff hT
  have hJ_c1 : ∀ i j, ContDiff ℝ 1 (fun x => J x i j) := fun i j => (hJ_cd i j).of_le (by simp)
  have hJ_d_cont : ∀ i j k, Continuous (fun x => matPartialDeriv J k x i j) := fun i j k =>
    ((hJ_c1 i j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hE_cont : Continuous (kEnergy J) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => (hJ_d_cont i j k).pow 2
  have hcont_inv : Continuous (fun x => (J x)⁻¹) := kInv_continuous hT
  have hN_pos : 0 < N := by linarith
  let χ : Vec n → ℝ := radialBump n N
  let A : Vec n → KMat n := fun x => (χ x ^ 2) • (1 : KMat n)
  have hA_cd : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j) ∧ HasCompactSupport (fun x => A x i j) := fun i j => by
    have h1 : ContDiff ℝ ∞ (fun x => χ x ^ 2) := (radialBump_contDiff N).pow 2
    have h2 : HasCompactSupport (fun x => χ x ^ 2) := kHasCompactSupport_sq (radialBump_hasCompactSupport hN_pos)
    by_cases hij : i = j
    · subst hij; simpa [A] using ⟨h1, h2⟩
    · simpa [A, Matrix.one_apply, hij] using ⟨contDiff_const, HasCompactSupport.zero⟩
  have hA_herm : ∀ x, (A x).IsHermitian := fun x => by
    unfold A Matrix.IsHermitian; simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hkm := hT.km_identity A hA_cd hA_herm
  -- Term 0 (LHS): `tr(A x) = n * χ(x)^2 ≤ n`
  have hLHS_le : (∫ x, (A x).trace ∂μ) ≤ (n : ℝ) := by
    have htr : ∀ x, (A x).trace = (n : ℝ) * χ x ^ 2 := fun x => by simp [A, Matrix.trace]
    simp_rw [htr]
    have hint : Integrable (fun x => (n : ℝ) * χ x ^ 2) μ :=
      (integrable_const (n : ℝ)).mono'
        ((continuous_const.mul ((radialBump_contDiff N).continuous.pow 2)).aestronglyMeasurable)
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 : χ x ^ 2 ≤ 1 := by nlinarith [radialBump_nonneg N x, radialBump_le_one N x]
          nlinarith)
    exact (integral_mono hint (integrable_const (n : ℝ)) fun x => by
      have h1 : χ x ^ 2 ≤ 1 := by nlinarith [radialBump_nonneg N x, radialBump_le_one N x]
      nlinarith).trans (by simp [integral_const])
  -- Term 1: `tr(A J D²V(T) J) ≥ 0`
  have hT1_nn : 0 ≤ ∫ x, (A x * J x * hessMat V (T x) * J x).trace ∂μ := by
    refine integral_nonneg fun x => ?_
    have hsymJ : Matrix.transpose (J x) = J x := by
      have h := (hT.jac_bounds x).1.eq
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have htr : (A x * J x * hessMat V (T x) * J x).trace =
        χ x ^ 2 * ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          J x i r * hessMat V (T x) i j * J x j r := by
      simp only [A, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1; rw [Matrix.trace]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hri : J x r i = J x i r := by
        have := congrFun (congrFun hsymJ i) r; simpa [Matrix.transpose_apply] using this
      rw [hri]
    rw [htr]
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun r _ => ?_)
    have hle := hV.hess_lower (T x) (fun i => J x i r)
    have hpos : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        J x i r * (α • (1 : KMat n)) i j * J x j r := by
      refine Finset.sum_nonneg fun i _ => ?_
      have hi : ∑ j : Fin n, J x i r * (α • (1 : KMat n)) i j * J x j r = α * (J x i r) ^ 2 := by
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
      rw [hi]; exact mul_nonneg hV.alpha_pos.le (sq_nonneg _)
    exact hpos.trans hle
  -- Term 2 + Term 3 pointwise lower bound
  have hT23_pt : ∀ x,
      (1 / (2 * c_max ^ 2)) * (χ x ^ 2 * kEnergy J x) -
        2 * (n : ℝ) * c_max ^ 2 / c_min ^ 2 * (B / N ^ 2) ≤
      (∑ i : Fin n, ∑ j : Fin n, A x i j *
        ((J x)⁻¹ * matPartialDeriv J i x * (J x)⁻¹ * matPartialDeriv J j x).trace) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        matPartialDeriv A k x i j * (J x)⁻¹ k l * matPartialDeriv J l x i j) := by
    intro x
    have hcmax_pos : 0 < c_max := hT.c_min_pos.trans_le hT.c_min_le_max
    have hcmin_pos : 0 < c_min := hT.c_min_pos
    let hJx := (hT.jac_bounds x).1
    let U := hJx.eigenvectorUnitary.val
    let lam := hJx.eigenvalues
    -- Term 2 ≥ `c_max⁻² * χ x ^ 2 * kEnergy J x`
    have hT2_ge : (1 / c_max ^ 2) * (χ x ^ 2 * kEnergy J x) ≤
        ∑ i : Fin n, ∑ j : Fin n, A x i j *
          ((J x)⁻¹ * matPartialDeriv J i x * (J x)⁻¹ * matPartialDeriv J j x).trace := by
      have hdiagA : (∑ i : Fin n, ∑ j : Fin n, A x i j *
            ((J x)⁻¹ * matPartialDeriv J i x * (J x)⁻¹ * matPartialDeriv J j x).trace) =
          χ x ^ 2 * ∑ r : Fin n, ((J x)⁻¹ * matPartialDeriv J r x * (J x)⁻¹ * matPartialDeriv J r x).trace := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by simp [A, Matrix.one_apply]
      rw [hdiagA]
      have htr_r : ∀ r : Fin n,
          (1 / c_max ^ 2) * (∑ a : Fin n, ∑ b : Fin n, (matPartialDeriv J r x a b) ^ 2) ≤
            ((J x)⁻¹ * matPartialDeriv J r x * (J x)⁻¹ * matPartialDeriv J r x).trace := fun r => by
        have htr_eq := kTrace_conj_inv_deriv hT x r r
        dsimp only at htr_eq
        rw [htr_eq]
        let M := Matrix.transpose U * matPartialDeriv J r x * U
        have hrot : (∑ a : Fin n, ∑ b : Fin n, (matPartialDeriv J r x a b) ^ 2) =
            ∑ a : Fin n, ∑ b : Fin n, M a b ^ 2 := by
          have h1 : (∑ a, ∑ b, (matPartialDeriv J r x a b) ^ 2) = kDot (matPartialDeriv J r x) (matPartialDeriv J r x) := by
            simp [kDot, sq]
          have h2 : (∑ a, ∑ b, M a b ^ 2) = kDot M M := by simp [kDot, sq]
          rw [h1, h2]; dsimp only [M]
          rw [kDot_rot _ _ U (kUnitary_right hJx),
            kDot_rot_left _ _ (Matrix.transpose U) (by rw [Matrix.transpose_transpose]; exact kUnitary_right hJx)]
        rw [hrot, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        have hla := kLambda_bounds hT x a
        have hlb := kLambda_bounds hT x b
        have hinv_le : 1 / c_max ^ 2 ≤ (lam a)⁻¹ * (lam b)⁻¹ := by
          rw [one_div, ← inv_pow, sq]
          exact mul_le_mul (inv_anti₀ (kLambda_pos hT x a) hla.2)
            (inv_anti₀ (kLambda_pos hT x b) hlb.2) (inv_nonneg.mpr hcmax_pos.le) (inv_nonneg.mpr (kLambda_pos hT x a).le)
        have hmul := mul_le_mul_of_nonneg_right hinv_le (sq_nonneg (M a b))
        dsimp only [M, U, lam, hJx] at hmul ⊢
        nlinarith
      have hsum_r := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => htr_r r
      rw [← Finset.mul_sum] at hsum_r
      have heq_E : (∑ r : Fin n, ∑ a : Fin n, ∑ b : Fin n, (matPartialDeriv J r x a b) ^ 2) = kEnergy J x := by
        unfold kEnergy
        calc ∑ r, ∑ a, ∑ b, matPartialDeriv J r x a b ^ 2
            = ∑ a, ∑ r, ∑ b, matPartialDeriv J r x a b ^ 2 := Finset.sum_comm
          _ = ∑ a, ∑ b, ∑ r, matPartialDeriv J r x a b ^ 2 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [heq_E] at hsum_r
      have := mul_le_mul_of_nonneg_left hsum_r (sq_nonneg (χ x))
      linarith
    -- Term 3 bound
    have hT3_abs : |∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          matPartialDeriv A k x i j * (J x)⁻¹ k l * matPartialDeriv J l x i j| ≤
        (1 / (2 * c_max ^ 2)) * (χ x ^ 2 * kEnergy J x) +
          2 * (n : ℝ) * c_max ^ 2 / c_min ^ 2 * (B / N ^ 2) := by
      have hAd : ∀ k i j, matPartialDeriv A k x i j =
          if i = j then 2 * χ x * partialDeriv χ k x else 0 := fun k i j => by
        by_cases hij : i = j
        · subst hij
          have h1 := partialDeriv_eq_deriv_line ((radialBump_contDiff N).pow 2 |>.of_le (by simp)) k x
          have h2 := (partialDeriv_eq_deriv_line ((radialBump_contDiff N).of_le (by simp)) k x).pow 2
          have hu : partialDeriv (fun y => χ y ^ 2) k x = 2 * χ x * partialDeriv χ k x := by
            have := h1.unique h2; simpa [zero_smul, add_zero, mul_comm, mul_left_comm, mul_assoc] using this
          simpa [A, matPartialDeriv] using hu
        · have h0 : (fun t : ℝ => A (x + t • stdBasis k) i j) = fun _ => 0 := by ext t; simp [A, hij]
          have h1 := partialDeriv_eq_deriv_line (hA_cd i j |>.1.of_le (by simp)) k x
          rw [h0] at h1
          have hu := h1.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
          change partialDeriv (fun y => A y i j) k x = if i = j then _ else 0
          rw [if_neg hij]; exact hu
      have hrew3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            matPartialDeriv A k x i j * (J x)⁻¹ k l * matPartialDeriv J l x i j) =
          ∑ i : Fin n, 2 * χ x * ∑ k : Fin n, ∑ l : Fin n,
            partialDeriv χ k x * (J x)⁻¹ k l * matPartialDeriv J l x i i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hj_eq : (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              matPartialDeriv A k x i j * (J x)⁻¹ k l * matPartialDeriv J l x i j) =
            ∑ k : Fin n, ∑ l : Fin n, (2 * χ x * partialDeriv χ k x) * (J x)⁻¹ k l * matPartialDeriv J l x i i := by
          rw [Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hAd k i i, if_pos rfl]
          · intro j _ hji
            refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by rw [hAd k i j, if_neg hji.symm]; ring
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hj_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hrew3]
      have hstep_i : ∀ i : Fin n,
          |2 * χ x * ∑ k : Fin n, ∑ l : Fin n, partialDeriv χ k x * (J x)⁻¹ k l * matPartialDeriv J l x i i| ≤
            (1 / (2 * c_max ^ 2)) * (χ x ^ 2 * ∑ l : Fin n, (matPartialDeriv J l x i i) ^ 2) +
              2 * c_max ^ 2 / c_min ^ 2 * (B / N ^ 2) := fun i => by
        have hχ_nn : 0 ≤ χ x := radialBump_nonneg N x
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hχ_nn]
        have hb := kInv_bilin_bound hT x (gradVec χ x) (fun l => matPartialDeriv J l x i i)
        have h1 := mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hχ_nn)
        have hg := hB_grad N hN x
        have hrt_g : Real.sqrt (eucSqNorm (gradVec χ x)) ≤ Real.sqrt (B / N ^ 2) := Real.sqrt_le_sqrt hg
        have h2 : 2 * χ x * (c_min⁻¹ * Real.sqrt (eucSqNorm (gradVec χ x)) *
              Real.sqrt (∑ l : Fin n, (matPartialDeriv J l x i i) ^ 2)) ≤
            2 * (χ x * Real.sqrt (∑ l : Fin n, (matPartialDeriv J l x i i) ^ 2) / (Real.sqrt 2 * c_max)) *
              (Real.sqrt 2 * c_max / c_min * Real.sqrt (B / N ^ 2)) := by
          have hrew : 2 * (χ x * Real.sqrt (∑ l : Fin n, (matPartialDeriv J l x i i) ^ 2) / (Real.sqrt 2 * c_max)) *
                (Real.sqrt 2 * c_max / c_min * Real.sqrt (B / N ^ 2)) =
              2 * χ x * (c_min⁻¹ * Real.sqrt (B / N ^ 2) *
                Real.sqrt (∑ l : Fin n, (matPartialDeriv J l x i i) ^ 2)) := by
            have hrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            field_simp [hrt2, hcmax_pos.ne', hcmin_pos.ne']
          rw [hrew]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrt_g (inv_nonneg.mpr hcmin_pos.le)) (Real.sqrt_nonneg _))
            (mul_nonneg (by norm_num) hχ_nn)
        have hyoung : 2 * (χ x * Real.sqrt (∑ l : Fin n, (matPartialDeriv J l x i i) ^ 2) / (Real.sqrt 2 * c_max)) *
              (Real.sqrt 2 * c_max / c_min * Real.sqrt (B / N ^ 2)) ≤
            (χ x * Real.sqrt (∑ l : Fin n, (matPartialDeriv J l x i i) ^ 2) / (Real.sqrt 2 * c_max)) ^ 2 +
              (Real.sqrt 2 * c_max / c_min * Real.sqrt (B / N ^ 2)) ^ 2 := by
          nlinarith [sq_nonneg ((χ x * Real.sqrt (∑ l : Fin n, (matPartialDeriv J l x i i) ^ 2) / (Real.sqrt 2 * c_max)) -
            (Real.sqrt 2 * c_max / c_min * Real.sqrt (B / N ^ 2)))]
        have hsq1 : (χ x * Real.sqrt (∑ l : Fin n, (matPartialDeriv J l x i i) ^ 2) / (Real.sqrt 2 * c_max)) ^ 2 =
            (1 / (2 * c_max ^ 2)) * (χ x ^ 2 * ∑ l : Fin n, (matPartialDeriv J l x i i) ^ 2) := by
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
        have hsq2 : (Real.sqrt 2 * c_max / c_min * Real.sqrt (B / N ^ 2)) ^ 2 =
            2 * c_max ^ 2 / c_min ^ 2 * (B / N ^ 2) := by
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            Real.sq_sqrt (by positivity : 0 ≤ B / N ^ 2)]
        have hchain := (h1.trans h2).trans hyoung
        rw [hsq1, hsq2] at hchain; exact hchain
      calc |∑ i : Fin n, 2 * χ x * ∑ k : Fin n, ∑ l : Fin n, partialDeriv χ k x * (J x)⁻¹ k l * matPartialDeriv J l x i i|
          ≤ ∑ i : Fin n, |2 * χ x * ∑ k : Fin n, ∑ l : Fin n, partialDeriv χ k x * (J x)⁻¹ k l * matPartialDeriv J l x i i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ((1 / (2 * c_max ^ 2)) * (χ x ^ 2 * ∑ l : Fin n, (matPartialDeriv J l x i i) ^ 2) +
              2 * c_max ^ 2 / c_min ^ 2 * (B / N ^ 2)) := Finset.sum_le_sum fun i _ => hstep_i i
        _ = (1 / (2 * c_max ^ 2)) * (χ x ^ 2 * ∑ i : Fin n, ∑ l : Fin n, (matPartialDeriv J l x i i) ^ 2) +
              2 * (n : ℝ) * c_max ^ 2 / c_min ^ 2 * (B / N ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        _ ≤ (1 / (2 * c_max ^ 2)) * (χ x ^ 2 * kEnergy J x) + 2 * (n : ℝ) * c_max ^ 2 / c_min ^ 2 * (B / N ^ 2) := by
            have hdiag_le : ∑ i : Fin n, ∑ l : Fin n, (matPartialDeriv J l x i i) ^ 2 ≤ kEnergy J x := by
              unfold kEnergy
              refine Finset.sum_le_sum fun i _ => ?_
              exact Finset.single_le_sum (f := fun j => ∑ l : Fin n, (matPartialDeriv J l x i j) ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
            have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiag_le (sq_nonneg (χ x))) (by positivity : 0 ≤ 1 / (2 * c_max ^ 2))
            linarith
    have hneg := (abs_le.mp hT3_abs).1
    have hhalf : (1 / (2 * c_max ^ 2)) * (χ x ^ 2 * kEnergy J x) =
        (1 / c_max ^ 2) * (χ x ^ 2 * kEnergy J x) - (1 / (2 * c_max ^ 2)) * (χ x ^ 2 * kEnergy J x) := by ring
    linarith
  -- Integrate `hT23_pt` over `μ`
  have hT2_supp : HasCompactSupport (fun x => ∑ i : Fin n, ∑ j : Fin n, A x i j *
      ((J x)⁻¹ * matPartialDeriv J i x * (J x)⁻¹ * matPartialDeriv J j x).trace) :=
    kHasCompactSupport_sum _ _ fun i _ => kHasCompactSupport_sum _ _ fun j _ => (hA_cd i j).2.mul_right
  have hT2_cont : Continuous (fun x => ∑ i : Fin n, ∑ j : Fin n, A x i j *
      ((J x)⁻¹ * matPartialDeriv J i x * (J x)⁻¹ * matPartialDeriv J j x).trace) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hA_cd i j).1.continuous.mul (Continuous.matrix_trace <|
        ((hcont_inv.matrix_mul (continuous_pi fun a => continuous_pi fun b => hJ_d_cont a b i)).matrix_mul hcont_inv).matrix_mul
          (continuous_pi fun a => continuous_pi fun b => hJ_d_cont a b j))
  have hT3_supp : HasCompactSupport (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      matPartialDeriv A k x i j * (J x)⁻¹ k l * matPartialDeriv J l x i j) :=
    kHasCompactSupport_sum _ _ fun i _ => kHasCompactSupport_sum _ _ fun j _ =>
      kHasCompactSupport_sum _ _ fun k _ => kHasCompactSupport_sum _ _ fun l _ =>
        ((kHasCompactSupport_matPartialDeriv i j k (hA_cd i j).2).mul_right (f' := fun x => (J x)⁻¹ k l)).mul_right
          (f' := fun x => matPartialDeriv J l x i j)
  have hT3_cont : Continuous (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      matPartialDeriv A k x i j * (J x)⁻¹ k l * matPartialDeriv J l x i j) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
        ((((((hA_cd i j).1.continuous_fderiv (by simp))).clm_apply continuous_const).mul
          (((continuous_apply l).comp (continuous_apply k)).comp hcont_inv)).mul (hJ_d_cont i j l))
  have hLHS_int : Integrable (fun x => χ x ^ 2 * kEnergy J x) μ :=
    (((radialBump_contDiff N).continuous.pow 2).mul hE_cont).integrable_of_hasCompactSupport
      ((kHasCompactSupport_sq (radialBump_hasCompactSupport hN_pos)).mul_right)
  have hT2_int : Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n, A x i j *
      ((J x)⁻¹ * matPartialDeriv J i x * (J x)⁻¹ * matPartialDeriv J j x).trace) μ :=
    hT2_cont.integrable_of_hasCompactSupport hT2_supp
  have hT3_int : Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      matPartialDeriv A k x i j * (J x)⁻¹ k l * matPartialDeriv J l x i j) μ :=
    hT3_cont.integrable_of_hasCompactSupport hT3_supp
  have hint_ineq := integral_mono ((hLHS_int.const_mul (1 / (2 * c_max ^ 2))).sub (integrable_const _))
    (hT2_int.add hT3_int) hT23_pt
  have hsub := integral_sub (hLHS_int.const_mul (1 / (2 * c_max ^ 2)))
    (integrable_const (μ := μ) (2 * (n : ℝ) * c_max ^ 2 / c_min ^ 2 * (B / N ^ 2)))
  have hadd := integral_add hT2_int hT3_int
  dsimp only [Pi.sub_apply, Pi.add_apply] at hint_ineq hsub hadd
  rw [hsub, hadd, integral_const_mul, integral_const, probReal_univ, one_smul] at hint_ineq
  have hN2 : B / N ^ 2 ≤ B := div_le_self hB_pos.le (by nlinarith)
  have hconst_le : 2 * (n : ℝ) * c_max ^ 2 / c_min ^ 2 * (B / N ^ 2) ≤
      2 * (n : ℝ) * c_max ^ 2 / c_min ^ 2 * B :=
    mul_le_mul_of_nonneg_left hN2 (by positivity)
  have hcomb : (1 / (2 * c_max ^ 2)) * ∫ x, χ x ^ 2 * kEnergy J x ∂μ ≤
      (n : ℝ) + 2 * (n : ℝ) * c_max ^ 2 / c_min ^ 2 * B := by linarith
  have hcmax2 : 0 < 2 * c_max ^ 2 := by have := hT.c_min_pos.trans_le hT.c_min_le_max; positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb hcmax2.le
  have hlhs_eq : (2 * c_max ^ 2) * ((1 / (2 * c_max ^ 2)) * ∫ x, χ x ^ 2 * kEnergy J x ∂μ) =
      ∫ x, χ x ^ 2 * kEnergy J x ∂μ := by rw [← mul_assoc, mul_one_div_cancel hcmax2.ne', one_mul]
  linarith

theorem nablaJ_integrable
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max) :
    Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv (jacobianMat T) k x i j) ^ 2)
      (stdGaussianMeasure n) := by
  letI := kGaussian_probability hf hT
  let μ := stdGaussianMeasure n
  let J := jacobianMat T
  have hJ_cd : ∀ i j, ContDiff ℝ ∞ (fun x => J x i j) := jacobianMat_contDiff hT
  have hJ_c1 : ∀ i j, ContDiff ℝ 1 (fun x => J x i j) := fun i j => (hJ_cd i j).of_le (by simp)
  have hJ_d_cont : ∀ i j k, Continuous (fun x => matPartialDeriv J k x i j) := fun i j k =>
    ((hJ_c1 i j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hE_cont : Continuous (kEnergy J) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => (hJ_d_cont i j k).pow 2
  obtain ⟨B, hB_pos, hB_grad⟩ := radialBump_grad_bound (n := n)
  have hbound_N : ∀ N : ℝ, 1 ≤ N →
      (∫ x, (radialBump n N x) ^ 2 * kEnergy J x ∂μ) ≤
        2 * c_max ^ 2 * ((n : ℝ) + 2 * (n : ℝ) * c_max ^ 2 / c_min ^ 2 * B) :=
    fun N hN => nablaJ_cutoff_bound hV hf hT hB_pos hB_grad N hN
  -- Monotone convergence over `m : ℕ` (`N = m + 1`)
  refine ⟨hE_cont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  change (∫⁻ x, ‖kEnergy J x‖ₑ ∂μ) < ⊤
  have hE_nn : ∀ x, 0 ≤ kEnergy J x := fun x =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have heq : (∫⁻ x, ‖kEnergy J x‖ₑ ∂μ) = ∫⁻ x, ENNReal.ofReal (kEnergy J x) ∂μ :=
    lintegral_congr fun x => Real.enorm_eq_ofReal (hE_nn x)
  rw [heq]
  let f_seq : ℕ → Vec n → ℝ≥0∞ := fun m x =>
    ({y : Vec n | eucSqNorm y ≤ ((m : ℝ) + 1) ^ 2}).indicator (fun y => ENNReal.ofReal (kEnergy J y)) x
  have hf_meas : ∀ m, Measurable (f_seq m) := fun m =>
    (ENNReal.measurable_ofReal.comp hE_cont.measurable).indicator
      (measurableSet_le continuous_eucSqNorm.measurable measurable_const)
  have hf_mono : Monotone f_seq := fun m₁ m₂ hm x => by
    dsimp only [f_seq]
    by_cases h1 : eucSqNorm x ≤ ((m₁ : ℝ) + 1) ^ 2
    · have h2 : eucSqNorm x ≤ ((m₂ : ℝ) + 1) ^ 2 := h1.trans (by
        have hcast : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm; nlinarith)
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h1]; exact bot_le
  have hsup : (fun x => ENNReal.ofReal (kEnergy J x)) = fun x => ⨆ m : ℕ, f_seq m x := by
    ext x
    refine le_antisymm ?_ (iSup_le fun m => by
      dsimp only [f_seq]; by_cases h : eucSqNorm x ≤ ((m : ℝ) + 1) ^ 2
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; exact bot_le)
    obtain ⟨m, hm⟩ := exists_nat_gt (eucSqNorm x)
    have hle : eucSqNorm x ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [eucSqNorm_nonneg x]
    calc ENNReal.ofReal (kEnergy J x) = f_seq m x := by dsimp only [f_seq]; rw [Set.indicator_of_mem hle]
      _ ≤ ⨆ k : ℕ, f_seq k x := le_iSup (fun k => f_seq k x) m
  rw [hsup, lintegral_iSup hf_meas hf_mono]
  let C_tot : ℝ := 2 * c_max ^ 2 * ((n : ℝ) + 2 * (n : ℝ) * c_max ^ 2 / c_min ^ 2 * B)
  refine lt_of_le_of_lt (iSup_le fun m => ?_) (ENNReal.ofReal_lt_top (r := C_tot))
  have hN : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpt : ∀ x, f_seq m x ≤ ENNReal.ofReal ((radialBump n ((m : ℝ) + 1) x) ^ 2 * kEnergy J x) := fun x => by
    dsimp only [f_seq]
    by_cases h : eucSqNorm x ≤ ((m : ℝ) + 1) ^ 2
    · rw [Set.indicator_of_mem h, radialBump_eq_one (by linarith) h, one_pow, one_mul]
    · rw [Set.indicator_of_notMem h]; exact bot_le
  have hint_m : Integrable (fun x => (radialBump n ((m : ℝ) + 1) x) ^ 2 * kEnergy J x) μ :=
    (((radialBump_contDiff ((m : ℝ) + 1)).continuous.pow 2).mul hE_cont).integrable_of_hasCompactSupport
      ((kHasCompactSupport_sq (radialBump_hasCompactSupport (by linarith))).mul_right)
  calc ∫⁻ x, f_seq m x ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal ((radialBump n ((m : ℝ) + 1) x) ^ 2 * kEnergy J x) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (∫ x, (radialBump n ((m : ℝ) + 1) x) ^ 2 * kEnergy J x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint_m (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hE_nn x))).symm
    _ ≤ ENNReal.ofReal C_tot := ENNReal.ofReal_le_ofReal (hbound_N ((m : ℝ) + 1) hN)

/-- **Daleckii–Krein `C¹` Regularity & Derivative Formula (public helper for §§7, 9, 10):**
For any `φ ∈ C¹(0, ∞)` and Kipp–Milman transport `T` with Jacobian `J = DT`,
the spectral matrix field `x ↦ φ(J(x))` is `C¹` entrywise, and its partial derivatives
in the eigenbasis of `J(x)` are given by `(Uᵀ ∂_k φ(J) U)_{ij} = φ[λ_i, λ_j] (Uᵀ ∂_k J U)_{ij}`. -/
theorem symMatFun_contDiff_one_and_deriv
    {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ 1 φ (Ioi 0)) :
    (∀ i j, ContDiff ℝ 1 (fun x => symMatFun (jacobianMat T x) (hT.jac_bounds x).1 φ i j)) ∧
    ∀ x k i j,
      let U := (hT.jac_bounds x).1.eigenvectorUnitary.val
      let lam := (hT.jac_bounds x).1.eigenvalues
      (Matrix.transpose U * matPartialDeriv (fun y => symMatFun (jacobianMat T y) (hT.jac_bounds y).1 φ) k x * U) i j =
        kDD φ (lam i) (lam j) * (Matrix.transpose U * matPartialDeriv (jacobianMat T) k x * U) i j := by
  let J := jacobianMat T
  have hJ_cd : ∀ i j, ContDiff ℝ 1 (fun x => J x i j) := fun i j => (jacobianMat_contDiff hT i j).of_le (by simp)
  have hJ_d_cont : ∀ i j k, Continuous (fun x => matPartialDeriv J k x i j) := fun i j k =>
    ((hJ_cd i j).continuous_fderiv (by simp)).clm_apply continuous_const
  -- Define candidate Daleckii–Krein derivative matrix `G k x = U * D(k, x) * Uᵀ`
  let G : Fin n → Vec n → KMat n := fun k x =>
    let U := (hT.jac_bounds x).1.eigenvectorUnitary.val
    let lam := (hT.jac_bounds x).1.eigenvalues
    let M : KMat n := Matrix.of fun a b =>
      kDD φ (lam a) (lam b) * (Matrix.transpose U * matPartialDeriv J k x * U) a b
    U * M * Matrix.transpose U
  -- For any `ε > 0`, pick polynomial `P` approximating `φ` in `C¹([c_min, c_max])`
  have hpoly_diff_val : ∀ (P : Polynomial ℝ) (ε : ℝ) (hε : 0 ≤ ε),
      (∀ y ∈ Icc c_min c_max, |P.eval y - φ y| ≤ ε) →
      ∀ x i j, |Polynomial.aeval (J x) P i j - kSpec hT φ x i j| ≤ Real.sqrt (n : ℝ) * ε := by
    intro P ε hε hP x i j
    have hdiff : Polynomial.aeval (J x) P - kSpec hT φ x =
        symMatFun (J x) (hT.jac_bounds x).1 (fun y => P.eval y - φ y) := by
      rw [← kSym_poly (J x) (hT.jac_bounds x).1 P]; dsimp only [kSpec]
      have : symMatFun (J x) (hT.jac_bounds x).1 (fun y => P.eval y - φ y) +
          symMatFun (J x) (hT.jac_bounds x).1 φ = symMatFun (J x) (hT.jac_bounds x).1 P.eval := by
        rw [← kSym_add]; congr 1; ext y; ring
      exact (eq_sub_of_add_eq this).symm
    have hsq : (Polynomial.aeval (J x) P i j - kSpec hT φ x i j) ^ 2 ≤ (n : ℝ) * ε ^ 2 := by
      have h1 : (Polynomial.aeval (J x) P i j - kSpec hT φ x i j) ^ 2 ≤
          ∑ a : Fin n, ∑ b : Fin n, (symMatFun (J x) (hT.jac_bounds x).1 (fun y => P.eval y - φ y) a b) ^ 2 := by
        have hij : Polynomial.aeval (J x) P i j - kSpec hT φ x i j =
            symMatFun (J x) (hT.jac_bounds x).1 (fun y => P.eval y - φ y) i j := by
          rw [← hdiff]; rfl
        rw [hij]
        exact (Finset.single_le_sum (f := fun b => (symMatFun (J x) (hT.jac_bounds x).1 (fun y => P.eval y - φ y) i b) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a => ∑ b, (symMatFun (J x) (hT.jac_bounds x).1 (fun y => P.eval y - φ y) a b) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      rw [kSym_frobSq] at h1
      have h2 : ∑ a : Fin n, (P.eval (kLambda hT x a) - φ (kLambda hT x a)) ^ 2 ≤ ∑ _a : Fin n, ε ^ 2 :=
        Finset.sum_le_sum fun a _ => by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (P.eval (kLambda hT x a) - φ (kLambda hT x a)), hε])
            (hP _ (kLambda_bounds hT x a))
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h2
      exact h1.trans h2
    have hrt := Real.le_sqrt_of_sq_le (by rwa [sq_abs] : |Polynomial.aeval (J x) P i j - kSpec hT φ x i j| ^ 2 ≤ (n : ℝ) * ε ^ 2)
    rwa [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hε] at hrt
  have hpoly_diff_G : ∀ (P : Polynomial ℝ) (ε : ℝ) (hε : 0 ≤ ε),
      (∀ u ∈ Icc c_min c_max, ∀ v ∈ Icc c_min c_max, |kDD P.eval u v - kDD φ u v| ≤ ε) →
      ∀ x k i j, |matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j - G k x i j| ≤
        ε * Real.sqrt (∑ a : Fin n, ∑ b : Fin n, (matPartialDeriv J k x a b) ^ 2) := by
    intro P ε hε hP x k i j
    let hJx := (hT.jac_bounds x).1
    let U := hJx.eigenvectorUnitary.val
    let lam := hJx.eigenvalues
    let D_diff : KMat n := Matrix.of fun a b =>
      (kDD P.eval (lam a) (lam b) - kDD φ (lam a) (lam b)) * (Matrix.transpose U * matPartialDeriv J k x * U) a b
    have hmat : matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x - G k x = U * D_diff * Matrix.transpose U := by
      have hconj : Matrix.transpose U * (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x - G k x) * U = D_diff := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
        ext a b
        have h1 := matPartialDeriv_poly_eigenbasis hJ_cd x hJx P k a b
        dsimp only at h1
        have h2 : (Matrix.transpose U * G k x * U) a b =
            kDD φ (lam a) (lam b) * (Matrix.transpose U * matPartialDeriv J k x * U) a b := by
          dsimp only [G]
          have hassoc : Matrix.transpose U * (U * (Matrix.of fun r s => kDD φ (lam r) (lam s) *
                (Matrix.transpose U * matPartialDeriv J k x * U) r s) * Matrix.transpose U) * U =
              (Matrix.transpose U * U) * (Matrix.of fun r s => kDD φ (lam r) (lam s) *
                (Matrix.transpose U * matPartialDeriv J k x * U) r s) * (Matrix.transpose U * U) := by
            simp only [Matrix.mul_assoc]
          rw [hassoc, kUnitary_left hJx, Matrix.one_mul, Matrix.mul_one]; rfl
        simp only [Matrix.sub_apply, h2, D_diff, Matrix.of_apply]
        dsimp only [U, lam]; rw [h1]; ring
      calc matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x - G k x
          = (U * Matrix.transpose U) * (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x - G k x) * (U * Matrix.transpose U) := by
            rw [kUnitary_right hJx, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Matrix.transpose U * (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x - G k x) * U) * Matrix.transpose U := by
            simp only [Matrix.mul_assoc]
        _ = U * D_diff * Matrix.transpose U := by rw [hconj]
    have hsq : (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j - G k x i j) ^ 2 ≤
        ε ^ 2 * ∑ a : Fin n, ∑ b : Fin n, (matPartialDeriv J k x a b) ^ 2 := by
      have h1 : (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j - G k x i j) ^ 2 ≤
          kDot (U * D_diff * Matrix.transpose U) (U * D_diff * Matrix.transpose U) := by
        have hij : matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j - G k x i j =
            (U * D_diff * Matrix.transpose U) i j := by rw [← hmat]; rfl
        rw [hij, kDot, sq]
        exact (Finset.single_le_sum (f := fun b => (U * D_diff * Matrix.transpose U) i b * (U * D_diff * Matrix.transpose U) i b)
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a => ∑ b, (U * D_diff * Matrix.transpose U) a b * (U * D_diff * Matrix.transpose U) a b)
            (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
      rw [kDot_rot _ _ (Matrix.transpose U) (by rw [Matrix.transpose_transpose]; exact kUnitary_left hJx),
        kDot_rot_left _ _ U (kUnitary_left hJx)] at h1
      have h2 : kDot D_diff D_diff ≤ ε ^ 2 * kDot (Matrix.transpose U * matPartialDeriv J k x * U)
          (Matrix.transpose U * matPartialDeriv J k x * U) := by
        unfold kDot; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        simp only [D_diff, Matrix.of_apply, ← sq, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (kDD P.eval (lam a) (lam b) - kDD φ (lam a) (lam b)), hε])
          (hP _ (kLambda_bounds hT x a) _ (kLambda_bounds hT x b))
      have h3 : kDot (Matrix.transpose U * matPartialDeriv J k x * U)
            (Matrix.transpose U * matPartialDeriv J k x * U) =
          ∑ a : Fin n, ∑ b : Fin n, (matPartialDeriv J k x a b) ^ 2 := by
        rw [kDot_rot _ _ U (kUnitary_right hJx),
          kDot_rot_left _ _ (Matrix.transpose U) (by rw [Matrix.transpose_transpose]; exact kUnitary_right hJx)]
        simp [kDot, sq]
      rw [h3] at h2; exact h1.trans h2
    have hrt := Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hsq :
      |matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j - G k x i j| ^ 2 ≤
        ε ^ 2 * ∑ a : Fin n, ∑ b : Fin n, (matPartialDeriv J k x a b) ^ 2)
    rwa [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε] at hrt
  -- Continuity of `G k x i j` everywhere (local uniform limit of continuous polynomial derivatives!)
  have hG_cont : ∀ k i j, Continuous (fun x => G k x i j) := fun k i j => by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [Metric.continuousAt_iff]
    intro δ hδ
    have hnorm_cont : Continuous (fun x => Real.sqrt (∑ a : Fin n, ∑ b : Fin n, (matPartialDeriv J k x a b) ^ 2)) :=
      (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (hJ_d_cont a b k).pow 2).sqrt
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn hnorm_cont.continuousOn
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    obtain ⟨P, _, hP_dd⟩ := exists_poly_approx_c1 hT.c_min_pos hT.c_min_le_max hφ (ε := δ / (3 * M')) (by positivity)
    have hP_cont : Continuous (fun x => matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j) :=
      ((contDiff_mat_aeval hJ_cd P i j).continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hP_cont.continuousAt (δ / 3) (by positivity)
    refine ⟨min r 1, lt_min hr_pos zero_lt_one, fun x hx => ?_⟩
    rw [Real.dist_eq]
    have hx_ball : x ∈ Metric.closedBall x₀ 1 := by
      rw [Metric.mem_closedBall]; exact (lt_of_lt_of_le hx (min_le_right _ _)).le
    have hx0_ball : x₀ ∈ Metric.closedBall x₀ 1 := Metric.mem_closedBall_self zero_le_one
    have h1 := hpoly_diff_G P (δ / (3 * M')) (by positivity) hP_dd x k i j
    have h2 := hpoly_diff_G P (δ / (3 * M')) (by positivity) hP_dd x₀ k i j
    have h3 : |matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j -
        matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x₀ i j| < δ / 3 := by
      simpa [Real.dist_eq] using hr (lt_of_lt_of_le hx (min_le_left _ _))
    have hb1 : Real.sqrt (∑ a, ∑ b, (matPartialDeriv J k x a b) ^ 2) ≤ M' := by
      have := hM x hx_ball; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
      exact this.trans (le_max_left M 1)
    have hb2 : Real.sqrt (∑ a, ∑ b, (matPartialDeriv J k x₀ a b) ^ 2) ≤ M' := by
      have := hM x₀ hx0_ball; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
      exact this.trans (le_max_left M 1)
    have h1' : |matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j - G k x i j| ≤ δ / 3 :=
      h1.trans (by calc δ / (3 * M') * Real.sqrt _ ≤ δ / (3 * M') * M' := mul_le_mul_of_nonneg_left hb1 (by positivity)
        _ = δ / 3 := by field_simp [hM'_pos.ne'])
    have h2' : |matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x₀ i j - G k x₀ i j| ≤ δ / 3 :=
      h2.trans (by calc δ / (3 * M') * Real.sqrt _ ≤ δ / (3 * M') * M' := mul_le_mul_of_nonneg_left hb2 (by positivity)
        _ = δ / 3 := by field_simp [hM'_pos.ne'])
    have htri : |G k x i j - G k x₀ i j| ≤
        |matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j - G k x i j| +
        |matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j -
          matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x₀ i j| +
        |matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x₀ i j - G k x₀ i j| := by
      have : G k x i j - G k x₀ i j =
          -(matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j - G k x i j) +
          (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j -
            matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x₀ i j) +
          (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x₀ i j - G k x₀ i j) := by ring
      rw [this]
      have ha1 := abs_add_le
        (-(matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j - G k x i j))
        (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j -
          matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x₀ i j)
      have ha2 := abs_neg (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j - G k x i j)
      calc _ ≤ |-(matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j - G k x i j) +
              (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x i j -
                matPartialDeriv (fun y => Polynomial.aeval (J y) P) k x₀ i j)| + _ := abs_add_le _ _
        _ ≤ _ := by linarith
    linarith
  -- FTC along any segment `x + t • h` (`t ∈ [0, 1]`) for `kSpec hT φ`
  have hftc : ∀ (i j : Fin n) (x h : Vec n),
      kSpec hT φ (x + h) i j - kSpec hT φ x i j =
        ∫ t in (0 : ℝ)..1, ∑ k : Fin n, G k (x + t • h) i j * h k := by
    intro i j x h
    have hseg_eq : ∀ (P : Polynomial ℝ),
        Polynomial.aeval (J (x + h)) P i j - Polynomial.aeval (J x) P i j =
          ∫ t in (0 : ℝ)..1, ∑ k : Fin n, matPartialDeriv (fun y => Polynomial.aeval (J y) P) k (x + t • h) i j * h k := by
      intro P
      let gP : Vec n → ℝ := fun y => Polynomial.aeval (J y) P i j
      have hgP : ContDiff ℝ 1 gP := (contDiff_mat_aeval (jacobianMat_contDiff hT) P i j).of_le (by simp)
      have hd_t : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s => gP (x + s • h))
            (∑ k : Fin n, partialDeriv gP k (x + t • h) * h k) t := fun t _ => by
        have hfd := (hgP.differentiable (by simp) (x + t • h)).hasFDerivAt
        have hl : HasDerivAt (fun s : ℝ => x + s • h) h t := by
          simpa using ((hasDerivAt_id' t).smul_const h).const_add x
        have hcomp := hfd.comp_hasDerivAt t hl
        have hdecomp : h = ∑ k : Fin n, h k • stdBasis k := by
          ext l; simp [stdBasis, Pi.single_apply]
        have hlin : fderiv ℝ gP (x + t • h) h = ∑ k : Fin n, partialDeriv gP k (x + t • h) * h k := by
          conv_lhs => arg 2; rw [hdecomp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
        rwa [hlin] at hcomp
      have hcont_t : Continuous (fun t : ℝ => ∑ k : Fin n, partialDeriv gP k (x + t • h) * h k) :=
        continuous_finsetSum _ fun k _ =>
          ((((hgP.continuous_fderiv (by simp)).clm_apply continuous_const).comp
            (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const)
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_t (hcont_t.intervalIntegrable (μ := volume) 0 1)
      simpa [gP, matPartialDeriv, zero_smul, one_smul, add_zero] using hi.symm
    -- Take `ε → 0` via `eq_of_forall_dist_le` (or `abs_sub_le_iff`)
    refine eq_of_abs_sub_le_all fun δ hδ => ?_
    -- Bound `∑_k |h k| * √(∑_{a,b} (∂_k J (x + t • h) a b)²)` on `t ∈ [0, 1]`
    have hcont_bnd : Continuous (fun t : ℝ => ∑ k : Fin n, |h k| *
        Real.sqrt (∑ a : Fin n, ∑ b : Fin n, (matPartialDeriv J k (x + t • h) a b) ^ 2)) :=
      continuous_finsetSum _ fun k _ => continuous_const.mul
        ((continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          ((hJ_d_cont a b k).comp (continuous_const.add (continuous_id.smul continuous_const))).pow 2).sqrt)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont_bnd.continuousOn
    let K : ℝ := 2 * Real.sqrt (n : ℝ) + max M 1
    have hK_pos : 0 < K := by positivity
    obtain ⟨P, hP_val, hP_dd⟩ := exists_poly_approx_c1 hT.c_min_pos hT.c_min_le_max hφ (ε := δ / K) (by positivity)
    have hv1 := hpoly_diff_val P (δ / K) (by positivity) hP_val (x + h) i j
    have hv2 := hpoly_diff_val P (δ / K) (by positivity) hP_val x i j
    have hint_diff : |∫ t in (0 : ℝ)..1, ∑ k : Fin n,
          (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k (x + t • h) i j - G k (x + t • h) i j) * h k| ≤
        (δ / K) * max M 1 := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := (δ / K) * max M 1)
        (f := fun t => ∑ k : Fin n,
          (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k (x + t • h) i j - G k (x + t • h) i j) * h k)
        fun t ht => by
          rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
          rw [Real.norm_eq_abs]
          have hm_t : ∑ k, |h k| * Real.sqrt (∑ a, ∑ b, (matPartialDeriv J k (x + t • h) a b) ^ 2) ≤ max M 1 := by
            have := hM t ⟨ht.1.le, ht.2⟩
            rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))] at this
            exact this.trans (le_max_left M 1)
          calc |∑ k, (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k (x + t • h) i j - G k (x + t • h) i j) * h k|
              ≤ ∑ k, |(matPartialDeriv (fun y => Polynomial.aeval (J y) P) k (x + t • h) i j - G k (x + t • h) i j) * h k| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k, (δ / K) * (|h k| * Real.sqrt (∑ a, ∑ b, (matPartialDeriv J k (x + t • h) a b) ^ 2)) :=
                Finset.sum_le_sum fun k _ => by
                  rw [abs_mul]
                  have := mul_le_mul_of_nonneg_right (hpoly_diff_G P (δ / K) (by positivity) hP_dd (x + t • h) k i j) (abs_nonneg (h k))
                  linarith
            _ = (δ / K) * ∑ k, |h k| * Real.sqrt (∑ a, ∑ b, (matPartialDeriv J k (x + t • h) a b) ^ 2) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (δ / K) * max M 1 := mul_le_mul_of_nonneg_left hm_t (by positivity)
      simpa [Real.norm_eq_abs] using hnorm
    have hP_cont_t : Continuous (fun t : ℝ => ∑ k : Fin n, matPartialDeriv (fun y => Polynomial.aeval (J y) P) k (x + t • h) i j * h k) :=
      continuous_finsetSum _ fun k _ =>
        (((((contDiff_mat_aeval hJ_cd P i j).continuous_fderiv (by simp)).clm_apply continuous_const).comp
          (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const)
    have hG_cont_t : Continuous (fun t : ℝ => ∑ k : Fin n, G k (x + t • h) i j * h k) :=
      continuous_finsetSum _ fun k _ =>
        (((hG_cont k i j).comp (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const)
    have hsub_int : (∫ t in (0 : ℝ)..1, ∑ k : Fin n, matPartialDeriv (fun y => Polynomial.aeval (J y) P) k (x + t • h) i j * h k) -
        (∫ t in (0 : ℝ)..1, ∑ k : Fin n, G k (x + t • h) i j * h k) =
        ∫ t in (0 : ℝ)..1, ∑ k : Fin n,
          (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k (x + t • h) i j - G k (x + t • h) i j) * h k := by
      rw [← intervalIntegral.integral_sub (hP_cont_t.intervalIntegrable (μ := volume) 0 1)
        (hG_cont_t.intervalIntegrable (μ := volume) 0 1)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hsplit_eq : (kSpec hT φ (x + h) i j - kSpec hT φ x i j) -
          (∫ t in (0 : ℝ)..1, ∑ k : Fin n, G k (x + t • h) i j * h k) =
        -(Polynomial.aeval (J (x + h)) P i j - kSpec hT φ (x + h) i j) +
        (Polynomial.aeval (J x) P i j - kSpec hT φ x i j) +
        ((∫ t in (0 : ℝ)..1, ∑ k : Fin n, matPartialDeriv (fun y => Polynomial.aeval (J y) P) k (x + t • h) i j * h k) -
          (∫ t in (0 : ℝ)..1, ∑ k : Fin n, G k (x + t • h) i j * h k)) := by
      rw [← hseg_eq P]; ring
    rw [hsplit_eq, hsub_int]
    have htri : |-(Polynomial.aeval (J (x + h)) P i j - kSpec hT φ (x + h) i j) +
          (Polynomial.aeval (J x) P i j - kSpec hT φ x i j) +
          ∫ t in (0 : ℝ)..1, ∑ k : Fin n,
            (matPartialDeriv (fun y => Polynomial.aeval (J y) P) k (x + t • h) i j - G k (x + t • h) i j) * h k| ≤
        Real.sqrt (n : ℝ) * (δ / K) + Real.sqrt (n : ℝ) * (δ / K) + (δ / K) * max M 1 := by
      have ha1 := abs_add_le
        (-(Polynomial.aeval (J (x + h)) P i j - kSpec hT φ (x + h) i j))
        (Polynomial.aeval (J x) P i j - kSpec hT φ x i j)
      have ha2 := abs_neg (Polynomial.aeval (J (x + h)) P i j - kSpec hT φ (x + h) i j)
      calc _ ≤ |-(Polynomial.aeval (J (x + h)) P i j - kSpec hT φ (x + h) i j) +
              (Polynomial.aeval (J x) P i j - kSpec hT φ x i j)| + _ := abs_add_le _ _
        _ ≤ _ := by linarith
    have hK_eq : Real.sqrt (n : ℝ) * (δ / K) + Real.sqrt (n : ℝ) * (δ / K) + (δ / K) * max M 1 = δ := by
      dsimp only [K]; field_simp [hK_pos.ne']; ring
    linarith
  -- Deduce `HasFDerivAt` everywhere with linear map `L i j x = ∑ k, G k x i j • proj k`
  let L : Fin n → Fin n → Vec n → (Vec n →L[ℝ] ℝ) := fun i j x =>
    ∑ k : Fin n, (G k x i j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k
  have hL_apply : ∀ i j x h, L i j x h = ∑ k : Fin n, G k x i j * h k := fun i j x h => by
    have : ∀ (s : Finset (Fin n)),
        (∑ k ∈ s, (G k x i j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) h =
          ∑ k ∈ s, G k x i j * h k := fun s => by
      classical induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih, smul_eq_mul]
    exact this Finset.univ
  have hfd_all : ∀ i j x, HasFDerivAt (fun y => kSpec hT φ y i j) (L i j x) x := fun i j x => by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    -- Pick `r > 0` such that `‖y‖ < r ⇒ ∑ k, |G k (x + y) i j - G k x i j| ≤ c`
    have hsum_cont : Continuous (fun y : Vec n => ∑ k : Fin n, |G k (x + y) i j - G k x i j|) :=
      continuous_finsetSum _ fun k _ =>
        (((hG_cont k i j).comp (continuous_const.add continuous_id)).sub continuous_const).abs
    have hsum_0 : (∑ k : Fin n, |G k (x + 0) i j - G k x i j|) = 0 := by simp
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hsum_cont.continuousAt (x := 0)) c hc
    filter_upwards [Metric.ball_mem_nhds (0 : Vec n) hr_pos] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [hftc i j x h, hL_apply i j x h]
    have hconst_int : (∑ k : Fin n, G k x i j * h k) =
        ∫ _t in (0 : ℝ)..1, ∑ k : Fin n, G k x i j * h k := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    have hG_line_cont : Continuous (fun t : ℝ => ∑ k : Fin n, G k (x + t • h) i j * h k) :=
      continuous_finsetSum _ fun k _ =>
        (((hG_cont k i j).comp (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const)
    have hsub_i := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := 1) (μ := volume)
      (hG_line_cont.intervalIntegrable (μ := volume) 0 1)
      (intervalIntegrable_const (c := ∑ k : Fin n, G k x i j * h k))
    rw [hconst_int, ← hsub_i]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := c * ‖h‖)
      (f := fun t => (∑ k : Fin n, G k (x + t • h) i j * h k) - ∑ k : Fin n, G k x i j * h k)
      fun t ht => by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
        have hth : ‖t • h‖ < r := by
          rw [norm_smul, Real.norm_of_nonneg ht.1.le]
          calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)
            _ = ‖h‖ := one_mul _
            _ < r := hh
        have hbd := hr (show dist (t • h) 0 < r by rwa [dist_zero_right])
        rw [hsum_0, Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hbd
        calc |∑ k, (G k (x + t • h) i j * h k - G k x i j * h k)|
            ≤ ∑ k, |G k (x + t • h) i j * h k - G k x i j * h k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k, |G k (x + t • h) i j - G k x i j| * ‖h‖ := Finset.sum_le_sum fun k _ => by
              rw [← sub_mul, abs_mul]
              exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h k) (abs_nonneg _)
          _ = (∑ k, |G k (x + t • h) i j - G k x i j|) * ‖h‖ := (Finset.sum_mul _ _ _).symm
          _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hbd.le (norm_nonneg h)
    simpa [Real.norm_eq_abs] using hnorm
  refine ⟨fun i j => ?_, fun x k i j => ?_⟩
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hfd_all i j x).differentiableAt, ?_⟩
    have hfderiv_eq : fderiv ℝ (fun y => kSpec hT φ y i j) = L i j :=
      funext fun x => (hfd_all i j x).fderiv
    change Continuous (fderiv ℝ (fun y => kSpec hT φ y i j))
    rw [hfderiv_eq]
    exact continuous_finsetSum _ fun k _ => (hG_cont k i j).smul continuous_const
  · have hmat_eq : matPartialDeriv (fun y => kSpec hT φ y) k x = G k x := by
      ext r s
      change fderiv ℝ (fun y => kSpec hT φ y r s) x (stdBasis k) = G k x r s
      rw [(hfd_all r s x).fderiv, hL_apply]
      simp [stdBasis, Pi.single_apply]
    dsimp only
    let hJx := (hT.jac_bounds x).1
    let U := hJx.eigenvectorUnitary.val
    let lam := hJx.eigenvalues
    change (Matrix.transpose U * matPartialDeriv (fun y => kSpec hT φ y) k x * U) i j =
      kDD φ (lam i) (lam j) * (Matrix.transpose U * matPartialDeriv J k x * U) i j
    rw [hmat_eq]; dsimp only [G]
    have hassoc : Matrix.transpose U * (U * (Matrix.of fun a b => kDD φ (lam a) (lam b) *
          (Matrix.transpose U * matPartialDeriv J k x * U) a b) * Matrix.transpose U) * U =
        (Matrix.transpose U * U) * (Matrix.of fun a b => kDD φ (lam a) (lam b) *
          (Matrix.transpose U * matPartialDeriv J k x * U) a b) * (Matrix.transpose U * U) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, kUnitary_left hJx, Matrix.one_mul, Matrix.mul_one]; rfl

private lemma kSpectral_energy_eq_aux {n : ℕ}
    (U : KMat n) (hUr : U * Matrix.transpose U = 1)
    (lam : Fin n → ℝ) (p : ℝ → ℝ)
    (M : Fin n → KMat n) (Θ : Fin n → Fin n → Fin n → ℝ)
    (hstep_t : ∀ t : Fin n,
      ∑ i : Fin n, ∑ j : Fin n, kDD p (lam i) (lam j) ^ 2 * M t i j ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, kDD p (lam i) (lam j) ^ 2 * M t i j ^ 2)
    (hth : ∀ i j k : Fin n, Θ i j k = ∑ t : Fin n, U t k * M t j i) :
    (∑ t : Fin n, ∑ i : Fin n, ∑ j : Fin n, kDD p (lam i) (lam j) ^ 2 * M t i j ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, kDD p (lam i) (lam j) ^ 2 * Θ i j k ^ 2 := by
  have hsum_k : ∀ i j : Fin n, ∑ k : Fin n, Θ i j k ^ 2 = ∑ t : Fin n, M t j i ^ 2 := fun i j => by
    simp_rw [hth i j, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ t₁, ∑ k, ∑ t₂, U t₁ k * M t₁ j i * (U t₂ k * M t₂ j i)
        = ∑ t₁, ∑ t₂, ∑ k, U t₁ k * M t₁ j i * (U t₂ k * M t₂ j i) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t₁, ∑ t₂, (M t₁ j i * M t₂ j i) * (U * Matrix.transpose U) t₁ t₂ := by
          refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by simp only [Matrix.transpose_apply]; ring
      _ = ∑ t₁, M t₁ j i * M t₁ j i := Finset.sum_congr rfl fun t₁ _ => by
          rw [hUr]; simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc ∑ t, ∑ i, ∑ j, kDD p (lam i) (lam j) ^ 2 * M t i j ^ 2
      = ∑ i, ∑ t, ∑ j, kDD p (lam i) (lam j) ^ 2 * M t i j ^ 2 := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ t, kDD p (lam i) (lam j) ^ 2 * M t i j ^ 2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ t, kDD p (lam j) (lam i) ^ 2 * M t j i ^ 2 := Finset.sum_comm
    _ = ∑ i, ∑ j, kDD p (lam i) (lam j) ^ 2 * ∑ t, M t j i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by rw [kDD_comm]
    _ = ∑ i, ∑ j, ∑ k, kDD p (lam i) (lam j) ^ 2 * Θ i j k ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← hsum_k i j, Finset.mul_sum]

private lemma kSpectral_energy_eq
    {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    (p : ℝ → ℝ) (hp : ContDiffOn ℝ 1 p (Ioi 0)) (x : Vec n) :
    kEnergy (kSpec hT p) x =
      ∑ i, ∑ j, ∑ k,
        kDD p (kLambda hT x i) (kLambda hT x j) ^ 2 * kTheta hT x i j k ^ 2 := by
  have hderiv := (symMatFun_contDiff_one_and_deriv hT p hp).2
  let hJx := (hT.jac_bounds x).1
  let U := hJx.eigenvectorUnitary.val
  let lam := hJx.eigenvalues
  let M : Fin n → KMat n := fun t => Matrix.transpose U * matPartialDeriv (jacobianMat T) t x * U
  have hstep_t : ∀ t : Fin n,
      ∑ a : Fin n, ∑ b : Fin n, (matPartialDeriv (kSpec hT p) t x a b) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, kDD p (lam i) (lam j) ^ 2 * M t i j ^ 2 := fun t => by
    have h1 : (∑ a, ∑ b, (matPartialDeriv (kSpec hT p) t x a b) ^ 2) =
        kDot (matPartialDeriv (kSpec hT p) t x) (matPartialDeriv (kSpec hT p) t x) := by simp [kDot, sq]
    rw [h1, ← kDot_rot _ _ U (kUnitary_right hJx),
      ← kDot_rot_left _ _ (Matrix.transpose U) (by rw [Matrix.transpose_transpose]; exact kUnitary_right hJx)]
    unfold kDot
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hd := hderiv x t i j
    dsimp only at hd
    have hrew : (Matrix.transpose U * (matPartialDeriv (kSpec hT p) t x * U)) i j =
        kDD p (lam i) (lam j) * M t i j := by
      rw [← Matrix.mul_assoc]; exact hd
    rw [hrew]; ring
  have hth : ∀ i j k : Fin n, kTheta hT x i j k = ∑ t : Fin n, U t k * M t j i := by
    intro i j k; unfold kTheta; dsimp only [U, M]
    calc ∑ r, ∑ s, ∑ t, U r i * U s j * U t k * matPartialDeriv (jacobianMat T) t x s r
        = ∑ r, ∑ t, ∑ s, U r i * U s j * U t k * matPartialDeriv (jacobianMat T) t x s r :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t, ∑ r, ∑ s, U r i * U s j * U t k * matPartialDeriv (jacobianMat T) t x s r := Finset.sum_comm
      _ = ∑ t, U t k * (Matrix.transpose U * matPartialDeriv (jacobianMat T) t x * U) j i := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
            simp only [Matrix.transpose_apply]; ring
  calc kEnergy (kSpec hT p) x
      = ∑ t, ∑ a, ∑ b, (matPartialDeriv (kSpec hT p) t x a b) ^ 2 := by
        unfold kEnergy
        calc ∑ a, ∑ b, ∑ t, matPartialDeriv (kSpec hT p) t x a b ^ 2
            = ∑ a, ∑ t, ∑ b, matPartialDeriv (kSpec hT p) t x a b ^ 2 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ t, ∑ a, ∑ b, matPartialDeriv (kSpec hT p) t x a b ^ 2 := Finset.sum_comm
    _ = ∑ t, ∑ i, ∑ j, kDD p (lam i) (lam j) ^ 2 * M t i j ^ 2 :=
        Finset.sum_congr rfl fun t _ => hstep_t t
    _ = ∑ i, ∑ j, ∑ k, kDD p (lam i) (lam j) ^ 2 * kTheta hT x i j k ^ 2 :=
        kSpectral_energy_eq_aux U (kUnitary_right hJx) lam p M (kTheta hT x) (fun _ => rfl) hth

private lemma kSpectral_derivative
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    (p : ℝ → ℝ) (hp : ContDiffOn ℝ 1 p (Ioi 0)) :
    kRegular (kSpec hT p) ∧
    ∀ x, kEnergy (kSpec hT p) x =
      ∑ i, ∑ j, ∑ k,
        kDD p (kLambda hT x i) (kLambda hT x j) ^ 2 * kTheta hT x i j k ^ 2 := by
  letI := kGaussian_probability hf hT
  have hcd := (symMatFun_contDiff_one_and_deriv hT p hp).1
  have hE_J := nablaJ_integrable hn hV hf hT
  have hEnergy_eq := kSpectral_energy_eq hT p hp
  -- Uniform bounds on `p` and `kDD p` on `[c_min, c_max]`
  have hp_cont : ContinuousOn p (Icc c_min c_max) :=
    hp.continuousOn.mono fun y hy => hT.c_min_pos.trans_le hy.1
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := c_min) (b := c_max)).exists_bound_of_continuousOn hp_cont
  have hdp_cont : ContinuousOn (deriv p) (Icc c_min c_max) := by
    refine ((hp.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn le_rfl).mono
      fun y (hy : y ∈ Icc c_min c_max) => hT.c_min_pos.trans_le hy.1).congr fun y (hy : y ∈ Icc c_min c_max) =>
      (derivWithin_of_isOpen isOpen_Ioi (hT.c_min_pos.trans_le hy.1)).symm
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := c_min) (b := c_max)).exists_bound_of_continuousOn hdp_cont
  have hkDD_bd : ∀ u ∈ Icc c_min c_max, ∀ v ∈ Icc c_min c_max, |kDD p u v| ≤ max M₁ 0 := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; rw [kDD_self]; exact (hM₁ u hu).trans (le_max_left _ _)
    · wlog hlt : u < v generalizing u v
      · rw [kDD_comm]; exact this v hv u hu (Ne.symm huv) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm huv))
      have hsub : Icc u v ⊆ Icc c_min c_max := fun t ht => ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
      have hd : ∀ t ∈ uIcc u v, HasDerivAt p (deriv p t) t := fun t ht => by
        rw [uIcc_of_le hlt.le] at ht
        exact (kDifferentiable hp (hT.c_min_pos.trans_le (hsub ht).1)).hasDerivAt
      rw [kDD, if_neg huv, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hdp_cont.mono (by rw [uIcc_of_le hlt.le]; exact hsub)).intervalIntegrable (μ := volume)), abs_div, abs_of_pos (sub_pos.mpr hlt)]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := max M₁ 0)
        (f := deriv p) fun t ht => by
          rw [uIoc_of_le hlt.le] at ht; exact (hM₁ t (hsub ⟨ht.1.le, ht.2⟩)).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)] at hnorm
      exact (div_le_iff₀ (sub_pos.mpr hlt)).mpr hnorm
  refine ⟨fun i j => ⟨hcd i j, ?_, ?_⟩, hEnergy_eq⟩
  · refine (integrable_const ((n : ℝ) * (max M₀ 0) ^ 2)).mono'
      ((hcd i j).continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : (kSpec hT p x i j) ^ 2 ≤ ∑ a : Fin n, ∑ b : Fin n, (kSpec hT p x a b) ^ 2 :=
      (Finset.single_le_sum (f := fun b => (kSpec hT p x i b) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, (kSpec hT p x a b) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    dsimp only [kSpec] at h1; rw [kSym_frobSq] at h1
    have h2 : ∑ a : Fin n, (p (kLambda hT x a)) ^ 2 ≤ ∑ _a : Fin n, (max M₀ 0) ^ 2 :=
      Finset.sum_le_sum fun a _ => by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (p (kLambda hT x a)), le_max_right M₀ 0])
          ((hM₀ _ (kLambda_bounds hT x a)).trans (le_max_left _ _))
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h2
    exact h1.trans h2
  · have hcont_g : Continuous (fun x => eucSqNorm (gradVec (fun z => kSpec hT p z i j) x)) :=
      continuous_finsetSum _ fun k _ =>
        ((((hcd i j).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
    refine (hE_J.const_mul ((max M₁ 0) ^ 2)).mono' hcont_g.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
    have h1 : eucSqNorm (gradVec (fun z => kSpec hT p z i j) x) ≤ kEnergy (kSpec hT p) x := by
      unfold eucSqNorm gradVec kEnergy
      exact (Finset.single_le_sum (f := fun b => ∑ k, (matPartialDeriv (kSpec hT p) k x i b) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, ∑ k, (matPartialDeriv (kSpec hT p) k x a b) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    rw [hEnergy_eq x] at h1
    have h2 : ∑ a, ∑ b, ∑ k, kDD p (kLambda hT x a) (kLambda hT x b) ^ 2 * kTheta hT x a b k ^ 2 ≤
        (max M₁ 0) ^ 2 * ∑ a, ∑ b, ∑ k, kTheta hT x a b k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (kDD p (kLambda hT x a) (kLambda hT x b)), le_max_right M₁ 0])
        (hkDD_bd _ (kLambda_bounds hT x a) _ (kLambda_bounds hT x b))
    rw [kTheta_sq_sum] at h2
    exact h1.trans h2

/-- Public helper: for any `φ ∈ C¹(0, ∞)`, `‖∇φ(J)‖_F²` is integrable under `γ_n`. -/
theorem symMatFun_grad_integrable
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ 1 φ (Ioi 0)) :
    Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (matPartialDeriv (fun y => symMatFun (jacobianMat T y) (hT.jac_bounds y).1 φ) k x i j) ^ 2)
      (stdGaussianMeasure n) :=
  kRegular_energy (kSpectral_derivative hn hV hf hT φ hφ).1

private lemma km_poly_eig_id
    {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max) (Q : Polynomial ℝ) (x : Vec n) :
    (∑ i : Fin n, ∑ j : Fin n, Polynomial.aeval (jacobianMat T x) Q i j *
      ((jacobianMat T x)⁻¹ * matPartialDeriv (jacobianMat T) i x * (jacobianMat T x)⁻¹ *
        matPartialDeriv (jacobianMat T) j x).trace) +
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      matPartialDeriv (fun y => Polynomial.aeval (jacobianMat T y) Q) k x i j *
        (jacobianMat T x)⁻¹ k l * matPartialDeriv (jacobianMat T) l x i j) =
    kTestDensity hT Q.eval x := by
  let J := jacobianMat T
  have hJ_c1 : ∀ i j, ContDiff ℝ 1 (fun x => J x i j) := fun i j => (jacobianMat_contDiff hT i j).of_le (by simp)
  let hJx := (hT.jac_bounds x).1
  let U := hJx.eigenvectorUnitary.val
  let lam := hJx.eigenvalues
  have hinv := kSym_inv (J x) hJx (kLambda_pos hT x)
  have hQ_sym := (kSym_poly (J x) hJx Q).symm
  let M : Fin n → KMat n := fun t => Matrix.transpose U * matPartialDeriv J t x * U
  have hsym_t : ∀ t, Matrix.transpose (matPartialDeriv J t x) = matPartialDeriv J t x := fun t => by
    ext a b; simp only [Matrix.transpose_apply]
    have hJsym : (fun y => J y b a) = fun y => J y a b := by
      ext y; have := congrFun (congrFun (hT.jac_bounds y).1 a) b
      simpa [Matrix.conjTranspose_apply] using this
    exact congrFun (congrArg (fun f => partialDeriv f t) hJsym) x
  have hsymM : ∀ t, Matrix.transpose (M t) = M t := fun t => by
    dsimp only [M]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym_t t, Matrix.mul_assoc]
  have hth : ∀ a b c : Fin n, kTheta hT x a b c = ∑ t : Fin n, U t c * M t b a := by
    intro a b c; unfold kTheta; dsimp only [U, M]
    calc ∑ r, ∑ s, ∑ t, U r a * U s b * U t c * matPartialDeriv J t x s r
        = ∑ r, ∑ t, ∑ s, U r a * U s b * U t c * matPartialDeriv J t x s r :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t, ∑ r, ∑ s, U r a * U s b * U t c * matPartialDeriv J t x s r := Finset.sum_comm
      _ = ∑ t, U t c * (Matrix.transpose U * matPartialDeriv J t x * U) b a := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
            simp only [Matrix.transpose_apply]; ring
  -- Term 2 = `∑ i j k, (Q.eval (lam i) / (lam j * lam k)) * (kTheta x i j k)^2`
  have hterm2 : (∑ r : Fin n, ∑ s : Fin n, Polynomial.aeval (J x) Q r s *
        ((J x)⁻¹ * matPartialDeriv J r x * (J x)⁻¹ * matPartialDeriv J s x).trace) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        Q.eval (lam i) / (lam j * lam k) * kTheta hT x i j k ^ 2 := by
    have htr_rs : ∀ r s : Fin n,
        ((J x)⁻¹ * matPartialDeriv J r x * (J x)⁻¹ * matPartialDeriv J s x).trace =
          ∑ j : Fin n, ∑ k : Fin n, (lam j)⁻¹ * (lam k)⁻¹ * M r j k * M s j k := fun r s =>
      kTrace_conj_inv_deriv hT x r s
    have hQ_rs : ∀ r s : Fin n, Polynomial.aeval (J x) Q r s = ∑ i : Fin n, U r i * Q.eval (lam i) * U s i := fun r s => by
      rw [hQ_sym]; unfold symMatFun; rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp_rw [htr_rs, hQ_rs, Finset.sum_mul, Finset.mul_sum]
    calc ∑ r, ∑ s, ∑ i, ∑ j, ∑ k, U r i * Q.eval (lam i) * U s i * ((lam j)⁻¹ * (lam k)⁻¹ * M r j k * M s j k)
        = ∑ i, ∑ j, ∑ k, Q.eval (lam i) / (lam j * lam k) *
            (∑ r, U r i * M r j k) * (∑ s, U s i * M s j k) := by
          have h1 : ∀ r, (∑ s, ∑ i, ∑ j, ∑ k, U r i * Q.eval (lam i) * U s i * ((lam j)⁻¹ * (lam k)⁻¹ * M r j k * M s j k)) =
              ∑ i, ∑ j, ∑ k, ∑ s, U r i * Q.eval (lam i) * U s i * ((lam j)⁻¹ * (lam k)⁻¹ * M r j k * M s j k) := fun r => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul, div_eq_mul_inv, mul_inv]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ i, ∑ j, ∑ k, Q.eval (lam i) / (lam j * lam k) * kTheta hT x i j k ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have heq_t : ∑ r, U r i * M r j k = kTheta hT x i j k := by
            rw [kTheta_swap, hth k j i]
          rw [heq_t]; ring
  -- Term 3 = `∑ i j k, (kDD Q.eval (lam i) (lam j) / lam k) * (kTheta x i j k)^2`
  have hterm3 : (∑ r : Fin n, ∑ s : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        matPartialDeriv (fun y => Polynomial.aeval (J y) Q) a x r s * (J x)⁻¹ a b * matPartialDeriv J b x r s) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        kDD Q.eval (lam i) (lam j) / lam k * kTheta hT x i j k ^ 2 := by
    have hdot_ab : ∀ a b : Fin n,
        (∑ r : Fin n, ∑ s : Fin n, matPartialDeriv (fun y => Polynomial.aeval (J y) Q) a x r s * matPartialDeriv J b x r s) =
          ∑ i : Fin n, ∑ j : Fin n, kDD Q.eval (lam i) (lam j) * M a i j * M b i j := fun a b => by
      have h1 : (∑ r, ∑ s, matPartialDeriv (fun y => Polynomial.aeval (J y) Q) a x r s * matPartialDeriv J b x r s) =
          kDot (matPartialDeriv (fun y => Polynomial.aeval (J y) Q) a x) (matPartialDeriv J b x) := rfl
      rw [h1, ← kDot_rot _ _ U (kUnitary_right hJx),
        ← kDot_rot_left _ _ (Matrix.transpose U) (by rw [Matrix.transpose_transpose]; exact kUnitary_right hJx)]
      unfold kDot
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h1 := matPartialDeriv_poly_eigenbasis hJ_c1 x hJx Q a i j
      dsimp only at h1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      dsimp only [M, U, lam, hJx]
      rw [h1]
    have hinv_ab : ∀ a b : Fin n, (J x)⁻¹ a b = ∑ k : Fin n, U a k * (lam k)⁻¹ * U b k := fun a b => by
      rw [hinv]; unfold symMatFun; rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    calc ∑ r, ∑ s, ∑ a, ∑ b, matPartialDeriv (fun y => Polynomial.aeval (J y) Q) a x r s * (J x)⁻¹ a b * matPartialDeriv J b x r s
        = ∑ a, ∑ b, (J x)⁻¹ a b * ∑ r, ∑ s, matPartialDeriv (fun y => Polynomial.aeval (J y) Q) a x r s * matPartialDeriv J b x r s := by
          have h1 : ∀ r, (∑ s, ∑ a, ∑ b, matPartialDeriv (fun y => Polynomial.aeval (J y) Q) a x r s * (J x)⁻¹ a b * matPartialDeriv J b x r s) =
              ∑ a, ∑ b, ∑ s, matPartialDeriv (fun y => Polynomial.aeval (J y) Q) a x r s * (J x)⁻¹ a b * matPartialDeriv J b x r s := fun r => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ i, ∑ j, ∑ k, kDD Q.eval (lam i) (lam j) / lam k * (∑ a, U a k * M a i j) * (∑ b, U b k * M b i j) := by
          have hrew_l : (∑ a, ∑ b, (J x)⁻¹ a b * ∑ r, ∑ s, matPartialDeriv (fun y => Polynomial.aeval (J y) Q) a x r s * matPartialDeriv J b x r s) =
              ∑ a, ∑ b, ∑ k, ∑ i, ∑ j, U a k * (lam k)⁻¹ * U b k * (kDD Q.eval (lam i) (lam j) * M a i j * M b i j) := by
            simp_rw [hdot_ab, hinv_ab, Finset.sum_mul, Finset.mul_sum]
          rw [hrew_l]
          have h1 : ∀ a, (∑ b, ∑ k, ∑ i, ∑ j, U a k * (lam k)⁻¹ * U b k * (kDD Q.eval (lam i) (lam j) * M a i j * M b i j)) =
              ∑ i, ∑ j, ∑ k, ∑ b, U a k * (lam k)⁻¹ * U b k * (kDD Q.eval (lam i) (lam j) * M a i j * M b i j) := fun a => by
            rw [Finset.sum_comm]
            calc ∑ k, ∑ b, ∑ i, ∑ j, _ = ∑ k, ∑ i, ∑ j, ∑ b, _ := Finset.sum_congr rfl fun k _ => by
                    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ i, ∑ k, ∑ j, ∑ b, _ := Finset.sum_comm
              _ = ∑ i, ∑ j, ∑ k, ∑ b, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul, div_eq_mul_inv]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ i, ∑ j, ∑ k, kDD Q.eval (lam i) (lam j) / lam k * kTheta hT x i j k ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hsym_ij : ∀ t, M t i j = M t j i := fun t => by
            have := congrFun (congrFun (hsymM t) j) i; simpa [Matrix.transpose_apply] using this
          have heq_t : ∑ a, U a k * M a i j = kTheta hT x i j k := by
            rw [hth i j k]; exact Finset.sum_congr rfl fun a _ => by rw [hsym_ij a]
          rw [heq_t]; ring
  rw [hterm2, hterm3]
  unfold kTestDensity
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← add_mul, kDD_product Q.eval (kPoly_contDiff Q).contDiffOn (kLambda_pos hT x i)]
  have hlj : (lam j) ≠ 0 := (kLambda_pos hT x j).ne'
  have hlk : (lam k) ≠ 0 := (kLambda_pos hT x k).ne'
  dsimp only [kLambda, lam] at hlj hlk ⊢
  field_simp [hlj, hlk]

set_option maxHeartbeats 800000 in
private lemma km_poly_cutoff_bound
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    (Q : Polynomial ℝ) (hQ_nn : ∀ y ∈ Icc c_min c_max, 0 ≤ Q.eval y)
    (hQ_dens_int : Integrable (kTestDensity hT Q.eval) (stdGaussianMeasure n))
    {B M_Q : ℝ}
    (hB_grad : ∀ N : ℝ, 1 ≤ N → ∀ x : Vec n, eucSqNorm (gradVec (radialBump n N) x) ≤ B / N ^ 2)
    (hM_Q : ∀ y ∈ Icc c_min c_max, ‖Q.eval y‖ ≤ M_Q)
    (m : ℕ) :
    let N : ℝ := (m : ℝ) + 1
    (∫ x, (radialBump n N x) ^ 2 * kTestDensity hT Q.eval x ∂(stdGaussianMeasure n)) ≤
      (∫ x, (radialBump n N x) ^ 2 * (kSpec hT Q.eval x).trace ∂(stdGaussianMeasure n)) +
      (2 * Real.sqrt ((n : ℝ) * (max M_Q 0) ^ 2) / c_min * Real.sqrt (B / N ^ 2)) *
        (∫ x, Real.sqrt (kEnergy (jacobianMat T) x) ∂(stdGaussianMeasure n)) := by
  letI := kGaussian_probability hf hT
  let μ := stdGaussianMeasure n
  let J := jacobianMat T
  have hE_J := nablaJ_integrable hn hV hf hT
  have hJ_cd := jacobianMat_contDiff hT
  have hQ_cd : ∀ i j, ContDiff ℝ ∞ (fun x => Polynomial.aeval (J x) Q i j) :=
    contDiff_mat_aeval hJ_cd Q
  have hJ_c1 : ∀ i j, ContDiff ℝ 1 (fun x => J x i j) := fun i j => (hJ_cd i j).of_le (by simp)
  have hJ_d_cont : ∀ i j k, Continuous (fun x => matPartialDeriv J k x i j) := fun i j k =>
    ((hJ_c1 i j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcont_inv : Continuous (fun x => (J x)⁻¹) := kInv_continuous hT
  have hQ_c1 : ∀ i j, ContDiff ℝ 1 (fun x => Polynomial.aeval (J x) Q i j) :=
    fun i j => (hQ_cd i j).of_le (by simp)
  let N : ℝ := (m : ℝ) + 1
  have hN : 1 ≤ N := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hN_pos : 0 < N := by linarith
  let χ : Vec n → ℝ := radialBump n N
  let A : Vec n → KMat n := fun x => (χ x ^ 2) • Polynomial.aeval (J x) Q
  have hA_cd : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j) ∧ HasCompactSupport (fun x => A x i j) := fun i j =>
    ⟨((radialBump_contDiff N).pow 2).mul (hQ_cd i j),
      (kHasCompactSupport_sq (radialBump_hasCompactSupport hN_pos)).mul_right⟩
  have hA_herm : ∀ x, (A x).IsHermitian := fun x => by
    have hQs := symMatFun_isHermitian (J x) (hT.jac_bounds x).1 Q.eval
    rw [kSym_poly] at hQs
    unfold A Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, star_trivial, hQs]
  have hkm := hT.km_identity A hA_cd hA_herm
  -- Term 1 ≥ 0 because `Q(J) * J * D²V(T) * J` has nonnegative trace
  have hT1_nn : 0 ≤ ∫ x, (A x * J x * hessMat V (T x) * J x).trace ∂μ := by
    refine integral_nonneg fun x => ?_
    let hJx := (hT.jac_bounds x).1
    let U := hJx.eigenvectorUnitary.val
    let lam := hJx.eigenvalues
    have h1 : (A x * J x * hessMat V (T x) * J x).trace =
        χ x ^ 2 * ∑ r : Fin n, (Q.eval (lam r) * lam r ^ 2) *
          ∑ i : Fin n, ∑ j : Fin n, U i r * hessMat V (T x) i j * U j r := by
      simp only [A, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      have htr : (Polynomial.aeval (J x) Q * J x * hessMat V (T x) * J x).trace =
          (Matrix.transpose U * (J x * Polynomial.aeval (J x) Q * J x) * U *
            (Matrix.transpose U * hessMat V (T x) * U)).trace := by
        have hc1 : (Polynomial.aeval (J x) Q * J x * hessMat V (T x) * J x).trace =
            ((J x * Polynomial.aeval (J x) Q * J x) * hessMat V (T x)).trace := by
          rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
        rw [hc1]; symm
        calc (Matrix.transpose U * (J x * Polynomial.aeval (J x) Q * J x) * U *
              (Matrix.transpose U * hessMat V (T x) * U)).trace
            = (Matrix.transpose U * (J x * Polynomial.aeval (J x) Q * J x) * (U * Matrix.transpose U) *
              hessMat V (T x) * U).trace := by simp only [Matrix.mul_assoc]
          _ = (Matrix.transpose U * ((J x * Polynomial.aeval (J x) Q * J x) * hessMat V (T x)) * U).trace := by
              rw [kUnitary_right hJx, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = ((J x * Polynomial.aeval (J x) Q * J x) * hessMat V (T x)).trace := by
              rw [Matrix.trace_mul_cycle, kUnitary_right hJx, Matrix.one_mul]
      have hdiag : Matrix.transpose U * (J x * Polynomial.aeval (J x) Q * J x) * U =
          Matrix.diagonal (fun r => Q.eval (lam r) * lam r ^ 2) := by
        have hJQJ : J x * Polynomial.aeval (J x) Q * J x =
            symMatFun (J x) hJx (fun y => Q.eval y * y ^ 2) := by
          have h1 := kSym_id (J x) hJx
          have h2 := kSym_poly (J x) hJx Q
          calc J x * Polynomial.aeval (J x) Q * J x
              = symMatFun (J x) hJx (fun y => y) * symMatFun (J x) hJx Q.eval * symMatFun (J x) hJx (fun y => y) := by
                rw [h1, h2]
            _ = symMatFun (J x) hJx (fun y => Q.eval y * y ^ 2) := by
                rw [← kSym_mul_fun, ← kSym_mul_fun]; congr 1; ext y; simp [sq]; ring
        rw [hJQJ]; unfold symMatFun
        calc Matrix.transpose U * (U * Matrix.diagonal (fun r => Q.eval (lam r) * lam r ^ 2) * Matrix.transpose U) * U
            = (Matrix.transpose U * U) * Matrix.diagonal (fun r => Q.eval (lam r) * lam r ^ 2) * (Matrix.transpose U * U) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun r => Q.eval (lam r) * lam r ^ 2) := by
              rw [kUnitary_left hJx, Matrix.one_mul, Matrix.mul_one]
      rw [htr, hdiag, Matrix.trace]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [h1]
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun r _ => mul_nonneg
      (mul_nonneg (hQ_nn _ (kLambda_bounds hT x r)) (sq_nonneg _)) ?_)
    have hle := hV.hess_lower (T x) (fun i => U i r)
    have hpos : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, U i r * (α • (1 : KMat n)) i j * U j r := by
      refine Finset.sum_nonneg fun i _ => ?_
      have hi : ∑ j : Fin n, U i r * (α • (1 : KMat n)) i j * U j r = α * (U i r) ^ 2 := by
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
      rw [hi]; exact mul_nonneg hV.alpha_pos.le (sq_nonneg _)
    exact hpos.trans hle
  -- Decompose `matPartialDeriv A k x i j = χ^2 * ∂_k(Q(J))_{ij} + 2 χ (∂_k χ) Q(J)_{ij}`
  have hAd : ∀ x k i j, matPartialDeriv A k x i j =
      χ x ^ 2 * matPartialDeriv (fun y => Polynomial.aeval (J y) Q) k x i j +
      2 * χ x * partialDeriv χ k x * Polynomial.aeval (J x) Q i j := fun x k i j => by
    have h1 := partialDeriv_eq_deriv_line ((hA_cd i j).1.of_le (by simp)) k x
    have hχ2 : HasDerivAt (fun t : ℝ => χ (x + t • stdBasis k) ^ 2)
        (2 * χ x * partialDeriv χ k x) 0 := by
      simpa [zero_smul, add_zero, mul_comm, mul_left_comm, mul_assoc] using
        (partialDeriv_eq_deriv_line ((radialBump_contDiff N).of_le (by simp)) k x).fun_pow 2
    have hQ1 := partialDeriv_eq_deriv_line (hQ_c1 i j) k x
    have hprod : HasDerivAt (fun t : ℝ => A (x + t • stdBasis k) i j)
        (2 * χ x * partialDeriv χ k x * Polynomial.aeval (J x) Q i j +
          χ x ^ 2 * matPartialDeriv (fun y => Polynomial.aeval (J y) Q) k x i j) 0 := by
      simpa [A, zero_smul, add_zero, matPartialDeriv] using hχ2.fun_mul hQ1
    have hu := h1.unique hprod
    change partialDeriv (fun y => A y i j) k x = _
    rw [hu]; ring
  -- Bound the boundary term pointwise
  have hbd_pt : ∀ x,
      |∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (2 * χ x * partialDeriv χ k x * Polynomial.aeval (J x) Q i j) * (J x)⁻¹ k l * matPartialDeriv J l x i j| ≤
      (2 * Real.sqrt ((n : ℝ) * (max M_Q 0) ^ 2) / c_min * Real.sqrt (B / N ^ 2)) * Real.sqrt (kEnergy J x) := by
    intro x
    have hcmin_pos : 0 < c_min := hT.c_min_pos
    have hχ_nn : 0 ≤ χ x := radialBump_nonneg N x
    let hJx := (hT.jac_bounds x).1
    have hQ_frob : ∑ i : Fin n, ∑ j : Fin n, (Polynomial.aeval (J x) Q i j) ^ 2 ≤ (n : ℝ) * (max M_Q 0) ^ 2 := by
      rw [← kSym_poly (J x) hJx Q, kSym_frobSq]
      calc ∑ a : Fin n, (Q.eval (kLambda hT x a)) ^ 2
          ≤ ∑ _a : Fin n, (max M_Q 0) ^ 2 := Finset.sum_le_sum fun a _ => by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (Q.eval (kLambda hT x a)), le_max_right M_Q 0])
              ((hM_Q _ (kLambda_bounds hT x a)).trans (le_max_left _ _))
        _ = (n : ℝ) * (max M_Q 0) ^ 2 := by simp
    have hrew_bd : (∑ i, ∑ j, ∑ k, ∑ l, (2 * χ x * partialDeriv χ k x * Polynomial.aeval (J x) Q i j) * (J x)⁻¹ k l * matPartialDeriv J l x i j) =
        2 * χ x * ∑ i : Fin n, ∑ j : Fin n, Polynomial.aeval (J x) Q i j *
          ∑ k : Fin n, ∑ l : Fin n, partialDeriv χ k x * (J x)⁻¹ k l * matPartialDeriv J l x i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hrew_bd, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hχ_nn]
    have hsum_ij : |∑ i, ∑ j, Polynomial.aeval (J x) Q i j *
          ∑ k, ∑ l, partialDeriv χ k x * (J x)⁻¹ k l * matPartialDeriv J l x i j| ≤
        c_min⁻¹ * Real.sqrt (B / N ^ 2) * Real.sqrt ((n : ℝ) * (max M_Q 0) ^ 2) * Real.sqrt (kEnergy J x) := by
      calc _ ≤ ∑ i, ∑ j, |Polynomial.aeval (J x) Q i j| *
            (c_min⁻¹ * Real.sqrt (B / N ^ 2) * Real.sqrt (∑ l, (matPartialDeriv J l x i j) ^ 2)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact (kInv_bilin_bound hT x (gradVec χ x) (fun l => matPartialDeriv J l x i j)).trans
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (Real.sqrt_le_sqrt (hB_grad N hN x)) (inv_nonneg.mpr hcmin_pos.le)) (Real.sqrt_nonneg _))))
        _ = (c_min⁻¹ * Real.sqrt (B / N ^ 2)) *
            ∑ p : Fin n × Fin n, |Polynomial.aeval (J x) Q p.1 p.2| * Real.sqrt (∑ l, (matPartialDeriv J l x p.1 p.2) ^ 2) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (c_min⁻¹ * Real.sqrt (B / N ^ 2)) *
            (Real.sqrt ((n : ℝ) * (max M_Q 0) ^ 2) * Real.sqrt (kEnergy J x)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (inv_nonneg.mpr hcmin_pos.le) (Real.sqrt_nonneg _))
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n × Fin n)))
            (f := fun p => |Polynomial.aeval (J x) Q p.1 p.2|)
            (g := fun p => Real.sqrt (∑ l, (matPartialDeriv J l x p.1 p.2) ^ 2))
          have hsq1 : (∑ p : Fin n × Fin n, |Polynomial.aeval (J x) Q p.1 p.2| ^ 2) ≤ (n : ℝ) * (max M_Q 0) ^ 2 := by
            rw [Fintype.sum_prod_type]; simpa [sq_abs] using hQ_frob
          have hsq2 : (∑ p : Fin n × Fin n, (Real.sqrt (∑ l, (matPartialDeriv J l x p.1 p.2) ^ 2)) ^ 2) = kEnergy J x := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [hsq2] at hcs
          have hcs' : (∑ p : Fin n × Fin n, |Polynomial.aeval (J x) Q p.1 p.2| * Real.sqrt (∑ l, (matPartialDeriv J l x p.1 p.2) ^ 2)) ^ 2 ≤
              ((n : ℝ) * (max M_Q 0) ^ 2) * kEnergy J x :=
            hcs.trans (mul_le_mul_of_nonneg_right hsq1 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          have hrt := Real.le_sqrt_of_sq_le hcs'
          rwa [Real.sqrt_mul (by positivity)] at hrt
        _ = c_min⁻¹ * Real.sqrt (B / N ^ 2) * Real.sqrt ((n : ℝ) * (max M_Q 0) ^ 2) * Real.sqrt (kEnergy J x) := by ring
    have hχ_le1 : χ x ≤ 1 := radialBump_le_one N x
    have h1 := mul_le_mul_of_nonneg_left hsum_ij (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hχ_nn)
    have hrhs_nn : 0 ≤ c_min⁻¹ * Real.sqrt (B / N ^ 2) * Real.sqrt ((n : ℝ) * (max M_Q 0) ^ 2) * Real.sqrt (kEnergy J x) :=
      mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hcmin_pos.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχ_le1 (by norm_num : (0 : ℝ) ≤ 2)) hrhs_nn
    have hrew : 2 * 1 * (c_min⁻¹ * Real.sqrt (B / N ^ 2) * Real.sqrt ((n : ℝ) * (max M_Q 0) ^ 2) * Real.sqrt (kEnergy J x)) =
        2 * Real.sqrt ((n : ℝ) * (max M_Q 0) ^ 2) / c_min * Real.sqrt (B / N ^ 2) * Real.sqrt (kEnergy J x) := by
      rw [div_eq_mul_inv]; ring
    linarith
  -- Combine Term 2 + Term 3 with `km_poly_eig_id` and `hbd_pt`
  have hT2_int : Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n, A x i j *
      ((J x)⁻¹ * matPartialDeriv J i x * (J x)⁻¹ * matPartialDeriv J j x).trace) μ :=
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hA_cd i j).1.continuous.mul (Continuous.matrix_trace <|
        ((hcont_inv.matrix_mul (continuous_pi fun a => continuous_pi fun b => hJ_d_cont a b i)).matrix_mul hcont_inv).matrix_mul
          (continuous_pi fun a => continuous_pi fun b => hJ_d_cont a b j))).integrable_of_hasCompactSupport
      (kHasCompactSupport_sum _ _ fun i _ => kHasCompactSupport_sum _ _ fun j _ => (hA_cd i j).2.mul_right)
  have hT3_int : Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      matPartialDeriv A k x i j * (J x)⁻¹ k l * matPartialDeriv J l x i j) μ :=
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
        ((((((hA_cd i j).1.continuous_fderiv (by simp))).clm_apply continuous_const).mul
          (((continuous_apply l).comp (continuous_apply k)).comp hcont_inv)).mul (hJ_d_cont i j l))).integrable_of_hasCompactSupport
      (kHasCompactSupport_sum _ _ fun i _ => kHasCompactSupport_sum _ _ fun j _ =>
        kHasCompactSupport_sum _ _ fun k _ => kHasCompactSupport_sum _ _ fun l _ =>
          ((kHasCompactSupport_matPartialDeriv i j k (hA_cd i j).2).mul_right (f' := fun x => (J x)⁻¹ k l)).mul_right
            (f' := fun x => matPartialDeriv J l x i j))
  have hrtE_int : Integrable (fun x => Real.sqrt (kEnergy J x)) μ := by
    refine ((integrable_const (1 : ℝ)).add hE_J).mono'
      ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => (hJ_d_cont i j k).pow 2).sqrt).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; dsimp only [Pi.add_apply]
    change Real.sqrt (kEnergy J x) ≤ 1 + kEnergy J x
    have hnn : 0 ≤ kEnergy J x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [Real.sq_sqrt hnn, sq_nonneg (Real.sqrt (kEnergy J x) - 1)]
  have hχ_td_int : Integrable (fun x => χ x ^ 2 * kTestDensity hT Q.eval x) μ := by
    refine hQ_dens_int.norm.mono' ((((radialBump_contDiff N).continuous.pow 2).aestronglyMeasurable).mul hQ_dens_int.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : χ x ^ 2 ≤ 1 := by nlinarith [radialBump_nonneg N x, radialBump_le_one N x]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have hpt_all : ∀ x, χ x ^ 2 * kTestDensity hT Q.eval x ≤
      ((∑ i : Fin n, ∑ j : Fin n, A x i j *
        ((J x)⁻¹ * matPartialDeriv J i x * (J x)⁻¹ * matPartialDeriv J j x).trace) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        matPartialDeriv A k x i j * (J x)⁻¹ k l * matPartialDeriv J l x i j)) +
      (2 * Real.sqrt ((n : ℝ) * (max M_Q 0) ^ 2) / c_min * Real.sqrt (B / N ^ 2)) * Real.sqrt (kEnergy J x) := by
    intro x
    have hsplit23 : (∑ i : Fin n, ∑ j : Fin n, A x i j *
          ((J x)⁻¹ * matPartialDeriv J i x * (J x)⁻¹ * matPartialDeriv J j x).trace) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          matPartialDeriv A k x i j * (J x)⁻¹ k l * matPartialDeriv J l x i j) =
        χ x ^ 2 * kTestDensity hT Q.eval x +
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (2 * χ x * partialDeriv χ k x * Polynomial.aeval (J x) Q i j) * (J x)⁻¹ k l * matPartialDeriv J l x i j := by
      rw [← km_poly_eig_id hT Q x, mul_add]
      have h2 : (∑ i, ∑ j, A x i j * ((J x)⁻¹ * matPartialDeriv J i x * (J x)⁻¹ * matPartialDeriv J j x).trace) =
          χ x ^ 2 * ∑ i, ∑ j, Polynomial.aeval (J x) Q i j *
            ((J x)⁻¹ * matPartialDeriv J i x * (J x)⁻¹ * matPartialDeriv J j x).trace := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [A]; ring
      have h3 : (∑ i, ∑ j, ∑ k, ∑ l, matPartialDeriv A k x i j * (J x)⁻¹ k l * matPartialDeriv J l x i j) =
          χ x ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, matPartialDeriv (fun y => Polynomial.aeval (J y) Q) k x i j * (J x)⁻¹ k l * matPartialDeriv J l x i j) +
          ∑ i, ∑ j, ∑ k, ∑ l, (2 * χ x * partialDeriv χ k x * Polynomial.aeval (J x) Q i j) * (J x)⁻¹ k l * matPartialDeriv J l x i j := by
        simp_rw [hAd, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [h2, h3]; ring
    rw [hsplit23]
    linarith [(abs_le.mp (hbd_pt x)).1]
  have htr_A : ∀ x, (A x).trace = χ x ^ 2 * (kSpec hT Q.eval x).trace := fun x => by
    dsimp only [A, kSpec]; rw [kSym_poly, Matrix.trace_smul, smul_eq_mul]
  have hint_m := integral_mono hχ_td_int ((hT2_int.add hT3_int).add (hrtE_int.const_mul _)) hpt_all
  have hadd1 := integral_add (hT2_int.add hT3_int) (hrtE_int.const_mul (2 * Real.sqrt ((n : ℝ) * (max M_Q 0) ^ 2) / c_min * Real.sqrt (B / N ^ 2)))
  have hadd2 := integral_add hT2_int hT3_int
  dsimp only [Pi.add_apply] at hint_m hadd1 hadd2
  rw [hadd1, hadd2, integral_const_mul] at hint_m
  simp_rw [htr_A] at hkm
  linarith

private lemma km_poly_test_limit
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    (Q : Polynomial ℝ) (hQ_nn : ∀ y ∈ Icc c_min c_max, 0 ≤ Q.eval y) :
    Integrable (kTestDensity hT Q.eval) (stdGaussianMeasure n) ∧
    (∫ x, kTestDensity hT Q.eval x ∂(stdGaussianMeasure n)) ≤
      ∫ x, (kSpec hT Q.eval x).trace ∂(stdGaussianMeasure n) := by
  letI := kGaussian_probability hf hT
  let μ := stdGaussianMeasure n
  let J := jacobianMat T
  have hE_J := nablaJ_integrable hn hV hf hT
  have hJ_cd := jacobianMat_contDiff hT
  have hQ_cd : ∀ i j, ContDiff ℝ ∞ (fun x => Polynomial.aeval (J x) Q i j) :=
    contDiff_mat_aeval hJ_cd Q
  have hJ_c1 : ∀ i j, ContDiff ℝ 1 (fun x => J x i j) := fun i j => (hJ_cd i j).of_le (by simp)
  have hJ_d_cont : ∀ i j k, Continuous (fun x => matPartialDeriv J k x i j) := fun i j k =>
    ((hJ_c1 i j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcont_inv : Continuous (fun x => (J x)⁻¹) := kInv_continuous hT
  have hQ_c1 : ∀ i j, ContDiff ℝ 1 (fun x => Polynomial.aeval (J x) Q i j) :=
    fun i j => (hQ_cd i j).of_le (by simp)
  -- Integrability of `kTestDensity hT Q.eval`
  have hQ_dens_int : Integrable (kTestDensity hT Q.eval) μ := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := c_min) (b := c_max)).exists_bound_of_continuousOn
      ((Polynomial.X * Q).derivative.continuous.continuousOn)
    have hcont_td : Continuous (kTestDensity hT Q.eval) := by
      have heq_fn : kTestDensity hT Q.eval = fun x =>
          (∑ i : Fin n, ∑ j : Fin n, Polynomial.aeval (J x) Q i j *
            ((J x)⁻¹ * matPartialDeriv J i x * (J x)⁻¹ * matPartialDeriv J j x).trace) +
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            matPartialDeriv (fun y => Polynomial.aeval (J y) Q) k x i j * (J x)⁻¹ k l * matPartialDeriv J l x i j) :=
        funext fun x => (km_poly_eig_id hT Q x).symm
      rw [heq_fn]
      exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (hQ_cd i j).continuous.mul (Continuous.matrix_trace <|
          ((hcont_inv.matrix_mul (continuous_pi fun a => continuous_pi fun b => hJ_d_cont a b i)).matrix_mul hcont_inv).matrix_mul
            (continuous_pi fun a => continuous_pi fun b => hJ_d_cont a b j))).add
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
            ((((hQ_c1 i j).continuous_fderiv (by simp)).clm_apply continuous_const).mul
              (((continuous_apply l).comp (continuous_apply k)).comp hcont_inv)).mul (hJ_d_cont i j l))
    let C_bd : ℝ := (max M 0) / c_min ^ 2
    refine (hE_J.const_mul C_bd).mono' hcont_td.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hdd_bd : ∀ u ∈ Icc c_min c_max, ∀ v ∈ Icc c_min c_max, |kDD (fun y => y * Q.eval y) u v| ≤ max M 0 := by
      intro u hu v hv
      have hfn : (fun y => y * Q.eval y) = (Polynomial.X * Q).eval := by ext y; simp
      rw [hfn]
      by_cases huv : u = v
      · subst huv
        have hdu : deriv (Polynomial.X * Q).eval u = (Polynomial.X * Q).derivative.eval u :=
          ((Polynomial.X * Q).hasDerivAt u).deriv
        rw [kDD_self, hdu]
        exact (hM u hu).trans (le_max_left _ _)
      · wlog hlt : u < v generalizing u v
        · rw [kDD_comm]; exact this v hv u hu (Ne.symm huv) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm huv))
        have hsub : Icc u v ⊆ Icc c_min c_max := fun t ht => ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
          (f := (Polynomial.X * Q).eval) (f' := (Polynomial.X * Q).derivative.eval)
          (fun t _ => (Polynomial.X * Q).hasDerivAt t)
          ((Polynomial.X * Q).derivative.continuous.intervalIntegrable (μ := volume) u v)
        rw [kDD, if_neg huv, ← hftc, abs_div, abs_of_pos (sub_pos.mpr hlt)]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := max M 0)
          (f := (Polynomial.X * Q).derivative.eval) fun t ht => by
            rw [uIoc_of_le hlt.le] at ht; exact (hM t (hsub ⟨ht.1.le, ht.2⟩)).trans (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)] at hnorm
        exact (div_le_iff₀ (sub_pos.mpr hlt)).mpr hnorm
    rw [Real.norm_eq_abs]
    unfold kTestDensity
    calc |∑ i, ∑ j, ∑ k, kDD (fun y => y * Q.eval y) (kLambda hT x i) (kLambda hT x j) / (kLambda hT x j * kLambda hT x k) * kTheta hT x i j k ^ 2|
        ≤ ∑ i, ∑ j, ∑ k, |kDD (fun y => y * Q.eval y) (kLambda hT x i) (kLambda hT x j) / (kLambda hT x j * kLambda hT x k) * kTheta hT x i j k ^ 2| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ i, ∑ j, ∑ k, C_bd * kTheta hT x i j k ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (kTheta hT x i j k)),
            abs_of_pos (mul_pos (kLambda_pos hT x j) (kLambda_pos hT x k))]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact div_le_div₀ (le_max_right M 0)
            (hdd_bd _ (kLambda_bounds hT x i) _ (kLambda_bounds hT x j)) (sq_pos_of_pos hT.c_min_pos)
            (by nlinarith [(kLambda_bounds hT x j).1, (kLambda_bounds hT x k).1, hT.c_min_pos])
      _ = C_bd * ∑ i, ∑ j, ∑ k, matPartialDeriv J k x i j ^ 2 := by
          rw [← kEnergy, ← kTheta_sq_sum hT x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  -- Now apply `km_poly_cutoff_bound` and let `m → ∞`!
  obtain ⟨B, hB_pos, hB_grad⟩ := radialBump_grad_bound (n := n)
  obtain ⟨M_Q, hM_Q⟩ := (isCompact_Icc (a := c_min) (b := c_max)).exists_bound_of_continuousOn Q.continuous.continuousOn
  have hbound_N := fun m => km_poly_cutoff_bound hn hV hf hT Q hQ_nn hQ_dens_int hB_grad hM_Q m
  -- Pass `m → ∞` via dominated convergence!
  refine ⟨hQ_dens_int, ?_⟩
  have hχ_tendsto : ∀ x, Tendsto (fun m : ℕ => (radialBump n ((m : ℝ) + 1) x) ^ 2) atTop (𝓝 1) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (eucSqNorm x)
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have hle : eucSqNorm x ≤ ((m : ℝ) + 1) ^ 2 := by
      have hcast : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      nlinarith [eucSqNorm_nonneg x]
    rw [radialBump_eq_one (by positivity) hle, one_pow]
  have hL_tendsto : Tendsto (fun m : ℕ => ∫ x, (radialBump n ((m : ℝ) + 1) x) ^ 2 * kTestDensity hT Q.eval x ∂μ)
      atTop (𝓝 (∫ x, kTestDensity hT Q.eval x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖kTestDensity hT Q.eval x‖)
      (fun m => (((radialBump_contDiff ((m : ℝ) + 1)).continuous.pow 2).aestronglyMeasurable).mul hQ_dens_int.aestronglyMeasurable)
      hQ_dens_int.norm
      (fun m => ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [radialBump_nonneg ((m : ℝ) + 1) x, radialBump_le_one ((m : ℝ) + 1) x]))
      (ae_of_all _ fun x => by simpa using (hχ_tendsto x).mul_const (kTestDensity hT Q.eval x))
  have htr_int : Integrable (fun x => (kSpec hT Q.eval x).trace) μ := by
    have hcont : Continuous (fun x => (kSpec hT Q.eval x).trace) := by
      have : (fun x => (kSpec hT Q.eval x).trace) = fun x => (Polynomial.aeval (J x) Q).trace :=
        funext fun x => by dsimp only [kSpec]; rw [kSym_poly]
      rw [this]; exact continuous_finsetSum _ fun i _ => (hQ_cd i i).continuous
    refine (integrable_const ((n : ℝ) * max M_Q 0)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; dsimp only [kSpec]; rw [kSym_trace]
    calc |∑ i : Fin n, Q.eval (kLambda hT x i)|
        ≤ ∑ i : Fin n, |Q.eval (kLambda hT x i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, max M_Q 0 := Finset.sum_le_sum fun i _ => (hM_Q _ (kLambda_bounds hT x i)).trans (le_max_left _ _)
      _ = (n : ℝ) * max M_Q 0 := by simp
  have hR1_tendsto : Tendsto (fun m : ℕ => ∫ x, (radialBump n ((m : ℝ) + 1) x) ^ 2 * (kSpec hT Q.eval x).trace ∂μ)
      atTop (𝓝 (∫ x, (kSpec hT Q.eval x).trace ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖(kSpec hT Q.eval x).trace‖)
      (fun m => (((radialBump_contDiff ((m : ℝ) + 1)).continuous.pow 2).aestronglyMeasurable).mul htr_int.aestronglyMeasurable)
      htr_int.norm
      (fun m => ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [radialBump_nonneg ((m : ℝ) + 1) x, radialBump_le_one ((m : ℝ) + 1) x]))
      (ae_of_all _ fun x => by simpa using (hχ_tendsto x).mul_const ((kSpec hT Q.eval x).trace))
  have hR2_tendsto : Tendsto (fun m : ℕ =>
      (2 * Real.sqrt ((n : ℝ) * (max M_Q 0) ^ 2) / c_min * Real.sqrt (B / ((m : ℝ) + 1) ^ 2)) *
        (∫ x, Real.sqrt (kEnergy J x) ∂μ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ => B / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop h1
    have hrt : Tendsto (fun m : ℕ => Real.sqrt (B / ((m : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
      have h0 := hinv.sqrt
      rwa [Real.sqrt_zero] at h0
    have hmul := (hrt.const_mul (2 * Real.sqrt ((n : ℝ) * (max M_Q 0) ^ 2) / c_min)).mul_const
      (∫ x, Real.sqrt (kEnergy J x) ∂μ)
    rwa [mul_zero, zero_mul] at hmul
  have hR_tendsto := hR1_tendsto.add hR2_tendsto
  rw [add_zero] at hR_tendsto
  exact le_of_tendsto_of_tendsto hL_tendsto hR_tendsto (Eventually.of_forall hbound_N)

private lemma kCompact_test_limit
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    (f : ℝ → ℝ) (hf_c1 : ContDiffOn ℝ 1 f (Ioi 0))
    (hf_nn : ∀ y > 0, 0 ≤ f y) :
    Integrable (kTestDensity hT f) (stdGaussianMeasure n) ∧
      (∫ x, kTestDensity hT f x ∂(stdGaussianMeasure n)) ≤
        ∫ x, (kSpec hT f x).trace ∂(stdGaussianMeasure n) := by
  letI := kGaussian_probability hf hT
  let μ := stdGaussianMeasure n
  let J := jacobianMat T
  have hE_J := nablaJ_integrable hn hV hf hT
  -- Construct polynomial sequence `Q_m` approximating `f` in `C¹([c_min, c_max])` with `Q_m ≥ 0`
  have hexQ : ∀ m : ℕ, ∃ Q : Polynomial ℝ,
      (∀ y ∈ Icc c_min c_max, 0 ≤ Q.eval y) ∧
      (∀ y ∈ Icc c_min c_max, |Q.eval y - f y| ≤ 2 / ((m : ℝ) + 1)) ∧
      (∀ u ∈ Icc c_min c_max, ∀ v ∈ Icc c_min c_max, |kDD Q.eval u v - kDD f u v| ≤ 1 / ((m : ℝ) + 1)) := fun m => by
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    obtain ⟨P, hPv, hPd⟩ := exists_poly_approx_c1 hT.c_min_pos hT.c_min_le_max hf_c1 (ε := ε) (by positivity)
    let Q := P + Polynomial.C ε
    refine ⟨Q, fun y hy => ?_, fun y hy => ?_, fun u hu v hv => ?_⟩
    · have h1 := (abs_le.mp (hPv y hy)).1
      have h2 := hf_nn y (hT.c_min_pos.trans_le hy.1)
      simp only [Q, Polynomial.eval_add, Polynomial.eval_C]; linarith
    · simp only [Q, Polynomial.eval_add, Polynomial.eval_C]
      have h1 : P.eval y + ε - f y = (P.eval y - f y) + ε := by ring
      rw [h1]
      calc |(P.eval y - f y) + ε| ≤ |P.eval y - f y| + |ε| := abs_add_le _ _
        _ ≤ ε + ε := by rw [abs_of_pos (by positivity : 0 < ε)]; linarith [hPv y hy]
        _ = 2 / ((m : ℝ) + 1) := by dsimp only [ε]; ring
    · have hdd_eq : kDD Q.eval u v = kDD P.eval u v := by
        by_cases huv : u = v
        · subst huv; rw [kDD_self, kDD_self]
          have hfn : Q.eval = fun y => P.eval y + ε := by ext y; simp [Q]
          rw [hfn, deriv_add_const]
        · simp [kDD, if_neg huv, Q]
      rw [hdd_eq]; exact hPd u hu v hv
  choose Q hQ_nn hQ_val hQ_dd using hexQ
  -- Pointwise comparison between `kTestDensity hT (Q m).eval x` and `kTestDensity hT f x`
  let K_diff : ℝ := (2 + c_max) / c_min ^ 2
  have hK_nn : 0 ≤ K_diff := by have := hT.c_min_pos.trans_le hT.c_min_le_max; positivity
  have hdiff_td : ∀ m x, |kTestDensity hT (Q m).eval x - kTestDensity hT f x| ≤
      (K_diff / ((m : ℝ) + 1)) * kEnergy J x := fun m x => by
    unfold kTestDensity
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ i j k,
        |kDD (fun y => y * (Q m).eval y) (kLambda hT x i) (kLambda hT x j) / (kLambda hT x j * kLambda hT x k) -
          kDD (fun y => y * f y) (kLambda hT x i) (kLambda hT x j) / (kLambda hT x j * kLambda hT x k)| ≤
        K_diff / ((m : ℝ) + 1) := fun i j k => by
      have hQm_c1 : ContDiffOn ℝ 1 (Q m).eval (Ioi 0) := by
        have : ContDiff ℝ 1 (Q m).eval := by
          induction (Q m) using Polynomial.induction_on' with
          | add p q hp hq =>
            have : (p + q).eval = fun y => p.eval y + q.eval y := by ext y; simp
            rw [this]; exact hp.add hq
          | monomial d a =>
            have : (Polynomial.monomial d a).eval = fun y => a * y ^ d := by ext y; simp [Polynomial.eval_monomial]
            rw [this]; exact contDiff_const.mul (contDiff_id.pow d)
        exact this.contDiffOn
      rw [kDD_product _ hQm_c1 (kLambda_pos hT x i),
        kDD_product _ hf_c1 (kLambda_pos hT x i), ← sub_div, abs_div,
        abs_of_pos (mul_pos (kLambda_pos hT x j) (kLambda_pos hT x k))]
      have hnum : |((Q m).eval (kLambda hT x i) + kLambda hT x j * kDD (Q m).eval (kLambda hT x i) (kLambda hT x j)) -
            (f (kLambda hT x i) + kLambda hT x j * kDD f (kLambda hT x i) (kLambda hT x j))| ≤
          (2 + c_max) / ((m : ℝ) + 1) := by
        have hrew : ((Q m).eval (kLambda hT x i) + kLambda hT x j * kDD (Q m).eval (kLambda hT x i) (kLambda hT x j)) -
              (f (kLambda hT x i) + kLambda hT x j * kDD f (kLambda hT x i) (kLambda hT x j)) =
            ((Q m).eval (kLambda hT x i) - f (kLambda hT x i)) +
              kLambda hT x j * (kDD (Q m).eval (kLambda hT x i) (kLambda hT x j) - kDD f (kLambda hT x i) (kLambda hT x j)) := by ring
        rw [hrew]
        calc _ ≤ |(Q m).eval (kLambda hT x i) - f (kLambda hT x i)| +
                |kLambda hT x j * (kDD (Q m).eval (kLambda hT x i) (kLambda hT x j) - kDD f (kLambda hT x i) (kLambda hT x j))| :=
              abs_add_le _ _
          _ ≤ 2 / ((m : ℝ) + 1) + c_max * (1 / ((m : ℝ) + 1)) := by
              rw [abs_mul, abs_of_pos (kLambda_pos hT x j)]
              exact add_le_add (hQ_val m _ (kLambda_bounds hT x i))
                (mul_le_mul (kLambda_bounds hT x j).2 (hQ_dd m _ (kLambda_bounds hT x i) _ (kLambda_bounds hT x j))
                  (abs_nonneg _) (hT.c_min_pos.trans_le hT.c_min_le_max).le)
          _ = (2 + c_max) / ((m : ℝ) + 1) := by ring
      have hden : c_min ^ 2 ≤ kLambda hT x j * kLambda hT x k := by
        nlinarith [(kLambda_bounds hT x j).1, (kLambda_bounds hT x k).1, hT.c_min_pos]
      calc _ ≤ ((2 + c_max) / ((m : ℝ) + 1)) / c_min ^ 2 :=
            div_le_div₀ (by have := hT.c_min_pos.trans_le hT.c_min_le_max; positivity) hnum (sq_pos_of_pos hT.c_min_pos) hden
        _ = K_diff / ((m : ℝ) + 1) := by dsimp only [K_diff]; ring
    calc |∑ i, ((∑ j, ∑ k, _) - (∑ j, ∑ k, _))|
        ≤ ∑ i, ∑ j, ∑ k, |kDD (fun y => y * (Q m).eval y) (kLambda hT x i) (kLambda hT x j) / (kLambda hT x j * kLambda hT x k) -
            kDD (fun y => y * f y) (kLambda hT x i) (kLambda hT x j) / (kLambda hT x j * kLambda hT x k)| * kTheta hT x i j k ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (kTheta hT x i j k))]
      _ ≤ ∑ i, ∑ j, ∑ k, (K_diff / ((m : ℝ) + 1)) * kTheta hT x i j k ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (hinner i j k) (sq_nonneg _)
      _ = (K_diff / ((m : ℝ) + 1)) * kEnergy J x := by
          rw [← kTheta_sq_sum hT x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  -- `kTestDensity hT f` is AEStronglyMeasurable (pointwise limit of integrable `kTestDensity hT (Q m).eval`!) and integrable!
  have hQ_lim := fun m => km_poly_test_limit hn hV hf hT (Q m) (hQ_nn m)
  have htd_tendsto : ∀ x, Tendsto (fun m : ℕ => kTestDensity hT (Q m).eval x) atTop (𝓝 (kTestDensity hT f x)) := fun x => by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have h1 : Tendsto (fun m : ℕ => (K_diff / ((m : ℝ) + 1)) * kEnergy J x) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ => K_diff / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h0.mul_const (kEnergy J x)
    rcases (Metric.tendsto_atTop.mp h1 δ hδ) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun m hm => ?_⟩
    rw [Real.dist_eq]
    have hb := hN₀ m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))] at hb
    exact (hdiff_td m x).trans_lt hb
  have htd_aesm : AEStronglyMeasurable (kTestDensity hT f) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m => (hQ_lim m).1.aestronglyMeasurable) (ae_of_all _ htd_tendsto)
  have htd_int : Integrable (kTestDensity hT f) μ := by
    refine (((hQ_lim 0).1.norm).add (hE_J.const_mul K_diff)).mono' htd_aesm (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
    have h0 := hdiff_td 0 x
    simp only [Nat.cast_zero, zero_add, div_one] at h0
    have htri : |kTestDensity hT f x| ≤ |kTestDensity hT (Q 0).eval x| + |kTestDensity hT (Q 0).eval x - kTestDensity hT f x| := by
      calc |kTestDensity hT f x|
          = |kTestDensity hT (Q 0).eval x - (kTestDensity hT (Q 0).eval x - kTestDensity hT f x)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    unfold kEnergy at h0
    rw [Real.norm_eq_abs]; linarith
  -- Trace integrability for `f`
  have hf_tr_int : Integrable (fun x => (kSpec hT f x).trace) μ := by
    obtain ⟨hcd_f, _⟩ := symMatFun_contDiff_one_and_deriv hT f hf_c1
    obtain ⟨M_f, hM_f⟩ := (isCompact_Icc (a := c_min) (b := c_max)).exists_bound_of_continuousOn
      (hf_c1.continuousOn.mono fun y hy => hT.c_min_pos.trans_le hy.1)
    refine (integrable_const ((n : ℝ) * max M_f 0)).mono'
      (continuous_finsetSum _ fun i _ => (hcd_f i i).continuous).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; dsimp only [kSpec]; rw [kSym_trace]
    calc |∑ i : Fin n, f (kLambda hT x i)|
        ≤ ∑ i : Fin n, |f (kLambda hT x i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, max M_f 0 := Finset.sum_le_sum fun i _ => (hM_f _ (kLambda_bounds hT x i)).trans (le_max_left _ _)
      _ = (n : ℝ) * max M_f 0 := by simp
  refine ⟨htd_int, ?_⟩
  -- Compare integrals of `Q m` and `f`, then send `m → ∞`
  have hineq_m : ∀ m : ℕ,
      (∫ x, kTestDensity hT f x ∂μ) ≤
        (∫ x, (kSpec hT f x).trace ∂μ) + (K_diff / ((m : ℝ) + 1)) * (∫ x, kEnergy J x ∂μ) +
        (2 * (n : ℝ)) / ((m : ℝ) + 1) := fun m => by
    have hL : (∫ x, kTestDensity hT f x ∂μ) ≤
        (∫ x, kTestDensity hT (Q m).eval x ∂μ) + (K_diff / ((m : ℝ) + 1)) * (∫ x, kEnergy J x ∂μ) := by
      have hm := integral_mono htd_int ((hQ_lim m).1.add (hE_J.const_mul (K_diff / ((m : ℝ) + 1)))) fun x => by
        dsimp only [Pi.add_apply]
        have hdm := (abs_le.mp (hdiff_td m x)).1
        unfold kEnergy at hdm; linarith
      have hadd := integral_add (hQ_lim m).1 (hE_J.const_mul (K_diff / ((m : ℝ) + 1)))
      dsimp only [Pi.add_apply] at hm hadd
      rwa [hadd, integral_const_mul] at hm
    have hQ_tr_int : Integrable (fun x => (kSpec hT (Q m).eval x).trace) μ := by
      have h1 : (fun x => (kSpec hT (Q m).eval x).trace) = fun x => (Polynomial.aeval (J x) (Q m)).trace :=
        funext fun x => by dsimp only [kSpec]; rw [kSym_poly]
      refine (hf_tr_int.norm.add (integrable_const (2 * (n : ℝ) / ((m : ℝ) + 1)))).mono'
        (by rw [h1]; exact (continuous_finsetSum _ fun i _ => (contDiff_mat_aeval (jacobianMat_contDiff hT) (Q m) i i).continuous).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have htr_diff : |(kSpec hT (Q m).eval x).trace - (kSpec hT f x).trace| ≤ 2 * (n : ℝ) / ((m : ℝ) + 1) := by
        dsimp only [kSpec]; rw [kSym_trace, kSym_trace, ← Finset.sum_sub_distrib]
        calc |∑ i : Fin n, ((Q m).eval (kLambda hT x i) - f (kLambda hT x i))|
            ≤ ∑ i : Fin n, |(Q m).eval (kLambda hT x i) - f (kLambda hT x i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, (2 / ((m : ℝ) + 1)) := Finset.sum_le_sum fun i _ => hQ_val m _ (kLambda_bounds hT x i)
          _ = 2 * (n : ℝ) / ((m : ℝ) + 1) := by simp; ring
      have htri : |(kSpec hT (Q m).eval x).trace| ≤ |(kSpec hT f x).trace| + |(kSpec hT (Q m).eval x).trace - (kSpec hT f x).trace| := by
        calc |(kSpec hT (Q m).eval x).trace|
            = |(kSpec hT f x).trace + ((kSpec hT (Q m).eval x).trace - (kSpec hT f x).trace)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith
    have hR : (∫ x, (kSpec hT (Q m).eval x).trace ∂μ) ≤
        (∫ x, (kSpec hT f x).trace ∂μ) + (2 * (n : ℝ)) / ((m : ℝ) + 1) := by
      have hm := integral_mono hQ_tr_int (hf_tr_int.add (integrable_const (2 * (n : ℝ) / ((m : ℝ) + 1)))) fun x => by
        dsimp only [Pi.add_apply]; dsimp only [kSpec]; rw [kSym_trace, kSym_trace]
        have hsum : ∑ i : Fin n, (Q m).eval (kLambda hT x i) - ∑ i : Fin n, f (kLambda hT x i) ≤ 2 * (n : ℝ) / ((m : ℝ) + 1) := by
          rw [← Finset.sum_sub_distrib]
          calc ∑ i : Fin n, ((Q m).eval (kLambda hT x i) - f (kLambda hT x i))
              ≤ ∑ _i : Fin n, (2 / ((m : ℝ) + 1)) := Finset.sum_le_sum fun i _ => (abs_le.mp (hQ_val m _ (kLambda_bounds hT x i))).2
            _ = 2 * (n : ℝ) / ((m : ℝ) + 1) := by simp; ring
        dsimp only [kLambda] at hsum; linarith
      have hadd := integral_add hf_tr_int (integrable_const (μ := μ) (2 * (n : ℝ) / ((m : ℝ) + 1)))
      dsimp only [Pi.add_apply] at hm hadd
      rwa [hadd, integral_const, probReal_univ, one_smul] at hm
    linarith [(hQ_lim m).2]
  have htend : Tendsto (fun m : ℕ =>
      (∫ x, (kSpec hT f x).trace ∂μ) + (K_diff / ((m : ℝ) + 1)) * (∫ x, kEnergy J x ∂μ) +
        (2 * (n : ℝ)) / ((m : ℝ) + 1)) atTop (𝓝 (∫ x, (kSpec hT f x).trace ∂μ)) := by
    have h1 : Tendsto (fun m : ℕ => (K_diff / ((m : ℝ) + 1)) * (∫ x, kEnergy J x ∂μ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ => K_diff / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [zero_mul] using h0.mul_const (∫ x, kEnergy J x ∂μ)
    have h2 : Tendsto (fun m : ℕ => (2 * (n : ℝ)) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds.add h1).add h2
  exact ge_of_tendsto htend (Eventually.of_forall hineq_m)

/-- **Section 7.1, eq. (7.3) (`eq:test`) & divided-difference energy bound:**
For any `C¹` nonnegative `f` on `(0, ∞)` with `g(y) = y f(y)` convex and `C¹` functions
`ψ₁, ψ₂` satisfying `(ψ₁')² + (ψ₂')² ≤ g'(y) / y²`,
`‖∇ψ₁(J)‖₂² + ‖∇ψ₂(J)‖₂² ≤ (1/n) E[tr(f(J))]`. -/
theorem divided_difference_energy_bound
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    (f ψ₁ ψ₂ : ℝ → ℝ)
    (hf_c1 : ContDiffOn ℝ 1 f (Ioi 0)) (hf_nn : ∀ y > 0, 0 ≤ f y)
    (hg_conv : ConvexOn ℝ (Ioi 0) (fun y => y * f y))
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Ioi 0)) (hψ₂ : ContDiffOn ℝ 1 ψ₂ (Ioi 0))
    (hdom : ∀ y > 0, (deriv ψ₁ y) ^ 2 + (deriv ψ₂ y) ^ 2 ≤ deriv (fun z => z * f z) y / y ^ 2) :
    let J := jacobianMat T
    let hJ := fun x => (hT.jac_bounds x).1
    matGradL2Sq (fun x => symMatFun (J x) (hJ x) ψ₁) +
      matGradL2Sq (fun x => symMatFun (J x) (hJ x) ψ₂) ≤
      (1 / (n : ℝ)) * ∫ x, (symMatFun (J x) (hJ x) f).trace ∂(stdGaussianMeasure n) := by
  obtain ⟨hr₁, hd₁⟩ := kSpectral_derivative hn hV hf hT ψ₁ hψ₁
  obtain ⟨hr₂, hd₂⟩ := kSpectral_derivative hn hV hf hT ψ₂ hψ₂
  obtain ⟨hit, ht⟩ := kCompact_test_limit hn hV hf hT f hf_c1 hf_nn
  have hg : ContDiffOn ℝ 1 (fun y => y * f y) (Ioi 0) := contDiffOn_id.mul hf_c1
  have hp (x : Vec n) :
      kEnergy (kSpec hT ψ₁) x + kEnergy (kSpec hT ψ₂) x ≤ kTestDensity hT f x := by
    rw [hd₁ x, hd₂ x]
    exact kSum_compare (kLambda hT x) (kLambda_pos hT x)
      (kTheta hT x) (kTheta_swap hT x) hg_conv hg hψ₁ hψ₂ hdom
  have hi₁ := kRegular_energy hr₁
  have hi₂ := kRegular_energy hr₂
  have h := (integral_mono (hi₁.add hi₂) hit hp).trans ht
  dsimp only [Pi.add_apply] at h
  rw [integral_add hi₁ hi₂] at h
  change (1 / (n : ℝ)) * (∫ x, kEnergy (kSpec hT ψ₁) x ∂(stdGaussianMeasure n)) +
    (1 / (n : ℝ)) * (∫ x, kEnergy (kSpec hT ψ₂) x ∂(stdGaussianMeasure n)) ≤
    (1 / (n : ℝ)) * ∫ x, (kSpec hT f x).trace ∂(stdGaussianMeasure n)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ### Lemma 7.1 (`lem:kinetic`) — Energy & Tail Fourth-Moment Bounds -/

private lemma kGrad_nonneg {n : ℕ} (A : Vec n → KMat n) :
    0 ≤ matGradL2Sq A := by
  unfold matGradL2Sq
  exact mul_nonneg (by positivity) (integral_nonneg fun x => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _)

private lemma kEnergy_single
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    (f p : ℝ → ℝ) (hf₁ : ContDiffOn ℝ 1 f (Ioi 0))
    (hf₀ : ∀ y > 0, 0 ≤ f y)
    (hc : ConvexOn ℝ (Ioi 0) (fun y => y * f y))
    (hp : ContDiffOn ℝ 1 p (Ioi 0))
    (hd : ∀ y > 0, (deriv p y) ^ 2 ≤ deriv (fun z => z * f z) y / y ^ 2) :
    matGradL2Sq (kSpec hT p) ≤
      (1 / (n : ℝ)) * ∫ x, (kSpec hT f x).trace ∂(stdGaussianMeasure n) := by
  have h := divided_difference_energy_bound hn hV hf hT f p (fun _ => 0)
    hf₁ hf₀ hc hp contDiffOn_const (by intro y hy; simpa using hd y hy)
  exact le_trans (le_add_of_nonneg_right (kGrad_nonneg (kSpec hT (fun _ => 0)))) h

private lemma kLog_energy
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max) :
    matGradL2Sq (SMat (jacobianMat T) (fun x => (hT.jac_bounds x).1)) ≤ 1 := by
  letI := kGaussian_probability hf hT
  let p : ℝ → ℝ := fun y => Real.log c0Const - Real.log y
  have hp : ContDiffOn ℝ 1 p (Ioi 0) :=
    contDiffOn_const.sub (contDiffOn_id.log fun x hx => ne_of_gt (show 0 < x from hx))
  have hc : ConvexOn ℝ (Ioi 0) (fun y : ℝ => y * 1) := by
    rw [show (fun y : ℝ => y * 1) = id by ext y; simp]; exact convexOn_id (convex_Ioi (0 : ℝ))
  have hd (y : ℝ) (hy : 0 < y) :
      (deriv p y) ^ 2 ≤ deriv (fun z : ℝ => z * 1) y / y ^ 2 := by
    have hlog : HasDerivAt p (0 - y⁻¹) y := (hasDerivAt_const y (Real.log c0Const)).sub (Real.hasDerivAt_log hy.ne')
    rw [hlog.deriv]; simp [div_eq_mul_inv]
  have h := kEnergy_single hn hV hf hT (fun _ => 1) p contDiffOn_const (by intros; norm_num) hc hp hd
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have htr (x : Vec n) : (kSpec hT (fun _ => 1) x).trace = (n : ℝ) := by simp [kSpec, kSym_one, Matrix.trace]
  simp only [htr] at h
  rw [integral_const, probReal_univ, one_smul, one_div, inv_mul_cancel₀ hn'] at h
  exact h

private lemma kWeighted_square {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have he : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    rw [show b = 1 - a by linarith]; ring
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))

private lemma kConvex_mul_id {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f) (hm : MonotoneOn f (Ioi 0)) :
    ConvexOn ℝ (Ioi 0) (fun y => y * f y) := by
  refine ⟨convex_Ioi _, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hxy : 0 ≤ (x - y) * (f x - f y) := by
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hm hx hy h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm hy hx h))
  have h := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h
  have hpos : 0 ≤ a * x + b * y :=
    add_nonneg (mul_nonneg ha (show 0 < x from hx).le) (mul_nonneg hb (show 0 < y from hy).le)
  apply le_trans (mul_le_mul_of_nonneg_left h hpos)
  have he : a * (x * f x) + b * (y * f y) - (a * x + b * y) * (a * f x + b * f y) =
      a * b * ((x - y) * (f x - f y)) := by
    rw [show b = 1 - a by linarith]; ring
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (mul_nonneg ha hb) hxy)

private lemma kJac_energy
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max) :
    3 * matGradL2Sq (jacobianMat T) ≤ matL2Sq (jacobianMat T) := by
  let f : ℝ → ℝ := fun y => y ^ 2 / 3
  have hf₁ : ContDiffOn ℝ 1 f (Ioi 0) := by unfold f; fun_prop
  have hf₀ (y : ℝ) (_hy : 0 < y) : 0 ≤ f y := by dsimp [f]; positivity
  have hc₀ : ConvexOn ℝ (Ioi 0) f := ⟨convex_Ioi _, fun x _ y _ a b ha hb hab => by
    simp only [smul_eq_mul, f]; linarith [kWeighted_square (x := x) (y := y) ha hb hab]⟩
  have hm : MonotoneOn f (Ioi 0) := fun x hx y _ hxy =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (show 0 < x from hx).le hxy 2) (by norm_num)
  have hd (y : ℝ) (hy : 0 < y) :
      (deriv (fun z : ℝ => z) y) ^ 2 ≤ deriv (fun z => z * f z) y / y ^ 2 := by
    have h : HasDerivAt (fun z => z * f z) (1 * f y + y * (2 * y ^ (2 - 1) * 1 / 3)) y :=
      (hasDerivAt_id' y).mul (((hasDerivAt_id' y).pow 2).div_const 3)
    have he : deriv (fun z => z * f z) y = y ^ 2 := by rw [h.deriv]; dsimp [f]; ring
    rw [he, div_self (ne_of_gt (sq_pos_of_pos hy))]; simp
  have h := kEnergy_single hn hV hf hT f (fun y => y) hf₁ hf₀ (kConvex_mul_id hc₀ hm) contDiffOn_id hd
  have hid : kSpec hT (fun y => y) = jacobianMat T := funext fun x => kSym_id _ _
  have htr (x : Vec n) : (kSpec hT f x).trace = (1 / 3 : ℝ) * ∑ i, ∑ j, (jacobianMat T x i j) ^ 2 :=
    kTrace_square_third _ _
  rw [hid] at h; simp only [htr] at h; rw [integral_const_mul] at h
  unfold matL2Sq; linarith

private def kRamp (y : ℝ) : ℝ := max (y - 3) 0
private def kTailPsi (y : ℝ) : ℝ := kRamp y ^ 2
private def kTailF (y : ℝ) : ℝ := kTailPsi y ^ 2 + 24 * kTailPsi y

private lemma kRamp_nonneg (y : ℝ) : 0 ≤ kRamp y := le_max_right _ _
private lemma kRamp_mono : Monotone kRamp := fun _ _ h => max_le_max (sub_le_sub_right h _) le_rfl
private lemma kTailPsi_mono : Monotone kTailPsi := fun x _ h => pow_le_pow_left₀ (kRamp_nonneg x) (kRamp_mono h) 2
private lemma kTailPsi_nonneg (y : ℝ) : 0 ≤ kTailPsi y := sq_nonneg _

private lemma kTailPsi_hasDeriv (y : ℝ) : HasDerivAt kTailPsi (2 * kRamp y) y := by
  rcases lt_trichotomy y 3 with h | h | h
  · have he : kTailPsi =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds h] with z hz
      simp [kTailPsi, kRamp, max_eq_right (sub_nonpos.mpr hz.le)]
    rw [show kRamp y = 0 from max_eq_right (sub_nonpos.mpr h.le), mul_zero]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq he
  · subst y
    have h0 : kRamp 3 = 0 := by norm_num [kRamp]
    rw [h0, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hc : Continuous kRamp := by unfold kRamp; fun_prop
    have ht : Tendsto kRamp (𝓝[≠] (3 : ℝ)) (𝓝 0) := by rw [← h0]; exact hc.continuousAt.continuousWithinAt
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z ≠ 3 := hz
    rw [slope_def_field]
    simp only [kTailPsi, h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [kRamp, max_eq_right (sub_nonpos.mpr h.le)]
    · rw [show kRamp z = z - 3 from max_eq_left (sub_nonneg.mpr h.le)]; field_simp
  · have he : kTailPsi =ᶠ[𝓝 y] fun z => (z - 3) ^ 2 := by
      filter_upwards [eventually_gt_nhds h] with z hz
      simp [kTailPsi, kRamp, max_eq_left (sub_nonneg.mpr hz.le)]
    have hd : HasDerivAt (fun z : ℝ => (z - 3) ^ 2) (2 * (y - 3)) y := by
      simpa using ((hasDerivAt_id' y).sub_const 3).fun_pow 2
    rw [show kRamp y = y - 3 from max_eq_left (sub_nonneg.mpr h.le)]
    exact hd.congr_of_eventuallyEq he

private lemma kTailPsi_c1 : ContDiff ℝ 1 kTailPsi := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (kTailPsi_hasDeriv y).differentiableAt, ?_⟩
  have he : deriv kTailPsi = fun y => 2 * kRamp y := funext fun y => (kTailPsi_hasDeriv y).deriv
  rw [he]; unfold kRamp; fun_prop

private lemma kTailF_c1 : ContDiff ℝ 1 kTailF :=
  (kTailPsi_c1.pow 2).add (contDiff_const.mul kTailPsi_c1)

private lemma kTailF_nonneg (y : ℝ) : 0 ≤ kTailF y :=
  add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (kTailPsi_nonneg y))

private lemma kTailF_mono : Monotone kTailF := fun x _ h =>
  add_le_add (pow_le_pow_left₀ (kTailPsi_nonneg x) (kTailPsi_mono h) 2)
    (mul_le_mul_of_nonneg_left (kTailPsi_mono h) (by norm_num))

private lemma kTailPsi_convex : ConvexOn ℝ (Ioi 0) kTailPsi := by
  refine ⟨convex_Ioi _, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hr : kRamp (a * x + b * y) ≤ a * kRamp x + b * kRamp y :=
    max_le (by linarith [mul_le_mul_of_nonneg_left (show x - 3 ≤ kRamp x from le_max_left _ _) ha,
        mul_le_mul_of_nonneg_left (show y - 3 ≤ kRamp y from le_max_left _ _) hb])
      (add_nonneg (mul_nonneg ha (kRamp_nonneg x)) (mul_nonneg hb (kRamp_nonneg y)))
  exact (pow_le_pow_left₀ (kRamp_nonneg _) hr 2).trans (kWeighted_square ha hb hab)

private lemma kTailF_convex : ConvexOn ℝ (Ioi 0) (fun y => y * kTailF y) := by
  apply kConvex_mul_id _ (kTailF_mono.monotoneOn _)
  refine ⟨convex_Ioi _, fun x hx y hy a b ha hb hab => ?_⟩
  have h := kTailPsi_convex.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have h₂ := (pow_le_pow_left₀ (kTailPsi_nonneg _) h 2).trans (kWeighted_square ha hb hab)
  unfold kTailF; linarith

private lemma kTail_dom (y : ℝ) (hy : 0 < y) :
    (deriv kTailPsi y) ^ 2 ≤ deriv (fun z => z * kTailF z) y / y ^ 2 := by
  have hp := kTailPsi_hasDeriv y
  have hf : HasDerivAt kTailF ((2 : ℕ) * kTailPsi y ^ (2 - 1) * (2 * kRamp y) + 24 * (2 * kRamp y)) y :=
    (hp.pow 2).add (hp.const_mul 24)
  have hg : HasDerivAt (fun z => z * kTailF z)
      (1 * kTailF y + y * ((2 : ℕ) * kTailPsi y ^ (2 - 1) * (2 * kRamp y) + 24 * (2 * kRamp y))) y :=
    (hasDerivAt_id' y).mul hf
  rw [hp.deriv, hg.deriv]; unfold kTailF
  apply (le_div_iff₀ (sq_pos_of_pos hy)).2
  rcases le_total y 3 with h | h
  · simp [kTailPsi, kRamp, max_eq_right (sub_nonpos.mpr h)]
  · have he : kRamp y = y - 3 := max_eq_left (sub_nonneg.mpr h)
    simp only [kTailPsi, he]
    have h₀ : 0 ≤ y - 3 := sub_nonneg.mpr h
    norm_num
    nlinarith only [sq_nonneg ((y - 3) * ((y - 3) - 6)), h₀]

private lemma kTail_energy
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max) :
    (∫ x, kEnergy (kSpec hT kTailPsi) x ∂(stdGaussianMeasure n)) ≤
      ∫ x, (kSpec hT kTailF x).trace ∂(stdGaussianMeasure n) := by
  have h := kEnergy_single hn hV hf hT kTailF kTailPsi kTailF_c1.contDiffOn
    (fun y _ => kTailF_nonneg y) kTailF_convex kTailPsi_c1.contDiffOn kTail_dom
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact le_of_mul_le_mul_left h (by positivity : 0 < 1 / (n : ℝ))

private lemma kJ_even {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max) (x : Vec n) :
    jacobianMat T (-x) = jacobianMat T x := by
  ext i j
  let g := fun z : Vec n => T z i
  have hg : ContDiff ℝ 1 g := (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp (hT.smooth.of_le (by simp))
  have hneg : (fun z => g (-z)) = fun z => -g z := funext fun z => by simp [g, hT.odd]
  have h₁ := (hg.differentiable (by simp) (-x)).hasFDerivAt.comp x (hasFDerivAt_id (𝕜 := ℝ) x).neg
  have h₂ := (hg.differentiable (by simp) x).hasFDerivAt.neg
  have he : (g ∘ Neg.neg) = -g := funext fun z => by simp [g, hT.odd]
  rw [he] at h₁
  have hu := congrArg (fun L : Vec n →L[ℝ] ℝ => L (stdBasis j)) (h₁.unique h₂)
  change fderiv ℝ g (-x) (stdBasis j) = fderiv ℝ g x (stdBasis j)
  simpa using hu

private lemma kSpec_even {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max) (p : ℝ → ℝ) (x : Vec n) :
    kSpec hT p (-x) = kSpec hT p x := by
  have h : ∀ (A B : KMat n) (ha : A.IsHermitian) (hb : B.IsHermitian),
      A = B → symMatFun A ha p = symMatFun B hb p := by intro A B ha hb h; subst B; rfl
  exact h _ _ _ _ (kJ_even hT x)

private def kMean {n : ℕ} (A : Vec n → KMat n) : KMat n :=
  Matrix.of fun i j => ∫ x, A x i j ∂(stdGaussianMeasure n)

private lemma kIntegrable_sq_sub {n : ℕ} {μ : Measure (Vec n)}
    {f g : Vec n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable (fun x => f x ^ 2) μ) (hj : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => (f x - g x) ^ 2) μ := by
  apply ((hi.add hj).const_mul 2).mono' ((hf.sub hg).pow 2).aestronglyMeasurable
  filter_upwards with x
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x - g x))]
  nlinarith [sq_nonneg (f x + g x)]

private lemma kVariance_integrable {n : ℕ} [IsProbabilityMeasure (stdGaussianMeasure n)]
    {A : Vec n → KMat n} (hA : kRegular A) (M : KMat n) :
    Integrable (fun x => kDot (A x - M) (A x - M)) (stdGaussianMeasure n) := by
  simp only [kDot, Matrix.sub_apply, ← pow_two]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    kIntegrable_sq_sub (hA i j).1.continuous continuous_const (hA i j).2.1 (integrable_const _)

private lemma kEven_poincare {n : ℕ} [IsProbabilityMeasure (stdGaussianMeasure n)]
    (hGauss : GaussianSobolevInputs) {A : Vec n → KMat n} (hA : kRegular A) (he : ∀ x, A (-x) = A x) :
    2 * (∫ x, kDot (A x - kMean A) (A x - kMean A) ∂(stdGaussianMeasure n)) ≤
      ∫ x, kEnergy A x ∂(stdGaussianMeasure n) := by
  let μ := stdGaussianMeasure n
  let P := fun (i j : Fin n) (x : Vec n) => (A x i j - kMean A i j) ^ 2
  let G := fun (i j : Fin n) (x : Vec n) => eucSqNorm (gradVec (fun z => A z i j) x)
  have hiP (i j : Fin n) : Integrable (P i j) μ :=
    kIntegrable_sq_sub (hA i j).1.continuous continuous_const (hA i j).2.1 (integrable_const _)
  have hiG (i j : Fin n) : Integrable (G i j) μ := (hA i j).2.2
  have hp (i j : Fin n) : 2 * (∫ x, P i j x ∂μ) ≤ ∫ x, G i j x ∂μ := by
    have h := hGauss.even_poincare (fun x => A x i j) (hA i j).1
      (fun x => by rw [he x]) (hA i j).2.1 (hA i j).2.2
    change (∫ x, P i j x ∂μ) ≤ (1 / 2 : ℝ) * ∫ x, G i j x ∂μ at h
    linarith
  have hleft (x : Vec n) : kDot (A x - kMean A) (A x - kMean A) = ∑ i, ∑ j, P i j x := by
    simp [kDot, P, pow_two]
  simp only [hleft]
  change 2 * (∫ x, ∑ i, ∑ j, P i j x ∂μ) ≤ ∫ x, ∑ i, ∑ j, G i j x ∂μ
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hiP i j)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hiG i j)), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hiP i j), integral_finsetSum _ (fun j _ => hiG i j), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hp i j

private lemma kC0_le_two : c0Const ≤ 2 := by
  have hp := Real.pi_gt_three; unfold c0Const
  exact Real.sqrt_le_iff.2 ⟨by norm_num, (div_le_iff₀ Real.pi_pos).2 (by linarith)⟩

private lemma kJ0_bounds (t : ℝ) : 0 ≤ jFun (t ^ 2 / 2) ∧ jFun (t ^ 2 / 2) ≤ 2 := by
  have hc : 0 ≤ c0Const := Real.sqrt_nonneg _
  have he : Real.exp (-(t ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  unfold jFun
  exact ⟨mul_nonneg hc (Real.exp_pos _).le, (mul_le_of_le_one_right hc he).trans kC0_le_two⟩

private lemma kJ0_continuous {n : ℕ} (i j : Fin n) :
    Continuous (fun x : Vec n => J0Mat n x i j) := by
  by_cases h : i = j
  · subst j; simp only [J0Mat, Matrix.diagonal_apply_eq, jFun]; fun_prop
  · simp [J0Mat, h]; exact continuous_const

private lemma kJ0_integrable {n : ℕ} [IsProbabilityMeasure (stdGaussianMeasure n)] (i j : Fin n) :
    Integrable (fun x => (J0Mat n x i j) ^ 2) (stdGaussianMeasure n) := by
  apply (integrable_const (μ := stdGaussianMeasure n) (4 : ℝ)).mono'
    ((kJ0_continuous i j).pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases h : i = j
  · subst j; simp only [J0Mat, Matrix.diagonal_apply_eq, Pi.pow_apply]
    obtain ⟨h₁, h₂⟩ := kJ0_bounds (x i); nlinarith
  · simp [J0Mat, h]

private lemma kResidual_integrable {n : ℕ} [IsProbabilityMeasure (stdGaussianMeasure n)]
    {A : Vec n → KMat n} (hA : kRegular A) :
    Integrable (fun x => kDot (A x - J0Mat n x) (A x - J0Mat n x)) (stdGaussianMeasure n) := by
  simp only [kDot, Matrix.sub_apply, ← pow_two]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    kIntegrable_sq_sub (hA i j).1.continuous (kJ0_continuous i j) (hA i j).2.1 (kJ0_integrable i j)

private lemma kScalar_tail {y : ℝ} :
    (if 8 < y then y ^ 4 else 0) ≤ 7 * kTailPsi y ^ 2 := by
  by_cases h : 8 < y
  · rw [if_pos h]
    have hr : kRamp y = y - 3 := max_eq_left (by linarith)
    have h₁ : y ≤ (8 / 5 : ℝ) * (y - 3) := by linarith
    have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ y) h₁ 4
    rw [mul_pow] at h₂; unfold kTailPsi; rw [hr]
    nlinarith only [h₂, sq_nonneg ((y - 3) ^ 2)]
  · rw [if_neg h]; positivity

private lemma kScalar_residual {y d : ℝ} (hd : d ≤ 2) : kTailPsi y ≤ (y - d) ^ 2 := by
  rcases le_total y 3 with h | h
  · simp only [kTailPsi, kRamp, max_eq_right (sub_nonpos.mpr h)]; nlinarith [sq_nonneg (y - d)]
  · unfold kTailPsi kRamp; rw [max_eq_left (sub_nonneg.mpr h)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) 2

private lemma kScalar_mean {y : ℝ} (hy : 0 < y) (w m : ℝ) :
    2 * (w * kTailPsi y) * m ≤ (1 / 3 : ℝ) * (w * kTailPsi y) ^ 2 + m * (m * y) := by
  by_cases h : y ≤ 3
  · rw [show kTailPsi y = 0 by simp [kTailPsi, kRamp, max_eq_right (sub_nonpos.mpr h)]]
    nlinarith [mul_nonneg (sq_nonneg m) hy.le]
  · have h' : 3 ≤ y := (lt_of_not_ge h).le
    nlinarith only [sq_nonneg (w * kTailPsi y - 3 * m), mul_nonneg (sub_nonneg.mpr h') (sq_nonneg m)]

private lemma kScalar_combined {y d : ℝ} (hy : 0 < y) (hd : d ≤ 2) (w m : ℝ) :
    w * (if 8 < y then y ^ 4 else 0) * w + 21 * (w * kTailF y * w) + 42 * (m * m) ≤
      42 * ((w * kTailPsi y - m) * (w * kTailPsi y - m)) +
        504 * ((w * y - d * w) * (w * y - d * w)) + 42 * (m * (m * y)) := by
  have h₁ := mul_le_mul_of_nonneg_right (kScalar_tail (y := y)) (sq_nonneg w)
  have h₂ := mul_le_mul_of_nonneg_right (kScalar_residual (y := y) hd) (sq_nonneg w)
  have h₃ := kScalar_mean hy w m
  unfold kTailF; nlinarith only [h₁, h₂, h₃]

private lemma kMatrix_combined {n : ℕ} (A : KMat n) (hA : A.IsHermitian)
    (hp : ∀ i, 0 < hA.eigenvalues i) (x : Vec n) (M : KMat n) :
    (symMatFun A hA (fun y => if 8 < y then y ^ 4 else 0)).trace +
        21 * (symMatFun A hA kTailF).trace + 42 * kDot M M ≤
      42 * kDot (symMatFun A hA kTailPsi - M) (symMatFun A hA kTailPsi - M) +
        504 * kDot (A - J0Mat n x) (A - J0Mat n x) + 42 * kDot M (M * A) := by
  let U := hA.eigenvectorUnitary.val
  have hu : U * Matrix.transpose U = 1 := kUnitary_right hA
  have hmul : M * A * U = M * U * Matrix.diagonal hA.eigenvalues := by
    rw [Matrix.mul_assoc, kEigen_mul A hA, ← Matrix.mul_assoc]
  rw [← kDot_one, ← kDot_one,
    ← kDot_rot (symMatFun A hA (fun y => if 8 < y then y ^ 4 else 0)) 1 U hu,
    ← kDot_rot (symMatFun A hA kTailF) 1 U hu, ← kDot_rot M M U hu,
    ← kDot_rot (symMatFun A hA kTailPsi - M) (symMatFun A hA kTailPsi - M) U hu,
    ← kDot_rot (A - J0Mat n x) (A - J0Mat n x) U hu, ← kDot_rot M (M * A) U hu,
    hmul, Matrix.one_mul, sub_mul, sub_mul]
  have hs (f : ℝ → ℝ) : symMatFun A hA f * U = U * Matrix.diagonal (fun i => f (hA.eigenvalues i)) := kSym_mul A hA f
  rw [hs, hs, hs, kEigen_mul A hA]
  simp only [kDot, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.sub_apply, J0Mat, Matrix.diagonal_mul]
  exact kScalar_combined (hp j) (kJ0_bounds (x i)).2 (U i j) ((M * U) i j)

private lemma kIntegrable_of_square {n : ℕ} {μ : Measure (Vec n)} [IsProbabilityMeasure μ]
    {f : Vec n → ℝ} (hc : Continuous f) (hi : Integrable (fun x => f x ^ 2) μ) : Integrable f μ := by
  apply ((integrable_const (μ := μ) (1 : ℝ)).add hi).mono' hc.aestronglyMeasurable
  filter_upwards with x
  simp only [Real.norm_eq_abs, Pi.add_apply]; rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (f x - 1), sq_nonneg (f x + 1)]

private lemma kRegular_trace {n : ℕ} [IsProbabilityMeasure (stdGaussianMeasure n)]
    {A : Vec n → KMat n} (hA : kRegular A) :
    Integrable (fun x => (A x).trace) (stdGaussianMeasure n) := by
  unfold Matrix.trace
  exact integrable_finsetSum _ fun i _ => kIntegrable_of_square (hA i i).1.continuous (hA i i).2.1

private noncomputable def kGauss1D (t : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))

private lemma kGaussian_coord_sq_integrable (n : ℕ) (i : Fin n) :
    Integrable (fun x : Vec n => (x i) ^ 2) (stdGaussianMeasure n) := by
  have h1D_int : Integrable (fun t : ℝ => kGauss1D t) volume := by
    unfold kGauss1D
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (fun t : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))) =
      fun t => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * t ^ 2) by ext t; congr 2; ring]
    exact h.const_mul _
  have h1D_sq : Integrable (fun t : ℝ => t ^ 2 * kGauss1D t) volume := by
    have h4 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
    refine (h4.const_mul (4 / Real.sqrt (2 * Real.pi))).mono'
      ((continuous_pow 2).mul (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have hpos : 0 ≤ kGauss1D t := by unfold kGauss1D; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) hpos)]
    unfold kGauss1D
    have hexp : Real.exp (-(t ^ 2 / 2)) = Real.exp (-(1 / 4) * t ^ 2) * Real.exp (-(1 / 4) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hquad : t ^ 2 * Real.exp (-(1 / 4) * t ^ 2) ≤ 4 := by
      have hb := Real.add_one_le_exp ((1 / 4) * t ^ 2)
      have hpos_e : 0 < Real.exp ((1 / 4) * t ^ 2) := Real.exp_pos _
      rw [show -(1 / 4) * t ^ 2 = -((1 / 4) * t ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos_e]
      nlinarith
    rw [hexp]
    have h1 := mul_le_mul_of_nonneg_right hquad (Real.exp_pos (-(1 / 4) * t ^ 2)).le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / Real.sqrt (2 * Real.pi))
    calc t ^ 2 * (1 / Real.sqrt (2 * Real.pi) * (Real.exp (-(1 / 4) * t ^ 2) * Real.exp (-(1 / 4) * t ^ 2)))
        = 1 / Real.sqrt (2 * Real.pi) * (t ^ 2 * Real.exp (-(1 / 4) * t ^ 2) * Real.exp (-(1 / 4) * t ^ 2)) := by ring
      _ ≤ 1 / Real.sqrt (2 * Real.pi) * (4 * Real.exp (-(1 / 4) * t ^ 2)) := h2
      _ = 4 / Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 4) * t ^ 2) := by ring
  have hmeas_g : AEMeasurable (fun x : Vec n => ENNReal.ofReal (stdGaussianDensity n x)) volume := by
    unfold stdGaussianDensity
    exact (ENNReal.measurable_ofReal.comp ((continuous_const.mul (Real.continuous_exp.comp
      ((continuous_eucSqNorm (n := n)).neg.div_const 2))).measurable)).aemeasurable
  rw [stdGaussianMeasure, lawOfDensity, integrable_withDensity_iff_integrable_smul₀' hmeas_g
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hprod : (fun x : Vec n => (ENNReal.ofReal (stdGaussianDensity n x)).toReal • (x i) ^ 2) =
      fun x => ∏ j : Fin n, (if j = i then (x j) ^ 2 * kGauss1D (x j) else kGauss1D (x j)) := by
    ext x
    have hnn : 0 ≤ stdGaussianDensity n x := by unfold stdGaussianDensity; positivity
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
    have hfac : stdGaussianDensity n x = ∏ j : Fin n, kGauss1D (x j) := by
      unfold stdGaussianDensity kGauss1D eucSqNorm
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
      have hexp_eq : -(∑ j : Fin n, x j ^ 2) / 2 = ∑ j : Fin n, -(x j ^ 2 / 2) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hexp_eq]
      have hpi : 0 < 2 * Real.pi := by positivity
      rw [div_pow, one_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpi.le,
        one_div, ← Real.rpow_neg hpi.le]
      congr 2; ring
    rw [hfac, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have herase : ∏ j ∈ Finset.univ.erase i,
          (if j = i then x j ^ 2 * kGauss1D (x j) else kGauss1D (x j)) =
        ∏ j ∈ Finset.univ.erase i, kGauss1D (x j) :=
      Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.mem_erase.mp hj).1]
    rw [herase]; ring
  rw [hprod]
  let g_fac : Fin n → ℝ → ℝ := fun j t => if j = i then t ^ 2 * kGauss1D t else kGauss1D t
  change Integrable (fun x : Vec n => ∏ j : Fin n, g_fac j (x j)) (Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
  exact Integrable.fintype_prod fun j => by
    by_cases hji : j = i
    · simpa [g_fac, hji] using h1D_sq
    · simpa [g_fac, hji] using h1D_int

private lemma kProjection_moments
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    (hGauss : GaussianSobolevInputs) :
    (∀ i, Integrable (fun x : Vec n => (x i) ^ 2) (stdGaussianMeasure n) ∧
      Integrable (fun x => (T x i) ^ 2) (stdGaussianMeasure n)) ∧
    ∀ v : Vec n,
      Integrable (fun x => eucInner v x ^ 2) (stdGaussianMeasure n) ∧
      Integrable (fun x => eucInner v (T x) ^ 2) (stdGaussianMeasure n) ∧
      (∫ x, eucInner v x ^ 2 ∂(stdGaussianMeasure n)) = eucSqNorm v ∧
      (∫ x, eucInner v (T x) ^ 2 ∂(stdGaussianMeasure n)) = eucSqNorm v := by
  letI := kGaussian_probability hf hT
  let μ := stdGaussianMeasure n
  let f := fun x : Vec n => Real.exp (-V x)
  have hgx_sq : ∀ i : Fin n, Integrable (fun x : Vec n => (x i) ^ 2) μ := kGaussian_coord_sq_integrable n
  have hgx_ij : ∀ i j : Fin n, Integrable (fun x : Vec n => x i * x j) μ ∧
      (∫ x, x i * x j ∂μ) = if i = j then 1 else 0 := fun i j => by
    have hi : Integrable (fun x : Vec n => x i * x j) μ := by
      refine (((hgx_sq i).add (hgx_sq j)).const_mul (1 / 2)).mono'
        ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i - x j), sq_nonneg (x i + x j)]
    have hval : (∫ x, x i * x j ∂μ) = if i = j then 1 else 0 := by
      have hcd : ContDiff ℝ 1 (fun x : Vec n => x j) := contDiff_apply ℝ (fun _ : Fin n => ℝ) j
      have hgrad : ∀ x : Vec n, gradVec (fun y : Vec n => y j) x = stdBasis j := fun x => by
        ext k
        have h1 := partialDeriv_eq_deriv_line hcd k x
        have h2 : HasDerivAt (fun t : ℝ => x j + t * stdBasis k j) (stdBasis k j) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (stdBasis k j)).const_add (x j)
        have heq : (fun t : ℝ => (x + t • stdBasis k) j) = fun t => x j + t * stdBasis k j := by ext t; simp
        rw [heq] at h1
        have hu := h1.unique h2
        change partialDeriv (fun y : Vec n => y j) k x = stdBasis j k
        rw [hu]; simp [stdBasis, Pi.single_apply, eq_comm]
      have hibp := hGauss.ibp (fun x : Vec n => x j) i hcd
        (by simpa [sq_abs] using hgx_sq j)
        (by simp_rw [hgrad]; exact integrable_const _)
      rw [hibp]
      have hpd : ∀ x : Vec n, partialDeriv (fun y : Vec n => y j) i x = if i = j then 1 else 0 := fun x => by
        have := congrFun (hgrad x) i
        simpa [gradVec, stdBasis, Pi.single_apply] using this
      simp_rw [hpd, integral_const, probReal_univ, one_smul]
    exact ⟨hi, hval⟩
  have hf_sq : ∀ i : Fin n, Integrable (fun y : Vec n => (y i) ^ 2 * f y) volume := fun i => by
    by_contra h
    have h1 := hf.cov_eq_id i i
    simp only [↓reduceIte, ← sq] at h1
    rw [integral_undef h] at h1; norm_num at h1
  have hf_ij : ∀ i j : Fin n, Integrable (fun y : Vec n => y i * y j * f y) volume := fun i j => by
    refine (((hf_sq i).add (hf_sq j)).const_mul (1 / 2)).mono'
      (((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg y)]; dsimp only [Pi.add_apply]
    have h1 : |y i * y j| ≤ (1 / 2) * ((y i) ^ 2 + (y j) ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y i - y j), sq_nonneg (y i + y j)]
    have := mul_le_mul_of_nonneg_right h1 (hf.nonneg y); linarith
  have hmeas_f : AEMeasurable (fun y : Vec n => ENNReal.ofReal (f y)) volume :=
    (ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp hV.smooth.continuous.neg).measurable)).aemeasurable
  have hTx_ij : ∀ i j : Fin n, Integrable (fun x : Vec n => T x i * T x j) μ ∧
      (∫ x, T x i * T x j ∂μ) = if i = j then 1 else 0 := fun i j => by
    have hcont : Continuous (fun y : Vec n => y i * y j) := (continuous_apply i).mul (continuous_apply j)
    have hlaw_int : Integrable (fun y : Vec n => y i * y j) (lawOfDensity f) := by
      rw [lawOfDensity, integrable_withDensity_iff_integrable_smul₀' hmeas_f (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact (hf_ij i j).congr (ae_of_all _ fun y => by
        dsimp only; rw [ENNReal.toReal_ofReal (hf.nonneg y), smul_eq_mul]; ring)
    have hpull : Integrable (fun x : Vec n => T x i * T x j) μ :=
      (integrable_map_measure hcont.aestronglyMeasurable hT.smooth.continuous.measurable.aemeasurable).mp
        (by rw [hT.pushforward]; exact hlaw_int)
    have hval : (∫ x, T x i * T x j ∂μ) = if i = j then 1 else 0 := by
      have hmap := integral_map hT.smooth.continuous.measurable.aemeasurable hcont.aestronglyMeasurable (μ := μ)
      rw [hT.pushforward, lawOfDensity, integral_withDensity_eq_integral_toReal_smul₀ hmeas_f
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hmap
      rw [← hmap]
      have hcongr : (∫ y, (ENNReal.ofReal (f y)).toReal • (y i * y j)) = ∫ y, y i * y j * f y :=
        integral_congr_ae (ae_of_all _ fun y => by dsimp only [f]; rw [ENNReal.toReal_ofReal (hf.nonneg y), smul_eq_mul]; ring)
      rw [hcongr]; exact hf.cov_eq_id i j
    exact ⟨hpull, hval⟩
  refine ⟨fun i => ⟨hgx_sq i, by simpa [sq] using (hTx_ij i i).1⟩, fun v => ?_⟩
  have hexp : ∀ w : Vec n, eucInner v w ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (w i * w j) := fun w => by
    unfold eucInner; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hgx_v_int : Integrable (fun x => eucInner v x ^ 2) μ := by
    simp_rw [hexp]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hgx_ij i j).1.const_mul (v i * v j)
  have hTx_v_int : Integrable (fun x => eucInner v (T x) ^ 2) μ := by
    simp_rw [hexp]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hTx_ij i j).1.const_mul (v i * v j)
  have hgx_v_val : (∫ x, eucInner v x ^ 2 ∂μ) = eucSqNorm v := by
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hgx_ij i j).1.const_mul (v i * v j)]
    unfold eucSqNorm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hgx_ij i j).1.const_mul (v i * v j)]
    simp_rw [integral_const_mul, (hgx_ij i _).2]
    simp [sq]
  have hTx_v_val : (∫ x, eucInner v (T x) ^ 2 ∂μ) = eucSqNorm v := by
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hTx_ij i j).1.const_mul (v i * v j)]
    unfold eucSqNorm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hTx_ij i j).1.const_mul (v i * v j)]
    simp_rw [integral_const_mul, (hTx_ij i _).2]
    simp [sq]
  exact ⟨hgx_v_int, hTx_v_int, hgx_v_val, hTx_v_val⟩

private lemma kMean_J_row
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    (hGauss : GaussianSobolevInputs) (hJ : kRegular (jacobianMat T)) (v : Vec n) :
    Integrable (fun x => ∑ j, v j * (∑ i, v i * jacobianMat T x i j)) (stdGaussianMeasure n) ∧
    (∫ x, ∑ j, v j * (∑ i, v i * jacobianMat T x i j) ∂(stdGaussianMeasure n)) ≤ eucSqNorm v := by
  letI := kGaussian_probability hf hT
  let μ := stdGaussianMeasure n
  obtain ⟨hcoord, hproj⟩ := kProjection_moments hn hV hf hT hGauss
  have hJint (i j : Fin n) : Integrable (fun x => jacobianMat T x i j) μ :=
    kIntegrable_of_square (hJ i j).1.continuous (hJ i j).2.1
  have hTcont (i : Fin n) : ContDiff ℝ 1 (fun x => T x i) :=
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp (hT.smooth.of_le (by simp))
  have hcross (i j : Fin n) : Integrable (fun x => x j * T x i) μ := by
    apply ((hcoord j).1.add (hcoord i).2).mono'
      (((continuous_apply j).mul (hTcont i).continuous).aestronglyMeasurable)
    filter_upwards with x
    dsimp only [Pi.mul_apply, Pi.add_apply]; rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (x j + T x i), sq_nonneg (x j - T x i), sq_nonneg (x j), sq_nonneg (T x i)]
  have hibp (i j : Fin n) : (∫ x, jacobianMat T x i j ∂μ) = ∫ x, x j * T x i ∂μ := by
    symm
    apply hGauss.ibp (fun x => T x i) j (hTcont i)
    · simpa only [sq_abs] using (hcoord i).2
    · exact integrable_finsetSum _ fun k _ => (hJ i k).2.1
  have hrow (j : Fin n) : Integrable (fun x => v j * (∑ i, v i * jacobianMat T x i j)) μ :=
    (integrable_finsetSum _ fun i _ => (hJint i j).const_mul (v i)).const_mul (v j)
  have hrow' (j : Fin n) : Integrable (fun x => v j * (∑ i, v i * (x j * T x i))) μ :=
    (integrable_finsetSum _ fun i _ => (hcross i j).const_mul (v i)).const_mul (v j)
  refine ⟨integrable_finsetSum _ fun j _ => hrow j, ?_⟩
  have hex : (∫ x, ∑ j, v j * (∑ i, v i * jacobianMat T x i j) ∂μ) =
      ∫ x, ∑ j, v j * (∑ i, v i * (x j * T x i)) ∂μ := by
    rw [integral_finsetSum _ (fun j _ => hrow j), integral_finsetSum _ (fun j _ => hrow' j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun i _ => (hJint i j).const_mul (v i)),
      integral_finsetSum _ (fun i _ => (hcross i j).const_mul (v i))]
    simp only [integral_const_mul, hibp]
  have he (x : Vec n) : (∑ j, v j * (∑ i, v i * (x j * T x i))) = eucInner v x * eucInner v (T x) := by
    unfold eucInner; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hci := integrable_finsetSum Finset.univ (fun j _ => hrow' j)
  obtain ⟨h₁, h₂, e₁, e₂⟩ := hproj v
  have hle (x : Vec n) : 2 * (∑ j, v j * (∑ i, v i * (x j * T x i))) ≤ eucInner v x ^ 2 + eucInner v (T x) ^ 2 := by
    rw [he]; nlinarith [sq_nonneg (eucInner v x - eucInner v (T x))]
  have hi := integral_mono (hci.const_mul 2) (h₁.add h₂) hle
  dsimp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add h₁ h₂, e₁, e₂] at hi
  change (∫ x, ∑ j, v j * (∑ i, v i * jacobianMat T x i j) ∂μ) ≤ _
  rw [hex]; linarith

private lemma kMean_J
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    (hGauss : GaussianSobolevInputs) (hJ : kRegular (jacobianMat T)) (M : KMat n) :
    Integrable (fun x => kDot M (M * jacobianMat T x)) (stdGaussianMeasure n) ∧
      (∫ x, kDot M (M * jacobianMat T x) ∂(stdGaussianMeasure n)) ≤ kDot M M := by
  have h (r : Fin n) := kMean_J_row hn hV hf hT hGauss hJ (fun i => M r i)
  simp only [kDot, Matrix.mul_apply]
  refine ⟨integrable_finsetSum _ fun r _ => (h r).1, ?_⟩
  rw [integral_finsetSum _ (fun r _ => (h r).1)]
  exact Finset.sum_le_sum fun r _ => by simpa only [eucSqNorm, pow_two] using (h r).2

private lemma kTail_bound
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    (hGauss : GaussianSobolevInputs) :
    (1 / (n : ℝ)) * (∫ x,
      (kSpec hT (fun y => if 8 < y then y ^ 4 else 0) x).trace ∂(stdGaussianMeasure n)) ≤
      504 * matL2Sq (fun x => jacobianMat T x - J0Mat n x) := by
  letI := kGaussian_probability hf hT
  let μ := stdGaussianMeasure n
  let Y := kSpec hT kTailPsi
  let M := kMean Y
  let R := fun x => kDot (jacobianMat T x - J0Mat n x) (jacobianMat T x - J0Mat n x)
  let W := fun x => kDot (Y x - M) (Y x - M)
  let B := fun x => kDot M (M * jacobianMat T x)
  let H := fun x => (kSpec hT kTailF x).trace
  let L := fun x => (kSpec hT (fun y => if 8 < y then y ^ 4 else 0) x).trace
  have hY : kRegular Y := (kSpectral_derivative hn hV hf hT kTailPsi kTailPsi_c1.contDiffOn).1
  have hF : kRegular (kSpec hT kTailF) := (kSpectral_derivative hn hV hf hT kTailF kTailF_c1.contDiffOn).1
  have hJ : kRegular (jacobianMat T) := by
    have h := (kSpectral_derivative hn hV hf hT (fun y => y) contDiffOn_id).1
    have he : kSpec hT (fun y => y) = jacobianMat T := funext fun x => kSym_id _ _
    rwa [he] at h
  have hiR : Integrable R μ := kResidual_integrable hJ
  have hiW : Integrable W μ := kVariance_integrable hY M
  have hiH : Integrable H μ := kRegular_trace hF
  obtain ⟨hiB, hB⟩ := kMean_J hn hV hf hT hGauss hJ M
  have hP : 2 * (∫ x, W x ∂μ) ≤ ∫ x, H x ∂μ :=
    (kEven_poincare hGauss hY (kSpec_even hT kTailPsi)).trans (kTail_energy hn hV hf hT)
  have hpoint (x : Vec n) : L x + 21 * H x + 42 * kDot M M ≤ 42 * W x + 504 * R x + 42 * B x :=
    kMatrix_combined (jacobianMat T x) (hT.jac_bounds x).1 (kLambda_pos hT x) x M
  have hR₀ : 0 ≤ ∫ x, R x ∂μ :=
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hmain : (∫ x, L x ∂μ) ≤ 504 * ∫ x, R x ∂μ := by
    by_cases hiL : Integrable L μ
    · have hiC : Integrable (fun _ : Vec n => 42 * kDot M M) μ := integrable_const _
      have hL1 : Integrable (fun x => L x + 21 * H x) μ := hiL.add (hiH.const_mul 21)
      have hleft : Integrable (fun x => (L x + 21 * H x) + 42 * kDot M M) μ := hL1.add hiC
      have hR1 : Integrable (fun x => 42 * W x + 504 * R x) μ := (hiW.const_mul 42).add (hiR.const_mul 504)
      have hright : Integrable (fun x => (42 * W x + 504 * R x) + 42 * B x) μ := hR1.add (hiB.const_mul 42)
      have h := integral_mono hleft hright hpoint
      rw [integral_add hL1 hiC, integral_add hiL (hiH.const_mul 21),
        integral_add hR1 (hiB.const_mul 42), integral_add (hiW.const_mul 42) (hiR.const_mul 504),
        integral_const_mul, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_const_mul, integral_const_mul] at h
      change (∫ x, B x ∂μ) ≤ kDot M M at hB
      linarith
    · rw [integral_undef hiL]; exact mul_nonneg (by norm_num) hR₀
  have he : matL2Sq (fun x => jacobianMat T x - J0Mat n x) = (1 / (n : ℝ)) * ∫ x, R x ∂μ := by
    simp only [matL2Sq, R, kDot, pow_two, μ]
  rw [he]; change (1 / (n : ℝ)) * (∫ x, L x ∂μ) ≤ _
  calc _ ≤ (1 / (n : ℝ)) * (504 * ∫ x, R x ∂μ) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring

/-- **Lemma 7.1 (`lem:kinetic`, Section 7.1):**
For the Gaussian optimal transport `T` with Jacobian `J = DT` and `κ = ‖J - J₀‖₂²`:
(1) `‖∇S‖₂² ≤ 1` and `3 ‖∇J‖₂² ≤ ‖J‖₂²` (eq. (7.2)),
(2) `(1/n) E[tr(J⁴ 1_{J > 8})] ≤ C κ` (eq. (7.3)). -/
theorem lemma_7_1
    (hGauss : GaussianSobolevInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (V : Vec n → ℝ) (α α' : ℝ),
        SmoothStrongPotential V α α' →
        EvenIsotropicLogConcave (fun x => Real.exp (-V x)) →
        ∀ (T : Vec n → Vec n) (c_min c_max : ℝ) (hT : KippMilmanTransport V T c_min c_max),
          let J := jacobianMat T
          let hJ := fun x => (hT.jac_bounds x).1
          let S := SMat J hJ
          let κ := matL2Sq (fun x => J x - J0Mat n x)
          matGradL2Sq S ≤ 1 ∧
          3 * matGradL2Sq J ≤ matL2Sq J ∧
          (1 / (n : ℝ)) * ∫ x,
            (symMatFun (J x) (hJ x) (fun y => if 8 < y then y ^ 4 else 0)).trace
            ∂(stdGaussianMeasure n) ≤ C * κ := by
  refine ⟨504, by norm_num, fun n hn V α α' hV hf T c_min c_max hT => ?_⟩
  exact ⟨kLog_energy hn hV hf hT, kJac_energy hn hV hf hT, kTail_bound hn hV hf hT hGauss⟩

end EntropyNearCube.Proofs
