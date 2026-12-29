-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Defs
public import EntropyNearCube.Inputs
public import EntropyNearCube.Proofs.Common
public import EntropyNearCube.Proofs.Optimality
public import EntropyNearCube.Proofs.EntropyUpper
public import EntropyNearCube.Proofs.SectionTransport
public import EntropyNearCube.Proofs.GaussianGap
public import EntropyNearCube.Proofs.Kinetic
public import EntropyNearCube.Proofs.TwoTests

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff BigOperators

namespace EntropyNearCube.Proofs

set_option maxHeartbeats 1600000

private def sfMean {n : ℕ} (A : Vec n → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x, A x i j ∂(stdGaussianMeasure n)

private def sfMeanSq {n : ℕ} (A : Vec n → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, (sfMean A i j) ^ 2

private def sfD {n : ℕ} (S : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ x, (S x).IsHermitian) (x : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  symMatFun (S x) (hS x) PFun -
    Matrix.diagonal (fun i => PFun ((x i) ^ 2 / 2))

private def sfZ {n : ℕ} (S : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ x, (S x).IsHermitian) (a : ℝ) (x : Vec n) :
    Matrix (Fin n) (Fin n) ℝ :=
  symMatFun (S x) (hS x) (fun s => max (s - 2 * a) 0)

private def sfVar {n : ℕ} (S : Vec n → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  matL2Sq (fun x => S x - QMat n x - sfMean (fun y => S y - QMat n y))

private def sfTail {n : ℕ} (J : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hJ : ∀ x, (J x).IsHermitian) : ℝ :=
  (1 / (n : ℝ)) * ∫ x,
    (symMatFun (J x) (hJ x) (fun y => if 8 < y then y ^ 4 else 0)).trace
    ∂(stdGaussianMeasure n)

private def sfQ {n : ℕ} (f : Vec n → ℝ) : ℝ :=
  w2Sq (lawOfDensity f) (uniformCubeMeasure n) / (n : ℝ)

private lemma sf_mat_nonneg {n : ℕ} (A : Vec n → Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matL2Sq A := by
  unfold matL2Sq
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro x
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _

private lemma sf_grad_nonneg {n : ℕ} (A : Vec n → Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matGradL2Sq A := by
  unfold matGradL2Sq
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro x
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => sq_nonneg _

private lemma sf_var_nonneg {n : ℕ} (S : Vec n → Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ sfVar S := by
  unfold sfVar
  exact sf_mat_nonneg _

private lemma sf_sum_integral {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} (g : ι → X → ℝ) (hg : ∀ i, Integrable (g i) μ) :
    Integrable (fun x => ∑ i, g i x) μ ∧
      (∫ x, ∑ i, g i x ∂μ) = ∑ i, ∫ x, g i x ∂μ := by
  classical
  suffices ∀ s : Finset ι, Integrable (fun x => ∑ i ∈ s, g i x) μ ∧
      (∫ x, ∑ i ∈ s, g i x ∂μ) = ∑ i ∈ s, ∫ x, g i x ∂μ from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hg i).add ih.1, ?_⟩
    rw [integral_add (hg i) ih.1, ih.2]

private lemma sf_double_integral {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} (g : ι → ι → X → ℝ) (hg : ∀ i j, Integrable (g i j) μ) :
    Integrable (fun x => ∑ i, ∑ j, g i j x) μ ∧
      (∫ x, ∑ i, ∑ j, g i j x ∂μ) = ∑ i, ∑ j, ∫ x, g i j x ∂μ := by
  have h := sf_sum_integral (μ := μ) (fun i x => ∑ j, g i j x)
    (fun i => (sf_sum_integral (g i) (hg i)).1)
  refine ⟨h.1, h.2.trans ?_⟩
  exact Finset.sum_congr rfl fun i _ => (sf_sum_integral (g i) (hg i)).2

private lemma sf_sq_bound {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    x ≤ y := by
  by_contra! hxy
  have hp : 0 < (x - y) * (x + y) :=
    mul_pos (sub_pos.mpr hxy) (by linarith)
  nlinarith

private lemma sf_young {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : z ^ 2 ≤ x * y) : 2 * z ≤ x + y := by
  apply sf_sq_bound (add_nonneg hx hy)
  nlinarith [sq_nonneg (x - y)]

private lemma sf_direction_sum {n : ℕ} (p m v b : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i) (hb : ∀ i, 0 ≤ b i)
    (hm : ∀ i, m i ≤ 3 * p i ∨
      (0 < m i ∧ 1 / 2 ≤ (2 * Real.sqrt (v i) / m i) * Real.sqrt (b i))) :
    (∑ i, m i) ≤ 3 * (∑ i, p i) +
      4 * Real.sqrt (∑ i, v i) * Real.sqrt (∑ i, b i) := by
  have hpoint : ∀ i, m i ≤ 3 * p i + 4 * (Real.sqrt (v i) * Real.sqrt (b i)) := by
    intro i
    rcases hm i with h | ⟨hmi, h⟩
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    · rw [div_mul_eq_mul_div] at h
      have h' := (le_div_iff₀ hmi).mp h
      nlinarith [hp i]
  have hcs :
      (∑ i, Real.sqrt (v i) * Real.sqrt (b i)) ≤
        Real.sqrt (∑ i, v i) * Real.sqrt (∑ i, b i) := by
    have hv' : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => hv i
    have hb' : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => hb i
    apply sf_sq_bound (by positivity)
    rw [mul_pow, Real.sq_sqrt hv', Real.sq_sqrt hb']
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (v i)) (fun i => Real.sqrt (b i))
    have hv2 : ∀ i, Real.sqrt (v i) ^ 2 = v i := fun i => Real.sq_sqrt (hv i)
    have hb2 : ∀ i, Real.sqrt (b i) ^ 2 = b i := fun i => Real.sq_sqrt (hb i)
    simpa only [hv2, hb2] using h
  calc
    (∑ i, m i) ≤ ∑ i, (3 * p i + 4 * (Real.sqrt (v i) * Real.sqrt (b i))) :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = 3 * (∑ i, p i) + 4 * (∑ i, Real.sqrt (v i) * Real.sqrt (b i)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by linarith

private def sfRegular {n : ℕ} (D : Vec n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, ContDiff ℝ 1 (fun x => D x i j) ∧
    (∀ x, D (-x) i j = D x i j) ∧
    Integrable (fun x => D x i j) (stdGaussianMeasure n) ∧
    Integrable (fun x => (D x i j) ^ 2) (stdGaussianMeasure n) ∧
    Integrable (fun x => eucSqNorm (gradVec (fun y => D y i j) x))
      (stdGaussianMeasure n)

private lemma sf_even_scalar (hGauss : GaussianSobolevInputs)
    {n : ℕ} [IsProbabilityMeasure (stdGaussianMeasure n)] (g : Vec n → ℝ)
    (hc : ContDiff ℝ 1 g) (he : ∀ x, g (-x) = g x)
    (hi : Integrable g (stdGaussianMeasure n))
    (h2 : Integrable (fun x => (g x) ^ 2) (stdGaussianMeasure n))
    (hg : Integrable (fun x => eucSqNorm (gradVec g x)) (stdGaussianMeasure n)) :
    2 * ((∫ x, (g x) ^ 2 ∂(stdGaussianMeasure n)) -
      (∫ x, g x ∂(stdGaussianMeasure n)) ^ 2) ≤
      ∫ x, eucSqNorm (gradVec g x) ∂(stdGaussianMeasure n) := by
  let m := ∫ x, g x ∂(stdGaussianMeasure n)
  have h := hGauss.even_poincare g hc he h2 hg
  have heq : (fun x => (g x - m) ^ 2) =
      (fun x => (g x) ^ 2 - (2 * m) * g x + m ^ 2) := by
    funext x
    ring
  change (∫ x, (g x - m) ^ 2 ∂(stdGaussianMeasure n)) ≤ _ at h
  have hconst : (∫ _x : Vec n, m ^ 2 ∂(stdGaussianMeasure n)) = m ^ 2 := by
    simp
  have hm : Integrable (fun x => 2 * m * g x) (stdGaussianMeasure n) :=
    hi.const_mul (2 * m)
  have hsub : Integrable (fun x => (g x) ^ 2 - 2 * m * g x)
      (stdGaussianMeasure n) := h2.sub hm
  rw [heq, integral_add hsub (integrable_const (m ^ 2)),
    integral_sub h2 hm, integral_const_mul, hconst] at h
  change 2 * ((∫ x, (g x) ^ 2 ∂(stdGaussianMeasure n)) - m ^ 2) ≤ _
  unfold m at *
  linarith

private lemma sf_even_matrix (hGauss : GaussianSobolevInputs)
    {n : ℕ} [IsProbabilityMeasure (stdGaussianMeasure n)]
    (D : Vec n → Matrix (Fin n) (Fin n) ℝ) (hD : sfRegular D) :
    2 * (matL2Sq D - sfMeanSq D) ≤ matGradL2Sq D := by
  have h1 := sf_double_integral (μ := stdGaussianMeasure n)
    (fun i j x => (D x i j) ^ 2) (fun i j => (hD i j).2.2.2.1)
  have h2 := sf_double_integral (μ := stdGaussianMeasure n)
    (fun i j x => ∑ k : Fin n, (matPartialDeriv D k x i j) ^ 2)
    (fun i j => (hD i j).2.2.2.2)
  have hs :
      (∑ i : Fin n, ∑ j : Fin n,
        2 * ((∫ x, (D x i j) ^ 2 ∂(stdGaussianMeasure n)) -
          (sfMean D i j) ^ 2)) ≤
      ∑ i : Fin n, ∑ j : Fin n, ∫ x,
        ∑ k : Fin n, (matPartialDeriv D k x i j) ^ 2 ∂(stdGaussianMeasure n) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    obtain ⟨hc, he, hi, hi2, hg⟩ := hD i j
    exact sf_even_scalar hGauss (fun x => D x i j) hc he hi hi2 hg
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib] at hs
  unfold matL2Sq sfMeanSq matGradL2Sq
  rw [h1.2, h2.2]
  have h := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / (n : ℝ))
  linarith

private def sfPair {n : ℕ} (D : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (W : Vec n → Vec n) : ℝ :=
  (1 / (n : ℝ)) * |∫ x, ∑ i : Fin n, ∑ j : Fin n,
    D x i j * partialDeriv (fun y => W y i) j x ∂(stdGaussianMeasure n)|

private def sfWSq {n : ℕ} (W : Vec n → Vec n) : ℝ :=
  (∫ x, eucSqNorm (W x) ∂(stdGaussianMeasure n)) / (n : ℝ)

private lemma sf_pairing (hGauss : GaussianSobolevInputs)
    {n : ℕ} (D : Vec n → Matrix (Fin n) (Fin n) ℝ) (W : Vec n → Vec n)
    (hD : sfRegular D) (hW : ContDiff ℝ 1 W)
    (hi : Integrable (fun x => eucSqNorm (W x)) (stdGaussianMeasure n))
    (hg : Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n,
      (partialDeriv (fun y => W y i) j x) ^ 2) (stdGaussianMeasure n)) :
    sfPair D W ≤ Real.sqrt (matL2Sq D + matGradL2Sq D) * Real.sqrt (sfWSq W) := by
  have h1 := sf_double_integral (μ := stdGaussianMeasure n)
    (fun i j x => (D x i j) ^ 2) (fun i j => (hD i j).2.2.2.1)
  have h2 := sf_double_integral (μ := stdGaussianMeasure n)
    (fun i j x => ∑ k : Fin n, (matPartialDeriv D k x i j) ^ 2)
    (fun i j => (hD i j).2.2.2.2)
  have h := hGauss.divergence_pairing D W (fun i j => (hD i j).1)
    hW h1.1 h2.1 hi hg
  have hn : 0 ≤ 1 / (n : ℝ) := by positivity
  unfold sfPair matL2Sq matGradL2Sq sfWSq
  refine (mul_le_mul_of_nonneg_left h hn).trans ?_
  rw [← mul_add]
  rw [show (∫ x, eucSqNorm (W x) ∂(stdGaussianMeasure n)) / (n : ℝ) =
    (1 / (n : ℝ)) * (∫ x, eucSqNorm (W x) ∂(stdGaussianMeasure n)) by ring]
  rw [Real.sqrt_mul hn, Real.sqrt_mul hn]
  apply le_of_eq
  rw [mul_mul_mul_comm (Real.sqrt (1 / (n : ℝ))) _
    (Real.sqrt (1 / (n : ℝ))) _, ← pow_two, Real.sq_sqrt hn]

private lemma sf_c0_pos : 0 < c0Const := by
  unfold c0Const
  positivity

private lemma sf_j_pos (s : ℝ) : 0 < jFun s :=
  mul_pos sf_c0_pos (Real.exp_pos _)

private lemma sf_j_antitone : Antitone jFun := by
  intro s u h
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg h)) sf_c0_pos.le

private lemma sf_j_deriv (s : ℝ) : HasDerivAt jFun (-jFun s) s := by
  have h := ((hasDerivAt_id' s).neg.exp).const_mul c0Const
  simp only [mul_neg, neg_mul, mul_one, one_mul] at h
  exact h

private lemma sf_p_diff : Differentiable ℝ PFun := by
  obtain ⟨_, _, hi, _⟩ := section_9_scalar_identities
  intro s
  obtain ⟨_, _, _, _, hM, hp, _⟩ := hi s
  by_contra h
  rw [deriv_zero_of_not_differentiableAt h] at hp
  exact (Real.sqrt_pos.mpr hM).ne hp

private lemma sf_p_slope (s : ℝ) :
    0 < tFun s ∧ jFun (max s 0) ≤ tFun s ∧
      kFun s ≤ tFun s ∧ tFun s ≤ 4 * deriv PFun s := by
  let f : ℝ → ℝ := fun v => Real.exp (-s * v ^ 2)
  let g : ℝ → ℝ := fun v => f v / (1 + v ^ 2)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by
    unfold g
    exact hf.div (by fun_prop) (fun v => by positivity)
  have hfi := hf.intervalIntegrable (μ := volume) 0 1
  have hgi := hg.intervalIntegrable (μ := volume) 0 1
  have hj : jFun (max s 0) ≤ tFun s := by
    unfold jFun tFun
    apply mul_le_mul_of_nonneg_left _ sf_c0_pos.le
    calc
      _ = ∫ _v in (0 : ℝ)..1, Real.exp (-max s 0) := by simp
      _ ≤ ∫ v in (0 : ℝ)..1, f v := by
        apply intervalIntegral.integral_mono_on zero_le_one
          (continuous_const.intervalIntegrable 0 1) hfi
        intro v hv
        unfold f
        apply Real.exp_le_exp.mpr
        have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
        rcases le_total 0 s with hs | hs
        · rw [max_eq_left hs]
          nlinarith [mul_le_mul_of_nonneg_left hv2 hs]
        · rw [max_eq_right hs]
          rw [neg_zero]
          exact mul_nonneg (neg_nonneg.mpr hs) (sq_nonneg v)
  have ht : 0 < tFun s := (sf_j_pos _).trans_le hj
  have hk : kFun s ≤ tFun s := by
    change c0Const * (∫ v in (0 : ℝ)..1, g v) ≤
      c0Const * (∫ v in (0 : ℝ)..1, f v)
    apply mul_le_mul_of_nonneg_left _ sf_c0_pos.le
    apply intervalIntegral.integral_mono_on zero_le_one hgi hfi
    intro v _
    unfold g
    apply (div_le_iff₀ (by positivity : 0 < 1 + v ^ 2)).mpr
    have hfv : 0 ≤ f v := (Real.exp_pos _).le
    nlinarith [mul_nonneg hfv (sq_nonneg v)]
  have htk : tFun s ≤ 2 * kFun s := by
    change c0Const * (∫ v in (0 : ℝ)..1, f v) ≤
      2 * (c0Const * (∫ v in (0 : ℝ)..1, g v))
    rw [mul_left_comm (2 : ℝ) c0Const]
    apply mul_le_mul_of_nonneg_left _ sf_c0_pos.le
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one hfi
      ((continuous_const.mul hg).intervalIntegrable 0 1)
    intro v hv
    change f v ≤ 2 * (f v / (1 + v ^ 2))
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < 1 + v ^ 2)).mpr
    have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
    have hfv : 0 ≤ f v := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left hv2 hfv]
  refine ⟨ht, hj, hk, ?_⟩
  obtain ⟨_, _, hi, _⟩ := section_9_scalar_identities
  obtain ⟨_, _, _, _, hM, hp, _⟩ := hi s
  have hk0 : 0 ≤ kFun s := by linarith
  have hk2 : kFun s ^ 2 ≤ 3 * MFun s := by
    unfold MFun
    nlinarith [mul_le_mul_of_nonneg_left hk hk0]
  have ht2 := pow_le_pow_left₀ ht.le htk 2
  rw [hp]
  apply sf_sq_bound (by positivity)
  rw [mul_pow, Real.sq_sqrt hM.le]
  nlinarith

private lemma sf_increasing {g d : ℝ → ℝ}
    (hg : ∀ z, HasDerivAt g (d z) z) {x y : ℝ}
    (hxy : x ≤ y) (hd : ∀ z ∈ Ioo x y, 0 ≤ d z) :
    g x ≤ g y := by
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  have hdiff : Differentiable ℝ g := fun z => (hg z).differentiableAt
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope g h
    hdiff.continuous.continuousOn hdiff.differentiableOn
  have h₀ := hd z hz
  rw [← (hg z).deriv, he] at h₀
  have h₁ := (le_div_iff₀ (sub_pos.mpr h)).mp h₀
  linarith

private lemma sf_p_mono : Monotone PFun := by
  intro x y hxy
  apply sf_increasing (g := PFun) (d := deriv PFun)
    (fun z => (sf_p_diff z).hasDerivAt) hxy
  intro z _
  obtain ⟨ht, _, _, hp⟩ := sf_p_slope z
  linarith

private lemma sf_p_lower {a s : ℝ} (ha : 1 ≤ a) (hs : s ≤ 2 * a) :
    1 ≤ 8 * Real.sqrt a * deriv PFun s := by
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨_, _, hi, _⟩ := section_9_scalar_identities
  obtain ⟨ht, hj, hk, hp⟩ := sf_p_slope s
  have hcal : 3 ≤ 6 * a * tFun s ^ 2 := by
    rcases le_total 0 s with h | h
    · rw [max_eq_left h] at hj
      have he := (hi s).2.2.1
      have h₁ := mul_le_mul_of_nonneg_left hk (sf_j_pos s).le
      have h₂ := mul_le_mul_of_nonneg_right hj ht.le
      have h₃ := mul_le_mul_of_nonneg_right hs (sq_nonneg (tFun s))
      have h₄ := mul_le_mul_of_nonneg_right ha (sq_nonneg (tFun s))
      linarith only [he, h₁, h₂, h₃, h₄]
    · rw [max_eq_right h] at hj
      have he := (hi 0).2.2.1
      have hk₀ := (sf_p_slope 0).2.2.1
      have ht₀ : tFun 0 = c0Const := by simp [tFun]
      have hj₀ : jFun 0 = c0Const := by simp [jFun]
      rw [ht₀] at hk₀
      rw [hj₀] at he hj
      have h₁ := mul_le_mul_of_nonneg_left hk₀ sf_c0_pos.le
      have h₂ := pow_le_pow_left₀ sf_c0_pos.le hj 2
      have h₃ := mul_le_mul_of_nonneg_right ha (sq_nonneg (tFun s))
      linarith only [he, h₁, h₂, h₃, sq_nonneg (tFun s)]
  have h₁ : 1 ≤ 2 * Real.sqrt a * tFun s := by
    apply sf_sq_bound (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt ha0]
    nlinarith
  have h₂ := mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg a)
  linarith

private lemma sf_clip_comparison {a : ℝ} (ha : 1 ≤ a) (s u : ℝ) :
    (min s (2 * a) - min u (2 * a)) ^ 2 ≤
      (64 * a) * (PFun s - PFun u) ^ 2 := by
  have ha0 : 0 ≤ a := by linarith
  let L := 8 * Real.sqrt a
  have hL : 0 ≤ L := by unfold L; positivity
  let g := fun z => L * PFun z - z
  have hg : ∀ z, HasDerivAt g (L * deriv PFun z - 1) z := by
    intro z
    exact ((sf_p_diff z).hasDerivAt.const_mul L).sub (hasDerivAt_id' z)
  have horder : ∀ x y : ℝ, x ≤ y →
      (min y (2 * a) - min x (2 * a)) ^ 2 ≤
        (64 * a) * (PFun y - PFun x) ^ 2 := by
    intro x y hxy
    by_cases hx : x ≤ 2 * a
    · rw [min_eq_left hx]
      have hxm := le_min hxy hx
      have hm : g x ≤ g (min y (2 * a)) := by
        apply sf_increasing (d := fun z => L * deriv PFun z - 1) hg hxm
        intro z hz
        exact sub_nonneg.mpr (sf_p_lower ha (hz.2.le.trans (min_le_right _ _)))
      have hp := mul_le_mul_of_nonneg_left
        (sf_p_mono (min_le_left y (2 * a))) hL
      have hle : min y (2 * a) - x ≤ L * (PFun y - PFun x) := by
        unfold g at hm
        linarith only [hm, hp]
      have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hxm) hle 2
      have he : L ^ 2 = 64 * a := by
        unfold L
        rw [mul_pow, Real.sq_sqrt ha0]
        ring
      rw [mul_pow, he] at hsq
      exact hsq
    · have hx' := le_of_not_ge hx
      rw [min_eq_right hx', min_eq_right (hx'.trans hxy), sub_self, zero_pow (by decide)]
      positivity
  rcases le_total u s with h | h
  · exact horder u s h
  · nlinarith only [horder s u h]

private lemma sf_j_slope {K s : ℝ} (hK : 0 < K) (hs : jFun s ≤ K) :
    jFun s ≤ 4 * (1 + K / c0Const) * deriv PFun s := by
  obtain ⟨ht, hj, _, hp⟩ := sf_p_slope s
  have hc := sf_c0_pos
  have hr : 0 ≤ K / c0Const := by positivity
  have h₁ : jFun s ≤ (1 + K / c0Const) * tFun s := by
    rcases le_total 0 s with h | h
    · rw [max_eq_left h] at hj
      exact hj.trans (le_mul_of_one_le_left ht.le (by linarith))
    · rw [max_eq_right h, jFun, neg_zero, Real.exp_zero, mul_one] at hj
      have hm := mul_le_mul_of_nonneg_left hj hr
      rw [div_mul_cancel₀ K hc.ne'] at hm
      linarith
  have h₂ := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 1 + K / c0Const by positivity)
  linarith

private lemma sf_cost_comparison (B : ℝ) (hB : 0 < B) :
    ∃ L : ℝ, 0 < L ∧ ∀ s u : ℝ, 0 ≤ u →
      (jFun s - jFun u) ^ 2 ≤
        L * ((PFun s - PFun u) * (jFun u - jFun s)) +
        (1 / (2 * B)) * (if 8 < jFun s then jFun s ^ 4 else 0) := by
  let K := 8 + c0Const + 2 * B
  have hc := sf_c0_pos
  have hK : 0 < K := by unfold K; positivity
  let L := 4 * (1 + K / c0Const)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L, hL, ?_⟩
  let g := fun z => L * PFun z + jFun z
  have hg : ∀ z, HasDerivAt g (L * deriv PFun z + -jFun z) z := by
    intro z
    exact ((sf_p_diff z).hasDerivAt.const_mul L).add (sf_j_deriv z)
  have horder : ∀ x y : ℝ, x ≤ y → jFun x ≤ K →
      (jFun x - jFun y) ^ 2 ≤
        L * ((PFun y - PFun x) * (jFun x - jFun y)) := by
    intro x y hxy hx
    have hm : g x ≤ g y := by
      apply sf_increasing (d := fun z => L * deriv PFun z + -jFun z) hg hxy
      intro z hz
      have hz' := (sf_j_antitone hz.1.le).trans hx
      have hsl : jFun z ≤ L * deriv PFun z := sf_j_slope hK hz'
      linarith
    have hle : jFun x - jFun y ≤ L * (PFun y - PFun x) := by
      unfold g at hm
      linarith
    have h₁ := mul_le_mul_of_nonneg_right hle
      (sub_nonneg.mpr (sf_j_antitone hxy))
    nlinarith only [h₁]
  intro s u hu
  have huK : jFun u ≤ K := by
    have h := sf_j_antitone hu
    rw [show jFun 0 = c0Const by simp [jFun]] at h
    unfold K
    linarith
  by_cases hs : jFun s ≤ K
  · have htail : 0 ≤ (1 / (2 * B)) *
        (if 8 < jFun s then jFun s ^ 4 else 0) := by
      split_ifs <;> positivity
    refine le_trans ?_ (le_add_of_nonneg_right htail)
    rcases le_total s u with h | h
    · nlinarith only [horder s u h hs]
    · nlinarith only [horder u s h huK]
  · have hsK : K < jFun s := lt_of_not_ge hs
    have hs8 : 8 < jFun s := by unfold K at hsK; linarith
    have hsu : s ≤ u := by
      by_contra h
      have hh := sf_j_antitone (le_of_not_ge h)
      linarith
    have hcost : 0 ≤ L * ((PFun s - PFun u) * (jFun u - jFun s)) :=
      mul_nonneg hL.le (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (sf_p_mono hsu)) (sub_nonpos.mpr (sf_j_antitone hsu)))
    refine le_trans ?_ (le_add_of_nonneg_left hcost)
    rw [if_pos hs8, one_div, ← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity : 0 < 2 * B)).mpr
    have hdiff : (jFun s - jFun u) ^ 2 ≤ jFun s ^ 2 := by
      apply pow_le_pow_left₀ (sub_nonneg.mpr (sf_j_antitone hsu))
      exact sub_le_self _ (sf_j_pos u).le
    have hbig : 2 * B ≤ jFun s ^ 2 := by
      unfold K at hsK
      nlinarith [sq_nonneg (jFun s - 1)]
    calc
      _ ≤ jFun s ^ 2 * jFun s ^ 2 :=
        mul_le_mul hdiff hbig (by positivity) (sq_nonneg _)
      _ = _ := by ring

private def sfMix {n : ℕ} (S : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ x, (S x).IsHermitian) (g : ℝ → ℝ → ℝ) (x : Vec n) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
    ((hS x).eigenvectorUnitary.val i j) ^ 2 *
      g ((hS x).eigenvalues j) ((x i) ^ 2 / 2)

private def sfRep {n : ℕ} (S : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ x, (S x).IsHermitian) (g : ℝ → ℝ → ℝ) (r : ℝ) : Prop :=
  Integrable (sfMix S hS g) (stdGaussianMeasure n) ∧
    (∫ x, sfMix S hS g x ∂(stdGaussianMeasure n)) = r

private lemma sf_rep_scale {n : ℕ} {S : Vec n → Matrix (Fin n) (Fin n) ℝ}
    {hS : ∀ x, (S x).IsHermitian} {g : ℝ → ℝ → ℝ} {r : ℝ}
    (h : sfRep S hS g r) (c : ℝ) :
    sfRep S hS (fun s u => c * g s u) (c * r) := by
  have he : sfMix S hS (fun s u => c * g s u) =
      fun x => c * sfMix S hS g x := by
    funext x
    simp only [sfMix, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold sfRep
  rw [he]
  refine ⟨h.1.const_mul c, ?_⟩
  rw [integral_const_mul, h.2]

private lemma sf_rep_add {n : ℕ} {S : Vec n → Matrix (Fin n) (Fin n) ℝ}
    {hS : ∀ x, (S x).IsHermitian} {g f : ℝ → ℝ → ℝ} {r t : ℝ}
    (hg : sfRep S hS g r) (hf : sfRep S hS f t) :
    sfRep S hS (fun s u => g s u + f s u) (r + t) := by
  have he : sfMix S hS (fun s u => g s u + f s u) =
      fun x => sfMix S hS g x + sfMix S hS f x := by
    funext x
    simp only [sfMix, mul_add, Finset.sum_add_distrib]
  unfold sfRep
  rw [he]
  refine ⟨hg.1.add hf.1, ?_⟩
  rw [integral_add hg.1 hf.1, hg.2, hf.2]

private lemma sf_rep_le {n : ℕ} {S : Vec n → Matrix (Fin n) (Fin n) ℝ}
    {hS : ∀ x, (S x).IsHermitian} {g f : ℝ → ℝ → ℝ} {r t : ℝ}
    (hg : sfRep S hS g r) (hf : sfRep S hS f t)
    (hle : ∀ s u : ℝ, 0 ≤ u → g s u ≤ f s u) :
    r ≤ t := by
  rw [← hg.2, ← hf.2]
  apply integral_mono hg.1 hf.1
  intro x
  unfold sfMix
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hle _ _ (by positivity)) (sq_nonneg _)

private lemma sf_orthogonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    let U := hA.eigenvectorUnitary.val
    U.transpose * U = 1 ∧ U * U.transpose = 1 := by
  let U := hA.eigenvectorUnitary.val
  have hu : star U * U = 1 ∧ U * star U = 1 :=
    hA.eigenvectorUnitary.property
  have he : star U = U.transpose := by
    ext i j
    simp [Matrix.star_eq_conjTranspose]
  rw [he] at hu
  exact hu

private lemma sf_spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    symMatFun A hA (fun t => t) = A := by
  exact hA.spectral_theorem.symm

private lemma sf_sym_comp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (f g : ℝ → ℝ)
    (hB : (symMatFun A hA f).IsHermitian) :
    symMatFun (symMatFun A hA f) hB g =
      symMatFun A hA (fun t => g (f t)) := by
  let U := hA.eigenvectorUnitary.val
  let V := hB.eigenvectorUnitary.val
  let a := fun i => f (hA.eigenvalues i)
  let b := hB.eigenvalues
  let M := U.transpose * V
  have hu₁ : U.transpose * U = 1 := (sf_orthogonal hA).1
  have hu₂ : U * U.transpose = 1 := (sf_orthogonal hA).2
  have hv₁ : V.transpose * V = 1 := (sf_orthogonal hB).1
  have hv₂ : V * V.transpose = 1 := (sf_orthogonal hB).2
  have he : U * Matrix.diagonal a * U.transpose =
      V * Matrix.diagonal b * V.transpose := (sf_spectral hB).symm
  have hm : Matrix.diagonal a * M = M * Matrix.diagonal b := by
    have h := congrArg
      (fun C : Matrix (Fin n) (Fin n) ℝ => U.transpose * C * V) he
    simp only [← Matrix.mul_assoc, hu₁, Matrix.one_mul] at h
    rw [Matrix.mul_assoc (Matrix.diagonal a) U.transpose V,
      Matrix.mul_assoc (U.transpose * V * Matrix.diagonal b) V.transpose V,
      hv₁, Matrix.mul_one] at h
    exact h
  have hg : Matrix.diagonal (fun i => g (a i)) * M =
      M * Matrix.diagonal (fun i => g (b i)) := by
    ext i j
    have hij := congrArg (fun C : Matrix (Fin n) (Fin n) ℝ => C i j) hm
    change (Matrix.diagonal a * M) i j = (M * Matrix.diagonal b) i j at hij
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hz : M i j = 0
    · simp [hz]
    have hab : a i = b j := mul_right_cancel₀ hz (hij.trans (mul_comm _ _))
    rw [hab, mul_comm]
  have hum : U * M = V := by
    unfold M
    rw [← Matrix.mul_assoc, hu₂, Matrix.one_mul]
  have hmv : M * V.transpose = U.transpose := by
    unfold M
    rw [Matrix.mul_assoc, hv₂, Matrix.mul_one]
  change V * Matrix.diagonal (fun i => g (b i)) * V.transpose =
    U * Matrix.diagonal (fun i => g (a i)) * U.transpose
  calc
    _ = U * (M * Matrix.diagonal (fun i => g (b i))) * V.transpose := by
      rw [← Matrix.mul_assoc U M, hum]
    _ = _ := by
      rw [← hg, ← Matrix.mul_assoc U (Matrix.diagonal (fun i => g (a i))),
        Matrix.mul_assoc (U * Matrix.diagonal (fun i => g (a i))) M, hmv]

private lemma sf_eigen_lower {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {c : ℝ}
    (h : matLE (c • (1 : Matrix (Fin n) (Fin n) ℝ)) A) (i : Fin n) :
    c ≤ hA.eigenvalues i := by
  let U := hA.eigenvectorUnitary.val
  have hu : U.transpose * U = 1 := (sf_orthogonal hA).1
  have hq : ∀ C : Matrix (Fin n) (Fin n) ℝ,
      (U.transpose * C * U) i i =
        ∑ j, ∑ k, U j i * C j k * U k i := by
    intro C
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hd : U.transpose * A * U = Matrix.diagonal hA.eigenvalues := by
    calc
      _ = U.transpose * (U * Matrix.diagonal hA.eigenvalues * U.transpose) * U :=
        congrArg (fun C : Matrix (Fin n) (Fin n) ℝ => U.transpose * C * U)
          (sf_spectral hA).symm
      _ = _ := by
        simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]
        rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  have ht := h (fun j => U j i)
  rw [← hq, ← hq, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu] at ht
  simpa using ht

private lemma sf_j_calc {n : ℕ} (J : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hJ : ∀ x, (J x).IsHermitian) (x : Vec n) {c : ℝ} (hc : 0 < c)
    (hl : matLE (c • (1 : Matrix (Fin n) (Fin n) ℝ)) (J x))
    (g : ℝ → ℝ) :
    symMatFun (SMat J hJ x) (SMat_isHermitian J hJ x) (fun s => g (jFun s)) =
      symMatFun (J x) (hJ x) g := by
  refine (sf_sym_comp (hJ x) (fun y => Real.log c0Const - Real.log y)
    (fun s => g (jFun s)) (SMat_isHermitian J hJ x)).trans ?_
  have he : (fun i => g (jFun (Real.log c0Const -
      Real.log ((hJ x).eigenvalues i)))) =
      fun i => g ((hJ x).eigenvalues i) := by
    funext i
    have hy := hc.trans_le (sf_eigen_lower (hJ x) hl i)
    rw [jFun, neg_sub, Real.exp_sub, Real.exp_log hy, Real.exp_log sf_c0_pos,
      mul_div_cancel₀ _ sf_c0_pos.ne']
  unfold symMatFun
  rw [he]

private def sfDelta {n : ℕ} (S : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ x, (S x).IsHermitian) (f : ℝ → ℝ) (x : Vec n) :
    Matrix (Fin n) (Fin n) ℝ :=
  symMatFun (S x) (hS x) f - Matrix.diagonal (fun i => f ((x i) ^ 2 / 2))

private def sfNormSq {n : ℕ} (A : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (x : Vec n) : ℝ :=
  ∑ i, ∑ j, (A x i j) ^ 2

private lemma sf_mix_mul {n : ℕ} (S : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ x, (S x).IsHermitian) (f g : ℝ → ℝ) :
    sfMix S hS (fun s u => (f s - f u) * (g s - g u)) =
      fun x => (1 / (n : ℝ)) * ∑ i, ∑ j,
        sfDelta S hS f x i j * sfDelta S hS g x i j := by
  funext x
  let U := (hS x).eigenvectorUnitary.val
  have hu₁ : U.transpose * U = 1 := (sf_orthogonal (hS x)).1
  have hu₂ : U * U.transpose = 1 := (sf_orthogonal (hS x)).2
  have hrot : ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      (∑ j, (A * U) i j * (B * U) i j) = ∑ j, A i j * B i j := by
    intro A B i
    change ((A * U) * (B * U).transpose) i i = (A * B.transpose) i i
    rw [Matrix.transpose_mul, Matrix.mul_assoc A U,
      ← Matrix.mul_assoc U, hu₂, Matrix.one_mul]
  have hentry : ∀ (φ : ℝ → ℝ) (i j : Fin n),
      (sfDelta S hS φ x * U) i j =
        U i j * (φ ((hS x).eigenvalues j) - φ ((x i) ^ 2 / 2)) := by
    intro φ i j
    let a := fun k => φ ((hS x).eigenvalues k)
    let b := fun k => φ ((x k) ^ 2 / 2)
    change ((U * Matrix.diagonal a * U.transpose - Matrix.diagonal b) * U) i j =
      U i j * (a j - b i)
    rw [Matrix.sub_mul, Matrix.mul_assoc (U * Matrix.diagonal a),
      hu₁, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  unfold sfMix
  apply congrArg ((1 / (n : ℝ)) * ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [← hrot (sfDelta S hS f x) (sfDelta S hS g x) i]
  apply Finset.sum_congr rfl
  intro j _
  rw [hentry, hentry]
  change (U i j) ^ 2 * _ = _
  ring

private lemma sf_mix_trace {n : ℕ} (S : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ x, (S x).IsHermitian) (f : ℝ → ℝ) :
    sfMix S hS (fun s _ => f s) =
      fun x => (1 / (n : ℝ)) * (symMatFun (S x) (hS x) f).trace := by
  funext x
  unfold sfMix
  apply congrArg ((1 / (n : ℝ)) * ·)
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, symMatFun, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

private lemma sf_rep_normalize {n : ℕ} {S : Vec n → Matrix (Fin n) (Fin n) ℝ}
    {hS : ∀ x, (S x).IsHermitian} {g : ℝ → ℝ → ℝ} {F : Vec n → ℝ}
    (he : sfMix S hS g = fun x => (1 / (n : ℝ)) * F x)
    (hi : Integrable F (stdGaussianMeasure n)) :
    sfRep S hS g ((1 / (n : ℝ)) * ∫ x, F x ∂(stdGaussianMeasure n)) := by
  unfold sfRep
  rw [he]
  exact ⟨hi.const_mul _, integral_const_mul _ _⟩

private lemma sf_rep_square {n : ℕ} (S : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ x, (S x).IsHermitian) (f : ℝ → ℝ)
    (hi : Integrable (sfNormSq (sfDelta S hS f)) (stdGaussianMeasure n)) :
    sfRep S hS (fun s u => (f s - f u) ^ 2) (matL2Sq (sfDelta S hS f)) := by
  refine sf_rep_normalize (F := sfNormSq (sfDelta S hS f)) ?_ hi
  simpa only [sfNormSq, pow_two] using sf_mix_mul S hS f f

private lemma sf_u0_deriv (t : ℝ) :
    HasDerivAt u0Map (jFun (t ^ 2 / 2)) t := by
  let g : ℝ → ℝ := fun y => Real.exp (-y ^ 2 / 2)
  have hc : Continuous g := by unfold g; fun_prop
  have hd : HasDerivAt (fun s => ∫ y in (0 : ℝ)..s, g y) (g t) t := by
    refine intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 t) ?_ hc.continuousAt
    exact ⟨Set.univ, Filter.univ_mem, hc.aestronglyMeasurable⟩
  have he : jFun (t ^ 2 / 2) = c0Const * g t := by
    simp [jFun, g, neg_div]
  rw [he]
  exact hd.const_mul c0Const

private lemma sf_W_derivative {n : ℕ} (T : Vec n → Vec n) (ht : ContDiff ℝ ∞ T) :
    let W := fun x => T x - T0Map n x
    ContDiff ℝ 1 W ∧ jacobianMat W = fun x => jacobianMat T x - J0Mat n x := by
  have hu : ContDiff ℝ 1 u0Map := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (sf_u0_deriv t).differentiableAt, ?_⟩
    have he : deriv u0Map = fun t => jFun (t ^ 2 / 2) :=
      funext fun t => (sf_u0_deriv t).deriv
    rw [he]
    unfold jFun
    fun_prop
  have h₀ : ContDiff ℝ 1 (T0Map n) := by
    apply contDiff_pi.mpr
    intro i
    have hi : ContDiff ℝ 1 (fun x : Vec n => x i) := by fun_prop
    exact hu.comp hi
  have ht' : ContDiff ℝ 1 T := ht.of_le (by simp)
  refine ⟨ht'.sub h₀, ?_⟩
  funext x
  ext i j
  let L : Vec n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hti : DifferentiableAt ℝ (fun y => T y i) x :=
    ((contDiff_pi.mp ht') i).differentiable (by simp) x
  have hd := (sf_u0_deriv (L x)).hasFDerivAt.comp x L.hasFDerivAt
  change fderiv ℝ ((fun y => T y i) - (u0Map ∘ L)) x (stdBasis j) =
    fderiv ℝ (fun y => T y i) x (stdBasis j) - J0Mat n x i j
  rw [(hti.hasFDerivAt.sub hd).fderiv]
  change fderiv ℝ (fun y => T y i) x (stdBasis j) -
      stdBasis j i * jFun ((x i) ^ 2 / 2) =
    fderiv ℝ (fun y => T y i) x (stdBasis j) - J0Mat n x i j
  apply congrArg (fun t : ℝ => fderiv ℝ (fun y => T y i) x (stdBasis j) - t)
  by_cases hij : i = j
  · subst j
    simp [stdBasis, J0Mat]
  · simp [stdBasis, J0Mat, Matrix.diagonal_apply, Pi.single_apply, hij, Ne.symm hij]

private lemma sf_rep_pair {n : ℕ} (S : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ x, (S x).IsHermitian) (W : Vec n → Vec n)
    (hD : sfRegular (sfD S hS)) (hW : ContDiff ℝ 1 W)
    (hj : sfDelta S hS jFun = jacobianMat W)
    (hi : ∀ i j, Integrable (fun x => (jacobianMat W x i j) ^ 2)
      (stdGaussianMeasure n)) :
    sfRep S hS (fun s u => (PFun s - PFun u) * (jFun u - jFun s))
      (sfPair (sfD S hS) W) := by
  let D := sfD S hS
  let F := fun x => ∑ i, ∑ j, D x i j * jacobianMat W x i j
  have hF : Integrable F (stdGaussianMeasure n) := by
    refine (sf_double_integral (μ := stdGaussianMeasure n)
      (fun i j x => D x i j * jacobianMat W x i j) ?_).1
    intro i j
    have hwi : ContDiff ℝ 1 (fun x => W x i) := (contDiff_pi.mp hW) i
    have hc : Continuous (fun x => jacobianMat W x i j) :=
      (hwi.continuous_fderiv (by simp)).clm_apply continuous_const
    have hd : Continuous (fun x => D x i j) := (hD i j).1.continuous
    refine ((hD i j).2.2.2.1.add (hi i j)).mono'
      (hd.mul hc).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    change |D x i j * jacobianMat W x i j| ≤
      (D x i j) ^ 2 + (jacobianMat W x i j) ^ 2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (D x i j - jacobianMat W x i j),
      sq_nonneg (D x i j + jacobianMat W x i j)]
  have he : sfMix S hS (fun s u => (PFun s - PFun u) * (jFun s - jFun u)) =
      fun x => (1 / (n : ℝ)) * F x := by
    rw [sf_mix_mul, hj]
    rfl
  have hr := sf_rep_normalize he hF
  have hsign : (1 / (n : ℝ)) * (∫ x, F x ∂(stdGaussianMeasure n)) ≤ 0 := by
    rw [← hr.2]
    apply integral_nonpos
    intro x
    unfold sfMix
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    rcases le_total ((hS x).eigenvalues j) ((x i) ^ 2 / 2) with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sf_p_mono h))
        (sub_nonneg.mpr (sf_j_antitone h))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (sf_p_mono h))
        (sub_nonpos.mpr (sf_j_antitone h))
  have habs : sfPair D W =
      (-1) * ((1 / (n : ℝ)) * ∫ x, F x ∂(stdGaussianMeasure n)) := by
    change (1 / (n : ℝ)) * |∫ x, F x ∂(stdGaussianMeasure n)| = _
    simpa only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ)),
      neg_one_mul] using abs_of_nonpos hsign
  have hneg := sf_rep_scale hr (-1)
  have hfun : (fun s u => (-1 : ℝ) * ((PFun s - PFun u) * (jFun s - jFun u))) =
      fun s u => (PFun s - PFun u) * (jFun u - jFun s) := by
    funext s u
    ring
  rw [hfun, ← habs] at hneg
  exact hneg

private def sfCenter {n : ℕ} (A : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (x : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  A x - sfMean A

private def sfExcess (n : ℕ) (a : ℝ) (x : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => max ((x i) ^ 2 / 2 - 2 * a) 0)

private lemma sf_clip_decompose {n : ℕ} (S : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ x, (S x).IsHermitian) (a : ℝ) (x : Vec n) :
    S x - QMat n x =
      sfDelta S hS (fun s => min s (2 * a)) x + sfZ S hS a x - sfExcess n a x := by
  have hd : ∀ u : Fin n → ℝ,
      Matrix.diagonal (fun i => min (u i) (2 * a)) +
        Matrix.diagonal (fun i => max (u i - 2 * a) 0) = Matrix.diagonal u := by
    intro u
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
      rcases le_total (u i) (2 * a) with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
      · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
        ring
    · simp [Matrix.diagonal_apply, hij]
  have hs : symMatFun (S x) (hS x) (fun s => min s (2 * a)) +
      symMatFun (S x) (hS x) (fun s => max (s - 2 * a) 0) = S x := by
    refine Eq.trans ?_ (sf_spectral (hS x))
    unfold symMatFun
    rw [← Matrix.add_mul, ← Matrix.mul_add, hd]
  have hq := hd (fun i => (x i) ^ 2 / 2)
  calc
    S x - QMat n x =
        (symMatFun (S x) (hS x) (fun s => min s (2 * a)) +
          symMatFun (S x) (hS x) (fun s => max (s - 2 * a) 0)) -
        (Matrix.diagonal (fun i => min ((x i) ^ 2 / 2) (2 * a)) +
          Matrix.diagonal (fun i => max ((x i) ^ 2 / 2 - 2 * a) 0)) := by
      rw [hs, hq]
      rfl
    _ = _ := by
      unfold sfDelta sfZ sfExcess
      abel

private lemma sf_center_scalar (u a z h m : ℝ) (he : u = a + z - h + m) :
    u ^ 2 ≤ 3 * (a ^ 2 + z ^ 2 + h ^ 2) + 2 * (m * u) := by
  rw [he]
  nlinarith only [sq_nonneg (a - z), sq_nonneg (a + h),
    sq_nonneg (z + h), sq_nonneg m]

private lemma sf_center_split {n : ℕ} [IsProbabilityMeasure (stdGaussianMeasure n)]
    (G A Z H : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (he : ∀ x, G x = A x + Z x - H x)
    (hi : ∀ i j, Integrable (fun x => G x i j) (stdGaussianMeasure n))
    (ha : Integrable (sfNormSq A) (stdGaussianMeasure n))
    (hz : Integrable (sfNormSq (sfCenter Z)) (stdGaussianMeasure n))
    (hh : Integrable (sfNormSq H) (stdGaussianMeasure n)) :
    matL2Sq (sfCenter G) ≤ 3 * matL2Sq A + 3 * matL2Sq (sfCenter Z) +
      3 * matL2Sq H := by
  let μ := stdGaussianMeasure n
  let B := fun x => sfNormSq A x + sfNormSq (sfCenter Z) x + sfNormSq H x
  let C := fun (i j : Fin n) (x : Vec n) =>
    (sfMean Z i j - sfMean G i j) * (G x i j - sfMean G i j)
  have hB : Integrable B μ := (ha.add hz).add hh
  have hC := sf_double_integral (μ := μ) C (fun i j =>
    ((hi i j).sub (integrable_const (sfMean G i j))).const_mul
      (sfMean Z i j - sfMean G i j))
  have hzero : (∫ x, ∑ i, ∑ j, C i j x ∂μ) = 0 := by
    rw [hC.2]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    unfold C
    rw [integral_const_mul, integral_sub (hi i j) (integrable_const _)]
    have hc : (∫ _x : Vec n, sfMean G i j ∂μ) = sfMean G i j := by
      unfold μ
      simp
    rw [hc]
    change (sfMean Z i j - sfMean G i j) * (sfMean G i j - sfMean G i j) = 0
    ring
  have hpoint : ∀ x, sfNormSq (sfCenter G) x ≤
      3 * B x + 2 * (∑ i, ∑ j, C i j x) := by
    intro x
    simp only [B, sfNormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    change (G x i j - sfMean G i j) ^ 2 ≤
      3 * ((A x i j) ^ 2 + (Z x i j - sfMean Z i j) ^ 2 + (H x i j) ^ 2) +
        2 * ((sfMean Z i j - sfMean G i j) * (G x i j - sfMean G i j))
    apply sf_center_scalar
    rw [he]
    simp only [Matrix.sub_apply, Matrix.add_apply]
    ring
  have hineq : (∫ x, sfNormSq (sfCenter G) x ∂μ) ≤
      ∫ x, 3 * B x + 2 * (∑ i, ∑ j, C i j x) ∂μ := by
    by_cases h : Integrable (sfNormSq (sfCenter G)) μ
    · exact integral_mono h ((hB.const_mul 3).add (hC.1.const_mul 2)) hpoint
    · rw [integral_undef h]
      apply integral_nonneg
      intro x
      refine le_trans ?_ (hpoint x)
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [integral_add (hB.const_mul 3) (hC.1.const_mul 2),
    integral_const_mul, integral_const_mul, hzero] at hineq
  unfold B at hineq
  have haz : Integrable (fun x => sfNormSq A x + sfNormSq (sfCenter Z) x) μ :=
    ha.add hz
  rw [integral_add haz hh, integral_add ha hz] at hineq
  have h := mul_le_mul_of_nonneg_left hineq (by positivity : 0 ≤ 1 / (n : ℝ))
  change (1 / (n : ℝ)) * (∫ x, sfNormSq (sfCenter G) x ∂μ) ≤
    3 * ((1 / (n : ℝ)) * ∫ x, sfNormSq A x ∂μ) +
    3 * ((1 / (n : ℝ)) * ∫ x, sfNormSq (sfCenter Z) x ∂μ) +
    3 * ((1 / (n : ℝ)) * ∫ x, sfNormSq H x ∂μ)
  linarith only [h]

private lemma sf_density_change_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : X → ℝ} (hp : AEMeasurable p μ) (hn : ∀ x, 0 ≤ p x) (g : X → ℝ) :
    (∫ x, g x ∂(μ.withDensity (fun x => ENNReal.ofReal (p x)))) =
      ∫ x, g x * p x ∂μ := by
  have ht : ∀ᵐ x ∂μ, ENNReal.ofReal (p x) < (⊤ : ℝ≥0∞) :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp.ennreal_ofReal ht g]
  apply integral_congr_ae
  filter_upwards with x
  simp only [ENNReal.toReal_ofReal (hn x), smul_eq_mul]
  exact mul_comm _ _

private lemma sf_gaussian_probability {n : ℕ} {V : Vec n → ℝ}
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    (hT : KippMilmanTransport V T c_min c_max) :
    IsProbabilityMeasure (stdGaussianMeasure n) := by
  constructor
  have hμ := isProbabilityMeasure_lawOfDensity hf.nonneg hf.integrable hf.mass
  have he := hμ.measure_univ
  rw [← hT.pushforward, Measure.map_apply hT.smooth.continuous.measurable
    MeasurableSet.univ, Set.preimage_univ] at he
  exact he

private lemma sf_gaussian_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [IsProbabilityMeasure (stdGaussianMeasure n)]
      (i : Fin n),
      Integrable (fun x : Vec n => Real.exp ((x i) ^ 2 / 4))
        (stdGaussianMeasure n) ∧
      (∫ x, Real.exp ((x i) ^ 2 / 4) ∂(stdGaussianMeasure n)) = C := by
  let k : ℝ → ℝ := fun t => Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  let l : ℝ → ℝ := fun t => Real.exp (-(1 / 4 : ℝ) * t ^ 2)
  have hpos : ∀ b : ℝ, 0 < b → 0 < ∫ t : ℝ, Real.exp (-b * t ^ 2) := by
    intro b hb
    have hi : Integrable (fun t : ℝ => Real.exp (-b * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq hb
    apply (integral_pos_iff_support_of_nonneg
      (fun t => (Real.exp_pos (-b * t ^ 2)).le) hi).mpr
    refine lt_of_lt_of_le
      (isOpen_univ.measure_pos (volume : Measure ℝ) Set.univ_nonempty)
      (measure_mono ?_)
    intro t _
    exact (Real.exp_pos _).ne'
  have hk : 0 < ∫ t, k t := hpos (1 / 2) (by norm_num)
  have hl : 0 < ∫ t, l t := hpos (1 / 4) (by norm_num)
  let C := (∫ t, l t) / (∫ t, k t)
  have hC : 0 < C := div_pos hl hk
  refine ⟨C, hC, ?_⟩
  intro n hμ i
  let c := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have hd : stdGaussianDensity n =
      fun x => c * ∏ j : Fin n, k (x j) := by
    funext x
    unfold stdGaussianDensity c k eucSqNorm
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 2
    ring
  have hm : Measurable (stdGaussianDensity n) := by
    rw [hd]
    unfold k
    fun_prop
  have hn : ∀ x, 0 ≤ stdGaussianDensity n x := by
    intro x
    unfold stdGaussianDensity
    positivity
  have hchange : ∀ g : Vec n → ℝ,
      (∫ x, g x ∂(stdGaussianMeasure n)) = ∫ x, g x * stdGaussianDensity n x :=
    fun g => sf_density_change_ae hm.aemeasurable hn g
  have hprod : ∀ F : Fin n → ℝ → ℝ,
      (∫ x : Vec n, ∏ j : Fin n, F j (x j)) = ∏ j : Fin n, ∫ t, F j t := by
    intro F
    exact integral_fintype_prod_volume_eq_prod (E := fun _ : Fin n => ℝ) F
  have hnorm : c * (∏ _j : Fin n, ∫ t, k t) = 1 := by
    have h := hchange (fun _ => 1)
    simp only [one_mul, integral_const, probReal_univ, one_smul] at h
    rw [hd, integral_const_mul, hprod (fun _ => k)] at h
    exact h.symm
  let F : Fin n → ℝ → ℝ :=
    fun j t => (if j = i then Real.exp (t ^ 2 / 4) else 1) * k t
  have hFi : ∀ j : Fin n, (∫ t, F j t) =
      (if j = i then C else 1) * (∫ t, k t) := by
    intro j
    by_cases hj : j = i
    · subst j
      have he : F i = l := by
        funext t
        unfold F
        rw [if_pos rfl]
        unfold k l
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he, if_pos rfl]
      exact (div_mul_cancel₀ _ hk.ne').symm
    · simp [F, hj]
  have hfun : (fun x : Vec n => Real.exp ((x i) ^ 2 / 4) *
      stdGaussianDensity n x) = fun x => c * ∏ j : Fin n, F j (x j) := by
    funext x
    rw [hd]
    simp only [F, Finset.prod_mul_distrib]
    have he : (∏ j : Fin n, if j = i then Real.exp ((x j) ^ 2 / 4) else 1) =
        Real.exp ((x i) ^ 2 / 4) := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rw [he]
    ring
  have he : (∫ x, Real.exp ((x i) ^ 2 / 4) ∂(stdGaussianMeasure n)) = C := by
    rw [hchange (fun x => Real.exp ((x i) ^ 2 / 4)), hfun,
      integral_const_mul, hprod F]
    simp only [hFi, Finset.prod_mul_distrib]
    have hp : (∏ j : Fin n, if j = i then C else 1) = C := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rw [hp, mul_left_comm, hnorm, mul_one]
  refine ⟨?_, he⟩
  by_contra hi
  rw [integral_undef hi] at he
  exact hC.ne he

private lemma sf_excess_scalar (t a : ℝ) :
    (max (t ^ 2 / 2 - 2 * a) 0) ^ 2 ≤
      (16 * Real.exp (-a)) * Real.exp (t ^ 2 / 4) := by
  let y := t ^ 2 / 2 - 2 * a
  have h : max y 0 ≤ 4 * Real.exp (y / 4) := by
    apply max_le
    · linarith [Real.add_one_le_exp (y / 4)]
    · positivity
  have hs := pow_le_pow_left₀ (le_max_right y 0) h 2
  refine hs.trans (le_of_eq ?_)
  rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, mul_assoc,
    ← Real.exp_add]
  unfold y
  rw [show (t ^ 2 / 2 - 2 * a) / 4 + (t ^ 2 / 2 - 2 * a) / 4 =
    -a + t ^ 2 / 4 by ring]
  norm_num

private lemma sf_excess_integral {n : ℕ} (i : Fin n) (a C : ℝ)
    (hi : Integrable (fun x : Vec n => Real.exp ((x i) ^ 2 / 4))
      (stdGaussianMeasure n))
    (he : (∫ x, Real.exp ((x i) ^ 2 / 4) ∂(stdGaussianMeasure n)) = C) :
    Integrable (fun x : Vec n => (max ((x i) ^ 2 / 2 - 2 * a) 0) ^ 2)
      (stdGaussianMeasure n) ∧
    (∫ x, (max ((x i) ^ 2 / 2 - 2 * a) 0) ^ 2 ∂(stdGaussianMeasure n)) ≤
      16 * C * Real.exp (-a) := by
  have hm : Continuous (fun x : Vec n => (max ((x i) ^ 2 / 2 - 2 * a) 0) ^ 2) := by
    fun_prop
  have hb := hi.const_mul (16 * Real.exp (-a))
  have hint : Integrable (fun x : Vec n =>
      (max ((x i) ^ 2 / 2 - 2 * a) 0) ^ 2) (stdGaussianMeasure n) := by
    refine hb.mono' hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sf_excess_scalar (x i) a
  refine ⟨hint, ?_⟩
  have h := integral_mono hint hb (fun x => sf_excess_scalar (x i) a)
  rw [integral_const_mul, he] at h
  linarith

private lemma sf_excess_matrix {n : ℕ} (hn : 1 ≤ n) (a C : ℝ)
    (h : ∀ i : Fin n,
      Integrable (fun x : Vec n => Real.exp ((x i) ^ 2 / 4))
        (stdGaussianMeasure n) ∧
      (∫ x, Real.exp ((x i) ^ 2 / 4) ∂(stdGaussianMeasure n)) = C) :
    Integrable (sfNormSq (sfExcess n a)) (stdGaussianMeasure n) ∧
    3 * matL2Sq (sfExcess n a) ≤ (48 * C) * Real.exp (-a) := by
  let g := fun (i : Fin n) (x : Vec n) => (max ((x i) ^ 2 / 2 - 2 * a) 0) ^ 2
  have he : sfNormSq (sfExcess n a) = fun x => ∑ i, g i x := by
    funext x
    unfold sfNormSq
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [sfExcess, g]
    · intro j _ hji
      simp [sfExcess, Matrix.diagonal_apply, Ne.symm hji]
    · simp
  have hb : ∀ i : Fin n, Integrable (g i) (stdGaussianMeasure n) ∧
      (∫ x, g i x ∂(stdGaussianMeasure n)) ≤ 16 * C * Real.exp (-a) :=
    fun i => sf_excess_integral i a C (h i).1 (h i).2
  have hs := sf_sum_integral (μ := stdGaussianMeasure n) g (fun i => (hb i).1)
  refine ⟨he.symm ▸ hs.1, ?_⟩
  have hsum : (∑ i, ∫ x, g i x ∂(stdGaussianMeasure n)) ≤
      (n : ℝ) * (16 * C * Real.exp (-a)) := by
    calc
      _ ≤ ∑ _i : Fin n, 16 * C * Real.exp (-a) :=
        Finset.sum_le_sum fun i _ => (hb i).2
      _ = _ := by simp
  change 3 * ((1 / (n : ℝ)) *
    ∫ x, sfNormSq (sfExcess n a) x ∂(stdGaussianMeasure n)) ≤ _
  rw [he, hs.2]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h' := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 1 / (n : ℝ) by positivity)
  rw [← mul_assoc (1 / (n : ℝ)) (n : ℝ), one_div_mul_cancel hn'.ne',
    one_mul] at h'
  linarith

private def sfL2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g : X → ℝ) : Prop :=
  Integrable g μ ∧ Integrable (fun x => (g x) ^ 2) μ

private lemma sf_l2_of_square {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ}
    (hm : Measurable g) (hs : Integrable (fun x => (g x) ^ 2) μ) :
    sfL2 μ g := by
  refine ⟨((integrable_const (1 : ℝ)).add hs).mono' hm.aestronglyMeasurable ?_, hs⟩
  filter_upwards with x
  rw [Real.norm_eq_abs]
  change |g x| ≤ 1 + (g x) ^ 2
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (g x - 1), sq_nonneg (g x + 1)]

private lemma sf_l2_bounded {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ} {B : ℝ}
    (hm : Measurable g) (hb : ∀ x, |g x| ≤ B) :
    sfL2 μ g := by
  apply sf_l2_of_square hm
  have hm2 : Measurable (fun x => (g x) ^ 2) := by
    simp only [pow_two]
    exact hm.mul hm
  refine (integrable_const (B ^ 2)).mono' hm2.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (g x)) (hb x) 2

private lemma sf_l2_sub {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : sfL2 μ f) (hg : sfL2 μ g) :
    sfL2 μ (fun x => f x - g x) := by
  have hi : Integrable (fun x => f x - g x) μ := hf.1.sub hg.1
  have hm : AEStronglyMeasurable (fun x => (f x - g x) ^ 2) μ := by
    simp only [pow_two]
    exact hi.aestronglyMeasurable.mul hi.aestronglyMeasurable
  refine ⟨hi, ((hf.2.add hg.2).const_mul 2).mono' hm ?_⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change (f x - g x) ^ 2 ≤ 2 * ((f x) ^ 2 + (g x) ^ 2)
  nlinarith [sq_nonneg (f x + g x)]

private lemma sf_l2_diagonal {n : ℕ} {μ : Measure (Vec n)} [IsFiniteMeasure μ]
    (g : Vec n → Fin n → ℝ) (hg : ∀ i, sfL2 μ (fun x => g x i))
    (i j : Fin n) :
    sfL2 μ (fun x => Matrix.diagonal (g x) i j) := by
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact hg i
  · simp only [Matrix.diagonal_apply, if_neg h]
    exact ⟨integrable_const _, integrable_const _⟩

private lemma sf_gaussian_quadratic {n : ℕ}
    [IsProbabilityMeasure (stdGaussianMeasure n)] (i : Fin n) (C : ℝ)
    (h : Integrable (fun x : Vec n => Real.exp ((x i) ^ 2 / 4))
        (stdGaussianMeasure n) ∧
      (∫ x, Real.exp ((x i) ^ 2 / 4) ∂(stdGaussianMeasure n)) = C) :
    sfL2 (stdGaussianMeasure n) (fun x => (x i) ^ 2 / 2) := by
  apply sf_l2_of_square (by fun_prop)
  have he : (fun x : Vec n => (max ((x i) ^ 2 / 2 - 2 * 0) 0) ^ 2) =
      fun x => ((x i) ^ 2 / 2) ^ 2 := by
    funext x
    rw [mul_zero, sub_zero, max_eq_left (by positivity)]
  rw [← he]
  exact (sf_excess_integral i 0 C h.1 h.2).1

private lemma sf_u0_bound (t : ℝ) : (u0Map t) ^ 2 ≤ c0Const ^ 2 * t ^ 2 := by
  have hu : u0Map 0 = 0 := by simp [u0Map]
  let g := fun x : ℝ => c0Const * x - u0Map x
  have hg : ∀ x, HasDerivAt g (c0Const - jFun (x ^ 2 / 2)) x := by
    intro x
    have h := ((hasDerivAt_id' x).const_mul c0Const).sub (sf_u0_deriv x)
    rw [mul_one] at h
    exact h
  have hm : Monotone g := by
    intro x y hxy
    apply sf_increasing (d := fun x => c0Const - jFun (x ^ 2 / 2)) hg hxy
    intro z _
    have h := sf_j_antitone (show 0 ≤ z ^ 2 / 2 by positivity)
    rw [show jFun 0 = c0Const by simp [jFun]] at h
    exact sub_nonneg.mpr h
  have hm' : Monotone u0Map := by
    intro x y hxy
    apply sf_increasing (d := fun z => jFun (z ^ 2 / 2)) sf_u0_deriv hxy
    intro z _
    exact (sf_j_pos _).le
  rw [← mul_pow]
  rcases le_total 0 t with h | h
  · have h₁ := hm h
    have h₂ := hm' h
    unfold g at h₁
    rw [hu] at h₁ h₂
    exact pow_le_pow_left₀ h₂ (by linarith) 2
  · have h₁ := hm h
    have h₂ := hm' h
    unfold g at h₁
    rw [hu] at h₁ h₂
    have hh := pow_le_pow_left₀ (neg_nonneg.mpr h₂)
      (show -u0Map t ≤ -(c0Const * t) by linarith) 2
    simpa only [neg_sq] using hh

private lemma sf_W_integrable {n : ℕ} {V : Vec n → ℝ}
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    (hT : KippMilmanTransport V T c_min c_max)
    (hq : ∀ i : Fin n, sfL2 (stdGaussianMeasure n) (fun x => (x i) ^ 2 / 2)) :
    Integrable (fun x => eucSqNorm (T x - T0Map n x)) (stdGaussianMeasure n) := by
  let μ := stdGaussianMeasure n
  let f := fun x => Real.exp (-V x)
  have ht : ∀ i : Fin n, Integrable (fun x => (T x i) ^ 2) μ := by
    intro i
    have he : (∫ x, (x i) ^ 2 ∂(lawOfDensity f)) = 1 := by
      refine (sf_density_change_ae hf.integrable.aestronglyMeasurable.aemeasurable
        hf.nonneg (fun x => (x i) ^ 2)).trans ?_
      simpa [pow_two] using hf.cov_eq_id i i
    have hi : Integrable (fun x => (x i) ^ 2) (lawOfDensity f) := by
      by_contra h
      rw [integral_undef h] at he
      norm_num at he
    unfold f at hi
    rw [← hT.pushforward] at hi
    exact hi.comp_measurable hT.smooth.continuous.measurable
  have h₀ : ∀ i : Fin n, Integrable (fun x : Vec n => (u0Map (x i)) ^ 2) μ := by
    intro i
    have hu : Continuous u0Map := continuous_iff_continuousAt.mpr
      (fun t => (sf_u0_deriv t).continuousAt)
    have hc : Continuous (fun x : Vec n => (u0Map (x i)) ^ 2) :=
      (hu.comp (continuous_apply i)).pow 2
    refine ((hq i).1.const_mul (2 * c0Const ^ 2)).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (u0Map (x i)) ^ 2 ≤ 2 * c0Const ^ 2 * ((x i) ^ 2 / 2)
    linarith only [sf_u0_bound (x i)]
  have h₁ : Integrable (fun x => eucSqNorm (T x)) μ :=
    (sf_sum_integral (μ := μ) (fun i x => (T x i) ^ 2) ht).1
  have h₂ : Integrable (fun x => eucSqNorm (T0Map n x)) μ :=
    (sf_sum_integral (μ := μ) (fun i x => (u0Map (x i)) ^ 2) h₀).1
  have hw := (sf_W_derivative T hT.smooth).1
  refine ((h₁.add h₂).const_mul 2).mono'
    (continuous_eucSqNorm.comp hw.continuous).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
  exact eucSqNorm_sub_le _ _

private lemma sf_eigen_upper {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {c : ℝ}
    (h : matLE A (c • (1 : Matrix (Fin n) (Fin n) ℝ))) (i : Fin n) :
    hA.eigenvalues i ≤ c := by
  let U := hA.eigenvectorUnitary.val
  have hu : U.transpose * U = 1 := (sf_orthogonal hA).1
  have hq : ∀ C : Matrix (Fin n) (Fin n) ℝ,
      (U.transpose * C * U) i i =
        ∑ j, ∑ k, U j i * C j k * U k i := by
    intro C
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hd : U.transpose * A * U = Matrix.diagonal hA.eigenvalues := by
    calc
      _ = U.transpose * (U * Matrix.diagonal hA.eigenvalues * U.transpose) * U :=
        congrArg (fun C : Matrix (Fin n) (Fin n) ℝ => U.transpose * C * U)
          (sf_spectral hA).symm
      _ = _ := by
        simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]
        rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  have ht := h (fun j => U j i)
  rw [← hq, ← hq, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu] at ht
  simpa using ht

private lemma sf_spectral_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (g : ℝ → ℝ) {B : ℝ}
    (hb : ∀ k, |g (hA.eigenvalues k)| ≤ B) (i j : Fin n) :
    |symMatFun A hA g i j| ≤ B := by
  let U := hA.eigenvectorUnitary.val
  have hu : U * U.transpose = 1 := (sf_orthogonal hA).2
  have hrow : ∀ r : Fin n, ∑ k, (U r k) ^ 2 = 1 := by
    intro r
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M r r) hu
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      pow_two] using h
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb i)
  rw [symMatFun, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  change |∑ k, U i k * g (hA.eigenvalues k) * U j k| ≤ B
  calc
    _ ≤ ∑ k, |U i k * g (hA.eigenvalues k) * U j k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, ((U i k) ^ 2 + (U j k) ^ 2) * (B / 2) := by
      apply Finset.sum_le_sum
      intro k _
      have hs : |U i k| * |U j k| ≤ ((U i k) ^ 2 + (U j k) ^ 2) / 2 := by
        nlinarith [sq_nonneg (|U i k| - |U j k|), sq_abs (U i k), sq_abs (U j k)]
      rw [abs_mul, abs_mul, mul_right_comm]
      calc
        _ ≤ (((U i k) ^ 2 + (U j k) ^ 2) / 2) * B :=
          mul_le_mul hs (hb k) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    _ = B := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, hrow, hrow]
      ring

private lemma sf_jacobian_even {n : ℕ} (T : Vec n → Vec n)
    (ht : ContDiff ℝ ∞ T) (ho : ∀ x, T (-x) = -T x) (x : Vec n) :
    jacobianMat T (-x) = jacobianMat T x := by
  ext i j
  let g := fun y => T y i
  have hc : ContDiff ℝ 1 g := ((contDiff_pi.mp ht) i).of_le (by simp)
  have hg := hc.differentiable (by simp)
  have hneg : HasFDerivAt (fun y : Vec n => -y)
      (-(ContinuousLinearMap.id ℝ (Vec n))) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).neg
  have hd : HasFDerivAt (fun y => g (-y))
      ((fderiv ℝ g (-x)).comp (-(ContinuousLinearMap.id ℝ (Vec n)))) x :=
    (hg (-x)).hasFDerivAt.comp x hneg
  have he : (fun y => g (-y)) = fun y => -g y := by
    funext y
    simp [g, ho]
  rw [he] at hd
  have hu := hd.unique (hg x).hasFDerivAt.neg
  have hv := DFunLike.congr_fun hu (stdBasis j)
  change fderiv ℝ g (-x) (stdBasis j) = fderiv ℝ g x (stdBasis j)
  simpa using hv

private lemma sf_sym_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (g : ℝ → ℝ) :
    symMatFun A hA g = symMatFun B hB g := by
  subst B
  rfl

private lemma sf_orth_entry {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hu : U.transpose * U = 1) (i j : Fin n) :
    |U i j| ≤ 1 := by
  have hs : (∑ k, (U k j) ^ 2) = 1 := by
    simp only [pow_two]
    change (U.transpose * U) j j = 1
    rw [hu, Matrix.one_apply_eq]
  have h := Finset.single_le_sum (f := fun k => (U k j) ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hs] at h
  apply sf_sq_bound zero_le_one
  rw [sq_abs, one_pow]
  exact h

private lemma sf_cross_entry {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (g : ℝ → ℝ) (i j : Fin n) :
    (hA.eigenvectorUnitary.val.transpose *
      (symMatFun A hA g - symMatFun B hB g) * hB.eigenvectorUnitary.val) i j =
      (g (hA.eigenvalues i) - g (hB.eigenvalues j)) *
        (hA.eigenvectorUnitary.val.transpose * hB.eigenvectorUnitary.val) i j := by
  let U := hA.eigenvectorUnitary.val
  let V := hB.eigenvectorUnitary.val
  let a := fun k => g (hA.eigenvalues k)
  let b := fun k => g (hB.eigenvalues k)
  have hu : U.transpose * U = 1 := (sf_orthogonal hA).1
  have hv : V.transpose * V = 1 := (sf_orthogonal hB).1
  have h₁ : U.transpose * (U * Matrix.diagonal a * U.transpose) =
      Matrix.diagonal a * U.transpose := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have h₂ : V * Matrix.diagonal b * V.transpose * V =
      V * Matrix.diagonal b := by
    rw [Matrix.mul_assoc (V * Matrix.diagonal b), hv, Matrix.mul_one]
  change (U.transpose *
    (U * Matrix.diagonal a * U.transpose - V * Matrix.diagonal b * V.transpose) *
      V) i j = (a i - b j) * (U.transpose * V) i j
  rw [Matrix.mul_sub, Matrix.sub_mul, h₁,
    Matrix.mul_assoc U.transpose (V * Matrix.diagonal b * V.transpose),
    h₂, Matrix.mul_assoc (Matrix.diagonal a), ← Matrix.mul_assoc U.transpose V,
    Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

private lemma sf_limit_sum_zero {X ι : Type*} [Fintype ι] {L : Filter X}
    (g : ι → X → ℝ) (hg : ∀ i, Tendsto (g i) L (𝓝 0)) :
    Tendsto (fun x => ∑ i, g i x) L (𝓝 0) := by
  classical
  suffices ∀ s : Finset ι, Tendsto (fun x => ∑ i ∈ s, g i x) L (𝓝 0) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h := (hg i).add ih
    rw [add_zero] at h
    exact h

private lemma sf_sandwich_limit {n : ℕ} {X : Type*} {L : Filter X}
    (A B C : X → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ x i j, |A x i j| ≤ 1)
    (hB : ∀ i j, Tendsto (fun x => B x i j) L (𝓝 0))
    (hC : ∀ x i j, |C x i j| ≤ 1) (i j : Fin n) :
    Tendsto (fun x => (A x * B x * C x) i j) L (𝓝 0) := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine sf_limit_sum_zero
    (fun r x => ∑ k, A x i k * B x k r * C x r j) ?_
  intro r
  refine sf_limit_sum_zero (fun k x => A x i k * B x k r * C x r j) ?_
  intro k
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp (hB k r)) ε hε] with x hx
  simp only [Real.dist_eq, sub_zero, abs_mul] at hx ⊢
  calc
    _ ≤ |A x i k| * |B x k r| * 1 :=
      mul_le_mul_of_nonneg_left (hC x r j) (by positivity)
    _ ≤ 1 * |B x k r| * 1 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hA x i k) (abs_nonneg _)) zero_le_one
    _ = |B x k r| := by ring
    _ < ε := hx

private lemma sf_weight_limit {X : Type*} {L : Filter X}
    (s w : X → ℝ) {b c d : ℝ}
    (hs : ∀ x, s x ∈ Icc c d) (hb : b ∈ Icc c d)
    (hw : ∀ x, |w x| ≤ 1)
    (h : Tendsto (fun x => (s x - b) * w x) L (𝓝 0))
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc c d)) :
    Tendsto (fun x => (g (s x) - g b) * w x) L (𝓝 0) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hb' : |g b| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB b hb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hb'
  have hpos : 0 < 2 * B + 1 := by positivity
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.continuousWithinAt_iff.mp (hg b hb) ε hε
  filter_upwards [h (δ * (ε / (2 * B + 1))) (by positivity)] with x hx
  simp only [Real.dist_eq, sub_zero, abs_mul] at hx ⊢
  by_cases hn : |s x - b| < δ
  · have hn' : dist (g (s x)) (g b) < ε := by
      apply hnear
      · exact hs x
      · rw [Real.dist_eq]
        exact hn
    rw [Real.dist_eq] at hn'
    exact lt_of_le_of_lt
      (mul_le_of_le_one_right (abs_nonneg _) (hw x)) hn'
  · have hsmall : |w x| < ε / (2 * B + 1) := by
      by_contra! h'
      exact (not_le_of_gt hx)
        (mul_le_mul (le_of_not_gt hn) h' (by positivity) (abs_nonneg _))
    have hs' : |g (s x)| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB (s x) (hs x)
    have hbound : |g (s x) - g b| ≤ 2 * B + 1 := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp hs'
      obtain ⟨h₃, h₄⟩ := abs_le.mp hb'
      rw [abs_le]
      constructor <;> linarith
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hbound (abs_nonneg _))
      ((lt_div_iff₀' hpos).mp hsmall)

private lemma sf_sym_continuous {n : ℕ}
    (A : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ x, (A x).IsHermitian)
    (hc : ∀ i j, Continuous (fun x => A x i j))
    {c d : ℝ} (hb : ∀ x k, (hA x).eigenvalues k ∈ Icc c d)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc c d)) (i j : Fin n) :
    Continuous (fun x => symMatFun (A x) (hA x) g i j) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let U := fun x => (hA x).eigenvectorUnitary.val
  let V := U y
  let G := fun x => symMatFun (A x) (hA x) g
  have hu₁ : ∀ x, (U x).transpose * U x = 1 :=
    fun x => (sf_orthogonal (hA x)).1
  have hu₂ : ∀ x, U x * (U x).transpose = 1 :=
    fun x => (sf_orthogonal (hA x)).2
  have hv₁ : V.transpose * V = 1 := hu₁ y
  have hv₂ : V * V.transpose = 1 := hu₂ y
  have hu : ∀ x r s, |U x r s| ≤ 1 :=
    fun x r s => sf_orth_entry (hu₁ x) r s
  have hv : ∀ r s, |V r s| ≤ 1 :=
    fun r s => sf_orth_entry hv₁ r s
  have hUV : ∀ x r s, |((U x).transpose * V) r s| ≤ 1 := by
    intro x r s
    apply sf_orth_entry
    rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (U x) (U x).transpose,
      hu₂ x, Matrix.one_mul, hv₁]
  have hdiff : ∀ r s, Tendsto (fun x => (A x - A y) r s) (𝓝 y) (𝓝 0) := by
    intro r s
    have h := ((hc r s).tendsto y).sub (tendsto_const_nhds (x := A y r s))
    rw [sub_self] at h
    exact h
  have hrot : ∀ r s, Tendsto
      (fun x => ((U x).transpose * (A x - A y) * V) r s) (𝓝 y) (𝓝 0) :=
    sf_sandwich_limit (fun x => (U x).transpose) (fun x => A x - A y)
      (fun _ => V) (fun x r s => hu x s r) hdiff (fun _ r s => hv r s)
  have hfun : ∀ r s, Tendsto
      (fun x => ((U x).transpose * (G x - G y) * V) r s) (𝓝 y) (𝓝 0) := by
    intro r s
    have he : ∀ x, ((U x).transpose * (A x - A y) * V) r s =
        ((hA x).eigenvalues r - (hA y).eigenvalues s) *
          ((U x).transpose * V) r s := by
      intro x
      have h := sf_cross_entry (hA x) (hA y) (fun t => t) r s
      rw [sf_spectral, sf_spectral] at h
      exact h
    have he' : ∀ x, ((U x).transpose * (G x - G y) * V) r s =
        (g ((hA x).eigenvalues r) - g ((hA y).eigenvalues s)) *
          ((U x).transpose * V) r s :=
      fun x => sf_cross_entry (hA x) (hA y) g r s
    have h := hrot r s
    simp only [he] at h
    simp only [he']
    exact sf_weight_limit (fun x => (hA x).eigenvalues r)
      (fun x => ((U x).transpose * V) r s)
      (fun x => hb x r) (hb y s) (fun x => hUV x r s) h g hg
  have hr := sf_sandwich_limit U
    (fun x => (U x).transpose * (G x - G y) * V)
    (fun _ => V.transpose) hu hfun (fun _ r s => hv s r) i j
  have hrec : ∀ x, U x * ((U x).transpose * (G x - G y) * V) *
      V.transpose = G x - G y := by
    intro x
    rw [← Matrix.mul_assoc (U x) _ V,
      ← Matrix.mul_assoc (U x) (U x).transpose, hu₂ x,
      Matrix.one_mul, Matrix.mul_assoc, hv₂, Matrix.mul_one]
  simp only [hrec, Matrix.sub_apply] at hr
  have h := hr.add (tendsto_const_nhds (x := G y i j))
  simp only [sub_add_cancel, zero_add] at h
  exact h

private lemma sf_measurable_eventually_eq {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (g : ℕ → X → ℝ) (hg : ∀ m, Measurable (g m))
    (h : ∀ x, ∀ᶠ m in atTop, g m x = f x) :
    Measurable f := by
  intro s hs
  have he : f ⁻¹' s = ⋃ k : ℕ, ⋂ m : ℕ, (g (k + m)) ⁻¹' s := by
    ext x
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h x)
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hx
      refine ⟨N, ?_⟩
      intro m
      rw [hN (N + m) (by omega)]
      exact hx
    · rintro ⟨k, hk⟩
      have hx := hk N
      rw [hN (k + N) (by omega)] at hx
      exact hx
  rw [he]
  exact MeasurableSet.iUnion fun k =>
    MeasurableSet.iInter fun m => (hg (k + m)) hs

private lemma sf_tail_measurable {n : ℕ}
    (A : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ x, (A x).IsHermitian)
    (hc : ∀ i j, Continuous (fun x => A x i j))
    {c d : ℝ} (hb : ∀ x k, (hA x).eigenvalues k ∈ Icc c d) :
    Measurable (fun x => (symMatFun (A x) (hA x)
      (fun t => if 8 < t then t ^ 4 else 0)).trace) := by
  let g := fun (m : ℕ) (t : ℝ) =>
    min 1 ((m : ℝ) * max (t - 8) 0) * t ^ 4
  let F := fun (m : ℕ) (x : Vec n) =>
    (symMatFun (A x) (hA x) (g m)).trace
  have hg : ∀ m, Continuous (g m) := by
    intro m
    unfold g
    fun_prop
  have hF : ∀ m, Measurable (F m) := by
    intro m
    have hentry := sf_sym_continuous A hA hc hb (g m) (hg m).continuousOn
    have hsum : ∀ s : Finset (Fin n),
        Continuous (fun x => ∑ i ∈ s, symMatFun (A x) (hA x) (g m) i i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hentry i i).add ih
    exact (hsum Finset.univ).measurable
  have ht : ∀ t : ℝ, ∀ᶠ m : ℕ in atTop,
      g m t = if 8 < t then t ^ 4 else 0 := by
    intro t
    by_cases h : 8 < t
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t - 8))
      filter_upwards [eventually_ge_atTop N] with m hm
      have hm' : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hr := (div_lt_iff₀ (sub_pos.mpr h)).mp (hN.trans_le hm')
      unfold g
      rw [max_eq_left (sub_nonneg.mpr h.le), min_eq_left hr.le,
        one_mul, if_pos h]
    · filter_upwards with m
      have h' : t - 8 ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
      simp [g, h, max_eq_right h']
  refine sf_measurable_eventually_eq _ F hF ?_
  intro x
  have hall : ∀ᶠ m : ℕ in atTop, ∀ k : Fin n,
      g m ((hA x).eigenvalues k) =
        if 8 < (hA x).eigenvalues k then (hA x).eigenvalues k ^ 4 else 0 :=
    Filter.eventually_all.mpr (fun k => ht _)
  filter_upwards [hall] with m hm
  have he : (fun k => g m ((hA x).eigenvalues k)) =
      fun k => if 8 < (hA x).eigenvalues k then (hA x).eigenvalues k ^ 4 else 0 :=
    funext hm
  unfold F symMatFun
  rw [he]

private lemma sf_log_contDiffOn : ContDiffOn ℝ 1 (fun y : ℝ => Real.log c0Const - Real.log y) (Ioi 0) :=
  contDiffOn_const.sub (Real.contDiffOn_log.mono fun _ hy => ne_of_gt hy)

private lemma sf_p_contDiff_one : ContDiff ℝ 1 PFun := by
  obtain ⟨_, _, hi, _⟩ := section_9_scalar_identities
  rw [contDiff_one_iff_deriv]
  refine ⟨sf_p_diff, ?_⟩
  have hd : deriv PFun = fun s => Real.sqrt (MFun s) := funext fun s => (hi s).2.2.2.2.2.1
  rw [hd]
  have hM_cont : Continuous MFun := by
    have ht_c : Continuous tFun := by
      unfold tFun
      exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s v => Real.exp (-s * v ^ 2)) (by fun_prop) 0 1)
    have hk_c : Continuous kFun := by
      unfold kFun
      refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s v => Real.exp (-s * v ^ 2) / (1 + v ^ 2)) ?_ 0 1)
      exact (Real.continuous_exp.comp (continuous_fst.neg.mul (continuous_snd.pow 2))).div
        (continuous_const.add (continuous_snd.pow 2)) (fun p => by positivity)
    unfold MFun; fun_prop
  exact Real.continuous_sqrt.comp hM_cont

private lemma sf_sym_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (f g : ℝ → ℝ) :
    symMatFun A hA f - symMatFun A hA g = symMatFun A hA (fun s => f s - g s) := by
  unfold symMatFun
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp

private lemma sf_sym_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (c : ℝ) :
    symMatFun A hA (fun _ => c) = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  unfold symMatFun
  have hd : Matrix.diagonal (fun _ : Fin n => c) = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  change (hA.eigenvectorUnitary.val * Matrix.diagonal (fun _ : Fin n => c)) *
    hA.eigenvectorUnitary.val.transpose = c • 1
  rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, (sf_orthogonal hA).2]

private lemma sf_sym_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (f g : ℝ → ℝ) :
    symMatFun A hA f * symMatFun A hA g = symMatFun A hA (fun s => f s * g s) := by
  unfold symMatFun
  let U := hA.eigenvectorUnitary.val
  change (U * Matrix.diagonal (fun i => f (hA.eigenvalues i)) * U.transpose) *
      (U * Matrix.diagonal (fun i => g (hA.eigenvalues i)) * U.transpose) =
    U * Matrix.diagonal (fun i => f (hA.eigenvalues i) * g (hA.eigenvalues i)) * U.transpose
  calc (U * Matrix.diagonal (fun i => f (hA.eigenvalues i)) * U.transpose) *
        (U * Matrix.diagonal (fun i => g (hA.eigenvalues i)) * U.transpose)
      = U * Matrix.diagonal (fun i => f (hA.eigenvalues i)) * (U.transpose * U) *
          Matrix.diagonal (fun i => g (hA.eigenvalues i)) * U.transpose := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => f (hA.eigenvalues i)) *
          Matrix.diagonal (fun i => g (hA.eigenvalues i))) * U.transpose := by
          rw [(sf_orthogonal hA).1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.diagonal_mul_diagonal]

private lemma sf_det_sym {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (symMatFun A hA f).det = ∏ r : Fin n, f (hA.eigenvalues r) := by
  unfold symMatFun
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, ← Matrix.det_mul,
    (sf_orthogonal hA).2, Matrix.det_one, one_mul]

private lemma sf_det_sub_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (c : ℝ) :
    (A - c • (1 : Matrix (Fin n) (Fin n) ℝ)).det = ∏ r : Fin n, (hA.eigenvalues r - c) := by
  have h1 : A - c • (1 : Matrix (Fin n) (Fin n) ℝ) = symMatFun A hA (fun s => s - c) := by
    conv_lhs => rw [← sf_spectral hA, ← sf_sym_const A hA c]
    exact sf_sym_sub A hA (fun s => s) (fun _ => c)
  rw [h1, sf_det_sym]

private lemma sf_tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun m => ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma sf_good_cutoff {n : ℕ} (hn : 1 ≤ n)
    {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max) (lo : ℝ) :
    ∃ a ∈ Ioo lo (lo + 1),
      stdGaussianMeasure n
        {x | ∃ r : Fin n, (SMat_isHermitian (jacobianMat T) (fun y => (hT.jac_bounds y).1) x).eigenvalues r = 2 * a} = 0 := by
  haveI : IsProbabilityMeasure (stdGaussianMeasure n) := sf_gaussian_probability hf hT
  let μ := stdGaussianMeasure n
  let J := jacobianMat T
  let hJ := fun x => (hT.jac_bounds x).1
  let S := SMat J hJ
  let hS := SMat_isHermitian J hJ
  have hcJ : ∀ i j, Continuous (fun x => J x i j) := fun i j => by
    have hi : ContDiff ℝ 1 (fun x => T x i) := ((contDiff_pi.mp hT.smooth) i).of_le (by simp)
    exact (hi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hbJ : ∀ x k, (hJ x).eigenvalues k ∈ Icc c_min c_max := fun x k =>
    ⟨sf_eigen_lower (hJ x) (hT.jac_bounds x).2.1 k, sf_eigen_upper (hJ x) (hT.jac_bounds x).2.2 k⟩
  have hlog_c : ContinuousOn (fun y => Real.log c0Const - Real.log y) (Icc c_min c_max) :=
    continuousOn_const.sub (continuous_id.continuousOn.log fun t ht => (hT.c_min_pos.trans_le ht.1).ne')
  let E : ℝ → Set (Vec n) := fun a => {x | ∃ r : Fin n, (hS x).eigenvalues r = 2 * a}
  have hE_closed : ∀ a : ℝ, IsClosed (E a) := fun a => by
    have heq : E a = (fun x => (S x - (2 * a) • (1 : Matrix (Fin n) (Fin n) ℝ)).det) ⁻¹' {0} := by
      ext x; simp only [E, mem_setOf_eq, mem_preimage, mem_singleton_iff]
      rw [sf_det_sub_smul (S x) (hS x) (2 * a), Finset.prod_eq_zero_iff]
      exact ⟨fun ⟨r, hr⟩ => ⟨r, Finset.mem_univ r, sub_eq_zero.mpr hr⟩,
        fun ⟨r, _, hr⟩ => ⟨r, sub_eq_zero.mp hr⟩⟩
    rw [heq]
    have hS_cont : Continuous S := continuous_pi fun i => continuous_pi fun j =>
      sf_sym_continuous J hJ hcJ hbJ (fun y => Real.log c0Const - Real.log y) hlog_c i j
    exact isClosed_singleton.preimage ((hS_cont.sub continuous_const).matrix_det)
  have hbad_count : {a : ℝ | μ (E a) ≠ 0}.Countable := by
    have hsub : {a : ℝ | μ (E a) ≠ 0} ⊆ ⋃ m : ℕ, {a : ℝ | (1 / ((m : ℝ) + 1)) ≤ (μ (E a)).toReal} := by
      intro a ha
      have hpos : 0 < (μ (E a)).toReal := ENNReal.toReal_pos ha (measure_ne_top μ _)
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (μ (E a)).toReal)
      refine mem_iUnion.mpr ⟨m, ?_⟩
      rw [mem_setOf_eq, div_le_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ hpos).mp hm
      linarith
    refine (Set.countable_iUnion fun m : ℕ => ?_).mono hsub
    refine Set.Finite.countable ?_
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := (Set.Infinite.exists_subset_card_eq (Set.not_finite.mp hinf) (n * (m + 1) + 1))
    have hpt : ∀ x : Vec n, ∑ a ∈ F, (E a).indicator (fun _ => (1 : ℝ)) x ≤ (n : ℝ) := fun x => by
      let Sx : Finset ℝ := Finset.univ.image (fun r : Fin n => (hS x).eigenvalues r / 2)
      have hsub_x : F.filter (fun a => x ∈ E a) ⊆ Sx := fun a ha => by
        obtain ⟨r, hr⟩ := (Finset.mem_filter.mp ha).2
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, by linarith⟩
      have hsum_eq : ∑ a ∈ F, (E a).indicator (fun _ => (1 : ℝ)) x = ((F.filter (fun a => x ∈ E a)).card : ℝ) := by
        simp [Set.indicator_apply, Finset.sum_filter]
      rw [hsum_eq]
      have hle : (F.filter (fun a => x ∈ E a)).card ≤ n :=
        (Finset.card_le_card hsub_x).trans ((Finset.card_image_le).trans (by simp))
      exact_mod_cast hle
    have hint_a : ∀ a ∈ F, Integrable ((E a).indicator (fun _ => (1 : ℝ))) μ := fun a _ =>
      (integrable_const (1 : ℝ)).indicator (hE_closed a).measurableSet
    have hm_int := integral_mono (integrable_finsetSum F hint_a) (integrable_const (n : ℝ)) hpt
    rw [integral_finsetSum F hint_a, integral_const, probReal_univ, one_smul] at hm_int
    have hsum_L : (F.card : ℝ) / ((m : ℝ) + 1) ≤ ∑ a ∈ F, ∫ x, (E a).indicator (fun _ => (1 : ℝ)) x ∂μ := by
      have hterm : ∀ a ∈ F, 1 / ((m : ℝ) + 1) ≤ ∫ x, (E a).indicator (fun _ => (1 : ℝ)) x ∂μ := fun a ha => by
        rw [integral_indicator (hE_closed a).measurableSet, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        exact hFsub ha
      calc (F.card : ℝ) / ((m : ℝ) + 1) = ∑ _a ∈ F, (1 / ((m : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum hterm
    have hcontra : (n : ℝ) * ((m : ℝ) + 1) + 1 ≤ (n : ℝ) * ((m : ℝ) + 1) := by
      have h1 : (F.card : ℝ) / ((m : ℝ) + 1) ≤ (n : ℝ) := hsum_L.trans hm_int
      rw [div_le_iff₀ (by positivity)] at h1
      rw [hFcard] at h1; push_cast at h1; linarith
    linarith
  have hne : ((Ioo lo (lo + 1)) \ {a : ℝ | μ (E a) ≠ 0}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
    have hvol0 : (volume : Measure ℝ) (Ioo lo (lo + 1)) = 0 :=
      (hbad_count.mono hemp).measure_zero volume
    rw [Real.volume_Ioo] at hvol0
    have h1 : ENNReal.ofReal ((lo + 1) - lo) = 1 := by simp
    rw [h1] at hvol0
    exact one_ne_zero hvol0
  obtain ⟨a, ha_mem, ha_good⟩ := hne
  exact ⟨a, ha_mem, by simpa using ha_good⟩

private lemma sf_spectral_sobolev (hGauss : GaussianSobolevInputs)
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max) :
    let J := jacobianMat T
    let hJ := fun x => (hT.jac_bounds x).1
    let S := SMat J hJ
    let hS := SMat_isHermitian J hJ
    let D := sfD S hS
    let μ := stdGaussianMeasure n
    (∀ i j, ContDiff ℝ 1 (fun x => D x i j) ∧
      Integrable (fun x => eucSqNorm (gradVec (fun y => D y i j) x)) μ) ∧
    ∀ a : ℝ, 1 ≤ a →
      μ {x | ∃ r : Fin n, (hS x).eigenvalues r = 2 * a} = 0 →
      matL2Sq (sfCenter (sfZ S hS a)) ≤ matGradL2Sq (sfZ S hS a) := by
  haveI : IsProbabilityMeasure (stdGaussianMeasure n) := sf_gaussian_probability hf hT
  let J := jacobianMat T
  let hJ := fun x => (hT.jac_bounds x).1
  let S := SMat J hJ
  let hS := SMat_isHermitian J hJ
  let D := sfD S hS
  let μ := stdGaussianMeasure n
  have hcJ : ∀ i j, Continuous (fun x => J x i j) := fun i j => by
    have hi : ContDiff ℝ 1 (fun x => T x i) := ((contDiff_pi.mp hT.smooth) i).of_le (by simp)
    exact (hi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hbJ : ∀ x k, (hJ x).eigenvalues k ∈ Icc c_min c_max := fun x k =>
    ⟨sf_eigen_lower (hJ x) (hT.jac_bounds x).2.1 k, sf_eigen_upper (hJ x) (hT.jac_bounds x).2.2 k⟩
  have hlog_c : ContinuousOn (fun y => Real.log c0Const - Real.log y) (Icc c_min c_max) :=
    continuousOn_const.sub (continuous_id.continuousOn.log fun t ht => (hT.c_min_pos.trans_le ht.1).ne')
  have hS_cont : ∀ i j, Continuous (fun x => S x i j) := fun i j =>
    sf_sym_continuous J hJ hcJ hbJ (fun y => Real.log c0Const - Real.log y) hlog_c i j
  let B_S := |Real.log c0Const| + |Real.log c_min| + |Real.log c_max|
  have hlog_bd : ∀ x k, |Real.log c0Const - Real.log ((hJ x).eigenvalues k)| ≤ B_S := fun x k => by
    have hl := (hbJ x k).1
    have hu := (hbJ x k).2
    have hp : 0 < (hJ x).eigenvalues k := hT.c_min_pos.trans_le hl
    have h₁ := Real.log_le_log hT.c_min_pos hl
    have h₂ := Real.log_le_log hp hu
    dsimp only [B_S]; rw [abs_le]
    constructor <;> linarith [le_abs_self (Real.log c0Const), neg_le_abs (Real.log c0Const),
      le_abs_self (Real.log c_max), neg_le_abs (Real.log c_min),
      abs_nonneg (Real.log c_min), abs_nonneg (Real.log c_max)]
  have hS_bd : ∀ (g : ℝ → ℝ), Continuous g → ∃ M : ℝ, 0 ≤ M ∧ ∀ x i j, |symMatFun (S x) (hS x) g i j| ≤ M := fun g hg => by
    have hB0 : 0 ≤ B_S := by dsimp [B_S]; positivity
    have hcomp : IsCompact (Icc (-B_S) B_S) := isCompact_Icc
    have hne : (Icc (-B_S) B_S).Nonempty := ⟨0, by linarith, hB0⟩
    obtain ⟨t₀, _, ht₀⟩ := hcomp.exists_isMaxOn hne (hg.abs.continuousOn)
    refine ⟨|g t₀|, abs_nonneg _, fun x i j => ?_⟩
    have hcomp : symMatFun (S x) (hS x) g =
        symMatFun (J x) (hJ x) (fun y => g (Real.log c0Const - Real.log y)) :=
      sf_sym_comp (hJ x) (fun y => Real.log c0Const - Real.log y) g (hS x)
    rw [hcomp]
    exact sf_spectral_entry (hJ x) (fun y => g (Real.log c0Const - Real.log y))
      (fun k => ht₀ (abs_le.mp (hlog_bd x k))) i j
  constructor
  · -- Part 1: `D` is `C¹` with square-integrable gradient
    let φP : ℝ → ℝ := fun y => PFun (Real.log c0Const - Real.log y)
    have hφP_c1 : ContDiffOn ℝ 1 φP (Ioi 0) := sf_p_contDiff_one.comp_contDiffOn sf_log_contDiffOn
    have hPS_eq : ∀ x, symMatFun (S x) (hS x) PFun = symMatFun (J x) (hJ x) φP := fun x =>
      sf_sym_comp (hJ x) (fun y => Real.log c0Const - Real.log y) PFun (hS x)
    have hPS_cd := (symMatFun_contDiff_one_and_deriv hT φP hφP_c1).1
    have hPS_grad_all := symMatFun_grad_integrable hn hV hf hT φP hφP_c1
    obtain ⟨Cexp, _, hexp⟩ := sf_gaussian_exp
    have hc0_le2 : c0Const ≤ 2 := by
      unfold c0Const
      have h1 : 6 / Real.pi ≤ 4 := by
        rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
      calc Real.sqrt (6 / Real.pi) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h1
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hPQ_cd : ∀ i j, ContDiff ℝ 1 (fun x : Vec n => Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2)) i j) := fun i j => by
      by_cases hij : i = j
      · subst hij
        have heq : (fun x : Vec n => Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2)) i i) =
            fun x => PFun ((x i) ^ 2 / 2) := funext fun x => Matrix.diagonal_apply_eq _ i
        rw [heq]
        exact sf_p_contDiff_one.comp (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).pow 2).div_const 2)
      · have heq : (fun x : Vec n => Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2)) i j) = fun _ => 0 :=
          funext fun x => Matrix.diagonal_apply_ne _ hij
        rw [heq]; exact contDiff_const
    intro i j
    have hD_eq : (fun x => D x i j) = fun x => symMatFun (J x) (hJ x) φP i j -
        Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2)) i j :=
      funext fun x => by dsimp only [D, sfD, Matrix.sub_apply]; rw [hPS_eq x]
    have hD_cd : ContDiff ℝ 1 (fun x => D x i j) := by rw [hD_eq]; exact (hPS_cd i j).sub (hPQ_cd i j)
    refine ⟨hD_cd, ?_⟩
    have hPS_grad_ij : Integrable (fun x => eucSqNorm (gradVec (fun y => symMatFun (J y) (hJ y) φP i j) x)) μ :=
      hPS_grad_all.mono'
        (continuous_finsetSum _ fun k _ => (((hPS_cd i j).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
          unfold eucSqNorm gradVec
          exact (Finset.single_le_sum (f := fun b => ∑ k, (matPartialDeriv (fun y => symMatFun (J y) (hJ y) φP) k x i b) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (f := fun a => ∑ b, ∑ k, (matPartialDeriv (fun y => symMatFun (J y) (hJ y) φP) k x a b) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
    have hPQ_grad_ij : Integrable (fun x => eucSqNorm (gradVec (fun y => Matrix.diagonal (fun k => PFun ((y k) ^ 2 / 2)) i j) x)) μ := by
      by_cases hij : i = j
      · subst hij
        have heq_f : (fun y : Vec n => Matrix.diagonal (fun k => PFun ((y k) ^ 2 / 2)) i i) =
            fun y => PFun ((y i) ^ 2 / 2) := funext fun y => Matrix.diagonal_apply_eq _ i
        rw [heq_f]
        have hpd : ∀ x k, partialDeriv (fun y : Vec n => PFun ((y i) ^ 2 / 2)) k x =
            if k = i then deriv PFun ((x i) ^ 2 / 2) * x i else 0 := fun x k => by
          have hcd1 : ContDiff ℝ 1 (fun y : Vec n => PFun ((y i) ^ 2 / 2)) :=
            sf_p_contDiff_one.comp (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).pow 2).div_const 2)
          have hl : HasDerivAt (fun t : ℝ => x + t • stdBasis k) (stdBasis k) 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (stdBasis k)).const_add x
          have hx0 : x + (0 : ℝ) • stdBasis k = x := by simp
          have h1 := (show HasFDerivAt (fun y : Vec n => PFun ((y i) ^ 2 / 2))
            (fderiv ℝ (fun y : Vec n => PFun ((y i) ^ 2 / 2)) x) (x + (0 : ℝ) • stdBasis k) by
            rw [hx0]; exact (hcd1.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt 0 hl
          change HasDerivAt (fun t : ℝ => PFun (((x + t • stdBasis k) i) ^ 2 / 2))
            (partialDeriv (fun y : Vec n => PFun ((y i) ^ 2 / 2)) k x) 0 at h1
          by_cases hki : k = i
          · subst hki; rw [if_pos rfl]
            have hline : (fun t : ℝ => PFun (((x + t • stdBasis k) k) ^ 2 / 2)) =
                fun t => PFun ((x k + t) ^ 2 / 2) := funext fun t => by simp [stdBasis, Pi.single_apply]
            have hsq : HasDerivAt (fun t : ℝ => (x k + t) ^ 2 / 2) (x k) 0 := by
              have ha := ((hasDerivAt_id' (0 : ℝ)).const_add (x k)).pow 2
              convert ha.div_const 2 using 1; ring
            have h2 := (sf_p_diff ((x k + 0) ^ 2 / 2)).hasDerivAt.comp (0 : ℝ) hsq
            change HasDerivAt (fun t : ℝ => PFun ((x k + t) ^ 2 / 2))
              (deriv PFun ((x k + 0) ^ 2 / 2) * x k) 0 at h2
            rw [hline] at h1
            have hu := h1.unique h2
            simpa using hu
          · rw [if_neg hki]
            have hline : (fun t : ℝ => PFun (((x + t • stdBasis k) i) ^ 2 / 2)) =
                fun _ => PFun ((x i) ^ 2 / 2) := funext fun t => by simp [stdBasis, Pi.single_apply, Ne.symm hki]
            rw [hline] at h1; exact h1.unique (hasDerivAt_const 0 _)
        have hderiv_le : ∀ s : ℝ, 0 ≤ s → (deriv PFun s) ^ 2 ≤ 4 := fun s hs => by
          obtain ⟨_, _, hi, _⟩ := section_9_scalar_identities
          have hM := (hi s).2.2.2.2.2.1
          have hM0 := (hi s).2.2.2.2.1
          rw [hM, Real.sq_sqrt hM0.le]
          have htk := (sf_p_slope s).2.2.1
          have ht0 := (sf_p_slope s).1
          have ht_le : tFun s ≤ c0Const := by
            unfold tFun
            have h1 : (∫ v in (0 : ℝ)..1, Real.exp (-s * v ^ 2)) ≤ ∫ _v in (0 : ℝ)..1, (1 : ℝ) :=
              intervalIntegral.integral_mono_on zero_le_one
                ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 1)
                (continuous_const.intervalIntegrable 0 1)
                fun v _ => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg v))
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
            nlinarith [sf_c0_pos]
          have hk0 : 0 ≤ kFun s := by
            unfold kFun; exact mul_nonneg sf_c0_pos.le
              (intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity)
          have hM_le : MFun s ≤ (tFun s) ^ 2 := by unfold MFun; nlinarith
          nlinarith
        have hq := (sf_gaussian_quadratic i Cexp (hexp n i)).2
        have hx2_int : Integrable (fun x : Vec n => (x i) ^ 2) μ :=
          (hq.const_mul 4 |>.add (integrable_const 1)).mono'
            ((continuous_apply i).pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg ((x i) ^ 2 - 1)])
        refine (hx2_int.const_mul 4).mono'
          (continuous_finsetSum _ fun k _ =>
            ((((sf_p_contDiff_one.comp (((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).pow 2).div_const 2)).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)).aestronglyMeasurable
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
        have hgrad_eq : eucSqNorm (gradVec (fun y : Vec n => PFun ((y i) ^ 2 / 2)) x) =
            (deriv PFun ((x i) ^ 2 / 2)) ^ 2 * (x i) ^ 2 := by
          unfold eucSqNorm gradVec
          simp [hpd, ite_pow, mul_pow]
        rw [hgrad_eq]
        exact mul_le_mul_of_nonneg_right (hderiv_le _ (by positivity)) (sq_nonneg _)
      · have heq_f : (fun y : Vec n => Matrix.diagonal (fun k => PFun ((y k) ^ 2 / 2)) i j) = fun _ => 0 :=
          funext fun y => Matrix.diagonal_apply_ne _ hij
        rw [heq_f]
        have h0 : ∀ x, eucSqNorm (gradVec (fun _ : Vec n => (0 : ℝ)) x) = 0 := fun x => by
          simp [eucSqNorm, gradVec, partialDeriv, fderiv_const]
        simp_rw [h0]; exact integrable_const 0
    have hpd_sub : ∀ x k, partialDeriv (fun y => D y i j) k x =
        partialDeriv (fun y => symMatFun (J y) (hJ y) φP i j) k x -
          partialDeriv (fun y => Matrix.diagonal (fun l => PFun ((y l) ^ 2 / 2)) i j) k x := fun x k => by
      have h1 := ((hPS_cd i j).differentiable (by simp) x).hasFDerivAt
      have h2 := ((hPQ_cd i j).differentiable (by simp) x).hasFDerivAt
      have h3 : fderiv ℝ (fun y => D y i j) x =
          fderiv ℝ (fun y => symMatFun (J y) (hJ y) φP i j) x -
            fderiv ℝ (fun y => Matrix.diagonal (fun l => PFun ((y l) ^ 2 / 2)) i j) x := by
        rw [hD_eq]; exact (h1.sub h2).fderiv
      exact congrArg (fun L : Vec n →L[ℝ] ℝ => L (stdBasis k)) h3
    refine ((hPS_grad_ij.add hPQ_grad_ij).const_mul 2).mono'
      (continuous_finsetSum _ fun k _ => (((hD_cd).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]; dsimp only [Pi.add_apply]
    unfold eucSqNorm gradVec; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hpd_sub x k]
    nlinarith [sq_nonneg (partialDeriv (fun y => symMatFun (J y) (hJ y) φP i j) k x +
      partialDeriv (fun y => Matrix.diagonal (fun l => PFun ((y l) ^ 2 / 2)) i j) k x)]
  · -- Part 2: `sf_Z_poincare` under `hno_atom`
    intro a ha hno_atom
    let Z := sfZ S hS a
    have hE_J := nablaJ_integrable hn hV hf hT
    let rδ : ℝ → ℝ → ℝ := fun δ s => (1 / 2) * ((s - 2 * a) + Real.sqrt ((s - 2 * a) ^ 2 + δ ^ 2))
    have hrδ_deriv : ∀ δ > 0, ∀ s, HasDerivAt (rδ δ)
        ((1 / 2) * (1 + (s - 2 * a) / Real.sqrt ((s - 2 * a) ^ 2 + δ ^ 2))) s := fun δ hδ s => by
      have hpos : (s - 2 * a) ^ 2 + δ ^ 2 ≠ 0 := by positivity
      have h1 : HasDerivAt (fun t : ℝ => t - 2 * a) 1 s := (hasDerivAt_id' s).sub_const (2 * a)
      have h2 : HasDerivAt (fun t : ℝ => (t - 2 * a) ^ 2 + δ ^ 2) (2 * (s - 2 * a)) s := by
        simpa using (h1.pow 2).add_const (δ ^ 2)
      have h3 : HasDerivAt (fun t : ℝ => Real.sqrt ((t - 2 * a) ^ 2 + δ ^ 2))
          ((s - 2 * a) / Real.sqrt ((s - 2 * a) ^ 2 + δ ^ 2)) s := by
        have hcomp := (Real.hasDerivAt_sqrt hpos).comp s h2
        refine hcomp.congr_deriv ?_
        have hrt : Real.sqrt ((s - 2 * a) ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hrt]
      exact (h1.add h3).const_mul (1 / 2)
    have hrδ_c1 : ∀ δ > 0, ContDiff ℝ 1 (rδ δ) := fun δ hδ => by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun s => (hrδ_deriv δ hδ s).differentiableAt, ?_⟩
      have hd : deriv (rδ δ) = fun s => (1 / 2) * (1 + (s - 2 * a) / Real.sqrt ((s - 2 * a) ^ 2 + δ ^ 2)) :=
        funext fun s => (hrδ_deriv δ hδ s).deriv
      rw [hd]
      exact continuous_const.mul (continuous_const.add ((continuous_id.sub continuous_const).div
        (((continuous_id.sub continuous_const).pow 2).add continuous_const).sqrt
        fun s => (Real.sqrt_pos.mpr (by positivity : 0 < (s - 2 * a) ^ 2 + δ ^ 2)).ne'))
    have hrδ_deriv_bd : ∀ δ > 0, ∀ s, 0 ≤ deriv (rδ δ) s ∧ deriv (rδ δ) s ≤ 1 := fun δ hδ s => by
      rw [(hrδ_deriv δ hδ s).deriv]
      have hrt : 0 < Real.sqrt ((s - 2 * a) ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have habs : |s - 2 * a| ≤ Real.sqrt ((s - 2 * a) ^ 2 + δ ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      have h1 := (abs_le.mp habs).1
      have h2 := (abs_le.mp habs).2
      constructor
      · have : -1 ≤ (s - 2 * a) / Real.sqrt ((s - 2 * a) ^ 2 + δ ^ 2) := (le_div_iff₀ hrt).mpr (by linarith)
        linarith
      · have : (s - 2 * a) / Real.sqrt ((s - 2 * a) ^ 2 + δ ^ 2) ≤ 1 := (div_le_iff₀ hrt).mpr (by linarith)
        linarith
    have hrδ_approx : ∀ δ > 0, ∀ s, |rδ δ s - max (s - 2 * a) 0| ≤ δ / 2 := fun δ hδ s => by
      have hmax : max (s - 2 * a) 0 = (1 / 2) * ((s - 2 * a) + |s - 2 * a|) := by
        rcases le_total (s - 2 * a) 0 with h | h
        · rw [max_eq_right h, abs_of_nonpos h]; ring
        · rw [max_eq_left h, abs_of_nonneg h]; ring
      rw [hmax]; dsimp only [rδ]
      have hdiff : (1 / 2) * ((s - 2 * a) + Real.sqrt ((s - 2 * a) ^ 2 + δ ^ 2)) -
          (1 / 2) * ((s - 2 * a) + |s - 2 * a|) =
          (1 / 2) * (Real.sqrt ((s - 2 * a) ^ 2 + δ ^ 2) - |s - 2 * a|) := by ring
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hge : |s - 2 * a| ≤ Real.sqrt ((s - 2 * a) ^ 2 + δ ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hle : Real.sqrt ((s - 2 * a) ^ 2 + δ ^ 2) ≤ |s - 2 * a| + δ := by
        apply sf_sq_bound (by positivity)
        rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_abs (s - 2 * a), abs_nonneg (s - 2 * a)]
      rw [abs_of_nonneg (by linarith)]; linarith
    let δseq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
    have hδ_pos : ∀ m, 0 < δseq m := fun m => by dsimp [δseq]; positivity
    let φm : ℕ → ℝ → ℝ := fun m y => rδ (δseq m) (Real.log c0Const - Real.log y)
    let Zm : ℕ → Vec n → Matrix (Fin n) (Fin n) ℝ := fun m x => symMatFun (J x) (hJ x) (φm m)
    have hφm_c1 : ∀ m, ContDiffOn ℝ 1 (φm m) (Ioi 0) := fun m =>
      (hrδ_c1 (δseq m) (hδ_pos m)).comp_contDiffOn sf_log_contDiffOn
    have hZm_eq : ∀ m x, Zm m x = symMatFun (S x) (hS x) (rδ (δseq m)) := fun m x =>
      (sf_sym_comp (hJ x) (fun y => Real.log c0Const - Real.log y) (rδ (δseq m)) (hS x)).symm
    have hpoin_m : ∀ m, matL2Sq (sfCenter (Zm m)) ≤ matGradL2Sq (Zm m) := fun m => by
      have hcd := (symMatFun_contDiff_one_and_deriv hT (φm m) (hφm_c1 m)).1
      have hgrad_all := symMatFun_grad_integrable hn hV hf hT (φm m) (hφm_c1 m)
      have hZm_bd : ∀ i j, Integrable (fun x => Zm m x i j) μ ∧ Integrable (fun x => (Zm m x i j) ^ 2) μ := fun i j => by
        obtain ⟨M, _, hM⟩ := hS_bd (rδ (δseq m)) (hrδ_c1 _ (hδ_pos m)).continuous
        have h1 : Integrable (fun x => Zm m x i j) μ :=
          (integrable_const M).mono' (hcd i j).continuous.aestronglyMeasurable
            (ae_of_all _ fun x => by rw [Real.norm_eq_abs, hZm_eq m x]; exact hM x i j)
        have h2 : Integrable (fun x => (Zm m x i j) ^ 2) μ :=
          (integrable_const (M ^ 2)).mono' ((hcd i j).continuous.pow 2).aestronglyMeasurable
            (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, hZm_eq m x]
              exact pow_le_pow_left₀ (abs_nonneg _) (hM x i j) 2)
        exact ⟨h1, h2⟩
      have hgrad_ij : ∀ i j, Integrable (fun x => eucSqNorm (gradVec (fun y => Zm m y i j) x)) μ := fun i j =>
        hgrad_all.mono'
          (continuous_finsetSum _ fun k _ => (((hcd i j).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
            unfold eucSqNorm gradVec
            exact (Finset.single_le_sum (f := fun b => ∑ k, (matPartialDeriv (Zm m) k x i b) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
              (Finset.single_le_sum (f := fun a => ∑ b, ∑ k, (matPartialDeriv (Zm m) k x a b) ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
      have hsum_le : ∑ i : Fin n, ∑ j : Fin n, ∫ x, (Zm m x i j - sfMean (Zm m) i j) ^ 2 ∂μ ≤
          ∑ i : Fin n, ∑ j : Fin n, ∫ x, eucSqNorm (gradVec (fun y => Zm m y i j) x) ∂μ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          hGauss.poincare (fun x => Zm m x i j) (hcd i j) (hZm_bd i j).2 (hgrad_ij i j)
      have hL_eq : ∑ i : Fin n, ∑ j : Fin n, ∫ x, (Zm m x i j - sfMean (Zm m) i j) ^ 2 ∂μ =
          ∫ x, ∑ i, ∑ j, (sfCenter (Zm m) x i j) ^ 2 ∂μ :=
        (sf_double_integral (μ := μ) (fun i j x => (Zm m x i j - sfMean (Zm m) i j) ^ 2) (fun i j =>
          (((hZm_bd i j).2.add (integrable_const (sfMean (Zm m) i j ^ 2))).const_mul 2).mono'
            (((hcd i j).continuous.sub continuous_const).pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg (Zm m x i j + sfMean (Zm m) i j)]))).2.symm
      have hR_eq : ∑ i : Fin n, ∑ j : Fin n, ∫ x, eucSqNorm (gradVec (fun y => Zm m y i j) x) ∂μ =
          ∫ x, ∑ i, ∑ j, ∑ k, (matPartialDeriv (Zm m) k x i j) ^ 2 ∂μ :=
        (sf_double_integral (μ := μ) (fun i j x => eucSqNorm (gradVec (fun y => Zm m y i j) x)) hgrad_ij).2.symm
      unfold matL2Sq matGradL2Sq
      rw [← hL_eq, ← hR_eq]
      exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have hZm_diff_pt : ∀ m x i j, |Zm m x i j - Z x i j| ≤ δseq m / 2 := fun m x i j => by
      rw [hZm_eq m x]
      have hsub : symMatFun (S x) (hS x) (rδ (δseq m)) - Z x =
          symMatFun (S x) (hS x) (fun s => rδ (δseq m) s - max (s - 2 * a) 0) := by
        dsimp only [Z, sfZ]; unfold symMatFun; rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext r s; simp [Matrix.diagonal_apply]; split_ifs <;> simp
      have hij : symMatFun (S x) (hS x) (rδ (δseq m)) i j - Z x i j =
          symMatFun (S x) (hS x) (fun s => rδ (δseq m) s - max (s - 2 * a) 0) i j := by rw [← hsub]; rfl
      rw [hij]
      exact sf_spectral_entry (hS x) (fun s => rδ (δseq m) s - max (s - 2 * a) 0)
        (fun r => hrδ_approx (δseq m) (hδ_pos m) _) i j
    have hδ_tendsto : Tendsto δseq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hL_tendsto : Tendsto (fun m => matL2Sq (sfCenter (Zm m))) atTop (𝓝 (matL2Sq (sfCenter Z))) := by
      obtain ⟨MZ, _, hMZ⟩ := hS_bd (fun s => max (s - 2 * a) 0)
        ((continuous_id.sub continuous_const).max continuous_const)
      have hZ_lim : ∀ x i j, Tendsto (fun m => Zm m x i j) atTop (𝓝 (Z x i j)) := fun x i j => by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (g := fun m => δseq m / 2) (fun _ => norm_nonneg _) (fun m => ?_) ?_)
        · simpa [Real.norm_eq_abs] using hZm_diff_pt m x i j
        · have h : Tendsto (fun m => δseq m / 2) atTop (𝓝 (0 / 2)) := hδ_tendsto.div_const 2
          rwa [zero_div] at h
      have hZm_uni : ∀ m x i j, |Zm m x i j| ≤ MZ + 1 := fun m x i j => by
        have h1 := hZm_diff_pt m x i j
        have h2 : |Z x i j| ≤ MZ := hMZ x i j
        have h3 : δseq m / 2 ≤ 1 := by
          dsimp [δseq]; rw [div_le_iff₀ (by norm_num)]
          have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          rw [div_le_iff₀ (by positivity)]; linarith
        have := abs_sub_abs_le_abs_sub (Zm m x i j) (Z x i j); linarith
      have hmean_lim : ∀ i j, Tendsto (fun m => sfMean (Zm m) i j) atTop (𝓝 (sfMean Z i j)) := fun i j =>
        tendsto_integral_of_dominated_convergence (fun _ => MZ + 1)
          (fun m => ((symMatFun_contDiff_one_and_deriv hT (φm m) (hφm_c1 m)).1 i j).continuous.aestronglyMeasurable)
          (integrable_const _)
          (fun m => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hZm_uni m x i j)
          (ae_of_all _ fun x => hZ_lim x i j)
      unfold matL2Sq
      refine Tendsto.const_mul (1 / (n : ℝ)) ?_
      refine tendsto_integral_of_dominated_convergence (fun _ => (n : ℝ) * (n : ℝ) * (2 * (MZ + 1)) ^ 2)
        (fun m => (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (((symMatFun_contDiff_one_and_deriv hT (φm m) (hφm_c1 m)).1 i j).continuous.sub continuous_const).pow 2).aestronglyMeasurable)
        (integrable_const _) (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (sfCenter (Zm m) x i j) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.norm_of_nonneg hnn]
        calc ∑ i : Fin n, ∑ j : Fin n, (sfCenter (Zm m) x i j) ^ 2
            ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * (MZ + 1)) ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                have h1 := hZm_uni m x i j
                have h2 : |sfMean (Zm m) i j| ≤ MZ + 1 := by
                  dsimp only [sfMean, Matrix.of_apply]
                  have hle := norm_integral_le_integral_norm (f := fun y => Zm m y i j) (μ := μ)
                  rw [Real.norm_eq_abs] at hle
                  refine hle.trans ((integral_mono ((integrable_const (MZ + 1)).mono'
                    ((symMatFun_contDiff_one_and_deriv hT (φm m) (hφm_c1 m)).1 i j).continuous.aestronglyMeasurable.norm
                    (ae_of_all _ fun y => by rw [norm_norm, Real.norm_eq_abs]; exact hZm_uni m y i j))
                    (integrable_const _) (fun y => by rw [Real.norm_eq_abs]; exact hZm_uni m y i j)).trans
                    (by simp [integral_const]))
                dsimp only [sfCenter, Matrix.sub_apply]; linarith [abs_sub (Zm m x i j) (sfMean (Zm m) i j)]
          _ = (n : ℝ) * (n : ℝ) * (2 * (MZ + 1)) ^ 2 := by simp [mul_assoc]
      · exact sf_tendsto_finset_sum Finset.univ fun i _ => sf_tendsto_finset_sum Finset.univ fun j _ =>
          ((hZ_lim x i j).sub (hmean_lim i j)).pow 2
    have hgrad_formula : ∀ (ψ : ℝ → ℝ) (hψ : ContDiffOn ℝ 1 ψ (Ioi 0)) (x : Vec n),
        ∑ i, ∑ j, ∑ k, (matPartialDeriv (fun y => symMatFun (J y) (hJ y) ψ) k x i j) ^ 2 =
          ∑ r, ∑ s, ∑ k, kDD ψ ((hJ x).eigenvalues r) ((hJ x).eigenvalues s) ^ 2 *
            ((Matrix.transpose (hJ x).eigenvectorUnitary.val * matPartialDeriv J k x * (hJ x).eigenvectorUnitary.val) r s) ^ 2 := by
      intro ψ hψ x
      let U := (hJ x).eigenvectorUnitary.val
      have hderiv := (symMatFun_contDiff_one_and_deriv hT ψ hψ).2 x
      have hstep_k : ∀ k : Fin n,
          ∑ i, ∑ j, (matPartialDeriv (fun y => symMatFun (J y) (hJ y) ψ) k x i j) ^ 2 =
            ∑ r, ∑ s, kDD ψ ((hJ x).eigenvalues r) ((hJ x).eigenvalues s) ^ 2 *
              ((Matrix.transpose U * matPartialDeriv J k x * U) r s) ^ 2 := fun k => by
        let A := matPartialDeriv (fun y => symMatFun (J y) (hJ y) ψ) k x
        have hfrob : ∑ i, ∑ j, (A i j) ^ 2 = ∑ r, ∑ s, ((Matrix.transpose U * A * U) r s) ^ 2 := by
          have h1 : ∀ X : Matrix (Fin n) (Fin n) ℝ, ∑ i, ∑ j, (X i j) ^ 2 = (Matrix.transpose X * X).trace := fun X => by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
            exact Finset.sum_comm
          rw [h1 A, h1 (Matrix.transpose U * A * U), Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          calc (Matrix.transpose A * A).trace
              = (Matrix.transpose U * (Matrix.transpose A * A) * U).trace := by
                rw [Matrix.trace_mul_cycle, (sf_orthogonal (hJ x)).2, Matrix.one_mul]
            _ = (Matrix.transpose U * Matrix.transpose A * (U * Matrix.transpose U) * A * U).trace := by
                rw [(sf_orthogonal (hJ x)).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [hfrob]; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        have hd := hderiv k r s; dsimp only at hd; rw [hd, mul_pow]
      calc ∑ i, ∑ j, ∑ k, (matPartialDeriv (fun y => symMatFun (J y) (hJ y) ψ) k x i j) ^ 2
          = ∑ i, ∑ k, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, _ := Finset.sum_comm
        _ = ∑ k, ∑ r, ∑ s, kDD ψ ((hJ x).eigenvalues r) ((hJ x).eigenvalues s) ^ 2 *
              ((Matrix.transpose U * matPartialDeriv J k x * U) r s) ^ 2 := Finset.sum_congr rfl fun k _ => hstep_k k
        _ = ∑ r, ∑ k, ∑ s, _ := Finset.sum_comm
        _ = ∑ r, ∑ s, ∑ k, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hkDD_φm_bd : ∀ m u, u ∈ Icc c_min c_max → ∀ v, v ∈ Icc c_min c_max →
        |kDD (φm m) u v| ≤ 1 / c_min := fun m u hu v hv => by
      have hderiv_φ : ∀ t ∈ Icc c_min c_max, HasDerivAt (φm m)
          (deriv (rδ (δseq m)) (Real.log c0Const - Real.log t) * (-t⁻¹)) t := fun t ht => by
        have ht_pos : 0 < t := hT.c_min_pos.trans_le ht.1
        have h1 : HasDerivAt (fun y : ℝ => Real.log c0Const - Real.log y) (-t⁻¹) t := by
          have h := (hasDerivAt_const t (Real.log c0Const)).sub (Real.hasDerivAt_log ht_pos.ne')
          exact h.congr_deriv (zero_sub _)
        exact ((hrδ_deriv (δseq m) (hδ_pos m) _).congr_deriv (hrδ_deriv (δseq m) (hδ_pos m) _).deriv.symm).comp t h1
      have hd_bd : ∀ t ∈ Icc c_min c_max, |deriv (rδ (δseq m)) (Real.log c0Const - Real.log t) * (-t⁻¹)| ≤ 1 / c_min := fun t ht => by
        have ht_pos : 0 < t := hT.c_min_pos.trans_le ht.1
        rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr ht_pos), abs_of_nonneg (hrδ_deriv_bd _ (hδ_pos m) _).1]
        calc deriv (rδ (δseq m)) (Real.log c0Const - Real.log t) * t⁻¹
            ≤ 1 * t⁻¹ := mul_le_mul_of_nonneg_right (hrδ_deriv_bd _ (hδ_pos m) _).2 (inv_nonneg.mpr ht_pos.le)
          _ = t⁻¹ := one_mul _
          _ ≤ 1 / c_min := by rw [one_div]; exact inv_anti₀ hT.c_min_pos ht.1
      by_cases huv : u = v
      · subst huv; rw [kDD, if_pos rfl, (hderiv_φ u hu).deriv]; exact hd_bd u hu
      · wlog hlt : u < v generalizing u v
        · have hcomm : kDD (φm m) u v = kDD (φm m) v u := by
            unfold kDD
            rw [if_neg huv, if_neg (Ne.symm huv)]
            field_simp [sub_ne_zero.mpr huv, sub_ne_zero.mpr (Ne.symm huv)]; ring
          rw [hcomm]; exact this v hv u hu (Ne.symm huv) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm huv))
        have hsub : Icc u v ⊆ Icc c_min c_max := fun t ht => ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
        have hd_cont : ContinuousOn (fun t => deriv (rδ (δseq m)) (Real.log c0Const - Real.log t) * (-t⁻¹)) (Icc u v) := by
          have h1 : ContinuousOn (deriv (rδ (δseq m))) univ :=
            ((hrδ_c1 _ (hδ_pos m)).continuous_deriv (by simp)).continuousOn
          have h2 : ContinuousOn (fun t : ℝ => Real.log c0Const - Real.log t) (Icc u v) :=
            continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => (hT.c_min_pos.trans_le (hsub ht).1).ne')
          exact (h1.comp h2 (fun _ _ => mem_univ _)).mul
            ((continuousOn_inv₀.mono fun t ht => (hT.c_min_pos.trans_le (hsub ht).1).ne').neg)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
          (fun t ht => hderiv_φ t (hsub (by rwa [uIcc_of_le hlt.le] at ht)))
          (hd_cont.intervalIntegrable_of_Icc hlt.le)
        rw [kDD, if_neg huv, ← hftc, abs_div, abs_of_pos (sub_pos.mpr hlt)]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := 1 / c_min)
          (f := fun t => deriv (rδ (δseq m)) (Real.log c0Const - Real.log t) * (-t⁻¹)) fun t ht => by
            rw [uIoc_of_le hlt.le] at ht; rw [Real.norm_eq_abs]; exact hd_bd t (hsub ⟨ht.1.le, ht.2⟩)
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)] at hnorm
        exact (div_le_iff₀ (sub_pos.mpr hlt)).mpr hnorm
    have hgrad_dom : ∀ m x, ∑ i, ∑ j, ∑ k, (matPartialDeriv (Zm m) k x i j) ^ 2 ≤
        (1 / c_min ^ 2) * ∑ i, ∑ j, ∑ k, (matPartialDeriv J k x i j) ^ 2 := fun m x => by
      rw [hgrad_formula (φm m) (hφm_c1 m) x]
      let U := (hJ x).eigenvectorUnitary.val
      have hrot : ∑ r, ∑ s, ∑ k, ((Matrix.transpose U * matPartialDeriv J k x * U) r s) ^ 2 =
          ∑ i, ∑ j, ∑ k, (matPartialDeriv J k x i j) ^ 2 := by
        have hstep : ∀ k, ∑ r, ∑ s, ((Matrix.transpose U * matPartialDeriv J k x * U) r s) ^ 2 =
            ∑ i, ∑ j, (matPartialDeriv J k x i j) ^ 2 := fun k => by
          have h1 : ∀ X : Matrix (Fin n) (Fin n) ℝ, ∑ i, ∑ j, (X i j) ^ 2 = (Matrix.transpose X * X).trace := fun X => by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
            exact Finset.sum_comm
          rw [h1, h1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          symm
          calc (Matrix.transpose (matPartialDeriv J k x) * matPartialDeriv J k x).trace
              = (Matrix.transpose U * (Matrix.transpose (matPartialDeriv J k x) * matPartialDeriv J k x) * U).trace := by
                rw [Matrix.trace_mul_cycle, (sf_orthogonal (hJ x)).2, Matrix.one_mul]
            _ = (Matrix.transpose U * Matrix.transpose (matPartialDeriv J k x) * (U * Matrix.transpose U) * matPartialDeriv J k x * U).trace := by
                rw [(sf_orthogonal (hJ x)).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
        calc ∑ r, ∑ s, ∑ k, ((Matrix.transpose U * matPartialDeriv J k x * U) r s) ^ 2
            = ∑ r, ∑ k, ∑ s, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k, ∑ r, ∑ s, _ := Finset.sum_comm
          _ = ∑ k, ∑ i, ∑ j, (matPartialDeriv J k x i j) ^ 2 := Finset.sum_congr rfl fun k _ => hstep k
          _ = ∑ i, ∑ k, ∑ j, _ := Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ k, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [← hrot, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hb := hkDD_φm_bd m _ (hbJ x r) _ (hbJ x s)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rwa [sq_abs, one_div_pow] at hsq
    have hgrad_ae_lim : ∀ᵐ x ∂μ,
        Tendsto (fun m => ∑ i, ∑ j, ∑ k, (matPartialDeriv (Zm m) k x i j) ^ 2) atTop
          (𝓝 (∑ i, ∑ j, ∑ k, (matPartialDeriv Z k x i j) ^ 2)) := by
      have hae : ∀ᵐ x ∂μ, ∀ r : Fin n, (hS x).eigenvalues r ≠ 2 * a := by
        rw [ae_iff]
        have hset : {x | ¬∀ r : Fin n, (hS x).eigenvalues r ≠ 2 * a} =
            {x | ∃ r : Fin n, (hS x).eigenvalues r = 2 * a} := by ext x; simp
        rw [hset]; exact hno_atom
      filter_upwards [hae] with x hx
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨r₀, _, hr₀_min⟩ := Finset.exists_min_image Finset.univ (fun r => |(hS x).eigenvalues r - 2 * a|) hne
      let η : ℝ := |(hS x).eigenvalues r₀ - 2 * a| / 2
      have hη_pos : 0 < η := half_pos (abs_pos.mpr (sub_ne_zero.mpr (hx r₀)))
      have hgap_x : ∀ r, 2 * η ≤ |(hS x).eigenvalues r - 2 * a| := fun r => by
        have := hr₀_min r (Finset.mem_univ r); dsimp only [η]; linarith
      let ψ : ℝ → ℝ := fun s =>
        if s ≤ 2 * a - η then 0
        else if 2 * a + η ≤ s then s - 2 * a
        else (s - (2 * a - η)) ^ 2 / (4 * η)
      let ψ' : ℝ → ℝ := fun s =>
        if s ≤ 2 * a - η then 0
        else if 2 * a + η ≤ s then 1
        else (s - (2 * a - η)) / (2 * η)
      have hψ_deriv : ∀ s, HasDerivAt ψ (ψ' s) s := fun s => by
        have hquad_d : ∀ t, HasDerivAt (fun u : ℝ => (u - (2 * a - η)) ^ 2 / (4 * η)) ((t - (2 * a - η)) / (2 * η)) t := fun t => by
          have h1 := ((hasDerivAt_id' t).sub_const (2 * a - η)).pow 2
          convert h1.div_const (4 * η) using 1; field_simp [hη_pos.ne']; ring
        rcases lt_trichotomy s (2 * a - η) with hlt | rfl | hgt
        · have hev : ψ =ᶠ[𝓝 s] fun _ => 0 :=
            Filter.Eventually.mono (Iio_mem_nhds hlt) fun t ht => by
              dsimp only [ψ]; rw [if_pos (le_of_lt ht)]
          rw [show ψ' s = 0 by dsimp [ψ']; rw [if_pos hlt.le]]
          exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
        · rw [show ψ' (2 * a - η) = 0 by dsimp [ψ']; rw [if_pos le_rfl]]
          rw [hasDerivAt_iff_tendsto_slope_zero]
          refine Metric.tendsto_nhds.mpr fun ε hε => eventually_nhdsWithin_iff.mpr
            (Metric.eventually_nhds_iff.mpr ⟨min η (4 * η * ε), by positivity, fun t ht ht0 => ?_⟩)
          rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht0
          rw [Real.dist_eq, sub_zero, smul_eq_mul]
          have hts : |t| < η := lt_of_lt_of_le (by simpa [Real.dist_eq] using ht) (min_le_left _ _)
          have hte : |t| < 4 * η * ε := lt_of_lt_of_le (by simpa [Real.dist_eq] using ht) (min_le_right _ _)
          have hψ0 : ψ (2 * a - η) = 0 := by dsimp [ψ]; rw [if_pos le_rfl]
          rw [hψ0, sub_zero]
          rcases le_or_gt t 0 with htn | htp
          · have hψt : ψ (2 * a - η + t) = 0 := by dsimp [ψ]; rw [if_pos (by linarith)]
            rw [hψt, mul_zero, abs_zero]; exact hε
          · have hψt : ψ (2 * a - η + t) = t ^ 2 / (4 * η) := by
              dsimp only [ψ]; rw [if_neg (by linarith), if_neg (by linarith [(abs_lt.mp hts).2])]; ring_nf
            rw [hψt, show t⁻¹ * (t ^ 2 / (4 * η)) = t / (4 * η) by field_simp [htp.ne'],
              abs_of_pos (div_pos htp (by positivity)), div_lt_iff₀ (by positivity)]
            rw [abs_of_pos htp] at hte; linarith
        · rcases lt_trichotomy s (2 * a + η) with hlt2 | rfl | hgt2
          · have hev : ψ =ᶠ[𝓝 s] fun u => (u - (2 * a - η)) ^ 2 / (4 * η) :=
              Filter.Eventually.mono (Ioo_mem_nhds hgt hlt2) fun t ht => by
                dsimp only [ψ]; rw [if_neg (not_le.mpr ht.1), if_neg (not_le.mpr ht.2)]
            rw [show ψ' s = (s - (2 * a - η)) / (2 * η) by dsimp [ψ']; rw [if_neg (not_le.mpr hgt), if_neg (not_le.mpr hlt2)]]
            exact (hquad_d s).congr_of_eventuallyEq hev
          · rw [show ψ' (2 * a + η) = 1 by dsimp [ψ']; rw [if_neg (by linarith), if_pos le_rfl]]
            rw [hasDerivAt_iff_tendsto_slope_zero]
            refine Metric.tendsto_nhds.mpr fun ε hε => eventually_nhdsWithin_iff.mpr
              (Metric.eventually_nhds_iff.mpr ⟨min η (4 * η * ε), by positivity, fun t ht ht0 => ?_⟩)
            rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht0
            rw [Real.dist_eq, smul_eq_mul]
            have hts : |t| < η := lt_of_lt_of_le (by simpa [Real.dist_eq] using ht) (min_le_left _ _)
            have hte : |t| < 4 * η * ε := lt_of_lt_of_le (by simpa [Real.dist_eq] using ht) (min_le_right _ _)
            have hψ1 : ψ (2 * a + η) = η := by dsimp [ψ]; rw [if_neg (by linarith), if_pos le_rfl]; ring
            rw [hψ1]
            rcases le_or_gt 0 t with htp | htn
            · have hψt : ψ (2 * a + η + t) = η + t := by dsimp [ψ]; rw [if_neg (by linarith), if_pos (by linarith)]; ring
              rw [hψt, show t⁻¹ * (η + t - η) = 1 by field_simp [ht0]; ring, sub_self, abs_zero]; exact hε
            · have hψt : ψ (2 * a + η + t) = (2 * η + t) ^ 2 / (4 * η) := by
                dsimp only [ψ]; rw [if_neg (by linarith [(abs_lt.mp hts).1]), if_neg (by linarith)]; ring_nf
              rw [hψt, show t⁻¹ * ((2 * η + t) ^ 2 / (4 * η) - η) - 1 = t / (4 * η) by field_simp [ht0, hη_pos.ne']; ring,
                abs_div, abs_of_pos (by positivity : 0 < 4 * η), div_lt_iff₀ (by positivity)]
              linarith
          · have hev : ψ =ᶠ[𝓝 s] fun u => u - 2 * a :=
              Filter.Eventually.mono (Ioi_mem_nhds hgt2) fun t ht => by
                dsimp only [ψ]; rw [if_neg (by linarith), if_pos ht.le]
            rw [show ψ' s = 1 by dsimp [ψ']; rw [if_neg (by linarith), if_pos hgt2.le]]
            exact ((hasDerivAt_id' s).sub_const (2 * a)).congr_of_eventuallyEq hev
      have hψ_c1 : ContDiff ℝ 1 ψ := by
        rw [contDiff_one_iff_deriv]
        refine ⟨fun s => (hψ_deriv s).differentiableAt, ?_⟩
        have hd : deriv ψ = ψ' := funext fun s => (hψ_deriv s).deriv
        rw [hd]
        have heq_min : ψ' = fun s => min (max ((s - (2 * a - η)) / (2 * η)) 0) 1 := by
          ext s; dsimp only [ψ']
          split_ifs with h1 h2
          · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), min_eq_left zero_le_one]
          · have hge1 : 1 ≤ (s - (2 * a - η)) / (2 * η) := (one_le_div (by positivity)).mpr (by linarith)
            rw [max_eq_left (by linarith), min_eq_right hge1]
          · push Not at h1 h2
            have h0 : 0 ≤ (s - (2 * a - η)) / (2 * η) := div_nonneg (by linarith) (by positivity)
            have hle1 : (s - (2 * a - η)) / (2 * η) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            rw [max_eq_left h0, min_eq_left hle1]
        rw [heq_min]; fun_prop
      have hψ_eq_max : ∀ s, η ≤ |s - 2 * a| → ψ s = max (s - 2 * a) 0 := fun s hs => by
        dsimp only [ψ]
        rcases le_or_gt s (2 * a - η) with h1 | h1
        · rw [if_pos h1, max_eq_right (by linarith)]
        · have h2 : 2 * a + η ≤ s := by rcases le_abs.mp hs with h | h <;> linarith
          rw [if_neg (not_le.mpr h1), if_pos h2, max_eq_left (by linarith)]
      have hS_frob_cont : Continuous (fun y => ∑ i, ∑ j, (S y i j - S x i j) ^ 2) :=
        continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          ((hS_cont i j).sub continuous_const).pow 2
      have hball : ∀ᶠ y in 𝓝 x, ∑ i, ∑ j, (S y i j - S x i j) ^ 2 < η ^ 2 := by
        have h0 : (∑ i : Fin n, ∑ j : Fin n, (S x i j - S x i j) ^ 2) < η ^ 2 := by simp [sq_pos_of_pos hη_pos]
        exact hS_frob_cont.continuousAt.eventually (gt_mem_nhds h0)
      have hev_Z : ∀ᶠ y in 𝓝 x, Z y = symMatFun (J y) (hJ y) (fun t => ψ (Real.log c0Const - Real.log t)) := by
        filter_upwards [hball] with y hy
        rw [← sf_sym_comp (hJ y) (fun t => Real.log c0Const - Real.log t) ψ (hS y)]
        dsimp only [Z, sfZ]; unfold symMatFun; congr 2; ext r s; simp only [Matrix.diagonal_apply, Function.comp_apply]
        split_ifs with hrs
        · subst hrs
          let μ_r := (hS y).eigenvalues r
          let v : Vec n := fun k => (hS y).eigenvectorUnitary.val k r
          have hv1 : ∑ k, (v k) ^ 2 = 1 := by
            have h := congrFun (congrFun (sf_orthogonal (hS y)).1 r) r
            simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq, v] using h
          have hSy_v : ∀ k, ∑ l, S y k l * v l = μ_r * v k := fun k => by
            let Uy := (hS y).eigenvectorUnitary.val
            have hmul : S y * Uy = Uy * Matrix.diagonal (hS y).eigenvalues := by
              have hsp : S y = Uy * Matrix.diagonal (hS y).eigenvalues * Uy.transpose := (sf_spectral (hS y)).symm
              calc S y * Uy
                  = (Uy * Matrix.diagonal (hS y).eigenvalues * Uy.transpose) * Uy := congrArg (· * Uy) hsp
                _ = Uy * Matrix.diagonal (hS y).eigenvalues * (Uy.transpose * Uy) := by
                    simp only [Matrix.mul_assoc]
                _ = Uy * Matrix.diagonal (hS y).eigenvalues := by
                    rw [(sf_orthogonal (hS y)).1, Matrix.mul_one]
            have hkr := congrFun (congrFun hmul k) r
            rw [Matrix.mul_apply, Matrix.mul_diagonal] at hkr
            simpa [Uy, v, μ_r, mul_comm] using hkr
          have hnorm_diff : ∑ k, (∑ l, (S x k l - (if k = l then μ_r else 0)) * v l) ^ 2 < η ^ 2 := by
            have heq : ∀ k, ∑ l, (S x k l - (if k = l then μ_r else 0)) * v l = ∑ l, (S x k l - S y k l) * v l := fun k => by
              simp_rw [sub_mul, Finset.sum_sub_distrib, hSy_v k]
              congr 1; simp [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
            simp_rw [heq]
            calc ∑ k, (∑ l, (S x k l - S y k l) * v l) ^ 2
                ≤ ∑ k, (∑ l, (S x k l - S y k l) ^ 2) * (∑ l, (v l) ^ 2) :=
                  Finset.sum_le_sum fun k _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
              _ = ∑ k, ∑ l, (S y k l - S x k l) ^ 2 := by
                  simp_rw [hv1, mul_one]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
              _ < η ^ 2 := hy
          have hspec_x : ∑ k, (∑ l, (S x k l - (if k = l then μ_r else 0)) * v l) ^ 2 =
              ∑ q, (∑ k, (hS x).eigenvectorUnitary.val k q * v k) ^ 2 * ((hS x).eigenvalues q - μ_r) ^ 2 := by
            let Ux := (hS x).eigenvectorUnitary.val
            let c : Fin n → ℝ := fun q => ((hS x).eigenvalues q - μ_r) * (∑ l, Ux l q * v l)
            have hsub : symMatFun (S x) (hS x) (fun s => s - μ_r) = S x - μ_r • 1 := by
              have hsp := sf_spectral (hS x)
              have hsc := sf_sym_const (S x) (hS x) μ_r
              have hsb := sf_sym_sub (S x) (hS x) (fun s => s) (fun _ => μ_r)
              rw [hsp, hsc] at hsb; exact hsb.symm
            have hrow : ∀ k, ∑ l, (S x k l - (if k = l then μ_r else 0)) * v l = ∑ q, Ux k q * c q := fun k => by
              have h1 : ∀ l, S x k l - (if k = l then μ_r else 0) =
                  ∑ q, Ux k q * ((hS x).eigenvalues q - μ_r) * Ux l q := fun l => by
                have hkl := congrFun (congrFun hsub k) l
                have hrhs : (S x - μ_r • (1 : Matrix (Fin n) (Fin n) ℝ)) k l =
                    S x k l - (if k = l then μ_r else 0) := by
                  by_cases h : k = l <;> simp [h]
                rw [← hrhs, ← hkl]; unfold symMatFun
                rw [Matrix.mul_apply]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [Matrix.mul_diagonal, Matrix.transpose_apply]
              simp_rw [h1, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              dsimp only [c]; rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => by ring
            simp_rw [hrow]
            calc ∑ k, (∑ q, Ux k q * c q) ^ 2
                = ∑ k, ∑ q₁, ∑ q₂, Ux k q₁ * c q₁ * (Ux k q₂ * c q₂) :=
                  Finset.sum_congr rfl fun k _ => by simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
              _ = ∑ q₁, ∑ k, ∑ q₂, Ux k q₁ * c q₁ * (Ux k q₂ * c q₂) := Finset.sum_comm
              _ = ∑ q₁, ∑ q₂, ∑ k, Ux k q₁ * c q₁ * (Ux k q₂ * c q₂) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ q₁, ∑ q₂, (c q₁ * c q₂) * (Ux.transpose * Ux) q₁ q₂ := by
                  refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
                  rw [Matrix.mul_apply, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun k _ => by simp only [Matrix.transpose_apply]; ring
              _ = ∑ q₁, c q₁ * c q₁ := Finset.sum_congr rfl fun q₁ _ => by
                  rw [(sf_orthogonal (hS x)).1]
                  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              _ = ∑ q, (∑ k, Ux k q * v k) ^ 2 * ((hS x).eigenvalues q - μ_r) ^ 2 :=
                  Finset.sum_congr rfl fun q _ => by dsimp only [c]; ring
          have hw_sum : ∑ q, (∑ k, (hS x).eigenvectorUnitary.val k q * v k) ^ 2 = 1 := by
            let Ux := (hS x).eigenvectorUnitary.val
            simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
            calc ∑ q, ∑ k₁, ∑ k₂, Ux k₁ q * v k₁ * (Ux k₂ q * v k₂)
                = ∑ k₁, ∑ q, ∑ k₂, _ := Finset.sum_comm
              _ = ∑ k₁, ∑ k₂, ∑ q, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ k₁, ∑ k₂, (v k₁ * v k₂) * (Ux * Matrix.transpose Ux) k₁ k₂ := by
                  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
                  rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by simp only [Matrix.transpose_apply]; ring
              _ = ∑ k₁, (v k₁) ^ 2 := Finset.sum_congr rfl fun k₁ _ => by
                  rw [(sf_orthogonal (hS x)).2]
                  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
              _ = 1 := hv1
          have hex_q : ∃ q : Fin n, |(hS x).eigenvalues q - μ_r| < η := by
            by_contra hall; push Not at hall
            have hge : η ^ 2 ≤ ∑ q, (∑ k, (hS x).eigenvectorUnitary.val k q * v k) ^ 2 * ((hS x).eigenvalues q - μ_r) ^ 2 := by
              calc η ^ 2 = (∑ q, (∑ k, (hS x).eigenvectorUnitary.val k q * v k) ^ 2) * η ^ 2 := by rw [hw_sum, one_mul]
                _ = ∑ q, (∑ k, (hS x).eigenvectorUnitary.val k q * v k) ^ 2 * η ^ 2 := Finset.sum_mul _ _ _
                _ ≤ _ := Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (by
                    have hq := hall q
                    rw [← sq_abs ((hS x).eigenvalues q - μ_r)]
                    exact pow_le_pow_left₀ hη_pos.le hq 2) (sq_nonneg _)
            linarith [hspec_x, hnorm_diff]
          obtain ⟨q, hq⟩ := hex_q
          have htri : |(hS x).eigenvalues q - 2 * a| ≤ |(hS x).eigenvalues q - μ_r| + |μ_r - 2 * a| := by
            have : (hS x).eigenvalues q - 2 * a = ((hS x).eigenvalues q - μ_r) + (μ_r - 2 * a) := by ring
            rw [this]; exact abs_add_le _ _
          exact (hψ_eq_max μ_r (by linarith [hgap_x q])).symm
        · rfl
      let φψ : ℝ → ℝ := fun t => ψ (Real.log c0Const - Real.log t)
      have hφψ_c1 : ContDiffOn ℝ 1 φψ (Ioi 0) := hψ_c1.comp_contDiffOn sf_log_contDiffOn
      have hpd_eq : ∀ k i j, matPartialDeriv Z k x i j = matPartialDeriv (fun y => symMatFun (J y) (hJ y) φψ) k x i j := fun k i j => by
        have hev_ij : (fun y => Z y i j) =ᶠ[𝓝 x] fun y => symMatFun (J y) (hJ y) φψ i j :=
          hev_Z.mono fun y hy => congrFun (congrFun hy i) j
        exact congrArg (fun L : Vec n →L[ℝ] ℝ => L (stdBasis k)) hev_ij.fderiv_eq
      have hgm : ∀ m, ∑ i, ∑ j, ∑ k, (matPartialDeriv (Zm m) k x i j) ^ 2 =
          ∑ r, ∑ s, ∑ k, kDD (φm m) ((hJ x).eigenvalues r) ((hJ x).eigenvalues s) ^ 2 *
            ((Matrix.transpose (hJ x).eigenvectorUnitary.val * matPartialDeriv J k x * (hJ x).eigenvectorUnitary.val) r s) ^ 2 :=
        fun m => hgrad_formula (φm m) (hφm_c1 m) x
      simp_rw [hpd_eq, hgrad_formula φψ hφψ_c1 x, hgm]
      refine sf_tendsto_finset_sum Finset.univ fun r _ =>
        sf_tendsto_finset_sum Finset.univ fun s _ =>
          sf_tendsto_finset_sum Finset.univ fun k _ => ?_
      refine Tendsto.mul_const _ (Tendsto.pow ?_ 2)
      have hlog_ge : ∀ q : Fin n, 2 * η ≤ |Real.log c0Const - Real.log ((hJ x).eigenvalues q) - 2 * a| := fun q => by
        let lam_q := Real.log c0Const - Real.log ((hJ x).eigenvalues q)
        have hdet : (S x - lam_q • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0 := by
          have h1 : S x - lam_q • (1 : Matrix (Fin n) (Fin n) ℝ) =
              symMatFun (J x) (hJ x) (fun y => (Real.log c0Const - Real.log y) - lam_q) := by
            change symMatFun (J x) (hJ x) (fun y => Real.log c0Const - Real.log y) - lam_q • 1 = _
            rw [← sf_sym_const (J x) (hJ x) lam_q, sf_sym_sub]
          rw [h1, sf_det_sym]
          exact Finset.prod_eq_zero (Finset.mem_univ q) (sub_self lam_q)
        rw [sf_det_sub_smul (S x) (hS x) lam_q, Finset.prod_eq_zero_iff] at hdet
        obtain ⟨i, _, hi⟩ := hdet
        change 2 * η ≤ |lam_q - 2 * a|
        rw [← sub_eq_zero.mp hi]; exact hgap_x i
      by_cases hrs : (hJ x).eigenvalues r = (hJ x).eigenvalues s
      · simp only [kDD, if_pos hrs]
        let u := (hJ x).eigenvalues r
        have hu_pos : 0 < u := hT.c_min_pos.trans_le (hbJ x r).1
        let sv := Real.log c0Const - Real.log u
        have hsv_ge : 2 * η ≤ |sv - 2 * a| := hlog_ge r
        have hd_m : ∀ m, deriv (φm m) u = deriv (rδ (δseq m)) sv * (-u⁻¹) := fun m => by
          have h1 : HasDerivAt (fun y : ℝ => Real.log c0Const - Real.log y) (-u⁻¹) u :=
            ((hasDerivAt_const u (Real.log c0Const)).sub (Real.hasDerivAt_log hu_pos.ne')).congr_deriv (zero_sub _)
          exact (((hrδ_deriv (δseq m) (hδ_pos m) sv).congr_deriv (hrδ_deriv (δseq m) (hδ_pos m) sv).deriv.symm).comp u h1).deriv
        have hd_ψ : deriv φψ u = ψ' sv * (-u⁻¹) := by
          have h1 : HasDerivAt (fun y : ℝ => Real.log c0Const - Real.log y) (-u⁻¹) u :=
            ((hasDerivAt_const u (Real.log c0Const)).sub (Real.hasDerivAt_log hu_pos.ne')).congr_deriv (zero_sub _)
          exact ((hψ_deriv sv).comp u h1).deriv
        change Tendsto (fun m => deriv (φm m) u) atTop (𝓝 (deriv φψ u))
        simp_rw [hd_m, hd_ψ]
        refine Tendsto.mul_const (-u⁻¹) ?_
        have hrt_lim : Tendsto (fun m => Real.sqrt ((sv - 2 * a) ^ 2 + (δseq m) ^ 2)) atTop (𝓝 |sv - 2 * a|) := by
          have h1 : Tendsto (fun m => (sv - 2 * a) ^ 2 + (δseq m) ^ 2) atTop (𝓝 ((sv - 2 * a) ^ 2 + 0 ^ 2)) :=
            tendsto_const_nhds.add (hδ_tendsto.pow 2)
          simpa [Real.sqrt_sq_eq_abs] using h1.sqrt
        have hlim_r : Tendsto (fun m => deriv (rδ (δseq m)) sv) atTop (𝓝 ((1 / 2) * (1 + (sv - 2 * a) / |sv - 2 * a|))) := by
          simp_rw [fun m => (hrδ_deriv (δseq m) (hδ_pos m) sv).deriv]
          exact (tendsto_const_nhds.add (tendsto_const_nhds.div hrt_lim (by linarith : |sv - 2 * a| ≠ 0))).const_mul (1 / 2)
        have heq_ψ' : ψ' sv = (1 / 2) * (1 + (sv - 2 * a) / |sv - 2 * a|) := by
          dsimp only [ψ']
          rcases le_or_gt sv (2 * a - η) with h1 | h1
          · rw [if_pos h1, abs_of_neg (by linarith), div_neg, div_self (by linarith)]; ring
          · have h2 : 2 * a + η ≤ sv := by rcases le_abs.mp hsv_ge with h | h <;> linarith
            rw [if_neg (not_le.mpr h1), if_pos h2, abs_of_pos (by linarith), div_self (by linarith)]; ring
        rwa [heq_ψ']
      · simp only [kDD, if_neg hrs]
        have hpt_lim : ∀ q : Fin n, Tendsto (fun m => φm m ((hJ x).eigenvalues q)) atTop (𝓝 (φψ ((hJ x).eigenvalues q))) := fun q => by
          have h1 := hψ_eq_max (Real.log c0Const - Real.log ((hJ x).eigenvalues q)) (by linarith [hlog_ge q])
          dsimp only [φm, φψ]; rw [h1]
          refine tendsto_iff_norm_sub_tendsto_zero.mpr
            (squeeze_zero (g := fun m => δseq m / 2) (fun _ => norm_nonneg _) (fun m => ?_) ?_)
          · simpa [Real.norm_eq_abs] using hrδ_approx (δseq m) (hδ_pos m) (Real.log c0Const - Real.log ((hJ x).eigenvalues q))
          · have h : Tendsto (fun m => δseq m / 2) atTop (𝓝 (0 / 2)) := hδ_tendsto.div_const 2
            rwa [zero_div] at h
        exact ((hpt_lim s).sub (hpt_lim r)).div_const _
    have hR_tendsto : Tendsto (fun m => matGradL2Sq (Zm m)) atTop (𝓝 (matGradL2Sq Z)) := by
      unfold matGradL2Sq
      refine Tendsto.const_mul (1 / (n : ℝ)) ?_
      refine tendsto_integral_of_dominated_convergence (fun x => (1 / c_min ^ 2) * ∑ i, ∑ j, ∑ k, (matPartialDeriv J k x i j) ^ 2)
        (fun m => (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
          ((((symMatFun_contDiff_one_and_deriv hT (φm m) (hφm_c1 m)).1 i j).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).aestronglyMeasurable)
        (hE_J.const_mul (1 / c_min ^ 2))
        (fun m => ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact hgrad_dom m x)
        hgrad_ae_lim
    exact le_of_tendsto_of_tendsto hL_tendsto hR_tendsto (Eventually.of_forall hpoin_m)

private lemma sf_spectral_regularity (hGauss : GaussianSobolevInputs)
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max) :
    let J := jacobianMat T
    let hJ := fun x => (hT.jac_bounds x).1
    let S := SMat J hJ
    let hS := SMat_isHermitian J hJ
    let D := sfD S hS
    let μ := stdGaussianMeasure n
    (∀ i j, ContDiff ℝ 1 (fun x => D x i j) ∧
      Integrable (fun x => eucSqNorm (gradVec (fun y => D y i j) x)) μ) ∧
    Measurable (fun x => (symMatFun (J x) (hJ x)
      (fun y => if 8 < y then y ^ 4 else 0)).trace) ∧
    (∀ i j, Measurable (fun x => S x i j)) ∧
    ∀ a : ℝ, 1 ≤ a →
      μ {x | ∃ r : Fin n, (hS x).eigenvalues r = 2 * a} = 0 →
      (∀ i j, Measurable (fun x => sfZ S hS a x i j)) ∧
      matL2Sq (sfCenter (sfZ S hS a)) ≤ matGradL2Sq (sfZ S hS a) := by
  let J := jacobianMat T
  let hJ := fun x => (hT.jac_bounds x).1
  let S := SMat J hJ
  let hS := SMat_isHermitian J hJ
  have hc : ∀ i j, Continuous (fun x => J x i j) := by
    intro i j
    have hi : ContDiff ℝ 1 (fun x => T x i) :=
      ((contDiff_pi.mp hT.smooth) i).of_le (by simp)
    exact (hi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hb : ∀ x k, (hJ x).eigenvalues k ∈ Icc c_min c_max := by
    intro x k
    exact ⟨sf_eigen_lower (hJ x) (hT.jac_bounds x).2.1 k,
      sf_eigen_upper (hJ x) (hT.jac_bounds x).2.2 k⟩
  let f := fun y => Real.log c0Const - Real.log y
  have hlog : ContinuousOn f (Icc c_min c_max) := by
    have hid : ContinuousOn (fun t : ℝ => t) (Icc c_min c_max) :=
      continuous_id.continuousOn
    exact continuousOn_const.sub
      (hid.log (fun t ht => (hT.c_min_pos.trans_le ht.1).ne'))
  obtain ⟨hreg, hzp⟩ := sf_spectral_sobolev hGauss hn hV hf hT
  refine ⟨hreg, sf_tail_measurable J hJ hc hb, ?_, ?_⟩
  · intro i j
    exact (sf_sym_continuous J hJ hc hb f hlog i j).measurable
  · intro a ha hno_atom
    refine ⟨?_, hzp a ha hno_atom⟩
    intro i j
    let g := fun s : ℝ => max (s - 2 * a) 0
    have hgc : Continuous g := by
      unfold g
      fun_prop
    have hg : ContinuousOn (fun y => g (f y)) (Icc c_min c_max) :=
      hgc.comp_continuousOn hlog
    have he : ∀ x, sfZ S hS a x =
        symMatFun (J x) (hJ x) (fun y => g (f y)) :=
      fun x => sf_sym_comp (hJ x) f g (hS x)
    change Measurable (fun x => sfZ S hS a x i j)
    simp only [he]
    exact (sf_sym_continuous J hJ hc hb (fun y => g (f y)) hg i j).measurable

private lemma sf_transport_analytic (hGauss : GaussianSobolevInputs) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (V : Vec n → ℝ) (α α' : ℝ),
        SmoothStrongPotential V α α' →
        EvenIsotropicLogConcave (fun x => Real.exp (-V x)) →
        ∀ (T : Vec n → Vec n) (c_min c_max : ℝ)
          (hT : KippMilmanTransport V T c_min c_max),
          let J := jacobianMat T
          let hJ := fun x => (hT.jac_bounds x).1
          let S := SMat J hJ
          let hS := SMat_isHermitian J hJ
          let W := fun x => T x - T0Map n x
          let μ := stdGaussianMeasure n
          sfRegular (sfD S hS) ∧
          Integrable (fun x => eucSqNorm (W x)) μ ∧
          (∀ i j, Integrable (fun x => ((J x - J0Mat n x) i j) ^ 2) μ) ∧
          Integrable (fun x => (symMatFun (J x) (hJ x)
            (fun y => if 8 < y then y ^ 4 else 0)).trace) μ ∧
          (∀ i j, Integrable (fun x => (S x - QMat n x) i j) μ) ∧
          ∀ a : ℝ, 1 ≤ a →
            μ {x | ∃ r : Fin n, (hS x).eigenvalues r = 2 * a} = 0 →
            Integrable (sfNormSq (sfDelta S hS (fun s => min s (2 * a)))) μ ∧
            Integrable (sfNormSq (sfCenter (sfZ S hS a))) μ ∧
            matL2Sq (sfCenter (sfZ S hS a)) ≤ matGradL2Sq (sfZ S hS a) ∧
            Integrable (sfNormSq (sfExcess n a)) μ ∧
            3 * matL2Sq (sfExcess n a) ≤ A * Real.exp (-a) := by
  obtain ⟨C, hC, hexp⟩ := sf_gaussian_exp
  refine ⟨48 * C, by positivity, ?_⟩
  intro n hn V α α' hV hf T c_min c_max hT
  let J := jacobianMat T
  let hJ := fun x => (hT.jac_bounds x).1
  let S := SMat J hJ
  let hS := SMat_isHermitian J hJ
  let D := sfD S hS
  let μ := stdGaussianMeasure n
  haveI : IsProbabilityMeasure (stdGaussianMeasure n) :=
    sf_gaussian_probability hf hT
  obtain ⟨hreg, htm, hsm, hzm⟩ := sf_spectral_regularity hGauss hn hV hf hT
  have hq : ∀ i : Fin n, sfL2 μ (fun x => (x i) ^ 2 / 2) :=
    fun i => sf_gaussian_quadratic i C (hexp n i)
  have hQi : ∀ i j, sfL2 μ (fun x => QMat n x i j) :=
    sf_l2_diagonal (fun x i => (x i) ^ 2 / 2) hq
  have hl : ∀ x k, c_min ≤ (hJ x).eigenvalues k :=
    fun x k => sf_eigen_lower (hJ x) (hT.jac_bounds x).2.1 k
  have hu : ∀ x k, (hJ x).eigenvalues k ≤ c_max :=
    fun x k => sf_eigen_upper (hJ x) (hT.jac_bounds x).2.2 k
  have hp : ∀ x k, 0 < (hJ x).eigenvalues k :=
    fun x k => hT.c_min_pos.trans_le (hl x k)
  let B := |Real.log c0Const| + |Real.log c_min| + |Real.log c_max|
  have hB : 0 ≤ B := by unfold B; positivity
  have hlog : ∀ x k,
      |Real.log c0Const - Real.log ((hJ x).eigenvalues k)| ≤ B := by
    intro x k
    have h₁ := Real.log_le_log hT.c_min_pos (hl x k)
    have h₂ := Real.log_le_log (hp x k) (hu x k)
    unfold B
    rw [abs_le]
    constructor <;> linarith [le_abs_self (Real.log c0Const),
      neg_le_abs (Real.log c0Const), le_abs_self (Real.log c_max),
      neg_le_abs (Real.log c_min), abs_nonneg (Real.log c_min),
      abs_nonneg (Real.log c_max)]
  have hSi : ∀ i j, sfL2 μ (fun x => S x i j) := by
    intro i j
    apply sf_l2_bounded (hsm i j) (B := B)
    intro x
    exact sf_spectral_entry (hJ x) (fun y => Real.log c0Const - Real.log y)
      (hlog x) i j
  have hfun : ∀ (g : ℝ → ℝ) (R : ℝ), (∀ t, |t| ≤ B → |g t| ≤ R) →
      ∀ x i j, |symMatFun (S x) (hS x) g i j| ≤ R := by
    intro g R hg x i j
    have he : symMatFun (S x) (hS x) g =
        symMatFun (J x) (hJ x) (fun y => g (Real.log c0Const - Real.log y)) :=
      sf_sym_comp (hJ x) (fun y => Real.log c0Const - Real.log y) g (hS x)
    rw [he]
    exact sf_spectral_entry (hJ x)
      (fun y => g (Real.log c0Const - Real.log y))
      (fun k => hg (Real.log c0Const - Real.log ((hJ x).eigenvalues k))
        (hlog x k)) i j
  have hDe : ∀ x, D (-x) = D x := by
    intro x
    have he : S (-x) = S x :=
      sf_sym_eq (hJ (-x)) (hJ x) (sf_jacobian_even T hT.smooth hT.odd x) _
    have hd : (fun i => PFun (((-x) i) ^ 2 / 2)) =
        fun i => PFun ((x i) ^ 2 / 2) := by
      funext i
      simp
    unfold D sfD
    rw [sf_sym_eq (hS (-x)) (hS x) he PFun, hd]
  have hP : ∀ x i j, |symMatFun (S x) (hS x) PFun i j| ≤
      |PFun (-B)| + |PFun B| := by
    apply hfun
    intro t ht
    obtain ⟨h₁, h₂⟩ := abs_le.mp ht
    rw [abs_le]
    constructor <;> linarith [sf_p_mono h₁, sf_p_mono h₂,
      le_abs_self (PFun B), neg_le_abs (PFun (-B)),
      abs_nonneg (PFun B), abs_nonneg (PFun (-B))]
  obtain ⟨K, hK, hid, _⟩ := section_9_scalar_identities
  have hPQ : ∀ i : Fin n, sfL2 μ (fun x => PFun ((x i) ^ 2 / 2)) := by
    intro i
    have hm : Continuous (fun x : Vec n => PFun ((x i) ^ 2 / 2)) :=
      sf_p_diff.continuous.comp (by fun_prop)
    apply sf_l2_of_square hm.measurable
    have hb : Integrable (fun x : Vec n =>
        K * (1 + (x i) ^ 2 / 2 + c0Const ^ 2)) μ :=
      (((integrable_const (1 : ℝ)).add (hq i).1).add
        (integrable_const (c0Const ^ 2))).const_mul K
    refine hb.mono' (hm.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    let u := (x i) ^ 2 / 2
    have hu0 : 0 ≤ u := by unfold u; positivity
    have hj := sf_j_antitone hu0
    rw [show jFun 0 = c0Const by simp [jFun]] at hj
    have hsq := pow_le_pow_left₀ (sf_j_pos u).le hj 2
    have hh := (hid u).2.2.2.2.2.2
    rw [max_eq_left hu0] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_right hsq _) hK.le)
  have hPQd := sf_l2_diagonal (fun x : Vec n => fun i => PFun ((x i) ^ 2 / 2)) hPQ
  have hD : sfRegular D := by
    intro i j
    obtain ⟨hc, hg⟩ := hreg i j
    have hc' : ContDiff ℝ 1 (fun x => D x i j) := hc
    have hm : Measurable (fun x => symMatFun (S x) (hS x) PFun i j) := by
      have he : (fun x => symMatFun (S x) (hS x) PFun i j) =
          fun x => D x i j + Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2)) i j := by
        funext x
        simp [D, sfD]
      rw [he]
      apply hc'.continuous.measurable.add
      by_cases hij : i = j
      · subst j
        simp only [Matrix.diagonal_apply_eq]
        exact (sf_p_diff.continuous.comp
          (show Continuous (fun x : Vec n => (x i) ^ 2 / 2) by fun_prop)).measurable
      · simp only [Matrix.diagonal_apply, if_neg hij]
        exact measurable_const
    have hi : sfL2 μ (fun x => symMatFun (S x) (hS x) PFun i j) :=
      sf_l2_bounded hm (fun x => hP x i j)
    have hdi : sfL2 μ (fun x => D x i j) := sf_l2_sub hi (hPQd i j)
    refine ⟨hc, ?_, hdi.1, hdi.2, hg⟩
    intro x
    rw [hDe]
  have hji : ∀ i j, Integrable (fun x => ((J x - J0Mat n x) i j) ^ 2) μ := by
    intro i j
    have hc : ContDiff ℝ 1 (fun x => T x i) :=
      ((contDiff_pi.mp hT.smooth) i).of_le (by simp)
    have hjc : Continuous (fun x => J x i j) :=
      (hc.continuous_fderiv (by simp)).clm_apply continuous_const
    have hj : sfL2 μ (fun x => J x i j) := by
      apply sf_l2_bounded hjc.measurable (B := c_max)
      intro x
      have h := sf_spectral_entry (hJ x) (fun t => t)
        (B := c_max) (fun k => by
          rw [abs_of_pos (hp x k)]
          exact hu x k) i j
      rw [sf_spectral] at h
      exact h
    have h₀ : ∀ k : Fin n, sfL2 μ (fun x => jFun ((x k) ^ 2 / 2)) := by
      intro k
      apply sf_l2_bounded (B := c0Const)
      · unfold jFun
        fun_prop
      · intro x
        rw [abs_of_pos (sf_j_pos _)]
        have hh := sf_j_antitone (show 0 ≤ (x k) ^ 2 / 2 by positivity)
        simpa [jFun] using hh
    have h₁ := sf_l2_diagonal (fun x : Vec n => fun k => jFun ((x k) ^ 2 / 2))
      h₀ i j
    exact (sf_l2_sub hj h₁).2
  let tail := fun y : ℝ => if 8 < y then y ^ 4 else 0
  have htail : Integrable (fun x => (symMatFun (J x) (hJ x) tail).trace) μ := by
    have hb : ∀ x k, |tail ((hJ x).eigenvalues k)| ≤ c_max ^ 4 := by
      intro x k
      unfold tail
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (hp x k).le (hu x k) 4
      · rw [abs_zero]
        positivity
    apply (sf_l2_bounded (μ := μ) htm (B := (n : ℝ) * c_max ^ 4) ?_).1
    intro x
    change |(symMatFun (J x) (hJ x) tail).trace| ≤ _
    unfold Matrix.trace
    calc
      _ ≤ ∑ i, |(symMatFun (J x) (hJ x) tail).diag i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, c_max ^ 4 :=
        Finset.sum_le_sum fun i _ => sf_spectral_entry (hJ x) tail (hb x) i i
      _ = _ := by simp
  refine ⟨hD, sf_W_integrable hf hT hq, hji, htail,
    fun i j => (sf_l2_sub (hSi i j) (hQi i j)).1, ?_⟩
  intro a ha hno_atom
  let Z := sfZ S hS a
  let H := sfExcess n a
  let Y := sfDelta S hS (fun s => min s (2 * a))
  obtain ⟨hZm, hZp⟩ := hzm a ha hno_atom
  have hZ : ∀ i j, sfL2 μ (fun x => Z x i j) := by
    intro i j
    apply sf_l2_bounded (hZm i j) (B := B)
    intro x
    apply hfun (fun s => max (s - 2 * a) 0) B _ x i j
    intro t ht
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [(abs_le.mp ht).2]) hB
  have hH : ∀ i j, sfL2 μ (fun x => H x i j) := by
    apply sf_l2_diagonal (fun x : Vec n => fun i => max ((x i) ^ 2 / 2 - 2 * a) 0)
    intro i
    exact sf_l2_of_square (by fun_prop)
      (sf_excess_integral i a C (hexp n i).1 (hexp n i).2).1
  have hY : ∀ i j, sfL2 μ (fun x => Y x i j) := by
    intro i j
    have he : (fun x => Y x i j) = fun x =>
        (S x i j - QMat n x i j) - (Z x i j - H x i j) := by
      funext x
      have hh : S x - QMat n x = Y x + Z x - H x :=
        sf_clip_decompose S hS a x
      have he' := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hh
      simp only [Matrix.sub_apply, Matrix.add_apply] at he'
      linarith
    rw [he]
    exact sf_l2_sub (sf_l2_sub (hSi i j) (hQi i j))
      (sf_l2_sub (hZ i j) (hH i j))
  have hZc : ∀ i j, sfL2 μ (fun x => sfCenter Z x i j) := by
    intro i j
    have hc : sfL2 μ (fun _ : Vec n => sfMean Z i j) :=
      ⟨integrable_const _, integrable_const _⟩
    exact sf_l2_sub (hZ i j) hc
  have hyi : Integrable (sfNormSq Y) μ :=
    (sf_double_integral (μ := μ) (fun i j x => (Y x i j) ^ 2)
      (fun i j => (hY i j).2)).1
  have hzi : Integrable (sfNormSq (sfCenter Z)) μ :=
    (sf_double_integral (μ := μ) (fun i j x => (sfCenter Z x i j) ^ 2)
      (fun i j => (hZc i j).2)).1
  exact ⟨hyi, hzi, hZp, sf_excess_matrix hn a C (hexp n)⟩

private lemma sf_transport_components (hGauss : GaussianSobolevInputs) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (V : Vec n → ℝ) (α α' : ℝ),
        SmoothStrongPotential V α α' →
        EvenIsotropicLogConcave (fun x => Real.exp (-V x)) →
        ∀ (T : Vec n → Vec n) (c_min c_max : ℝ)
          (hT : KippMilmanTransport V T c_min c_max),
          let J := jacobianMat T
          let hJ := fun x => (hT.jac_bounds x).1
          let S := SMat J hJ
          let hS := SMat_isHermitian J hJ
          let D := sfD S hS
          let W := fun x => T x - T0Map n x
          let κ := matL2Sq (fun x => J x - J0Mat n x)
          sfRegular D ∧
          ContDiff ℝ 1 W ∧
          Integrable (fun x => eucSqNorm (W x)) (stdGaussianMeasure n) ∧
          Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n,
            (partialDeriv (fun y => W y i) j x) ^ 2) (stdGaussianMeasure n) ∧
          sfRep S hS (fun s u => (jFun s - jFun u) ^ 2) κ ∧
          sfRep S hS (fun s u => (PFun s - PFun u) ^ 2) (matL2Sq D) ∧
          sfRep S hS (fun s u => (PFun s - PFun u) * (jFun u - jFun s))
            (sfPair D W) ∧
          sfRep S hS (fun s _ => if 8 < jFun s then jFun s ^ 4 else 0)
            (sfTail J hJ) ∧
          ∀ a : ℝ, 1 ≤ a →
            stdGaussianMeasure n {x | ∃ r : Fin n, (hS x).eigenvalues r = 2 * a} = 0 →
            ∃ X : ℝ, sfRep S hS
              (fun s u => (min s (2 * a) - min u (2 * a)) ^ 2) X ∧
              sfVar S ≤ 3 * X + 3 * matGradL2Sq (sfZ S hS a) +
                A * Real.exp (-a) := by
  obtain ⟨A, hA, han⟩ := sf_transport_analytic hGauss
  refine ⟨A, hA, ?_⟩
  intro n hn V α α' hV hf T c_min c_max hT
  let J := jacobianMat T
  let hJ := fun x => (hT.jac_bounds x).1
  let S := SMat J hJ
  let hS := SMat_isHermitian J hJ
  let D := sfD S hS
  let W := fun x => T x - T0Map n x
  let μ := stdGaussianMeasure n
  obtain ⟨hD, hWi, hJi, htail, hSi, hclip⟩ :=
    han n hn V α α' hV hf T c_min c_max hT
  haveI : IsProbabilityMeasure (stdGaussianMeasure n) := by
    constructor
    have hμ := isProbabilityMeasure_lawOfDensity hf.nonneg hf.integrable hf.mass
    have he := hμ.measure_univ
    rw [← hT.pushforward, Measure.map_apply hT.smooth.continuous.measurable
      MeasurableSet.univ, Set.preimage_univ] at he
    exact he
  obtain ⟨hW, hWj⟩ := sf_W_derivative T hT.smooth
  have hj : sfDelta S hS jFun = fun x => J x - J0Mat n x := by
    funext x
    have he : symMatFun (S x) (hS x) jFun = J x :=
      (sf_j_calc J hJ x hT.c_min_pos (hT.jac_bounds x).2.1
        (fun t => t)).trans (sf_spectral (hJ x))
    unfold sfDelta
    rw [he]
    rfl
  have hwj : sfDelta S hS jFun = jacobianMat W := hj.trans hWj.symm
  have hwgi : ∀ i j, Integrable (fun x => (jacobianMat W x i j) ^ 2) μ := by
    intro i j
    change Integrable (fun x => (jacobianMat (fun y => T y - T0Map n y) x i j) ^ 2) μ
    rw [hWj]
    exact hJi i j
  have hwg : Integrable (sfNormSq (jacobianMat W)) μ :=
    (sf_double_integral (μ := μ) (fun i j x => (jacobianMat W x i j) ^ 2) hwgi).1
  have hDi : Integrable (sfNormSq D) μ :=
    (sf_double_integral (μ := μ) (fun i j x => (D x i j) ^ 2)
      (fun i j => (hD i j).2.2.2.1)).1
  have hji : Integrable (sfNormSq (sfDelta S hS jFun)) μ := by
    rw [hwj]
    exact hwg
  have hjrep := sf_rep_square S hS jFun hji
  rw [hj] at hjrep
  have hprep := sf_rep_square S hS PFun hDi
  have hpair := sf_rep_pair S hS W hD hW hwj hwgi
  let g := fun y : ℝ => if 8 < y then y ^ 4 else 0
  have ht : sfMix S hS (fun s _ => g (jFun s)) =
      fun x => (1 / (n : ℝ)) * (symMatFun (J x) (hJ x) g).trace := by
    rw [sf_mix_trace S hS (fun s => g (jFun s))]
    funext x
    have he : symMatFun (S x) (hS x) (fun s => g (jFun s)) =
        symMatFun (J x) (hJ x) g :=
      sf_j_calc J hJ x hT.c_min_pos (hT.jac_bounds x).2.1 g
    rw [he]
  have htrep := sf_rep_normalize
    (F := fun x => (symMatFun (J x) (hJ x) g).trace) ht htail
  refine ⟨hD, hW, hWi, hwg, hjrep, hprep, hpair, htrep, ?_⟩
  intro a ha hno_atom
  let Y := sfDelta S hS (fun s => min s (2 * a))
  let Z := sfZ S hS a
  let H := sfExcess n a
  obtain ⟨hYi, hZi, hZ, hHi, hH⟩ := hclip a ha hno_atom
  refine ⟨matL2Sq Y, sf_rep_square S hS (fun s => min s (2 * a)) hYi, ?_⟩
  have hv : sfVar S ≤ 3 * matL2Sq Y + 3 * matL2Sq (sfCenter Z) +
      3 * matL2Sq H :=
    sf_center_split (fun x => S x - QMat n x) Y Z H
      (sf_clip_decompose S hS a) hSi hYi hZi hHi
  change matL2Sq (sfCenter Z) ≤ matGradL2Sq Z at hZ
  change 3 * matL2Sq H ≤ A * Real.exp (-a) at hH
  change sfVar S ≤ 3 * matL2Sq Y + 3 * matGradL2Sq Z + A * Real.exp (-a)
  linarith only [hv, hZ, hH]

private lemma sf_transport_estimates (hGauss : GaussianSobolevInputs)
    (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (V : Vec n → ℝ) (α α' : ℝ),
        SmoothStrongPotential V α α' →
        EvenIsotropicLogConcave (fun x => Real.exp (-V x)) →
        ∀ (T : Vec n → Vec n) (c_min c_max : ℝ)
          (hT : KippMilmanTransport V T c_min c_max),
          let J := jacobianMat T
          let hJ := fun x => (hT.jac_bounds x).1
          let S := SMat J hJ
          let hS := SMat_isHermitian J hJ
          let D := sfD S hS
          let W := fun x => T x - T0Map n x
          let κ := matL2Sq (fun x => J x - J0Mat n x)
          sfRegular D ∧
          ContDiff ℝ 1 W ∧
          Integrable (fun x => eucSqNorm (W x)) (stdGaussianMeasure n) ∧
          Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n,
            (partialDeriv (fun y => W y i) j x) ^ 2) (stdGaussianMeasure n) ∧
          κ ≤ R * sfPair D W + sfTail J hJ / (2 * B) ∧
          ∀ a : ℝ, 1 ≤ a →
            stdGaussianMeasure n {x | ∃ r : Fin n, (hS x).eigenvalues r = 2 * a} = 0 →
            sfVar S ≤ R * (a * (matL2Sq D + matGradL2Sq D +
              (c / a) * matGradL2Sq (sfZ S hS a)) + Real.exp (-a)) := by
  obtain ⟨L, hL, hcost⟩ := sf_cost_comparison B hB
  obtain ⟨A, hA, hdata⟩ := sf_transport_components hGauss
  let R := L + 192 + 3 / c + A
  have hc' : 0 < 3 / c := by positivity
  have hR : 0 < R := by unfold R; positivity
  have hRL : L ≤ R := by unfold R; linarith
  have hRD : 192 ≤ R := by unfold R; linarith
  have hRZ : 3 ≤ R * c := by
    apply (div_le_iff₀ hc).mp
    unfold R
    linarith
  have hRA : A ≤ R := by unfold R; linarith
  refine ⟨R, hR, ?_⟩
  intro n hn V α α' hV hf T c_min c_max hT
  let J := jacobianMat T
  let hJ := fun x => (hT.jac_bounds x).1
  let S := SMat J hJ
  let hS := SMat_isHermitian J hJ
  let D := sfD S hS
  let W := fun x => T x - T0Map n x
  let κ := matL2Sq (fun x => J x - J0Mat n x)
  obtain ⟨hD, hW, hi, hg, hj, hp, hpair, htail, hvar⟩ :=
    hdata n hn V α α' hV hf T c_min c_max hT
  refine ⟨hD, hW, hi, hg, ?_, ?_⟩
  · have h₁ : κ ≤ L * sfPair D W + (1 / (2 * B)) * sfTail J hJ :=
      sf_rep_le hj
        (sf_rep_add (sf_rep_scale hpair L) (sf_rep_scale htail (1 / (2 * B))))
        hcost
    have hpair0 : 0 ≤ sfPair D W := by
      unfold sfPair
      positivity
    calc
      κ ≤ L * sfPair D W + (1 / (2 * B)) * sfTail J hJ := h₁
      _ ≤ R * sfPair D W + (1 / (2 * B)) * sfTail J hJ :=
        add_le_add_left (mul_le_mul_of_nonneg_right hRL hpair0) _
      _ = R * sfPair D W + sfTail J hJ / (2 * B) := by ring
  · intro a ha hno_atom
    obtain ⟨X, hX, hv⟩ := hvar a ha hno_atom
    have ha0 : 0 < a := by linarith
    have hclip : X ≤ (64 * a) * matL2Sq D :=
      sf_rep_le hX (sf_rep_scale hp (64 * a))
        (fun s u _ => sf_clip_comparison ha s u)
    let Z := sfZ S hS a
    have h₁ := mul_le_mul_of_nonneg_right hRD
      (mul_nonneg ha0.le (sf_mat_nonneg D))
    have h₂ := mul_le_mul_of_nonneg_right hRZ (sf_grad_nonneg Z)
    have h₃ := mul_le_mul_of_nonneg_right hRA (Real.exp_pos (-a)).le
    have h₄ : 0 ≤ R * (a * matGradL2Sq D) :=
      mul_nonneg hR.le (mul_nonneg ha0.le (sf_grad_nonneg D))
    change sfVar S ≤ 3 * X + 3 * matGradL2Sq Z + A * Real.exp (-a) at hv
    change sfVar S ≤ R * (a * (matL2Sq D + matGradL2Sq D +
      (c / a) * matGradL2Sq Z) + Real.exp (-a))
    have he : a * ((c / a) * matGradL2Sq Z) = c * matGradL2Sq Z := by
      rw [← mul_assoc, mul_div_cancel₀ _ ha0.ne']
    rw [mul_add a, he]
    linarith only [hv, hclip, h₁, h₂, h₃, h₄]

private lemma sf_energy_algebra (A C R : ℝ) (hA : 0 < A) (hC : 0 < C)
    (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧
      ∀ d x g z m κ ρ w a e : ℝ,
        0 ≤ d → 0 ≤ x → 0 ≤ g → 0 ≤ z → 0 ≤ κ → 0 ≤ ρ → 0 ≤ w →
        1 ≤ a → 0 ≤ e →
        m ≤ (1 / 8) * x + A * (κ + Real.sqrt κ * ρ) →
        2 * (x - m) ≤ g →
        2 * d + g + z ≤ (4 / 3) * x + C * κ + C * e →
        ρ ^ 2 ≤ R * (a * (x + g + z) + e) →
        κ ≤ 2 * R * Real.sqrt (x + g + z) * Real.sqrt w →
        d ≤ K * (a ^ 2 * w + e) := by
  let B := 32 * A + 16 * C
  have hB : 0 < B := by unfold B; positivity
  let L := B + B ^ 2 * R + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L + (2 * R * L) ^ 2, by positivity, ?_⟩
  intro d x g z m κ ρ w a e hd hx hg hz hκ hρ hw ha he hm hp ht hv hk
  let H := x + g + z
  have hH : 0 ≤ H := by unfold H; positivity
  have ha0 : 0 < a := by linarith
  have hr : 0 ≤ Real.sqrt κ * ρ := by positivity
  have h0 : d + H ≤ 32 * A * (κ + Real.sqrt κ * ρ) + 16 * C * (κ + e) := by
    unfold H
    have hnn := mul_nonneg hA.le (add_nonneg hκ hr)
    linarith only [hd, hx, hg, hz, hm, hp, ht, hnn]
  have h1 : d + H ≤ B * (κ + Real.sqrt κ * ρ + e) := by
    unfold B
    linarith only [h0, mul_nonneg hA.le he, mul_nonneg hC.le hr]
  have hv' : ρ ^ 2 ≤ R * (a * (H + e)) := by
    refine hv.trans (mul_le_mul_of_nonneg_left ?_ hR.le)
    change a * H + e ≤ a * (H + e)
    nlinarith [mul_le_mul_of_nonneg_right ha he]
  have hy : 2 * (2 * B * Real.sqrt κ * ρ) ≤
      4 * B ^ 2 * R * a * κ + (H + e) := by
    apply sf_young (by positivity) (by positivity)
    calc
      (2 * B * Real.sqrt κ * ρ) ^ 2 = 4 * B ^ 2 * κ * ρ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hκ]
        ring
      _ ≤ 4 * B ^ 2 * κ * (R * (a * (H + e))) :=
        mul_le_mul_of_nonneg_left hv' (by positivity)
      _ = _ := by ring
  have hka : B * κ ≤ B * (a * κ) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hκ ha) hB.le
  have h2 : d + H / 2 ≤ L * (a * κ + e) := by
    unfold L
    have he' : 0 ≤ B ^ 2 * R * e := by positivity
    have hak : 0 ≤ a * κ := by positivity
    linarith only [h1, hy, hka, hH, he, he', hak]
  have hy2 : 2 * (2 * R * L * a * Real.sqrt H * Real.sqrt w) ≤
      H + (2 * R * L) ^ 2 * a ^ 2 * w := by
    apply sf_young hH (by positivity)
    rw [mul_pow, Real.sq_sqrt hw, mul_pow, Real.sq_sqrt hH]
    ring_nf
    exact le_rfl
  have h3 := mul_le_mul_of_nonneg_left hk (show 0 ≤ L * a by positivity)
  change L * a * κ ≤ L * a * (2 * R * Real.sqrt H * Real.sqrt w) at h3
  have hw' : 0 ≤ L * (a ^ 2 * w) := by positivity
  have he' : 0 ≤ (2 * R * L) ^ 2 * e := by positivity
  have hww : 0 ≤ (2 * R * L) ^ 2 * a ^ 2 * w := by positivity
  linarith only [h2, h3, hy2, hw', he', hww]

private lemma sf_log_one {q : ℝ} (hq : 0 < q) :
    1 ≤ Real.log (Real.exp 1 + 1 / q) := by
  calc
    1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right (by positivity))

private lemma sf_rate_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ shortfallRate q := by
  rcases hq.eq_or_lt with h | h
  · simp [← h, shortfallRate]
  · rw [shortfallRate, if_neg h.ne']
    have hL : 0 ≤ Real.log (Real.exp 1 + 1 / q) := le_trans zero_le_one (sf_log_one h)
    positivity

private lemma sf_rate_bounds (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 ≤ q → q ≤ B →
      shortfallRate q ≤ C * Real.sqrt q ∧
      shortfallRate q ≤ C * q ^ ((1 : ℝ) / 3) := by
  let U := (B * Real.exp 1 + 1) ^ ((1 : ℝ) / 6)
  let V := B ^ ((1 : ℝ) / 6)
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := by unfold V; positivity
  refine ⟨144 * U * (1 + V), by positivity, ?_⟩
  intro q hq hqB
  rcases hq.eq_or_lt with h | h
  · subst q
    rw [shortfallRate, if_pos rfl]
    constructor <;> positivity
  let X := Real.exp 1 + 1 / q
  let L := Real.log X
  have hX : 0 < X := by unfold X; positivity
  have hL : 1 ≤ L := sf_log_one h
  have hL0 : 0 ≤ L := by linarith
  have hlog : L ≤ 12 * X ^ ((1 : ℝ) / 12) := by
    have hp : 0 < X ^ ((1 : ℝ) / 12) := by positivity
    have hh := Real.log_le_sub_one_of_pos hp
    rw [Real.log_rpow hX] at hh
    unfold L
    linarith
  have hpow : L ^ ((3 : ℝ) / 2) ≤ 144 * X ^ ((1 : ℝ) / 6) := by
    calc
      L ^ ((3 : ℝ) / 2) ≤ L ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = L ^ 2 := Real.rpow_two _
      _ ≤ (12 * X ^ ((1 : ℝ) / 12)) ^ 2 := by
        nlinarith
      _ = _ := by
        rw [mul_pow, ← Real.rpow_two (X ^ ((1 : ℝ) / 12)),
          ← Real.rpow_mul hX.le]
        norm_num
  have hqx : q * X ≤ B * Real.exp 1 + 1 := by
    unfold X
    rw [mul_add, mul_one_div_cancel h.ne']
    exact add_le_add_left (mul_le_mul_of_nonneg_right hqB (Real.exp_pos _).le) _
  have hu : (q * X) ^ ((1 : ℝ) / 6) ≤ U :=
    Real.rpow_le_rpow (by positivity) hqx (by norm_num)
  have hbase : shortfallRate q ≤ 144 * U * Real.sqrt q := by
    rw [shortfallRate, if_neg h.ne']
    change q ^ ((2 : ℝ) / 3) * L ^ ((3 : ℝ) / 2) ≤ _
    calc
      _ ≤ q ^ ((2 : ℝ) / 3) * (144 * X ^ ((1 : ℝ) / 6)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 144 * ((q * X) ^ ((1 : ℝ) / 6)) * Real.sqrt q := by
        rw [Real.mul_rpow h.le hX.le, Real.sqrt_eq_rpow,
          show (2 : ℝ) / 3 = 1 / 6 + 1 / 2 by norm_num, Real.rpow_add h]
        ring
      _ ≤ 144 * U * Real.sqrt q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num))
          (Real.sqrt_nonneg _)
  have hsqrt : Real.sqrt q ≤ V * q ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, show (1 : ℝ) / 2 = 1 / 6 + 1 / 3 by norm_num,
      Real.rpow_add h]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow h.le hqB (by norm_num)) (by positivity)
  constructor
  · refine hbase.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  · calc
      _ ≤ 144 * U * Real.sqrt q := hbase
      _ ≤ 144 * U * (V * q ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ ≤ _ := by
        have hp : 0 ≤ 144 * U * q ^ ((1 : ℝ) / 3) := by positivity
        linarith

private lemma sf_cutoff_algebra (a₀ b K G : ℝ)
    (ha₀ : 0 < a₀) (hb : 0 < b) (hK : 0 < K) (hG : 0 < G) :
    ∃ C : ℝ, 0 < C ∧
      ∀ q w d : ℝ, 0 < q → q ≤ 2 → 0 ≤ w →
        w ≤ G * q ^ ((2 : ℝ) / 3) / Real.sqrt (Real.log (Real.exp 1 + 1 / q)) →
        (∀ lo : ℝ, 1 ≤ lo → a₀ ≤ lo → ∃ a ∈ Ioo lo (lo + 1), d ≤ K * (a ^ 2 * w + Real.exp (-b * a))) →
        d ≤ C * shortfallRate q := by
  let M := a₀ + 1 + 1 / b
  have hM : 0 < M := by unfold M; positivity
  refine ⟨K * (4 * M ^ 2 * G + 2), by positivity, ?_⟩
  intro q w d hq hq2 hw0 hw hd
  let X := Real.exp 1 + 1 / q
  let L := Real.log X
  have hX : 0 < X := by unfold X; positivity
  have hL : 1 ≤ L := sf_log_one hq
  have hL0 : 0 < L := by linarith
  have hM1 : 1 ≤ M := by
    unfold M
    have : 0 < 1 / b := by positivity
    linarith
  have hM0 : a₀ ≤ M := by
    unfold M
    have : 0 < 1 / b := by positivity
    linarith
  have hML : M ≤ M * L := le_mul_of_one_le_right hM.le hL
  have hbM : 1 ≤ b * M := by
    unfold M
    rw [mul_add, mul_one_div_cancel hb.ne']
    have : 0 ≤ b * (a₀ + 1) := by positivity
    linarith
  have hexp : Real.exp (-b * (M * L)) ≤ q := by
    calc
      _ ≤ Real.exp (-L) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right hbM hL0.le]
      _ = 1 / X := by rw [Real.exp_neg, show L = Real.log X from rfl,
        Real.exp_log hX, one_div]
      _ ≤ q := by
        apply (div_le_iff₀ hX).mpr
        unfold X
        rw [mul_add, mul_one_div_cancel hq.ne']
        have : 0 ≤ q * Real.exp 1 := by positivity
        linarith
  have hLpow : L ^ 2 / Real.sqrt L = L ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two L, ← Real.rpow_sub hL0]
    norm_num
  have hq13 : q ^ ((1 : ℝ) / 3) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow hq.le hq2 (by norm_num)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have hqrate : q ≤ 2 * shortfallRate q := by
    rw [shortfallRate, if_neg hq.ne']
    change q ≤ 2 * (q ^ ((2 : ℝ) / 3) * L ^ ((3 : ℝ) / 2))
    have hL' : 1 ≤ L ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow hL (by norm_num)
    calc
      q = q ^ ((2 : ℝ) / 3) * q ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hq, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num,
          Real.rpow_one]
      _ ≤ q ^ ((2 : ℝ) / 3) * 2 :=
        mul_le_mul_of_nonneg_left hq13 (by positivity)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hL'
          (show 0 ≤ q ^ ((2 : ℝ) / 3) by positivity)
        linarith
  have hw' : (M * L) ^ 2 * w ≤ M ^ 2 * G * shortfallRate q := by
    rw [shortfallRate, if_neg hq.ne']
    change (M * L) ^ 2 * w ≤ M ^ 2 * G * (q ^ ((2 : ℝ) / 3) * L ^ ((3 : ℝ) / 2))
    change w ≤ G * q ^ ((2 : ℝ) / 3) / Real.sqrt L at hw
    calc
      _ ≤ (M * L) ^ 2 * (G * q ^ ((2 : ℝ) / 3) / Real.sqrt L) :=
        mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ = M ^ 2 * G * (q ^ ((2 : ℝ) / 3) * (L ^ 2 / Real.sqrt L)) := by ring
      _ = _ := by rw [hLpow]
  obtain ⟨a, ha_mem, ha_le⟩ := hd (M * L) (hM1.trans hML) (hM0.trans hML)
  have ha_ub : a ≤ 2 * (M * L) := by linarith [ha_mem.2, hM1.trans hML]
  have ha_sq : a ^ 2 ≤ 4 * (M * L) ^ 2 := by
    have h0 : 0 ≤ a := by linarith [ha_mem.1, hM1.trans hML]
    nlinarith
  have ha_exp : Real.exp (-b * a) ≤ Real.exp (-b * (M * L)) :=
    Real.exp_le_exp.mpr (by nlinarith [ha_mem.1])
  calc
    d ≤ K * (a ^ 2 * w + Real.exp (-b * a)) := ha_le
    _ ≤ K * (4 * (M * L) ^ 2 * w + Real.exp (-b * (M * L))) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ha_sq hw0) ha_exp) hK.le
    _ ≤ K * (4 * (M ^ 2 * G * shortfallRate q) + 2 * shortfallRate q) :=
        mul_le_mul_of_nonneg_left (add_le_add (by linarith) (hexp.trans hqrate)) hK.le
    _ = _ := by ring


private lemma sf_c0_le_two : c0Const ≤ 2 := by
  unfold c0Const
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  rw [div_le_iff₀ Real.pi_pos]
  linarith [Real.pi_gt_three]

private lemma sf_unitary_left {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix.transpose hA.eigenvectorUnitary.val * hA.eigenvectorUnitary.val = 1 :=
  (sf_orthogonal hA).1

private lemma sf_unitary_right {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    hA.eigenvectorUnitary.val * Matrix.transpose hA.eigenvectorUnitary.val = 1 :=
  (sf_orthogonal hA).2

private lemma sf_unitary_row_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (i : Fin n) :
    ∑ r : Fin n, (hA.eigenvectorUnitary.val i r) ^ 2 = 1 := by
  have h := congrFun (congrFun (sf_unitary_right hA) i) i
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using h

private lemma sf_unitary_col_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (r : Fin n) :
    ∑ i : Fin n, (hA.eigenvectorUnitary.val i r) ^ 2 = 1 := by
  have h := congrFun (congrFun (sf_unitary_left hA) r) r
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using h

private lemma sf_symMatFun_id {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    symMatFun A hA id = A :=
  sf_spectral hA

private lemma sf_symMatFun_mul_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    symMatFun A hA f * symMatFun A hA g = symMatFun A hA (fun y => f y * g y) :=
  sf_sym_mul A hA f g

private lemma sf_symMatFun_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (symMatFun A hA f).trace = ∑ r : Fin n, f (hA.eigenvalues r) := by
  unfold symMatFun
  rw [Matrix.trace_mul_cycle, sf_unitary_left hA, Matrix.one_mul, Matrix.trace_diagonal]

private lemma sf_symMatFun_diag_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (f : ℝ → ℝ) (i : Fin n) :
    symMatFun A hA f i i = ∑ r : Fin n, (hA.eigenvectorUnitary.val i r) ^ 2 * f (hA.eigenvalues r) := by
  unfold symMatFun
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]; dsimp; ring

private lemma sf_unitary_norm_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : Vec n) :
    ∑ r : Fin n, (∑ k : Fin n, hA.eigenvectorUnitary.val k r * v k) ^ 2 = ∑ k : Fin n, (v k) ^ 2 := by
  let U := hA.eigenvectorUnitary.val
  change ∑ r : Fin n, (∑ k : Fin n, U k r * v k) ^ 2 = ∑ k : Fin n, (v k) ^ 2
  have h1 : ∀ r : Fin n, (∑ k : Fin n, U k r * v k) ^ 2 =
      ∑ k₁ : Fin n, ∑ k₂ : Fin n, (v k₁ * v k₂) * (U k₁ r * U.transpose r k₂) := fun r => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    simp only [Matrix.transpose_apply]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ k₁ : Fin n, ∑ r : Fin n, ∑ k₂ : Fin n, (v k₁ * v k₂) * (U k₁ r * U.transpose r k₂)
      = ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ r : Fin n, (v k₁ * v k₂) * (U k₁ r * U.transpose r k₂) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k₁ : Fin n, ∑ k₂ : Fin n, (v k₁ * v k₂) * (U * U.transpose) k₁ k₂ :=
        Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by
          rw [Matrix.mul_apply, Finset.mul_sum]
    _ = ∑ k₁ : Fin n, (v k₁) ^ 2 := Finset.sum_congr rfl fun k₁ _ => by
        rw [sf_unitary_right hA]; simp [Matrix.one_apply, sq]

private lemma sf_herm_eigvec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (i r : Fin n) :
    ∑ j : Fin n, A i j * hA.eigenvectorUnitary.val j r =
      hA.eigenvectorUnitary.val i r * hA.eigenvalues r := by
  let U := hA.eigenvectorUnitary.val
  have hmul : A * U = U * Matrix.diagonal hA.eigenvalues := by
    calc A * U = (U * Matrix.diagonal hA.eigenvalues * U.transpose) * U := by
            rw [show U * Matrix.diagonal hA.eigenvalues * U.transpose = A from sf_spectral hA]
      _ = U * Matrix.diagonal hA.eigenvalues * (U.transpose * U) := Matrix.mul_assoc _ _ _
      _ = U * Matrix.diagonal hA.eigenvalues := by rw [sf_unitary_left hA, Matrix.mul_one]
  have h := congrFun (congrFun hmul i) r
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
  exact h

private lemma sf_sym_quad_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (φ : ℝ → ℝ) (v : Vec n) :
    ∑ k : Fin n, ∑ l : Fin n, v k * symMatFun A hA φ k l * v l =
      ∑ r : Fin n, (∑ k : Fin n, hA.eigenvectorUnitary.val k r * v k) ^ 2 * φ (hA.eigenvalues r) := by
  let U := hA.eigenvectorUnitary.val
  have hentry : ∀ k l, symMatFun A hA φ k l = ∑ r : Fin n, U k r * φ (hA.eigenvalues r) * U l r := fun k l => by
    unfold symMatFun
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp_rw [hentry, Finset.mul_sum, Finset.sum_mul]
  calc ∑ k : Fin n, ∑ l : Fin n, ∑ r : Fin n, v k * (U k r * φ (hA.eigenvalues r) * U l r) * v l
      = ∑ k : Fin n, ∑ r : Fin n, ∑ l : Fin n, v k * (U k r * φ (hA.eigenvalues r) * U l r) * v l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r : Fin n, ∑ k : Fin n, ∑ l : Fin n, v k * (U k r * φ (hA.eigenvalues r) * U l r) * v l :=
        Finset.sum_comm
    _ = ∑ r : Fin n, (∑ k : Fin n, U k r * v k) ^ 2 * φ (hA.eigenvalues r) :=
        Finset.sum_congr rfl fun r _ => by
          rw [sq, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring

private lemma sf_herm_sq_quad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (w : Vec n) :
    ∑ k : Fin n, (∑ l : Fin n, M k l * w l) ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n, w a * (M * M) a b * w b := by
  have hsym : ∀ a k, M a k = M k a := fun a k => by
    have h := congrFun (congrFun hM.eq k) a
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] using h
  symm
  calc ∑ a : Fin n, ∑ b : Fin n, w a * (M * M) a b * w b
      = ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n, w a * (M a k * M k b) * w b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a : Fin n, ∑ k : Fin n, ∑ b : Fin n, w a * (M a k * M k b) * w b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, w a * (M a k * M k b) * w b := Finset.sum_comm
    _ = ∑ k : Fin n, (∑ l : Fin n, M k l * w l) ^ 2 := Finset.sum_congr rfl fun k _ => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [hsym a k]; ring

private lemma sf_jac_eig_bounds {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max) (x : Vec n) (r : Fin n) :
    (hT.jac_bounds x).1.eigenvalues r ∈ Icc c_min c_max :=
  ⟨sf_eigen_lower (hT.jac_bounds x).1 (hT.jac_bounds x).2.1 r,
   sf_eigen_upper (hT.jac_bounds x).1 (hT.jac_bounds x).2.2 r⟩

private lemma sf_jac_cont {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max) (i j : Fin n) :
    Continuous (fun x => jacobianMat T x i j) := by
  have hTi : ContDiff ℝ 1 (fun x => T x i) :=
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp (hT.smooth.of_le (by simp))
  exact ((hTi.continuous_fderiv (by simp)).clm_apply continuous_const)

private lemma sf_S_eq_log {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max) (φ : ℝ → ℝ) (x : Vec n) :
    symMatFun (SMat (jacobianMat T) (fun y => (hT.jac_bounds y).1) x)
      (SMat_isHermitian (jacobianMat T) (fun y => (hT.jac_bounds y).1) x) φ =
      symMatFun (jacobianMat T x) (hT.jac_bounds x).1 (fun y => φ (Real.log c0Const - Real.log y)) :=
  sf_sym_comp (hT.jac_bounds x).1 (fun y => Real.log c0Const - Real.log y) φ
    (SMat_isHermitian (jacobianMat T) (fun y => (hT.jac_bounds y).1) x)

private lemma sf_S_continuous {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (i j : Fin n) :
    Continuous (fun x => symMatFun (SMat (jacobianMat T) (fun y => (hT.jac_bounds y).1) x)
      (SMat_isHermitian (jacobianMat T) (fun y => (hT.jac_bounds y).1) x) φ i j) := by
  have heq : (fun x => symMatFun (SMat (jacobianMat T) (fun y => (hT.jac_bounds y).1) x)
      (SMat_isHermitian (jacobianMat T) (fun y => (hT.jac_bounds y).1) x) φ i j) =
      fun x => symMatFun (jacobianMat T x) (hT.jac_bounds x).1 (fun y => φ (Real.log c0Const - Real.log y)) i j :=
    funext fun x => congrFun (congrFun (sf_S_eq_log hT φ x) i) j
  rw [heq]
  refine sf_sym_continuous (jacobianMat T) (fun x => (hT.jac_bounds x).1) (sf_jac_cont hT)
    (sf_jac_eig_bounds hT) (fun y => φ (Real.log c0Const - Real.log y)) ?_ i j
  exact hφ.comp_continuousOn (continuousOn_const.sub (Real.continuousOn_log.mono fun y hy => (hT.c_min_pos.trans_le hy.1).ne'))


private lemma sf_M_le_t_sq (s : ℝ) : MFun s ≤ (tFun s) ^ 2 := by
  obtain ⟨ht, _, hk, _⟩ := sf_p_slope s
  have hk0 : 0 ≤ kFun s := by
    unfold kFun
    refine mul_nonneg sf_c0_pos.le (intervalIntegral.integral_nonneg zero_le_one fun v _ => by positivity)
  unfold MFun
  nlinarith

private lemma sf_t_le_j_of_nonpos {s : ℝ} (hs : s ≤ 0) : tFun s ≤ jFun s := by
  unfold tFun jFun
  apply mul_le_mul_of_nonneg_left _ sf_c0_pos.le
  calc (∫ v in (0 : ℝ)..1, Real.exp (-s * v ^ 2))
      ≤ ∫ _v in (0 : ℝ)..1, Real.exp (-s) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 1)
          intervalIntegrable_const fun v hv => Real.exp_le_exp.mpr ?_
        have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
        nlinarith
    _ = Real.exp (-s) := by simp

private lemma sf_t_le_c0_of_nonneg {s : ℝ} (hs : 0 ≤ s) : tFun s ≤ c0Const := by
  unfold tFun
  calc c0Const * (∫ v in (0 : ℝ)..1, Real.exp (-s * v ^ 2))
      ≤ c0Const * (∫ _v in (0 : ℝ)..1, (1 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
          ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 1)
          intervalIntegrable_const fun v _ => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])) sf_c0_pos.le
    _ = c0Const := by simp

private lemma sf_p_deriv_le_j {N s : ℝ} (hN : 0 ≤ N) (hs : s ≤ N) :
    deriv PFun s ≤ Real.exp N * jFun s := by
  obtain ⟨_, _, hi, _⟩ := section_9_scalar_identities
  obtain ⟨_, _, _, _, hM, hp, _⟩ := hi s
  rw [hp]
  have h1 : Real.sqrt (MFun s) ≤ tFun s := by
    rw [← Real.sqrt_sq (sf_p_slope s).1.le]
    exact Real.sqrt_le_sqrt (sf_M_le_t_sq s)
  rcases le_total s 0 with h0 | h0
  · calc Real.sqrt (MFun s) ≤ tFun s := h1
      _ ≤ jFun s := sf_t_le_j_of_nonpos h0
      _ ≤ Real.exp N * jFun s := le_mul_of_one_le_left (sf_j_pos s).le (Real.one_le_exp hN)
  · calc Real.sqrt (MFun s) ≤ tFun s := h1
      _ ≤ c0Const := sf_t_le_c0_of_nonneg h0
      _ = Real.exp s * jFun s := by unfold jFun; rw [← mul_assoc, mul_comm (Real.exp s), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp N * jFun s := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) (sf_j_pos s).le

private lemma sf_p_diff_le_j_diff {N s u : ℝ} (hN : 0 ≤ N) (hs : s ≤ N) (hu : u ≤ N) :
    (PFun s - PFun u) ^ 2 ≤ Real.exp (2 * N) * (jFun s - jFun u) ^ 2 := by
  have hord : ∀ x y : ℝ, x ≤ y → y ≤ N → PFun y - PFun x ≤ Real.exp N * (jFun x - jFun y) := by
    intro x y hxy hyN
    let g : ℝ → ℝ := fun z => Real.exp N * jFun z + PFun z
    have hg : ∀ z, HasDerivAt g (Real.exp N * (-jFun z) + deriv PFun z) z := fun z =>
      ((sf_j_deriv z).const_mul (Real.exp N)).add (sf_p_diff z).hasDerivAt
    have hdec : g y ≤ g x := by
      have hinc : (-g) x ≤ (-g) y := by
        apply sf_increasing (d := fun z => -(Real.exp N * (-jFun z) + deriv PFun z))
          (fun z => (hg z).neg) hxy fun z hz => ?_
        have hle := sf_p_deriv_le_j hN (hz.2.le.trans hyN)
        linarith
      simp only [Pi.neg_apply] at hinc; linarith
    dsimp only [g] at hdec; linarith
  have hsq_ord : ∀ x y : ℝ, x ≤ y → y ≤ N → (PFun y - PFun x) ^ 2 ≤ Real.exp (2 * N) * (jFun x - jFun y) ^ 2 := by
    intro x y hxy hyN
    have h1 := hord x y hxy hyN
    have hnn : 0 ≤ PFun y - PFun x := sub_nonneg.mpr (sf_p_mono hxy)
    have hsq := pow_le_pow_left₀ hnn h1 2
    rw [mul_pow, ← Real.exp_nat_mul] at hsq
    simpa [Nat.cast_ofNat] using hsq
  rcases le_total s u with h | h
  · have := hsq_ord s u h hu; nlinarith
  · have := hsq_ord u s h hs; nlinarith

private lemma sf_P_growth (s : ℝ) :
    (PFun s) ^ 2 ≤ 16 * (1 + max s 0 + (jFun s) ^ 2) := by
  obtain ⟨_, _, hi, _⟩ := section_9_scalar_identities
  have hP0 : PFun 0 = 0 := by unfold PFun; simp
  have hM_le_1 : ∀ z : ℝ, 0 ≤ z → MFun z ≤ 4 / (1 + z) := by
    intro z hz
    have hpos_k : 0 ≤ kFun z := by
      unfold kFun; exact mul_nonneg sf_c0_pos.le
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity)
    have htk := (sf_p_slope z).2.2.1
    have h3M : 3 * MFun z ≤ (tFun z) ^ 2 := by unfold MFun; nlinarith
    rcases le_total z 1 with hz1 | hz1
    · have ht2 : (tFun z) ^ 2 ≤ 4 := by
        have h1 := sf_t_le_c0_of_nonneg hz
        nlinarith [sf_c0_le_two, (sf_p_slope z).1]
      have hMle : MFun z ≤ 4 / 3 := by linarith
      have h1z : (4 : ℝ) / 3 ≤ 4 / (1 + z) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      exact hMle.trans h1z
    · have hcal := (hi z).2.2.1
      have h2t : 2 * z * (tFun z) ^ 2 ≤ 3 := by nlinarith [mul_nonneg (sf_j_pos z).le hpos_k]
      have h6tM : 6 * z * MFun z ≤ 3 := by nlinarith
      have hMle : MFun z ≤ 1 / (2 * z) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      have h1z : 1 / (2 * z) ≤ 4 / (1 + z) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      exact hMle.trans h1z
  rcases le_total 0 s with hs | hs
  · let g : ℝ → ℝ := fun z => 4 * Real.sqrt (1 + z) - PFun z
    have hg : ∀ z : ℝ, 0 ≤ z → HasDerivAt g (2 / Real.sqrt (1 + z) - deriv PFun z) z := fun z hz => by
      have h1 : HasDerivAt (fun w => 1 + w) 1 z := by simpa using (hasDerivAt_id' z).const_add 1
      have h2 : HasDerivAt (fun w => Real.sqrt (1 + w)) (1 / (2 * Real.sqrt (1 + z))) z := by
        have h := (Real.hasDerivAt_sqrt (by linarith : (1 + z) ≠ 0)).comp z h1
        rw [mul_one] at h
        exact h
      have h3 : HasDerivAt (fun w => 4 * Real.sqrt (1 + w)) (2 / Real.sqrt (1 + z)) z := by
        convert h2.const_mul 4 using 1
        have : 0 < Real.sqrt (1 + z) := Real.sqrt_pos.mpr (by linarith)
        field_simp [this.ne']; ring
      exact h3.sub (sf_p_diff z).hasDerivAt
    have hnondec : g 0 ≤ g s := by
      rcases hs.eq_or_lt with rfl | hlt
      · exact le_rfl
      · obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope g hlt
          (fun z hz => (hg z hz.1).continuousAt.continuousWithinAt)
          (fun z hz => (hg z hz.1.le).differentiableAt.differentiableWithinAt)
        have hd_z : 0 ≤ deriv g z := by
          rw [(hg z hz.1.le).deriv, (hi z).2.2.2.2.2.1]
          have hz0 : 0 ≤ z := hz.1.le
          have hsq : MFun z ≤ 4 / (1 + z) := hM_le_1 z hz0
          have hrt : Real.sqrt (MFun z) ≤ 2 / Real.sqrt (1 + z) := by
            calc Real.sqrt (MFun z) ≤ Real.sqrt (4 / (1 + z)) := Real.sqrt_le_sqrt hsq
              _ = Real.sqrt 4 / Real.sqrt (1 + z) := Real.sqrt_div (by norm_num) _
              _ = 2 / Real.sqrt (1 + z) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        have hpos := sub_pos.mpr hlt
        rw [he, div_nonneg_iff] at hd_z
        rcases hd_z with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    have hP_nn : 0 ≤ PFun s := hP0 ▸ sf_p_mono hs
    have hP_le : PFun s ≤ 4 * Real.sqrt (1 + s) := by
      dsimp only [g] at hnondec; rw [hP0] at hnondec; norm_num at hnondec; linarith
    have hsq := pow_le_pow_left₀ hP_nn hP_le 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
    rw [max_eq_left hs]
    nlinarith [sq_nonneg (jFun s)]
  · have hP_np : PFun s ≤ 0 := hP0 ▸ sf_p_mono hs
    have hdiff := sf_p_diff_le_j_diff (N := 0) le_rfl hs le_rfl
    rw [hP0, sub_zero, mul_zero, Real.exp_zero, one_mul] at hdiff
    have hj_ge : 0 ≤ jFun s - jFun 0 := sub_nonneg.mpr (sf_j_antitone hs)
    have hj_le : jFun s - jFun 0 ≤ jFun s := sub_le_self _ (sf_j_pos 0).le
    have hsq : (jFun s - jFun 0) ^ 2 ≤ (jFun s) ^ 2 := pow_le_pow_left₀ hj_ge hj_le 2
    rw [max_eq_right hs]
    nlinarith [sq_nonneg (jFun s)]


private def sfGauss1D (t : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))

private lemma sf_gauss1D_nonneg (t : ℝ) : 0 ≤ sfGauss1D t := by
  unfold sfGauss1D; positivity

private lemma sf_gauss1D_int : Integrable sfGauss1D volume := by
  have hrew : sfGauss1D = fun t => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * t ^ 2) := by
    ext t; unfold sfGauss1D; congr 2; ring
  rw [hrew]; exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

private lemma sf_gauss1D_mass : (∫ t : ℝ, sfGauss1D t) = 1 := by
  have hrew : sfGauss1D = fun t => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * t ^ 2) := by
    ext t; unfold sfGauss1D; congr 2; ring
  rw [hrew, integral_const_mul, integral_gaussian (1 / 2)]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, one_div,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma sf_stdGaussian_factor {n : ℕ} (x : Vec n) :
    stdGaussianDensity n x = ∏ j : Fin n, sfGauss1D (x j) := by
  unfold stdGaussianDensity sfGauss1D eucSqNorm
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  have hexp_eq : -(∑ j : Fin n, x j ^ 2) / 2 = ∑ j : Fin n, -(x j ^ 2 / 2) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hexp_eq]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [div_pow, one_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpi.le,
    one_div, ← Real.rpow_neg hpi.le]
  congr 1; congr 1; ring

private lemma sf_gauss_coord_integral {n : ℕ} (i : Fin n) (φ : ℝ → ℝ)
    (hφ : Integrable (fun t => φ t * sfGauss1D t) volume) :
    Integrable (fun x : Vec n => φ (x i)) (stdGaussianMeasure n) ∧
      (∫ x : Vec n, φ (x i) ∂(stdGaussianMeasure n)) = ∫ t : ℝ, φ t * sfGauss1D t := by
  have hmeas_g : AEMeasurable (fun x : Vec n => ENNReal.ofReal (stdGaussianDensity n x)) volume := by
    unfold stdGaussianDensity
    have hc : Continuous (fun x : Vec n => (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-eucSqNorm x / 2)) :=
      continuous_const.mul (Real.continuous_exp.comp ((continuous_eucSqNorm (n := n)).neg.div_const 2))
    exact (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable
  let g_fac : Fin n → ℝ → ℝ := fun j t => if j = i then φ t * sfGauss1D t else sfGauss1D t
  have hprod : (fun x : Vec n => (ENNReal.ofReal (stdGaussianDensity n x)).toReal • φ (x i)) =
      fun x => ∏ j : Fin n, g_fac j (x j) := by
    ext x
    have hnn : 0 ≤ stdGaussianDensity n x := by unfold stdGaussianDensity; positivity
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, sf_stdGaussian_factor x,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h1 : g_fac i (x i) = φ (x i) * sfGauss1D (x i) := by simp [g_fac]
    have h2 : ∏ j ∈ Finset.univ.erase i, g_fac j (x j) =
        ∏ j ∈ Finset.univ.erase i, sfGauss1D (x j) :=
      Finset.prod_congr rfl fun j hj => by simp [g_fac, (Finset.mem_erase.mp hj).1]
    rw [h1, h2]; ring
  have hint_prod : Integrable (fun x : Vec n => ∏ j : Fin n, g_fac j (x j))
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) :=
    Integrable.fintype_prod fun j => by
      by_cases hji : j = i
      · simpa [g_fac, hji] using hφ
      · simpa [g_fac, hji] using sf_gauss1D_int
  refine ⟨?_, ?_⟩
  · rw [stdGaussianMeasure, lawOfDensity, integrable_withDensity_iff_integrable_smul₀' hmeas_g
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hprod]
    exact hint_prod
  · rw [stdGaussianMeasure, lawOfDensity, integral_withDensity_eq_integral_toReal_smul₀ hmeas_g
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hprod]
    change (∫ x : Vec n, ∏ j : Fin n, g_fac j (x j) ∂(Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))) = _
    rw [integral_fintype_prod_eq_prod (f := g_fac), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h1 : (∫ t : ℝ, g_fac i t) = ∫ t : ℝ, φ t * sfGauss1D t := by simp [g_fac]
    have h2 : ∏ j ∈ Finset.univ.erase i, (∫ t : ℝ, g_fac j t) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hne := (Finset.mem_erase.mp hj).1
      simpa [g_fac, hne] using sf_gauss1D_mass
    rw [h1, h2, mul_one]

private lemma sf_gauss_exp_moment {n : ℕ} (i : Fin n) {α : ℝ} (hα : α < 1 / 2) :
    Integrable (fun x : Vec n => Real.exp (α * (x i) ^ 2)) (stdGaussianMeasure n) ∧
      (∫ x : Vec n, Real.exp (α * (x i) ^ 2) ∂(stdGaussianMeasure n)) =
        1 / Real.sqrt (1 - 2 * α) := by
  have h1D : Integrable (fun t : ℝ => Real.exp (α * t ^ 2) * sfGauss1D t) volume ∧
      (∫ t : ℝ, Real.exp (α * t ^ 2) * sfGauss1D t) = 1 / Real.sqrt (1 - 2 * α) := by
    have hrew : (fun t : ℝ => Real.exp (α * t ^ 2) * sfGauss1D t) =
        fun t => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 - α) * t ^ 2) := by
      ext t; unfold sfGauss1D
      rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hpos : 0 < 1 / 2 - α := by linarith
    have hint := (integrable_exp_neg_mul_sq hpos).const_mul (1 / Real.sqrt (2 * Real.pi))
    rw [hrew]
    refine ⟨hint, ?_⟩
    rw [integral_const_mul, integral_gaussian (1 / 2 - α)]
    have hpi : 0 < Real.pi := Real.pi_pos
    have h12 : 0 < 1 - 2 * α := by linarith
    have hdiv : Real.pi / (1 / 2 - α) = (2 * Real.pi) / (1 - 2 * α) := by field_simp [hpos.ne', h12.ne']
    rw [hdiv, Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi)]
    have hrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hrt]
  obtain ⟨hi, he⟩ := sf_gauss_coord_integral i (fun t => Real.exp (α * t ^ 2)) h1D.1
  exact ⟨hi, he.trans h1D.2⟩

private lemma sf_gauss_pow_int {n : ℕ} (i : Fin n) (k : ℕ) :
    Integrable (fun x : Vec n => |x i| ^ k) (stdGaussianMeasure n) := by
  have h1D : Integrable (fun t : ℝ => |t| ^ k * sfGauss1D t) volume := by
    have h1 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      ((4 * (k : ℝ) + 4) ^ k / Real.sqrt (2 * Real.pi))
    have hmeas : AEStronglyMeasurable (fun t : ℝ => |t| ^ k * sfGauss1D t) volume :=
      ((continuous_abs.pow k).mul (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable
    refine h1.mono' hmeas (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) k) (sf_gauss1D_nonneg t))]
    unfold sfGauss1D
    have hexp : Real.exp (-(t ^ 2 / 2)) = Real.exp (-(1 / 4) * t ^ 2) * Real.exp (-(1 / 4) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdom : |t| ^ k * Real.exp (-(1 / 4) * t ^ 2) ≤ (4 * (k : ℝ) + 4) ^ k := by
      rcases le_or_gt |t| (4 * (k : ℝ) + 4) with hle | hgt
      · calc |t| ^ k * Real.exp (-(1 / 4) * t ^ 2)
            ≤ |t| ^ k * 1 := mul_le_mul_of_nonneg_left
              (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])) (pow_nonneg (abs_nonneg t) k)
          _ = |t| ^ k := mul_one _
          _ ≤ (4 * (k : ℝ) + 4) ^ k := pow_le_pow_left₀ (abs_nonneg t) hle k
      · have he1 : Real.exp (-(1 / 4) * t ^ 2) = (Real.exp ((1 / 4) * t ^ 2))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [he1, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have hbase : 1 + |t| ≤ Real.exp (|t|) := by linarith [Real.add_one_le_exp |t|]
        have hstep : |t| ≤ Real.exp ((1 / 4) * t ^ 2 / ((k : ℝ) + 1)) := by
          have hlin : |t| ≤ (1 / 4) * t ^ 2 / ((k : ℝ) + 1) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1), ← sq_abs t]
            nlinarith [abs_nonneg t]
          linarith [Real.add_one_le_exp ((1 / 4) * t ^ 2 / ((k : ℝ) + 1))]
        have hpow := pow_le_pow_left₀ (abs_nonneg t) hstep k
        rw [← Real.exp_nat_mul] at hpow
        have hexp_le : Real.exp ((k : ℝ) * ((1 / 4) * t ^ 2 / ((k : ℝ) + 1))) ≤
            Real.exp ((1 / 4) * t ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hk_le : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          calc (k : ℝ) * ((1 / 4) * t ^ 2 / ((k : ℝ) + 1))
              = ((k : ℝ) / ((k : ℝ) + 1)) * ((1 / 4) * t ^ 2) := by ring
            _ ≤ 1 * ((1 / 4) * t ^ 2) := mul_le_mul_of_nonneg_right hk_le (by positivity)
            _ = (1 / 4) * t ^ 2 := one_mul _
        have hbig1 : (1 : ℝ) ≤ (4 * (k : ℝ) + 4) ^ k := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        calc |t| ^ k ≤ Real.exp ((1 / 4) * t ^ 2) := hpow.trans hexp_le
          _ ≤ (4 * (k : ℝ) + 4) ^ k * Real.exp ((1 / 4) * t ^ 2) :=
              le_mul_of_one_le_left (Real.exp_pos _).le hbig1
    rw [hexp]
    calc |t| ^ k * (1 / Real.sqrt (2 * Real.pi) * (Real.exp (-(1 / 4) * t ^ 2) * Real.exp (-(1 / 4) * t ^ 2)))
        = (1 / Real.sqrt (2 * Real.pi)) * ((|t| ^ k * Real.exp (-(1 / 4) * t ^ 2)) * Real.exp (-(1 / 4) * t ^ 2)) := by ring
      _ ≤ (1 / Real.sqrt (2 * Real.pi)) * ((4 * (k : ℝ) + 4) ^ k * Real.exp (-(1 / 4) * t ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdom (Real.exp_pos _).le) (by positivity)
      _ = (4 * (k : ℝ) + 4) ^ k / Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 4) * t ^ 2) := by ring
  exact (sf_gauss_coord_integral i (fun t => |t| ^ k) h1D).1

private lemma sf_gauss_tail_16 {n : ℕ} (i : Fin n) :
    Integrable (fun x : Vec n => if 16 < (x i) ^ 2 / 2 then (1 : ℝ) else 0) (stdGaussianMeasure n) ∧
      (∫ x : Vec n, (if 16 < (x i) ^ 2 / 2 then (1 : ℝ) else 0) ∂(stdGaussianMeasure n)) ≤ 1 / 128 := by
  obtain ⟨hexp_i, hexp_v⟩ := sf_gauss_exp_moment i (α := 1 / 4) (by norm_num)
  have hmeas : AEStronglyMeasurable (fun x : Vec n => if 16 < (x i) ^ 2 / 2 then (1 : ℝ) else 0)
      (stdGaussianMeasure n) :=
    (Measurable.ite (measurableSet_lt measurable_const (((measurable_pi_apply i).pow_const 2).div_const 2))
      measurable_const measurable_const).aestronglyMeasurable
  have hpt : ∀ x : Vec n, (if 16 < (x i) ^ 2 / 2 then (1 : ℝ) else 0) ≤
      Real.exp (-8) * Real.exp ((1 / 4) * (x i) ^ 2) := fun x => by
    split_ifs with h
    · rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    · positivity
  have hint : Integrable (fun x : Vec n => if 16 < (x i) ^ 2 / 2 then (1 : ℝ) else 0) (stdGaussianMeasure n) :=
    (hexp_i.const_mul (Real.exp (-8))).mono' hmeas (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by split_ifs <;> norm_num)]; exact hpt x)
  refine ⟨hint, ?_⟩
  have hm := integral_mono hint (hexp_i.const_mul (Real.exp (-8))) hpt
  rw [integral_const_mul, hexp_v] at hm
  have hrt : 1 / Real.sqrt (1 - 2 * (1 / 4 : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - 2 * (1 / 4 : ℝ)),
      Real.sqrt_nonneg (1 - 2 * (1 / 4 : ℝ))]
  have he8 : Real.exp (-8) ≤ 1 / 256 := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow := pow_le_pow_left₀ (by norm_num) he1 8
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow; linarith
  calc (∫ x, (if 16 < (x i) ^ 2 / 2 then (1 : ℝ) else 0) ∂(stdGaussianMeasure n))
      ≤ Real.exp (-8) * (1 / Real.sqrt (1 - 2 * (1 / 4 : ℝ))) := hm
    _ ≤ (1 / 256) * 2 := mul_le_mul he8 hrt (by positivity) (by norm_num)
    _ = 1 / 128 := by norm_num

private lemma sf_gauss_coord_moments (hGauss : GaussianSobolevInputs) {n : ℕ}
    [IsProbabilityMeasure (stdGaussianMeasure n)] (i : Fin n) :
    (∫ x : Vec n, (x i) ^ 2 ∂(stdGaussianMeasure n)) = 1 ∧
      (∫ x : Vec n, ((x i) ^ 2 / 2 - 1 / 2) ^ 2 ∂(stdGaussianMeasure n)) = 1 / 2 := by
  have hpd_pow : ∀ (k : ℕ) (x : Vec n) (j : Fin n),
      partialDeriv (fun y : Vec n => (y i) ^ k) j x =
        if j = i then (k : ℝ) * (x i) ^ (k - 1) else 0 := fun k x j => by
    have hcd : ContDiff ℝ 1 (fun y : Vec n => (y i) ^ k) := (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).pow k
    have hfd := (hcd.differentiable (by simp) x).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => x + t • stdBasis j) (stdBasis j) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (stdBasis j)).const_add x
    have hx0 : x + (0 : ℝ) • stdBasis j = x := by simp
    have h1 := (show HasFDerivAt (fun y : Vec n => (y i) ^ k) (fderiv ℝ (fun y : Vec n => (y i) ^ k) x)
      (x + (0 : ℝ) • stdBasis j) by rwa [hx0]).comp_hasDerivAt 0 hl
    change HasDerivAt (fun t : ℝ => ((x + t • stdBasis j) i) ^ k) _ 0 at h1
    by_cases hji : j = i
    · subst hji
      have heq : (fun t : ℝ => ((x + t • stdBasis j) j) ^ k) = fun t => (x j + t) ^ k := by
        ext t; simp [stdBasis, Pi.single_apply]
      rw [if_pos rfl]; change fderiv ℝ (fun y : Vec n => (y j) ^ k) x (stdBasis j) = _
      have h2 : HasDerivAt (fun t : ℝ => (x j + t) ^ k) ((k : ℝ) * (x j) ^ (k - 1)) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x j)).fun_pow k
      rw [heq] at h1; exact h1.unique h2
    · rw [if_neg hji]; change fderiv ℝ (fun y : Vec n => (y i) ^ k) x (stdBasis j) = 0
      have heq : (fun t : ℝ => ((x + t • stdBasis j) i) ^ k) = fun _ => (x i) ^ k := by
        ext t; simp [stdBasis, Pi.single_apply, Ne.symm hji]
      rw [heq] at h1; exact h1.unique (hasDerivAt_const 0 _)
  have h2_int : Integrable (fun x : Vec n => (x i) ^ 2) (stdGaussianMeasure n) := by
    simpa [sq_abs] using sf_gauss_pow_int i 2
  have h4_int : Integrable (fun x : Vec n => (x i) ^ 4) (stdGaussianMeasure n) := by
    have := sf_gauss_pow_int i 4
    exact this.congr (ae_of_all _ fun x => by dsimp only; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs])
  have h6_int : Integrable (fun x : Vec n => |x i| ^ 6) (stdGaussianMeasure n) := sf_gauss_pow_int i 6
  have h2_eq : (∫ x : Vec n, (x i) ^ 2 ∂(stdGaussianMeasure n)) = 1 := by
    have hibp := hGauss.ibp (fun x : Vec n => x i) i (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
      (by simpa [sq_abs] using h2_int)
      (by
        have hgrad : ∀ x : Vec n, eucSqNorm (gradVec (fun y : Vec n => y i) x) = 1 := fun x => by
          unfold eucSqNorm gradVec
          have := fun j => hpd_pow 1 x j
          simp only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one] at this
          simp [this]
        simp_rw [hgrad]; exact integrable_const 1)
    have h1 := hpd_pow 1
    simp only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one] at h1
    simp only [h1, ↓reduceIte, integral_const, probReal_univ, one_smul] at hibp
    simpa [sq] using hibp
  have h4_eq : (∫ x : Vec n, (x i) ^ 4 ∂(stdGaussianMeasure n)) = 3 := by
    have hibp := hGauss.ibp (fun x : Vec n => (x i) ^ 3) i
      ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).pow 3)
      (by
        refine h6_int.congr (ae_of_all _ fun x => ?_)
        dsimp only; rw [abs_pow, ← pow_mul])
      (by
        have hgrad : ∀ x : Vec n, eucSqNorm (gradVec (fun y : Vec n => (y i) ^ 3) x) = 9 * (x i) ^ 4 := fun x => by
          unfold eucSqNorm gradVec
          have h3 := fun j => hpd_pow 3 x j
          simp only [Nat.cast_ofNat] at h3
          simp only [h3, ite_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        simp_rw [hgrad]; exact h4_int.const_mul 9)
    have h3 := fun x => hpd_pow 3 x i
    simp only [↓reduceIte, Nat.cast_ofNat] at h3
    have hrew : (fun x : Vec n => x i * (x i) ^ 3) = fun x => (x i) ^ 4 := by ext x; ring
    rw [hrew] at hibp
    simp_rw [h3, integral_const_mul] at hibp
    rw [hibp]; norm_num; linarith
  refine ⟨h2_eq, ?_⟩
  have hrew : (fun x : Vec n => ((x i) ^ 2 / 2 - 1 / 2) ^ 2) =
      fun x => (1 / 4) * (x i) ^ 4 - (1 / 2) * (x i) ^ 2 + 1 / 4 := by ext x; ring
  have h1 : Integrable (fun x : Vec n => (1 / 4 : ℝ) * (x i) ^ 4 - (1 / 2) * (x i) ^ 2) (stdGaussianMeasure n) :=
    (h4_int.const_mul (1 / 4)).sub (h2_int.const_mul (1 / 2))
  rw [hrew, integral_add h1 (integrable_const (1 / 4 : ℝ)),
    integral_sub (h4_int.const_mul (1 / 4)) (h2_int.const_mul (1 / 2)),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, h4_eq, h2_eq]
  norm_num


private lemma sf_mix_inner_point {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (f₁ f₂ g₁ g₂ : ℝ → ℝ) (u : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
        (symMatFun A hA f₁ i j - Matrix.diagonal (fun k => g₁ (u k)) i j) *
        (symMatFun A hA f₂ i j - Matrix.diagonal (fun k => g₂ (u k)) i j)) =
      ∑ i : Fin n, ∑ r : Fin n, (hA.eigenvectorUnitary.val i r) ^ 2 *
        (f₁ (hA.eigenvalues r) - g₁ (u i)) * (f₂ (hA.eigenvalues r) - g₂ (u i)) := by
  let M₁ := symMatFun A hA f₁
  let M₂ := symMatFun A hA f₂
  let D₁ := Matrix.diagonal (fun k => g₁ (u k))
  let D₂ := Matrix.diagonal (fun k => g₂ (u k))
  have hsym₁ : Matrix.transpose M₁ = M₁ := by
    have := (symMatFun_isHermitian A hA f₁).eq; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hdot : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, (∑ i, ∑ j, X i j * Y i j) = (Matrix.transpose X * Y).trace := fun X Y => by
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [Matrix.transpose_apply]
  have h1 : (∑ i, ∑ j, M₁ i j * M₂ i j) = ∑ i, ∑ r, (hA.eigenvectorUnitary.val i r) ^ 2 *
      (f₁ (hA.eigenvalues r) * f₂ (hA.eigenvalues r)) := by
    rw [hdot, hsym₁]; dsimp only [M₁, M₂]
    rw [sf_symMatFun_mul_eq, sf_symMatFun_trace]
    calc ∑ r : Fin n, f₁ (hA.eigenvalues r) * f₂ (hA.eigenvalues r)
        = ∑ r : Fin n, (∑ i : Fin n, (hA.eigenvectorUnitary.val i r) ^ 2) *
            (f₁ (hA.eigenvalues r) * f₂ (hA.eigenvalues r)) :=
          Finset.sum_congr rfl fun r _ => by rw [sf_unitary_col_sum hA r, one_mul]
      _ = ∑ r : Fin n, ∑ i : Fin n, (hA.eigenvectorUnitary.val i r) ^ 2 *
            (f₁ (hA.eigenvalues r) * f₂ (hA.eigenvalues r)) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_mul _ _ _
      _ = _ := Finset.sum_comm
  have h2 : (∑ i, ∑ j, M₁ i j * D₂ i j) = ∑ i, ∑ r, (hA.eigenvectorUnitary.val i r) ^ 2 *
      (f₁ (hA.eigenvalues r) * g₂ (u i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [D₂, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    dsimp only [M₁]; rw [sf_symMatFun_diag_entry, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  have h3 : (∑ i, ∑ j, D₁ i j * M₂ i j) = ∑ i, ∑ r, (hA.eigenvectorUnitary.val i r) ^ 2 *
      (g₁ (u i) * f₂ (hA.eigenvalues r)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [D₁, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    dsimp only [M₂]; rw [sf_symMatFun_diag_entry, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have h4 : (∑ i, ∑ j, D₁ i j * D₂ i j) = ∑ i, ∑ r, (hA.eigenvectorUnitary.val i r) ^ 2 *
      (g₁ (u i) * g₂ (u i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [D₁, D₂, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_mul, sf_unitary_row_sum hA i, one_mul]
  calc (∑ i, ∑ j, (M₁ i j - D₁ i j) * (M₂ i j - D₂ i j))
      = (∑ i, ∑ j, M₁ i j * M₂ i j) - (∑ i, ∑ j, M₁ i j * D₂ i j) -
        (∑ i, ∑ j, D₁ i j * M₂ i j) + (∑ i, ∑ j, D₁ i j * D₂ i j) := by
          simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    _ = ∑ i, ∑ r, (hA.eigenvectorUnitary.val i r) ^ 2 *
          (f₁ (hA.eigenvalues r) - g₁ (u i)) * (f₂ (hA.eigenvalues r) - g₂ (u i)) := by
          rw [h1, h2, h3, h4]
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring


private lemma sf_S_entry_bounded {n : ℕ} {V : Vec n → ℝ} {T : Vec n → Vec n}
    {c_min c_max : ℝ} (hT : KippMilmanTransport V T c_min c_max)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x i j,
      |symMatFun (SMat (jacobianMat T) (fun y => (hT.jac_bounds y).1) x)
        (SMat_isHermitian (jacobianMat T) (fun y => (hT.jac_bounds y).1) x) φ i j| ≤ M := by
  have hcont_on : ContinuousOn (fun y => φ (Real.log c0Const - Real.log y)) (Icc c_min c_max) :=
    hφ.comp_continuousOn (continuousOn_const.sub (Real.continuousOn_log.mono fun y hy => (hT.c_min_pos.trans_le hy.1).ne'))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := c_min) (b := c_max)).exists_bound_of_continuousOn hcont_on
  refine ⟨Real.sqrt (n : ℝ) * max M₀ 0, by positivity, fun x i j => ?_⟩
  rw [sf_S_eq_log hT φ x]
  have hsq : (symMatFun (jacobianMat T x) (hT.jac_bounds x).1 (fun y => φ (Real.log c0Const - Real.log y)) i j) ^ 2 ≤
      (n : ℝ) * (max M₀ 0) ^ 2 := by
    have h1 : (symMatFun (jacobianMat T x) (hT.jac_bounds x).1 (fun y => φ (Real.log c0Const - Real.log y)) i j) ^ 2 ≤
        ∑ a : Fin n, ∑ b : Fin n, (symMatFun (jacobianMat T x) (hT.jac_bounds x).1 (fun y => φ (Real.log c0Const - Real.log y)) a b) ^ 2 :=
      (Finset.single_le_sum (f := fun b => (symMatFun _ _ _ i b) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, (symMatFun _ _ _ a b) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have h2 : (∑ a : Fin n, ∑ b : Fin n, (symMatFun (jacobianMat T x) (hT.jac_bounds x).1 (fun y => φ (Real.log c0Const - Real.log y)) a b) ^ 2) =
        ∑ r : Fin n, (φ (Real.log c0Const - Real.log ((hT.jac_bounds x).1.eigenvalues r))) ^ 2 := by
      have hdot := sf_mix_inner_point (jacobianMat T x) (hT.jac_bounds x).1
        (fun y => φ (Real.log c0Const - Real.log y)) (fun y => φ (Real.log c0Const - Real.log y))
        (fun _ => 0) (fun _ => 0) (fun _ => 0)
      simp only [Matrix.diagonal_zero, Matrix.zero_apply, sub_zero, ← sq] at hdot
      rw [hdot, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by
        simp_rw [mul_assoc, ← Finset.sum_mul, sf_unitary_col_sum _ r, one_mul, sq]
    rw [h2] at h1
    have h3 : ∑ r : Fin n, (φ (Real.log c0Const - Real.log ((hT.jac_bounds x).1.eigenvalues r))) ^ 2 ≤
        ∑ _r : Fin n, (max M₀ 0) ^ 2 :=
      Finset.sum_le_sum fun r _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hM₀ _ (sf_jac_eig_bounds hT x r)).trans (le_max_left _ _)) 2
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h3
    exact h1.trans h3
  apply sf_sq_bound (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact hsq

private lemma sf_S_entry_integrable {n : ℕ} [IsProbabilityMeasure (stdGaussianMeasure n)]
    {V : Vec n → ℝ} {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max) (φ : ℝ → ℝ) (hφ : Continuous φ) (i j : Fin n) :
    Integrable (fun x => symMatFun (SMat (jacobianMat T) (fun y => (hT.jac_bounds y).1) x)
      (SMat_isHermitian (jacobianMat T) (fun y => (hT.jac_bounds y).1) x) φ i j) (stdGaussianMeasure n) := by
  obtain ⟨M, _, hM⟩ := sf_S_entry_bounded hT φ hφ
  exact (integrable_const M).mono' (sf_S_continuous hT φ hφ i j).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x i j)


private lemma sf_ky_fan_trace {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA01 : ∀ r, (hA.eigenvalues r = 0 ∨ hA.eigenvalues r = 1)) :
    let r := (Finset.univ.filter fun k : Fin n => hA.eigenvalues k = 1).card
    ∃ I : Finset (Fin n), I.card = r ∧
      (A * B).trace ≤ ∑ i ∈ I, hB.eigenvalues i := by
  classical
  let r := (Finset.univ.filter fun k : Fin n => hA.eigenvalues k = 1).card
  have htrA : A.trace = (r : ℝ) := by
    have h1 := sf_symMatFun_id A hA
    rw [← h1, sf_symMatFun_trace]
    change ∑ k : Fin n, hA.eigenvalues k = (r : ℝ)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => hA.eigenvalues k = 1)]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬hA.eigenvalues k = 1), hA.eigenvalues k = 0 :=
      Finset.sum_eq_zero fun k hk => (hA01 k).resolve_right (Finset.mem_filter.mp hk).2
    have h1' : ∑ k ∈ Finset.univ.filter (fun k : Fin n => hA.eigenvalues k = 1), hA.eigenvalues k = (r : ℝ) := by
      rw [Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2]
      simp [r]
    rw [h0, h1', add_zero]
  let U := hB.eigenvectorUnitary.val
  let a : Fin n → ℝ := fun i => (Matrix.transpose U * A * U) i i
  have ha_bd : ∀ i, 0 ≤ a i ∧ a i ≤ 1 := fun i => by
    let v : Vec n := fun k => U k i
    have hv1 : ∑ k, (v k) ^ 2 = 1 := sf_unitary_col_sum hB i
    have hdiag : a i = ∑ k : Fin n, (∑ l : Fin n, hA.eigenvectorUnitary.val l k * v l) ^ 2 * hA.eigenvalues k := by
      have ha_quad : a i = ∑ k : Fin n, ∑ l : Fin n, v k * A k l * v l := by
        dsimp only [a, v]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [ha_quad]
      have hq := sf_sym_quad_form A hA id v
      rw [sf_symMatFun_id] at hq
      simpa using hq
    have hnorm : ∑ k : Fin n, (∑ l : Fin n, hA.eigenvectorUnitary.val l k * v l) ^ 2 = 1 := by
      rw [sf_unitary_norm_sq hA v, hv1]
    rw [hdiag]
    constructor
    · exact Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by rcases hA01 k with h | h <;> linarith)
    · calc ∑ k, (∑ l, hA.eigenvectorUnitary.val l k * v l) ^ 2 * hA.eigenvalues k
          ≤ ∑ k, (∑ l, hA.eigenvectorUnitary.val l k * v l) ^ 2 * 1 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by rcases hA01 k with h | h <;> linarith) (sq_nonneg _)
        _ = 1 := by simpa using hnorm
  have hsum_a : ∑ i : Fin n, a i = (r : ℝ) := by
    have htr : (Matrix.transpose U * A * U).trace = A.trace := by
      rw [Matrix.trace_mul_cycle, sf_unitary_right hB, Matrix.one_mul]
    rw [← htrA, ← htr]; rfl
  have htrAB : (A * B).trace = ∑ i : Fin n, a i * hB.eigenvalues i := by
    have hBid := sf_symMatFun_id B hB
    conv_lhs => rw [← hBid]
    unfold symMatFun
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc,
      Matrix.mul_assoc]
    calc (Matrix.transpose U * (A * (U * Matrix.diagonal hB.eigenvalues))).trace
        = ((Matrix.transpose U * A * U) * Matrix.diagonal hB.eigenvalues).trace := by
          simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin n, a i * hB.eigenvalues i := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, a]
  -- Pick the `r` largest eigenvalues of `B` using a maximal-sum `r`-element subset `I`
  have hcard_le : r ≤ Fintype.card (Fin n) := by
    simpa [r] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun k => hA.eigenvalues k = 1)
  have hne : (Finset.powersetCard r (Finset.univ : Finset (Fin n))).Nonempty := by
    obtain ⟨I, _, hIc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hcard_le)
    exact ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIc⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image _ (fun S => ∑ i ∈ S, hB.eigenvalues i) hne
  have hI_card : I.card = r := (Finset.mem_powersetCard.mp hI_mem).2
  refine ⟨I, hI_card, ?_⟩
  rw [htrAB]
  -- By maximality of `I`, every `i ∈ I` and `j ∉ I` satisfies `hB.eigenvalues j ≤ hB.eigenvalues i`!
  have hdom : ∀ i ∈ I, ∀ j ∉ I, hB.eigenvalues j ≤ hB.eigenvalues i := by
    intro i hi j hj
    let I' := insert j (I.erase i)
    have hI'_card : I'.card = r := by
      have hj_ne : j ∉ I.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hj_ne, Finset.card_erase_of_mem hi, hI_card]
      have : 0 < r := hI_card ▸ Finset.card_pos.mpr ⟨i, hi⟩
      omega
    have hle := hI_max I' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I', hI'_card⟩)
    have hsum1 : ∑ k ∈ I', hB.eigenvalues k = hB.eigenvalues j + ∑ k ∈ I.erase i, hB.eigenvalues k :=
      Finset.sum_insert (fun h => hj (Finset.mem_of_mem_erase h))
    have hsum2 : ∑ k ∈ I, hB.eigenvalues k = hB.eigenvalues i + ∑ k ∈ I.erase i, hB.eigenvalues k :=
      (Finset.add_sum_erase I hB.eigenvalues hi).symm
    linarith
  by_cases hI_e : I = ∅
  · subst hI_e
    have hr0 : r = 0 := hI_card.symm
    have ha0 : ∀ i, a i = 0 := fun i => by
      have h1 : ∑ k : Fin n, a k = 0 := by simpa [hr0] using hsum_a
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => (ha_bd k).1).mp h1 i (Finset.mem_univ i)
    simp [ha0]
  · obtain ⟨i₀, hi₀, hi₀_min⟩ := Finset.exists_min_image I hB.eigenvalues (Finset.nonempty_iff_ne_empty.mpr hI_e)
    let t := hB.eigenvalues i₀
    have hge_t : ∀ i ∈ I, t ≤ hB.eigenvalues i := fun i hi => hi₀_min i hi
    have hle_t : ∀ j ∉ I, hB.eigenvalues j ≤ t := fun j hj => hdom i₀ hi₀ j hj
    have hsplit : ∑ i : Fin n, a i * hB.eigenvalues i - ∑ i ∈ I, hB.eigenvalues i =
        (∑ i ∈ I, (a i - 1) * hB.eigenvalues i) + ∑ j ∈ Finset.univ \ I, a j * hB.eigenvalues j := by
      rw [← Finset.sum_sdiff (Finset.subset_univ I)]
      have hsub : (∑ i ∈ I, a i * hB.eigenvalues i) - (∑ i ∈ I, hB.eigenvalues i) =
          ∑ i ∈ I, (a i - 1) * hB.eigenvalues i := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    have h1 : ∑ i ∈ I, (a i - 1) * hB.eigenvalues i ≤ ∑ i ∈ I, (a i - 1) * t :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonpos_left (hge_t i hi) (sub_nonpos.mpr (ha_bd i).2)
    have h2 : ∑ j ∈ Finset.univ \ I, a j * hB.eigenvalues j ≤ ∑ j ∈ Finset.univ \ I, a j * t :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hle_t j (Finset.mem_sdiff.mp hj).2) (ha_bd j).1
    have hzero : (∑ i ∈ I, (a i - 1) * t) + ∑ j ∈ Finset.univ \ I, a j * t = 0 := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_one, hI_card]
      have htot : (∑ i ∈ I, a i) + ∑ j ∈ Finset.univ \ I, a j = (r : ℝ) := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ I)]; exact hsum_a
      rw [show (∑ i ∈ I, a i) - (r : ℝ) + ∑ j ∈ Finset.univ \ I, a j = 0 by linarith, zero_mul]
    linarith

private lemma sf_jensen_sq {n : ℕ} [IsProbabilityMeasure (stdGaussianMeasure n)]
    {f : Vec n → ℝ} (hf : Integrable f (stdGaussianMeasure n))
    (hf2 : Integrable (fun x => (f x) ^ 2) (stdGaussianMeasure n)) :
    (∫ x, f x ∂(stdGaussianMeasure n)) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂(stdGaussianMeasure n) := by
  let μ := stdGaussianMeasure n
  let c := ∫ x, f x ∂μ
  have hnn : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hsub_i : Integrable (fun x => (f x) ^ 2 - (2 * c) * f x) μ := hf2.sub (hf.const_mul (2 * c))
  have heq : (fun x => (f x - c) ^ 2) = fun x => ((f x) ^ 2 - (2 * c) * f x) + c ^ 2 := by
    ext x; ring
  rw [heq, integral_add hsub_i (integrable_const (c ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  dsimp only [c] at hnn; linarith

private lemma sf_cs_integral {n : ℕ} {f g : Vec n → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf : Integrable f (stdGaussianMeasure n)) (hg : Integrable g (stdGaussianMeasure n))
    (hfg : Integrable (fun x => Real.sqrt (f x) * Real.sqrt (g x)) (stdGaussianMeasure n)) :
    (∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂(stdGaussianMeasure n)) ≤
      Real.sqrt (∫ x, f x ∂(stdGaussianMeasure n)) * Real.sqrt (∫ x, g x ∂(stdGaussianMeasure n)) := by
  let μ := stdGaussianMeasure n
  have hIf : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf_nn
  have hIg : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg_nn
  by_cases hf0 : (∫ x, f x ∂μ) = 0
  · have hae := (integral_eq_zero_iff_of_nonneg hf_nn hf).mp hf0
    rw [integral_eq_zero_of_ae (hae.mono fun x hx => by simp [hx]), hf0, Real.sqrt_zero, zero_mul]
  · by_cases hg0 : (∫ x, g x ∂μ) = 0
    · have hae := (integral_eq_zero_iff_of_nonneg hg_nn hg).mp hg0
      rw [integral_eq_zero_of_ae (hae.mono fun x hx => by simp [hx]), hg0, Real.sqrt_zero, mul_zero]
    · have hfp : 0 < ∫ x, f x ∂μ := lt_of_le_of_ne hIf (Ne.symm hf0)
      have hgp : 0 < ∫ x, g x ∂μ := lt_of_le_of_ne hIg (Ne.symm hg0)
      let t := Real.sqrt (∫ x, g x ∂μ) / Real.sqrt (∫ x, f x ∂μ)
      have ht : 0 < t := by positivity
      have hpt : ∀ x, Real.sqrt (f x) * Real.sqrt (g x) ≤ (t / 2) * f x + (1 / (2 * t)) * g x := fun x => by
        have hsq := sq_nonneg (Real.sqrt t * Real.sqrt (f x) - Real.sqrt (g x) / Real.sqrt t)
        have h1 : (Real.sqrt t * Real.sqrt (f x)) ^ 2 = t * f x := by rw [mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (hf_nn x)]
        have h2 : (Real.sqrt (g x) / Real.sqrt t) ^ 2 = g x / t := by rw [div_pow, Real.sq_sqrt (hg_nn x), Real.sq_sqrt ht.le]
        have h3 : Real.sqrt t * Real.sqrt (f x) * (Real.sqrt (g x) / Real.sqrt t) = Real.sqrt (f x) * Real.sqrt (g x) := by
          have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'; field_simp [hrt]
        have hdiv2 : (1 / (2 * t)) * g x = (1 / 2) * (g x / t) := by ring
        nlinarith
      have hm := integral_mono hfg ((hf.const_mul (t / 2)).add (hg.const_mul (1 / (2 * t)))) hpt
      dsimp only [Pi.add_apply] at hm
      rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul] at hm
      have heq : (t / 2) * (∫ x, f x ∂μ) + (1 / (2 * t)) * (∫ x, g x ∂μ) =
          Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, g x ∂μ) := by
        dsimp only [t]
        have h1 : Real.sqrt (∫ x, f x ∂μ) ≠ 0 := (Real.sqrt_pos.mpr hfp).ne'
        have h2 : Real.sqrt (∫ x, g x ∂μ) ≠ 0 := (Real.sqrt_pos.mpr hgp).ne'
        field_simp [h1, h2]
        nlinarith [Real.sq_sqrt hfp.le, Real.sq_sqrt hgp.le]
      linarith

private lemma sf_proj_frob_split {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAsq : A * A = A) :
    (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2) =
      (∑ i : Fin n, ∑ j : Fin n, (((1 - A) * M) i j) ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, ((A * M) i j) ^ 2) := by
  have hsymA : Matrix.transpose A = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hBsq : (1 - A) * (1 - A) = 1 - A := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hAsq]; abel
  have hsymB : Matrix.transpose (1 - A) = 1 - A := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hsymA]
  have hfrob : ∀ X : Matrix (Fin n) (Fin n) ℝ, (∑ i, ∑ j, (X i j) ^ 2) = (Matrix.transpose X * X).trace := fun X => by
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [Matrix.transpose_apply, sq]
  rw [hfrob M, hfrob ((1 - A) * M), hfrob (A * M),
    Matrix.transpose_mul, Matrix.transpose_mul, hsymB, hsymA,
    ← Matrix.trace_add]
  congr 1
  have h1 : Matrix.transpose M * (1 - A) * ((1 - A) * M) = Matrix.transpose M * ((1 - A) * M) := by
    calc Matrix.transpose M * (1 - A) * ((1 - A) * M)
        = Matrix.transpose M * ((1 - A) * (1 - A) * M) := by simp only [Matrix.mul_assoc]
      _ = Matrix.transpose M * ((1 - A) * M) := by rw [hBsq]
  have h2 : Matrix.transpose M * A * (A * M) = Matrix.transpose M * (A * M) := by
    calc Matrix.transpose M * A * (A * M)
        = Matrix.transpose M * (A * A * M) := by simp only [Matrix.mul_assoc]
      _ = Matrix.transpose M * (A * M) := by rw [hAsq]
  rw [h1, h2]
  calc Matrix.transpose M * M
      = Matrix.transpose M * (1 * M) := by rw [Matrix.one_mul]
    _ = Matrix.transpose M * (((1 - A) + A) * M) := by rw [sub_add_cancel]
    _ = Matrix.transpose M * ((1 - A) * M) + Matrix.transpose M * (A * M) := by rw [Matrix.add_mul, Matrix.mul_add]

private lemma sf_projection_estimates (hGauss : GaussianSobolevInputs) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (V : Vec n → ℝ) (α α' : ℝ),
        SmoothStrongPotential V α α' →
        EvenIsotropicLogConcave (fun x => Real.exp (-V x)) →
        ∀ (T : Vec n → Vec n) (c_min c_max : ℝ)
          (hT : KippMilmanTransport V T c_min c_max),
          let J := jacobianMat T
          let hJ := fun x => (hT.jac_bounds x).1
          let S := SMat J hJ
          let hS := SMat_isHermitian J hJ
          let D := sfD S hS
          let κ := matL2Sq (fun x => J x - J0Mat n x)
          ∃ p m v b : Fin n → ℝ,
            (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, 0 ≤ b i) ∧
            (∑ i, p i) ≤ K * κ ∧
            (∑ i, v i) ≤ 2 * sfVar S + (∑ i, p i) ∧
            (∑ i, b i) ≤ 4096 * (∑ i, p i) + sfTail J hJ ∧
            (∀ i, m i ≤ 3 * p i ∨
              (0 < m i ∧ 1 / 2 ≤ (2 * Real.sqrt (v i) / m i) * Real.sqrt (b i))) ∧
            sfMeanSq D ≤ (1 / 8) * matL2Sq D +
              K * (κ + (∑ i, p i) + (∑ i, m i)) := by
  -- Constants with `N = 17` (`N - 1 = 16`, `p_tail ≤ 1/128`)
  let N : ℝ := 17
  let C_N : ℝ := 1 / (c0Const * Real.exp (-N) * (Real.exp 1 - 1)) ^ 2
  have he1_gt : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hCN_pos : 0 < C_N := by dsimp [C_N]; have := sf_c0_pos; positivity
  let K_tot : ℝ := max (128 * C_N) (1000 + 8 * Real.exp (2 * (N + 1)) + 1000 / c0Const)
  have hK_pos : 0 < K_tot := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K_tot, hK_pos, ?_⟩
  intro n hn V α α' hV hf T c_min c_max hT
  haveI : IsProbabilityMeasure (stdGaussianMeasure n) := sf_gaussian_probability hf hT
  let μ := stdGaussianMeasure n
  let J := jacobianMat T
  let hJ := fun x => (hT.jac_bounds x).1
  let S := SMat J hJ
  let hS := SMat_isHermitian J hJ
  let D := sfD S hS
  let κ := matL2Sq (fun x => J x - J0Mat n x)
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  -- Continuous cutoff `f0(s) = min (max (s - N) 0) 1`, `F0(x) = f0(S(x))`, `E0(x) = diag(1_{u_i ≤ 16})`
  let f0 : ℝ → ℝ := fun s => min (max (s - N) 0) 1
  have hf0_cont : Continuous f0 := ((continuous_id.sub continuous_const).max continuous_const).min continuous_const
  have hf0_bd : ∀ s, 0 ≤ f0 s ∧ f0 s ≤ 1 := fun s => ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  let F0 : Vec n → Matrix (Fin n) (Fin n) ℝ := fun x => symMatFun (S x) (hS x) f0
  let F0sq : Vec n → Matrix (Fin n) (Fin n) ℝ := fun x => symMatFun (S x) (hS x) (fun s => (f0 s) ^ 2)
  have hF0_sq : ∀ x, F0 x * F0 x = F0sq x := fun x => by
    dsimp only [F0, F0sq]; rw [sf_symMatFun_mul_eq]; congr 1; ext s; ring
  let MF : Matrix (Fin n) (Fin n) ℝ := sfMean F0sq
  have hMF_herm : MF.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp only [Matrix.transpose_apply, MF, sfMean, Matrix.of_apply]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have := (symMatFun_isHermitian (S x) (hS x) (fun s => (f0 s) ^ 2)).eq
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (congrFun (congrFun this i) j)
  -- Deterministic projection `A = 1_{MF > 1/32}`
  let aInd : ℝ → ℝ := fun t => if 1 / 32 < t then 1 else 0
  let A : Matrix (Fin n) (Fin n) ℝ := symMatFun MF hMF_herm aInd
  have hA_herm : A.IsHermitian := symMatFun_isHermitian MF hMF_herm aInd
  have hA_sq : A * A = A := by
    dsimp only [A]; rw [sf_symMatFun_mul_eq]; congr 1; ext t; dsimp [aInd]; split_ifs <;> norm_num
  have hA_eig01 : ∀ r, hA_herm.eigenvalues r = 0 ∨ hA_herm.eigenvalues r = 1 := fun r => by
    let v : Vec n := fun i => hA_herm.eigenvectorUnitary.val i r
    have hv1 : ∑ i, (v i) ^ 2 = 1 := sf_unitary_col_sum hA_herm r
    have hAv : ∀ i, ∑ j, A i j * v j = hA_herm.eigenvalues r * v i := fun i => by
      have := sf_herm_eigvec A hA_herm i r; dsimp only [v]; linarith
    have hA2v : ∀ i, ∑ j, (A * A) i j * v j = hA_herm.eigenvalues r ^ 2 * v i := fun i => by
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      calc ∑ j, ∑ k, A i k * A k j * v j
          = ∑ k, A i k * ∑ j, A k j * v j := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ k, A i k * (hA_herm.eigenvalues r * v k) := Finset.sum_congr rfl fun k _ => by rw [hAv k]
        _ = hA_herm.eigenvalues r * ∑ k, A i k * v k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = hA_herm.eigenvalues r ^ 2 * v i := by rw [hAv i]; ring
    have heq_sq : hA_herm.eigenvalues r ^ 2 = hA_herm.eigenvalues r := by
      have hsum : ∑ i, v i * (hA_herm.eigenvalues r ^ 2 * v i) = ∑ i, v i * (hA_herm.eigenvalues r * v i) :=
        Finset.sum_congr rfl fun i _ => by rw [← hA2v i, hA_sq, hAv i]
      have hL : ∑ i, v i * (hA_herm.eigenvalues r ^ 2 * v i) = hA_herm.eigenvalues r ^ 2 := by
        calc _ = hA_herm.eigenvalues r ^ 2 * ∑ i, (v i) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by rw [hv1, mul_one]
      have hR : ∑ i, v i * (hA_herm.eigenvalues r * v i) = hA_herm.eigenvalues r := by
        calc _ = hA_herm.eigenvalues r * ∑ i, (v i) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by rw [hv1, mul_one]
      linarith
    have hfac : hA_herm.eigenvalues r * (hA_herm.eigenvalues r - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  -- Show `(1/n) tr(A) ≤ 128 * C_N * κ`
  have hF0sq_int : ∀ i j, Integrable (fun x => F0sq x i j) μ :=
    fun i j => sf_S_entry_integrable hT (fun s => (f0 s) ^ 2) (hf0_cont.pow 2) i j
  have htrA_le : (1 / (n : ℝ)) * A.trace ≤ 128 * C_N * κ := by
    let E0 : Vec n → Matrix (Fin n) (Fin n) ℝ := fun x =>
      Matrix.diagonal (fun i => if (x i) ^ 2 / 2 ≤ 16 then 1 else 0)
    -- Pointwise `‖F0 E0‖_F² ≤ C_N ‖J - J0‖_F²`
    have hF0E0_pt : ∀ x, (∑ i, ∑ j, (F0 x * E0 x) i j ^ 2) ≤
        C_N * ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 := fun x => by
      have hL : (∑ i, ∑ j, (F0 x * E0 x) i j ^ 2) =
          ∑ i, ∑ r, ((hS x).eigenvectorUnitary.val i r) ^ 2 *
            ((f0 ((hS x).eigenvalues r)) ^ 2 * (if (x i) ^ 2 / 2 ≤ 16 then 1 else 0)) := by
        have h1 : ∀ j, ∑ i, (F0 x * E0 x) i j ^ 2 =
            (if (x j) ^ 2 / 2 ≤ 16 then 1 else 0) * F0sq x j j := fun j => by
          have hcol : ∀ i, (F0 x * E0 x) i j = F0 x i j * (if (x j) ^ 2 / 2 ≤ 16 then 1 else 0) := fun i => by
            simp [E0, Matrix.mul_diagonal]
          simp_rw [hcol, mul_pow]
          rw [← Finset.sum_mul]
          have hsq_j : ∑ i, F0 x i j ^ 2 = F0sq x j j := by
            rw [← hF0_sq x, Matrix.mul_apply]
            have hsym := (symMatFun_isHermitian (S x) (hS x) f0).eq
            refine Finset.sum_congr rfl fun i _ => ?_
            have hij := congrFun (congrFun hsym i) j
            simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at hij
            change F0 x j i = F0 x i j at hij
            rw [sq, hij]
          rw [hsq_j, mul_comm]; congr 1; split_ifs <;> norm_num
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h1 j]; dsimp only [F0sq]; rw [sf_symMatFun_diag_entry, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      have hR : (∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2) =
          ∑ i, ∑ r, ((hS x).eigenvectorUnitary.val i r) ^ 2 *
            (jFun ((hS x).eigenvalues r) - jFun ((x i) ^ 2 / 2)) ^ 2 := by
        have hJ_eq : J x = symMatFun (S x) (hS x) jFun := by
          rw [sf_S_eq_log hT jFun x]
          have hfn : ∀ r, jFun (Real.log c0Const - Real.log ((hJ x).eigenvalues r)) = (hJ x).eigenvalues r := fun r => by
            have hpos := hT.c_min_pos.trans_le (sf_jac_eig_bounds hT x r).1
            unfold jFun
            rw [neg_sub, Real.exp_sub, Real.exp_log hpos, Real.exp_log sf_c0_pos]
            field_simp [sf_c0_pos.ne']
          have h2 : symMatFun (J x) (hJ x) (fun y => jFun (Real.log c0Const - Real.log y)) = symMatFun (J x) (hJ x) id := by
            unfold symMatFun; congr 2; ext a b; simp only [Matrix.diagonal_apply, Function.comp_apply, id]
            split_ifs with h; subst h; exact hfn a; rfl
          rw [h2, sf_symMatFun_id]
        have hdot := sf_mix_inner_point (S x) (hS x) jFun jFun jFun jFun (fun i => (x i) ^ 2 / 2)
        rw [← hJ_eq] at hdot
        calc (∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2)
            = ∑ i, ∑ j, (J x i j - Matrix.diagonal (fun k => jFun ((x k) ^ 2 / 2)) i j) *
                (J x i j - Matrix.diagonal (fun k => jFun ((x k) ^ 2 / 2)) i j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [J0Mat, sq]
          _ = ∑ i, ∑ r, ((hS x).eigenvectorUnitary.val i r) ^ 2 *
                (jFun ((hS x).eigenvalues r) - jFun ((x i) ^ 2 / 2)) ^ 2 := by
              rw [hdot]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hL, hR, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      conv_rhs => rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      by_cases hs : (hS x).eigenvalues r ≤ N
      · have : f0 ((hS x).eigenvalues r) = 0 := by
          dsimp only [f0]; rw [max_eq_right (sub_nonpos.mpr hs), min_eq_left zero_le_one]
        rw [this, zero_pow (by decide), zero_mul]; positivity
      · push Not at hs
        split_ifs with hu
        · rw [mul_one]
          have hdiff : c0Const * Real.exp (-N) * (Real.exp 1 - 1) ≤
              jFun ((x i) ^ 2 / 2) - jFun ((hS x).eigenvalues r) := by
            have h1 : c0Const * Real.exp (-16) ≤ jFun ((x i) ^ 2 / 2) := by
              unfold jFun; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) sf_c0_pos.le
            have h2 : jFun ((hS x).eigenvalues r) ≤ c0Const * Real.exp (-N) := by
              unfold jFun; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) sf_c0_pos.le
            have h3 : Real.exp (-16) - Real.exp (-N) = Real.exp (-N) * (Real.exp 1 - 1) := by
              rw [mul_sub, mul_one, ← Real.exp_add]; dsimp [N]; norm_num
            nlinarith [sf_c0_pos]
          have hpos_g : 0 < c0Const * Real.exp (-N) * (Real.exp 1 - 1) := by have := sf_c0_pos; positivity
          have hsq_g := pow_le_pow_left₀ hpos_g.le hdiff 2
          have hf0_1 : f0 ((hS x).eigenvalues r) ^ 2 ≤ 1 := by
            have := hf0_bd ((hS x).eigenvalues r); nlinarith
          dsimp only [C_N]; rw [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hpos_g)]
          nlinarith
        · rw [mul_zero]; positivity
    -- For every unit vector `w`, `wᵀ MF w ≤ 2 E[‖F0 E0 w‖²] + (1/64) ‖w‖²`
    have hMF_quad : ∀ w : Vec n, (∑ i, ∑ j, w i * MF i j * w j) ≤
        2 * (∫ x, ∑ i, (∑ j, (F0 x * E0 x) i j * w j) ^ 2 ∂μ) + (1 / 64) * eucSqNorm w := by
      intro w
      have hpt : ∀ x, (∑ i, ∑ j, w i * F0sq x i j * w j) ≤
          2 * (∑ i, (∑ j, (F0 x * E0 x) i j * w j) ^ 2) +
            2 * (∑ j, (if 16 < (x j) ^ 2 / 2 then (1 : ℝ) else 0) * (w j) ^ 2) := fun x => by
        have hL : (∑ i, ∑ j, w i * F0sq x i j * w j) = ∑ i, (∑ j, F0 x i j * w j) ^ 2 := by
          rw [← hF0_sq x]
          have hsym := (symMatFun_isHermitian (S x) (hS x) f0).eq
          calc ∑ i, ∑ j, w i * (F0 x * F0 x) i j * w j
              = ∑ i, ∑ j, ∑ k, w i * (F0 x i k * F0 x k j) * w j :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            _ = ∑ i, ∑ k, ∑ j, w i * (F0 x i k * F0 x k j) * w j :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ j, w i * (F0 x i k * F0 x k j) * w j := Finset.sum_comm
            _ = ∑ k, (∑ i, F0 x k i * w i) ^ 2 := Finset.sum_congr rfl fun k _ => by
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                have hki := congrFun (congrFun hsym k) i
                simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at hki
                change F0 x i k = F0 x k i at hki
                rw [hki]; ring
        rw [hL]
        let u₁ : Vec n := fun j => if (x j) ^ 2 / 2 ≤ 16 then w j else 0
        let u₂ : Vec n := fun j => if 16 < (x j) ^ 2 / 2 then w j else 0
        have hu_sum : ∀ j, w j = u₁ j + u₂ j := fun j => by
          dsimp only [u₁, u₂]; by_cases h : (x j) ^ 2 / 2 ≤ 16
          · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
          · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]
        have hF0_op : ∑ i, (∑ j, F0 x i j * u₂ j) ^ 2 ≤ ∑ j, (u₂ j) ^ 2 := by
          have hsym := (symMatFun_isHermitian (S x) (hS x) f0).eq
          have hL2 : ∑ i, (∑ j, F0 x i j * u₂ j) ^ 2 =
              ∑ r, (∑ j, (hS x).eigenvectorUnitary.val j r * u₂ j) ^ 2 * (f0 ((hS x).eigenvalues r)) ^ 2 := by
            have hq : ∑ i, (∑ j, F0 x i j * u₂ j) ^ 2 = ∑ a, ∑ b, u₂ a * F0sq x a b * u₂ b := by
              rw [← hF0_sq x]
              symm
              calc ∑ a, ∑ b, u₂ a * (F0 x * F0 x) a b * u₂ b
                  = ∑ a, ∑ b, ∑ i, u₂ a * (F0 x a i * F0 x i b) * u₂ b :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                      rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
                _ = ∑ a, ∑ i, ∑ b, u₂ a * (F0 x a i * F0 x i b) * u₂ b :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ i, ∑ a, ∑ b, u₂ a * (F0 x a i * F0 x i b) * u₂ b := Finset.sum_comm
                _ = ∑ i, (∑ j, F0 x i j * u₂ j) ^ 2 := Finset.sum_congr rfl fun i _ => by
                    rw [sq, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun b _ => ?_
                    have hia := congrFun (congrFun hsym i) a
                    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at hia
                    change F0 x a i = F0 x i a at hia
                    rw [hia]; ring
            rw [hq]; exact sf_sym_quad_form (S x) (hS x) (fun s => (f0 s) ^ 2) u₂
          rw [hL2, ← sf_unitary_norm_sq (hS x) u₂]
          refine Finset.sum_le_sum fun r _ => ?_
          have hbd := hf0_bd ((hS x).eigenvalues r)
          have hf1 : (f0 ((hS x).eigenvalues r)) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (∑ j, (hS x).eigenvectorUnitary.val j r * u₂ j)]
        have hF0E0_eq : ∀ i, ∑ j, (F0 x * E0 x) i j * w j = ∑ j, F0 x i j * u₁ j := fun i => by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [E0, Matrix.mul_diagonal, u₁]; split_ifs <;> ring
        have hu2_sq : ∑ j, (u₂ j) ^ 2 = ∑ j, (if 16 < (x j) ^ 2 / 2 then (1 : ℝ) else 0) * (w j) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by dsimp only [u₂]; split_ifs <;> ring
        have hsplit : ∑ i, (∑ j, F0 x i j * w j) ^ 2 ≤
            2 * ∑ i, (∑ j, F0 x i j * u₁ j) ^ 2 + 2 * ∑ i, (∑ j, F0 x i j * u₂ j) ^ 2 := by
          rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have : ∑ j, F0 x i j * w j = (∑ j, F0 x i j * u₁ j) + ∑ j, F0 x i j * u₂ j := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [hu_sum j, mul_add]
          rw [this]; nlinarith [sq_nonneg ((∑ j, F0 x i j * u₁ j) - ∑ j, F0 x i j * u₂ j)]
        simp_rw [hF0E0_eq]; linarith
      have hiL : Integrable (fun x => ∑ i, ∑ j, w i * F0sq x i j * w j) μ :=
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
          have := (hF0sq_int i j).const_mul (w i * w j)
          exact this.congr (ae_of_all _ fun x => by ring)
      have hiR1 : Integrable (fun x => ∑ i, (∑ j, (F0 x * E0 x) i j * w j) ^ 2) μ := by
        obtain ⟨M, hM0, hM⟩ := sf_S_entry_bounded hT f0 hf0_cont
        refine (integrable_const ((n : ℝ) * ((n : ℝ) * M * (∑ j, |w j|)) ^ 2)).mono' ?_ (ae_of_all _ fun x => ?_)
        · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
            (Finset.aestronglyMeasurable_fun_sum _ fun j _ => by
              have hmeas : Measurable (fun x : Vec n => (if (x j) ^ 2 / 2 ≤ 16 then (1 : ℝ) else 0)) :=
                Measurable.ite (measurableSet_le (((measurable_pi_apply j).pow_const 2).div_const 2) measurable_const)
                  measurable_const measurable_const
              have heq : (fun x : Vec n => (F0 x * E0 x) i j * w j) =
                  fun x => F0 x i j * (if (x j) ^ 2 / 2 ≤ 16 then 1 else 0) * w j := by
                ext x; simp [E0, Matrix.mul_diagonal]
              rw [heq]
              exact (((sf_S_continuous hT f0 hf0_cont i j).measurable.mul hmeas).mul measurable_const).aestronglyMeasurable).pow 2
        · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          calc ∑ i : Fin n, (∑ j, (F0 x * E0 x) i j * w j) ^ 2
              ≤ ∑ _i : Fin n, ((n : ℝ) * M * ∑ j, |w j|) ^ 2 := Finset.sum_le_sum fun i _ => by
                rw [← sq_abs]
                refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                calc |∑ j, (F0 x * E0 x) i j * w j|
                    ≤ ∑ j, |(F0 x * E0 x) i j * w j| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ j, M * |w j| := Finset.sum_le_sum fun j _ => by
                      simp only [E0, Matrix.mul_diagonal, abs_mul]
                      have h1 : |if (x j) ^ 2 / 2 ≤ 16 then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
                      have h2 : |F0 x i j| ≤ M := hM x i j
                      have h12 : |F0 x i j| * |if (x j) ^ 2 / 2 ≤ 16 then (1 : ℝ) else 0| ≤ M := by
                        nlinarith [abs_nonneg (F0 x i j)]
                      exact mul_le_mul_of_nonneg_right h12 (abs_nonneg (w j))
                  _ = M * ∑ j, |w j| := (Finset.mul_sum _ _ _).symm
                  _ ≤ (n : ℝ) * M * ∑ j, |w j| := by
                      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                      have hsw : 0 ≤ ∑ j, |w j| := Finset.sum_nonneg fun j _ => abs_nonneg (w j)
                      have hMn : M ≤ (n : ℝ) * M := le_mul_of_one_le_left hM0 h1n
                      exact mul_le_mul_of_nonneg_right hMn hsw
            _ = _ := by simp
      have hiR2 : Integrable (fun x => ∑ j, (if 16 < (x j) ^ 2 / 2 then (1 : ℝ) else 0) * (w j) ^ 2) μ :=
        integrable_finsetSum _ fun j _ => ((sf_gauss_tail_16 j).1.mul_const ((w j) ^ 2))
      have hm := integral_mono hiL ((hiR1.const_mul 2).add (hiR2.const_mul 2)) hpt
      have hL_eq : (∫ x, ∑ i, ∑ j, w i * F0sq x i j * w j ∂μ) = ∑ i, ∑ j, w i * MF i j * w j := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          ((hF0sq_int i j).const_mul (w i * w j)).congr (ae_of_all _ fun x => by ring)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => ((hF0sq_int i j).const_mul (w i * w j)).congr (ae_of_all _ fun x => by ring)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hrew : (fun x => w i * F0sq x i j * w j) = fun x => (w i * w j) * F0sq x i j := by ext x; ring
        rw [hrew, integral_const_mul]; dsimp only [MF, sfMean, Matrix.of_apply]; ring
      have hR2_le : (∫ x, ∑ j, (if 16 < (x j) ^ 2 / 2 then (1 : ℝ) else 0) * (w j) ^ 2 ∂μ) ≤
          (1 / 128) * eucSqNorm w := by
        rw [integral_finsetSum _ fun j _ => (sf_gauss_tail_16 j).1.mul_const _]
        unfold eucSqNorm; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (sf_gauss_tail_16 j).2 (sq_nonneg _)
      dsimp only [Pi.add_apply] at hm
      rw [hL_eq, integral_add (hiR1.const_mul 2) (hiR2.const_mul 2), integral_const_mul, integral_const_mul] at hm
      linarith
    -- Sum `hMF_quad` over eigenvectors of `MF` with eigenvalue `> 1/32`!
    let U_M := hMF_herm.eigenvectorUnitary.val
    have hstep_r : ∀ r : Fin n, aInd (hMF_herm.eigenvalues r) ≤
        128 * (∫ x, ∑ i, (∑ j, (F0 x * E0 x) i j * U_M j r) ^ 2 ∂μ) := fun r => by
      dsimp only [aInd]
      split_ifs with hr
      · let w : Vec n := fun j => U_M j r
        have hw1 : eucSqNorm w = 1 := sf_unitary_col_sum hMF_herm r
        have hq := hMF_quad w
        have hval : ∑ i, ∑ j, w i * MF i j * w j = hMF_herm.eigenvalues r := by
          have hrow : ∀ i, ∑ j, MF i j * w j = w i * hMF_herm.eigenvalues r := fun i =>
            sf_herm_eigvec MF hMF_herm i r
          calc ∑ i, ∑ j, w i * MF i j * w j
              = ∑ i, w i * ∑ j, MF i j * w j := Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = (∑ i, (w i) ^ 2) * hMF_herm.eigenvalues r := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [hrow i]; ring
            _ = hMF_herm.eigenvalues r := by change eucSqNorm w * _ = _; rw [hw1, one_mul]
        rw [hval, hw1, mul_one] at hq
        linarith
      · exact mul_nonneg (by norm_num) (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hA_tr : A.trace = ∑ r : Fin n, aInd (hMF_herm.eigenvalues r) := sf_symMatFun_trace MF hMF_herm aInd
    have hsum_FE : ∀ x, ∑ r : Fin n, ∑ i : Fin n, (∑ j : Fin n, (F0 x * E0 x) i j * U_M j r) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (F0 x * E0 x) i j ^ 2 := fun x => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := sf_unitary_norm_sq hMF_herm (fun j => (F0 x * E0 x) i j)
      simpa [U_M, mul_comm] using this
    have hi_r : ∀ r, Integrable (fun x => ∑ i, (∑ j, (F0 x * E0 x) i j * U_M j r) ^ 2) μ := fun r => by
      obtain ⟨M, hM0, hM⟩ := sf_S_entry_bounded hT f0 hf0_cont
      refine (integrable_const ((n : ℝ) * ((n : ℝ) * M * (∑ j, |U_M j r|)) ^ 2)).mono' ?_ (ae_of_all _ fun x => ?_)
      · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
          (Finset.aestronglyMeasurable_fun_sum _ fun j _ => by
            have hmeas : Measurable (fun x : Vec n => (if (x j) ^ 2 / 2 ≤ 16 then (1 : ℝ) else 0)) :=
              Measurable.ite (measurableSet_le (((measurable_pi_apply j).pow_const 2).div_const 2) measurable_const)
                measurable_const measurable_const
            have heq : (fun x : Vec n => (F0 x * E0 x) i j * U_M j r) =
                fun x => F0 x i j * (if (x j) ^ 2 / 2 ≤ 16 then 1 else 0) * U_M j r := by
              ext x; simp [E0, Matrix.mul_diagonal]
            rw [heq]; exact (((sf_S_continuous hT f0 hf0_cont i j).measurable.mul hmeas).mul measurable_const).aestronglyMeasurable).pow 2
      · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        calc ∑ i : Fin n, (∑ j, (F0 x * E0 x) i j * U_M j r) ^ 2
            ≤ ∑ _i : Fin n, ((n : ℝ) * M * ∑ j, |U_M j r|) ^ 2 := Finset.sum_le_sum fun i _ => by
              rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
              calc |∑ j, (F0 x * E0 x) i j * U_M j r|
                  ≤ ∑ j, |(F0 x * E0 x) i j * U_M j r| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ j, M * |U_M j r| := Finset.sum_le_sum fun j _ => by
                    simp only [E0, Matrix.mul_diagonal, abs_mul]
                    have h1 : |if (x j) ^ 2 / 2 ≤ 16 then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
                    have h2 : |F0 x i j| ≤ M := hM x i j
                    have h12 : |F0 x i j| * |if (x j) ^ 2 / 2 ≤ 16 then (1 : ℝ) else 0| ≤ M := by
                      nlinarith [abs_nonneg (F0 x i j)]
                    exact mul_le_mul_of_nonneg_right h12 (abs_nonneg (U_M j r))
                _ = M * ∑ j, |U_M j r| := (Finset.mul_sum _ _ _).symm
                _ ≤ (n : ℝ) * M * ∑ j, |U_M j r| := by
                    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                    have hsw : 0 ≤ ∑ j, |U_M j r| := Finset.sum_nonneg fun j _ => abs_nonneg (U_M j r)
                    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM0 h1n) hsw
          _ = _ := by simp
    have hi_Jdiff : Integrable (fun x => ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2) μ := by
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      have hJ_cont : Continuous (fun x => J x i j - J0Mat n x i j) := by
        have hJ0c : Continuous (fun x : Vec n => J0Mat n x i j) := by
          by_cases h : i = j
          · subst h; simp only [J0Mat, Matrix.diagonal_apply_eq, jFun]; fun_prop
          · simp [J0Mat, h]; exact continuous_const
        exact (sf_jac_cont hT i j).sub hJ0c
      obtain ⟨M, _, hM⟩ := sf_S_entry_bounded hT jFun (by unfold jFun; fun_prop)
      refine (integrable_const ((M + 2) ^ 2)).mono' (hJ_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have h1 : |J x i j| ≤ M := by
        have hJ_eq : J x = symMatFun (S x) (hS x) jFun := by
          rw [sf_S_eq_log hT jFun x]
          have hfn : ∀ r, jFun (Real.log c0Const - Real.log ((hJ x).eigenvalues r)) = (hJ x).eigenvalues r := fun r => by
            have hpos := hT.c_min_pos.trans_le (sf_jac_eig_bounds hT x r).1
            unfold jFun; rw [neg_sub, Real.exp_sub, Real.exp_log hpos, Real.exp_log sf_c0_pos]; field_simp [sf_c0_pos.ne']
          have h2 : symMatFun (J x) (hJ x) (fun y => jFun (Real.log c0Const - Real.log y)) = symMatFun (J x) (hJ x) id := by
            unfold symMatFun; congr 2; ext a b; simp only [Matrix.diagonal_apply, Function.comp_apply, id]
            split_ifs with h; subst h; exact hfn a; rfl
          rw [h2, sf_symMatFun_id]
        rw [hJ_eq]; exact hM x i j
      have h2 : |J0Mat n x i j| ≤ 2 := by
        by_cases h : i = j
        · subst h; simp only [J0Mat, Matrix.diagonal_apply_eq, abs_of_pos (sf_j_pos _)]
          exact (sf_j_antitone (by positivity : (0 : ℝ) ≤ (x i) ^ 2 / 2)).trans (by simpa [jFun] using sf_c0_le_two)
        · simp [J0Mat, h]
      linarith [abs_sub (J x i j) (J0Mat n x i j)]
    have hsum_tr : A.trace ≤ 128 * C_N * ∫ x, ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ := by
      calc A.trace = ∑ r : Fin n, aInd (hMF_herm.eigenvalues r) := hA_tr
        _ ≤ ∑ r : Fin n, 128 * (∫ x, ∑ i, (∑ j, (F0 x * E0 x) i j * U_M j r) ^ 2 ∂μ) :=
            Finset.sum_le_sum fun r _ => hstep_r r
        _ = 128 * (∫ x, ∑ r, ∑ i, (∑ j, (F0 x * E0 x) i j * U_M j r) ^ 2 ∂μ) := by
            rw [← Finset.mul_sum, integral_finsetSum _ fun r _ => hi_r r]
        _ = 128 * (∫ x, ∑ i, ∑ j, (F0 x * E0 x) i j ^ 2 ∂μ) := by simp_rw [hsum_FE]
        _ ≤ 128 * (C_N * ∫ x, ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hFE_int : Integrable (fun x => ∑ i, ∑ j, (F0 x * E0 x) i j ^ 2) μ := by
              have hrew : (fun x => ∑ i, ∑ j, (F0 x * E0 x) i j ^ 2) =
                  fun x => ∑ r, ∑ i, (∑ j, (F0 x * E0 x) i j * U_M j r) ^ 2 := funext fun x => (hsum_FE x).symm
              rw [hrew]; exact integrable_finsetSum _ fun r _ => hi_r r
            have := integral_mono hFE_int (hi_Jdiff.const_mul C_N) hF0E0_pt
            rwa [integral_const_mul] at this
        _ = 128 * C_N * ∫ x, ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ := by ring
    unfold κ matL2Sq
    calc (1 / (n : ℝ)) * A.trace
        ≤ (1 / (n : ℝ)) * (128 * C_N * ∫ x, ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hsum_tr (by positivity)
      _ = 128 * C_N * ((1 / (n : ℝ)) * ∫ x, ∑ i, ∑ j, ((J x - J0Mat n x) i j) ^ 2 ∂μ) := by
          simp only [Matrix.sub_apply]; ring
  -- Now set `ES = sfMean S`, apply `sf_ky_fan_trace` to `A` and `ES` to get `I_top`!
  let ES : Matrix (Fin n) (Fin n) ℝ := sfMean S
  have hES_herm : ES.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp only [Matrix.transpose_apply, ES, sfMean, Matrix.of_apply]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have := (hS x).eq; simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (congrFun (congrFun this i) j)
  obtain ⟨I_top, hItop_card, hkyfan⟩ := sf_ky_fan_trace A ES hA_herm hES_herm hA_eig01
  have htrA_eq_card : A.trace = (I_top.card : ℝ) := by
    rw [hItop_card]
    have h1 : A.trace = ∑ k : Fin n, hA_herm.eigenvalues k := by
      have hid := sf_symMatFun_id A hA_herm
      conv_lhs => rw [← hid]
      rw [sf_symMatFun_trace]; rfl
    rw [h1]
    change ∑ k : Fin n, hA_herm.eigenvalues k = _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => hA_herm.eigenvalues k = 1)]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬hA_herm.eigenvalues k = 1), hA_herm.eigenvalues k = 0 :=
      Finset.sum_eq_zero fun k hk => (hA_eig01 k).resolve_right (Finset.mem_filter.mp hk).2
    have h1' : ∑ k ∈ Finset.univ.filter (fun k : Fin n => hA_herm.eigenvalues k = 1), hA_herm.eigenvalues k =
        ((Finset.univ.filter fun k : Fin n => hA_herm.eigenvalues k = 1).card : ℝ) := by
      rw [Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2]; simp
    rw [h0, h1', add_zero]
  -- Define `p, m, v, b` using eigenvectors `u_i` of `ES` on `I_top`
  let U_S := hES_herm.eigenvectorUnitary.val
  let u_vec : Fin n → Vec n := fun i k => U_S k i
  let p_vec : Fin n → ℝ := fun i => if i ∈ I_top then 1 / (n : ℝ) else 0
  let m_vec : Fin n → ℝ := fun i => if i ∈ I_top then max ((1 / (n : ℝ)) * hES_herm.eigenvalues i) 0 else 0
  let v_vec : Fin n → ℝ := fun i => if i ∈ I_top then
    (1 / (n : ℝ)) * ∫ x, ∑ k : Fin n, (∑ l : Fin n, (S x - ES) k l * u_vec i l) ^ 2 ∂μ else 0
  let b_vec : Fin n → ℝ := fun i => if i ∈ I_top then
    (1 / (n : ℝ)) * ∫ x, ∑ k : Fin n, ∑ l : Fin n,
      u_vec i k * symMatFun (J x) (hJ x) (fun y => y ^ 4) k l * u_vec i l ∂μ else 0
  refine ⟨p_vec, m_vec, v_vec, b_vec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only [p_vec]; split_ifs <;> positivity
  · intro i; dsimp only [v_vec]; split_ifs
    · exact mul_nonneg (by positivity) (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact le_rfl
  · intro i; dsimp only [b_vec]; split_ifs
    · refine mul_nonneg (by positivity) (integral_nonneg fun x => ?_)
      have hpos_q : ∑ k, ∑ l, u_vec i k * symMatFun (J x) (hJ x) (fun y => y ^ 4) k l * u_vec i l =
          ∑ r, (∑ k, (hJ x).eigenvectorUnitary.val k r * u_vec i k) ^ 2 * ((hJ x).eigenvalues r) ^ 4 :=
        sf_sym_quad_form (J x) (hJ x) (fun y => y ^ 4) (u_vec i)
      rw [hpos_q]; exact Finset.sum_nonneg fun r _ => mul_nonneg (sq_nonneg _) (by positivity)
    · exact le_rfl
  · -- `∑ i, p_vec i = (1/n) tr(A) ≤ 128 C_N κ ≤ K_tot κ`
    have hsum_p : ∑ i : Fin n, p_vec i = (1 / (n : ℝ)) * A.trace := by
      dsimp only [p_vec]; rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        htrA_eq_card, mul_comm]
    rw [hsum_p]
    exact htrA_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sf_mat_nonneg _))
  · -- `∑ i, v_vec i ≤ 2 * sfVar S + ∑ i, p_vec i`
    have hS_int : ∀ k l, Integrable (fun x => S x k l) μ := fun k l => by
      have h1 := sf_S_entry_integrable hT id continuous_id k l
      exact h1.congr (ae_of_all _ fun x => by dsimp only; rw [sf_symMatFun_id])
    have hQ_int : ∀ k l, Integrable (fun x => QMat n x k l) μ := fun k l => by
      by_cases hkl : k = l
      · subst hkl
        have h2 : Integrable (fun x : Vec n => (x k) ^ 2) μ := by simpa [sq_abs] using sf_gauss_pow_int k 2
        exact (h2.div_const 2).congr (ae_of_all _ fun x => by simp [QMat])
      · exact (integrable_const (0 : ℝ)).congr (ae_of_all _ fun x => by simp [QMat, hkl])
    have hmean_Q : sfMean (QMat n) = (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext k l; simp only [sfMean, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hkl : k = l
      · subst hkl; simp only [QMat, Matrix.diagonal_apply_eq, ↓reduceIte, mul_one]
        rw [integral_div, (sf_gauss_coord_moments hGauss k).1]
      · simp [QMat, hkl]
    let ESQ := sfMean (fun y => S y - QMat n y)
    have hES_split : ∀ k l, ES k l = ESQ k l + sfMean (QMat n) k l := fun k l => by
      simp only [ES, ESQ, sfMean, Matrix.of_apply, Matrix.sub_apply]
      rw [integral_sub (hS_int k l) (hQ_int k l)]; ring
    have hS_decomp : ∀ x, S x - ES = (S x - QMat n x - ESQ) + (QMat n x - (1 / 2 : ℝ) • 1) := fun x => by
      ext k l; simp only [Matrix.sub_apply, Matrix.add_apply]; rw [hES_split k l, hmean_Q]; ring
    let G : Vec n → Matrix (Fin n) (Fin n) ℝ := fun x => S x - QMat n x - ESQ
    let H : Vec n → Matrix (Fin n) (Fin n) ℝ := fun x => QMat n x - (1 / 2 : ℝ) • 1
    have hG_int_entry : ∀ k l, Integrable (fun x => (G x k l) ^ 2) μ := fun k l => by
      have hS2 : Integrable (fun x => (S x k l) ^ 2) μ := by
        obtain ⟨M, _, hM⟩ := sf_S_entry_bounded hT id continuous_id
        refine (integrable_const (M ^ 2)).mono'
          (((sf_S_continuous hT id continuous_id k l).congr fun x => by rw [sf_symMatFun_id]).pow 2).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            have hx := hM x k l; rw [sf_symMatFun_id] at hx
            exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
      have hQ2 : Integrable (fun x => (QMat n x k l) ^ 2) μ := by
        by_cases hkl : k = l
        · subst hkl
          have h4 : Integrable (fun x : Vec n => (x k) ^ 4) μ :=
            (sf_gauss_pow_int k 4).congr (ae_of_all _ fun x => by dsimp only; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs])
          exact (h4.div_const 4).congr (ae_of_all _ fun x => by simp [QMat]; ring)
        · exact (integrable_const (0 : ℝ)).congr (ae_of_all _ fun x => by simp [QMat, hkl])
      have hcont_G : Continuous (fun x => (G x k l) ^ 2) := by
        have hSc : Continuous (fun x => S x k l) := (sf_S_continuous hT id continuous_id k l).congr fun x => by rw [sf_symMatFun_id]
        have hQc : Continuous (fun x => QMat n x k l) := by
          by_cases hkl : k = l
          · subst hkl; simp only [QMat, Matrix.diagonal_apply_eq]; exact ((continuous_apply k).pow 2).div_const 2
          · simp only [QMat, Matrix.diagonal_apply_ne _ hkl]; exact continuous_const
        exact ((hSc.sub hQc).sub continuous_const).pow 2
      refine (((hS2.add hQ2).add (integrable_const (ESQ k l ^ 2))).const_mul 3).mono' hcont_G.aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [G, Pi.add_apply, Matrix.sub_apply]
          nlinarith [sq_nonneg (S x k l + QMat n x k l), sq_nonneg (S x k l + ESQ k l), sq_nonneg (QMat n x k l - ESQ k l)])
    have hH_int_entry : ∀ k, Integrable (fun x : Vec n => ((x k) ^ 2 / 2 - 1 / 2) ^ 2) μ := fun k => by
      have h2 : Integrable (fun x : Vec n => (x k) ^ 2) μ := by simpa [sq_abs] using sf_gauss_pow_int k 2
      have h4 : Integrable (fun x : Vec n => (x k) ^ 4) μ :=
        (sf_gauss_pow_int k 4).congr (ae_of_all _ fun x => by dsimp only; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs])
      exact (((h4.const_mul (1 / 4)).sub (h2.const_mul (1 / 2))).add (integrable_const (1 / 4))).congr
        (ae_of_all _ fun x => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
    have hH_vec_int : ∀ i : Fin n, Integrable (fun x => ∑ k : Fin n, (∑ l : Fin n, H x k l * u_vec i l) ^ 2) μ ∧
        (∫ x, ∑ k : Fin n, (∑ l : Fin n, H x k l * u_vec i l) ^ 2 ∂μ) = 1 / 2 := fun i => by
      have hrew : ∀ x k, (∑ l : Fin n, H x k l * u_vec i l) ^ 2 = ((x k) ^ 2 / 2 - 1 / 2) ^ 2 * (u_vec i k) ^ 2 := fun x k => by
        rw [Finset.sum_eq_single k]
        · simp [H, QMat, mul_pow]
        · intro l _ hlk; simp [H, QMat, Matrix.diagonal_apply_ne _ (Ne.symm hlk), Matrix.one_apply_ne (Ne.symm hlk)]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      simp_rw [hrew]
      have hsum := sf_sum_integral (μ := μ) (fun k x => ((x k) ^ 2 / 2 - 1 / 2) ^ 2 * (u_vec i k) ^ 2)
        (fun k => (hH_int_entry k).mul_const _)
      refine ⟨hsum.1, hsum.2.trans ?_⟩
      calc ∑ k : Fin n, ∫ x, ((x k) ^ 2 / 2 - 1 / 2) ^ 2 * (u_vec i k) ^ 2 ∂μ
          = ∑ k : Fin n, (1 / 2 : ℝ) * (u_vec i k) ^ 2 :=
            Finset.sum_congr rfl fun k _ => by rw [integral_mul_const, (sf_gauss_coord_moments hGauss k).2]
        _ = 1 / 2 := by rw [← Finset.mul_sum, sf_unitary_col_sum hES_herm i, mul_one]
    have hG_vec_int : ∀ i : Fin n, Integrable (fun x => ∑ k : Fin n, (∑ l : Fin n, G x k l * u_vec i l) ^ 2) μ := fun i => by
      have hcont : Continuous (fun x => ∑ k : Fin n, (∑ l : Fin n, G x k l * u_vec i l) ^ 2) :=
        continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun l _ => by
          have hSc : Continuous (fun x => S x k l) := (sf_S_continuous hT id continuous_id k l).congr fun x => by rw [sf_symMatFun_id]
          have hQc : Continuous (fun x => QMat n x k l) := by
            by_cases hkl : k = l
            · subst hkl; simp only [QMat, Matrix.diagonal_apply_eq]; exact ((continuous_apply k).pow 2).div_const 2
            · simp only [QMat, Matrix.diagonal_apply_ne _ hkl]; exact continuous_const
          exact ((hSc.sub hQc).sub continuous_const).mul continuous_const).pow 2
      have hdom : Integrable (fun x => ∑ k : Fin n, ∑ l : Fin n, (G x k l) ^ 2) μ :=
        (sf_double_integral (μ := μ) (fun k l x => (G x k l) ^ 2) hG_int_entry).1
      refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun k _ => ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := fun l => G x k l) (g := fun l => u_vec i l)
      rwa [sf_unitary_col_sum hES_herm i, mul_one] at hcs
    have hv_step : ∀ i ∈ I_top,
        v_vec i ≤ (2 / (n : ℝ)) * (∫ x, ∑ k : Fin n, (∑ l : Fin n, G x k l * u_vec i l) ^ 2 ∂μ) + p_vec i := fun i hi => by
      dsimp only [v_vec, p_vec]; rw [if_pos hi, if_pos hi]
      have hpt : ∀ x, ∑ k : Fin n, (∑ l : Fin n, (S x - ES) k l * u_vec i l) ^ 2 ≤
          2 * (∑ k : Fin n, (∑ l : Fin n, G x k l * u_vec i l) ^ 2) +
            2 * (∑ k : Fin n, (∑ l : Fin n, H x k l * u_vec i l) ^ 2) := fun x => by
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
        have hsum_k : ∑ l : Fin n, (S x - ES) k l * u_vec i l =
            (∑ l : Fin n, G x k l * u_vec i l) + ∑ l : Fin n, H x k l * u_vec i l := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
          rw [hS_decomp x, Matrix.add_apply, add_mul]
        rw [hsum_k]; nlinarith [sq_nonneg ((∑ l, G x k l * u_vec i l) - ∑ l, H x k l * u_vec i l)]
      have hL_int : Integrable (fun x => ∑ k : Fin n, (∑ l : Fin n, (S x - ES) k l * u_vec i l) ^ 2) μ := by
        have hcont : Continuous (fun x => ∑ k : Fin n, (∑ l : Fin n, (S x - ES) k l * u_vec i l) ^ 2) :=
          continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun l _ =>
            ((((sf_S_continuous hT id continuous_id k l).congr fun x => by rw [sf_symMatFun_id]).sub continuous_const).mul continuous_const)).pow 2
        exact (((hG_vec_int i).const_mul 2).add ((hH_vec_int i).1.const_mul 2)).mono' hcont.aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; exact hpt x)
      have hm := integral_mono hL_int (((hG_vec_int i).const_mul 2).add ((hH_vec_int i).1.const_mul 2)) hpt
      dsimp only [Pi.add_apply] at hm
      rw [integral_add ((hG_vec_int i).const_mul 2) ((hH_vec_int i).1.const_mul 2),
        integral_const_mul, integral_const_mul, (hH_vec_int i).2] at hm
      have hm' := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      ring_nf at hm' ⊢; linarith
    have hsum_G : ∀ x, ∑ i : Fin n, ∑ k : Fin n, (∑ l : Fin n, G x k l * u_vec i l) ^ 2 =
        ∑ k : Fin n, ∑ l : Fin n, (G x k l) ^ 2 := fun x => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
      have := sf_unitary_norm_sq hES_herm (fun l => G x k l)
      simpa [u_vec, U_S, mul_comm] using this
    calc ∑ i : Fin n, v_vec i
        = ∑ i ∈ I_top, v_vec i := by
          rw [← Finset.sum_subset (Finset.subset_univ I_top) fun i _ hi => by simp [v_vec, hi]]
      _ ≤ ∑ i ∈ I_top, ((2 / (n : ℝ)) * (∫ x, ∑ k, (∑ l, G x k l * u_vec i l) ^ 2 ∂μ) + p_vec i) :=
          Finset.sum_le_sum fun i hi => hv_step i hi
      _ = (2 / (n : ℝ)) * (∑ i ∈ I_top, ∫ x, ∑ k, (∑ l, G x k l * u_vec i l) ^ 2 ∂μ) + ∑ i ∈ I_top, p_vec i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (2 / (n : ℝ)) * (∑ i : Fin n, ∫ x, ∑ k, (∑ l, G x k l * u_vec i l) ^ 2 ∂μ) + ∑ i : Fin n, p_vec i := by
          have h1 : ∑ i ∈ I_top, ∫ x, ∑ k, (∑ l, G x k l * u_vec i l) ^ 2 ∂μ ≤
              ∑ i : Fin n, ∫ x, ∑ k, (∑ l, G x k l * u_vec i l) ^ 2 ∂μ :=
            Finset.sum_le_univ_sum_of_nonneg fun i => integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h2 : ∑ i ∈ I_top, p_vec i = ∑ i : Fin n, p_vec i := by
            rw [← Finset.sum_subset (Finset.subset_univ I_top) fun i _ hi => by simp [p_vec, hi]]
          rw [h2]; linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ))]
      _ = 2 * sfVar S + ∑ i : Fin n, p_vec i := by
          rw [← (sf_sum_integral (μ := μ) (fun i x => ∑ k, (∑ l, G x k l * u_vec i l) ^ 2) hG_vec_int).2]
          simp_rw [hsum_G]; unfold sfVar matL2Sq; ring
  · -- `∑ i, b_vec i ≤ 4096 * ∑ i, p_vec i + sfTail J hJ`
    let g4 : ℝ → ℝ := fun y => y ^ 4
    let gtail : ℝ → ℝ := fun y => if 8 < y then y ^ 4 else 0
    have hquad_J : ∀ x (i : Fin n) (φ : ℝ → ℝ),
        ∑ k, ∑ l, u_vec i k * symMatFun (J x) (hJ x) φ k l * u_vec i l =
          ∑ r, (∑ k, (hJ x).eigenvectorUnitary.val k r * u_vec i k) ^ 2 * φ ((hJ x).eigenvalues r) :=
      fun x i φ => sf_sym_quad_form (J x) (hJ x) φ (u_vec i)
    have hg_pt : ∀ x (i : Fin n),
        ∑ k, ∑ l, u_vec i k * symMatFun (J x) (hJ x) g4 k l * u_vec i l ≤
          4096 + ∑ k, ∑ l, u_vec i k * symMatFun (J x) (hJ x) gtail k l * u_vec i l := fun x i => by
      have hnorm : ∑ r, (∑ k, (hJ x).eigenvectorUnitary.val k r * u_vec i k) ^ 2 = 1 := by
        rw [sf_unitary_norm_sq (hJ x) (u_vec i), sf_unitary_col_sum hES_herm i]
      rw [hquad_J x i g4, hquad_J x i gtail]
      calc ∑ r, (∑ k, (hJ x).eigenvectorUnitary.val k r * u_vec i k) ^ 2 * g4 ((hJ x).eigenvalues r)
          ≤ ∑ r, (∑ k, (hJ x).eigenvectorUnitary.val k r * u_vec i k) ^ 2 * (4096 + gtail ((hJ x).eigenvalues r)) :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (by
              dsimp only [g4, gtail]
              have hpos := hT.c_min_pos.trans_le (sf_jac_eig_bounds hT x r).1
              split_ifs with h8
              · linarith
              · push Not at h8
                have h4 : ((hJ x).eigenvalues r) ^ 4 ≤ 8 ^ 4 := pow_le_pow_left₀ hpos.le h8 4
                norm_num at h4; linarith) (sq_nonneg _)
        _ = 4096 * (∑ r, (∑ k, (hJ x).eigenvectorUnitary.val k r * u_vec i k) ^ 2) +
              ∑ r, (∑ k, (hJ x).eigenvectorUnitary.val k r * u_vec i k) ^ 2 * gtail ((hJ x).eigenvalues r) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm _ (4096 : ℝ)]
        _ = 4096 + ∑ r, (∑ k, (hJ x).eigenvectorUnitary.val k r * u_vec i k) ^ 2 * gtail ((hJ x).eigenvalues r) := by
            rw [hnorm, mul_one]
    have hsum_gtail : ∀ x, ∑ i : Fin n, ∑ k, ∑ l, u_vec i k * symMatFun (J x) (hJ x) gtail k l * u_vec i l =
        (symMatFun (J x) (hJ x) gtail).trace := fun x => by
      have htr : (Matrix.transpose U_S * symMatFun (J x) (hJ x) gtail * U_S).trace =
          (symMatFun (J x) (hJ x) gtail).trace := by
        rw [Matrix.trace_mul_cycle, sf_unitary_right hES_herm, Matrix.one_mul]
      rw [← htr, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hg4_int : ∀ i : Fin n, Integrable (fun x => ∑ k, ∑ l, u_vec i k * symMatFun (J x) (hJ x) g4 k l * u_vec i l) μ := fun i => by
      have h1 : ∀ k l, Integrable (fun x => symMatFun (J x) (hJ x) g4 k l) μ := fun k l => by
        have hrew : (fun x => symMatFun (J x) (hJ x) g4 k l) = fun x => symMatFun (S x) (hS x) (fun s => jFun s ^ 4) k l := by
          ext x; exact congrFun (congrFun (sf_j_calc J hJ x hT.c_min_pos (hT.jac_bounds x).2.1 g4).symm k) l
        rw [hrew]; exact sf_S_entry_integrable hT (fun s => jFun s ^ 4) (by unfold jFun; fun_prop) k l
      exact (sf_double_integral (μ := μ) (fun k l x => u_vec i k * symMatFun (J x) (hJ x) g4 k l * u_vec i l)
        (fun k l => ((h1 k l).const_mul (u_vec i k * u_vec i l)).congr (ae_of_all _ fun x => by ring))).1
    have hgtail_tr_int : Integrable (fun x => (symMatFun (J x) (hJ x) gtail).trace) μ := by
      have hmeas : Measurable (fun x => (symMatFun (J x) (hJ x) gtail).trace) :=
        sf_tail_measurable J hJ (sf_jac_cont hT) (sf_jac_eig_bounds hT)
      refine (integrable_const ((n : ℝ) * c_max ^ 4)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [sf_symMatFun_trace, Real.norm_of_nonneg (Finset.sum_nonneg fun r _ => by dsimp [gtail]; split_ifs <;> positivity)]
      calc ∑ r : Fin n, gtail ((hJ x).eigenvalues r)
          ≤ ∑ _r : Fin n, c_max ^ 4 := Finset.sum_le_sum fun r _ => by
            dsimp only [gtail]; split_ifs
            · exact pow_le_pow_left₀ (hT.c_min_pos.trans_le (sf_jac_eig_bounds hT x r).1).le (sf_jac_eig_bounds hT x r).2 4
            · positivity
        _ = (n : ℝ) * c_max ^ 4 := by simp
    have hsum_b_pt : ∀ x, ∑ i ∈ I_top, ∑ k, ∑ l, u_vec i k * symMatFun (J x) (hJ x) g4 k l * u_vec i l ≤
        4096 * (I_top.card : ℝ) + (symMatFun (J x) (hJ x) gtail).trace := fun x => by
      calc ∑ i ∈ I_top, ∑ k, ∑ l, u_vec i k * symMatFun (J x) (hJ x) g4 k l * u_vec i l
          ≤ ∑ i ∈ I_top, (4096 + ∑ k, ∑ l, u_vec i k * symMatFun (J x) (hJ x) gtail k l * u_vec i l) :=
            Finset.sum_le_sum fun i _ => hg_pt x i
        _ = 4096 * (I_top.card : ℝ) + ∑ i ∈ I_top, ∑ k, ∑ l, u_vec i k * symMatFun (J x) (hJ x) gtail k l * u_vec i l := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (I_top.card : ℝ)]
        _ ≤ 4096 * (I_top.card : ℝ) + ∑ i : Fin n, ∑ k, ∑ l, u_vec i k * symMatFun (J x) (hJ x) gtail k l * u_vec i l := by
            have hle : ∑ i ∈ I_top, ∑ k, ∑ l, u_vec i k * symMatFun (J x) (hJ x) gtail k l * u_vec i l ≤
                ∑ i : Fin n, ∑ k, ∑ l, u_vec i k * symMatFun (J x) (hJ x) gtail k l * u_vec i l :=
              Finset.sum_le_univ_sum_of_nonneg fun i => by
                rw [hquad_J x i gtail]; exact Finset.sum_nonneg fun r _ => mul_nonneg (sq_nonneg _) (by dsimp [gtail]; split_ifs <;> positivity)
            linarith
        _ = 4096 * (I_top.card : ℝ) + (symMatFun (J x) (hJ x) gtail).trace := by rw [hsum_gtail x]
    have hm := integral_mono (integrable_finsetSum I_top fun i _ => hg4_int i)
      ((integrable_const (4096 * (I_top.card : ℝ))).add hgtail_tr_int) hsum_b_pt
    dsimp only [Pi.add_apply] at hm
    rw [integral_finsetSum I_top fun i _ => hg4_int i,
      integral_add (integrable_const (4096 * (I_top.card : ℝ))) hgtail_tr_int,
      integral_const, probReal_univ, one_smul] at hm
    have hL_eq : ∑ i : Fin n, b_vec i = (1 / (n : ℝ)) * ∑ i ∈ I_top,
        ∫ x, ∑ k, ∑ l, u_vec i k * symMatFun (J x) (hJ x) g4 k l * u_vec i l ∂μ := by
      rw [← Finset.sum_subset (Finset.subset_univ I_top) fun i _ hi => by simp [b_vec, hi], Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by simp [b_vec, g4, hi]
    have hp_eq : ∑ i : Fin n, p_vec i = (1 / (n : ℝ)) * (I_top.card : ℝ) := by
      dsimp only [p_vec]; rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hL_eq, hp_eq]; unfold sfTail
    have hm' := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    linarith
  · -- Per-direction dichotomy: `m_vec i ≤ 3 * p_vec i ∨ (0 < m_vec i ∧ 1/2 ≤ (2 √(v_vec i) / m_vec i) √(b_vec i))`
    intro i
    by_cases hi : i ∈ I_top
    · let lam_i := hES_herm.eigenvalues i
      by_cases hlam : lam_i ≤ 3
      · left; dsimp only [m_vec, p_vec]; rw [if_pos hi, if_pos hi]
        refine max_le ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left hlam (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)); linarith
      · push Not at hlam
        right
        have hmi_eq : m_vec i = (1 / (n : ℝ)) * lam_i := by
          simp only [m_vec, if_pos hi, lam_i]
          exact max_eq_left (by positivity)
        have hmi_pos : 0 < m_vec i := by rw [hmi_eq]; positivity
        refine ⟨hmi_pos, ?_⟩
        let u := u_vec i
        have hu1 : ∑ k : Fin n, (u k) ^ 2 = 1 := sf_unitary_col_sum hES_herm i
        let g : Vec n → ℝ := fun x => ∑ k : Fin n, u k * T x k
        have hg_c1 : ContDiff ℝ 1 g := by
          have hsum : ∀ s : Finset (Fin n), ContDiff ℝ 1 (fun x : Vec n => ∑ k ∈ s, u k * T x k) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp only [Finset.sum_empty]; exact contDiff_const
            | @insert k s hk ih =>
              simp only [Finset.sum_insert hk]
              exact (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n => ℝ) k).comp (hT.smooth.of_le (by simp)))).add ih
          exact hsum Finset.univ
        have hg_grad : ∀ x, eucSqNorm (gradVec g x) =
            ∑ k, ∑ l, u k * symMatFun (J x) (hJ x) (fun y => y ^ 2) k l * u l := fun x => by
          have hpd : ∀ l, partialDeriv g l x = ∑ k : Fin n, u k * J x k l := fun l => by
            have hsum_fd : ∀ s : Finset (Fin n),
                HasFDerivAt (fun z : Vec n => ∑ k ∈ s, u k * T z k)
                  (∑ k ∈ s, u k • fderiv ℝ (fun y => T y k) x) x := by
              intro s; induction s using Finset.induction_on with
              | empty => simp only [Finset.sum_empty]; exact hasFDerivAt_const _ _
              | @insert k s hk ih =>
                simp only [Finset.sum_insert hk]
                have hTk : ContDiff ℝ 1 (fun y : Vec n => T y k) :=
                  (contDiff_apply ℝ (fun _ : Fin n => ℝ) k).comp (hT.smooth.of_le (by simp))
                exact ((hTk.differentiable (by simp) x).hasFDerivAt.const_mul (u k)).add ih
            have h1 := (hg_c1.differentiable (by simp) x).hasFDerivAt
            have h2 := hsum_fd Finset.univ
            have heq := congrArg (fun L : Vec n →L[ℝ] ℝ => L (stdBasis l)) (h1.unique h2)
            have hsum_app : ∀ (s : Finset (Fin n)) (L : Fin n → (Vec n →L[ℝ] ℝ)) (v : Vec n),
                (∑ k ∈ s, L k) v = ∑ k ∈ s, L k v := by
              intro s L v; induction s using Finset.induction_on with
              | empty => simp
              | @insert k s hk ih => simp [Finset.sum_insert hk, ih]
            rw [hsum_app] at heq
            simpa [partialDeriv, jacobianMat, J, smul_eq_mul] using heq
          have hsq : symMatFun (J x) (hJ x) (fun y => y ^ 2) = J x * J x := by
            calc symMatFun (J x) (hJ x) (fun y => y ^ 2)
                = symMatFun (J x) (hJ x) (fun y => id y * id y) := by congr 1; ext y; simp [sq]
              _ = symMatFun (J x) (hJ x) id * symMatFun (J x) (hJ x) id := (sf_symMatFun_mul_eq (J x) (hJ x) id id).symm
              _ = J x * J x := by rw [sf_symMatFun_id]
          have hsymJ : ∀ k l, J x l k = J x k l := fun k l => by
            have := congrFun (congrFun (hJ x).eq k) l
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] using this
          unfold eucSqNorm gradVec; simp_rw [hpd, hsq]
          calc ∑ l, (∑ k, u k * J x k l) ^ 2
              = ∑ l, ∑ k₁, ∑ k₂, u k₁ * J x k₁ l * (u k₂ * J x k₂ l) :=
                Finset.sum_congr rfl fun l _ => by
                  rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => Finset.mul_sum _ _ _
            _ = ∑ k₁, ∑ l, ∑ k₂, u k₁ * J x k₁ l * (u k₂ * J x k₂ l) := Finset.sum_comm
            _ = ∑ k₁, ∑ k₂, ∑ l, u k₁ * J x k₁ l * (u k₂ * J x k₂ l) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k₁, ∑ k₂, u k₁ * (J x * J x) k₁ k₂ * u k₂ :=
                Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by
                  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun l _ => by rw [hsymJ l k₂]; ring
        have hg_push : ∀ φ : ℝ → ℝ, Measurable φ →
            (∫ x, φ (g x) ∂μ) = ∫ y, φ (∑ k, u k * y k) * Real.exp (-V y) := fun φ hφ => by
          have hlin_c : Continuous (fun y : Vec n => ∑ k : Fin n, u k * y k) :=
            continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)
          have h1 := integral_map (μ := μ) hT.smooth.continuous.measurable.aemeasurable
            (hφ.comp hlin_c.measurable).aestronglyMeasurable
          rw [hT.pushforward] at h1
          have hdens : (∫ y, φ (∑ k, u k * y k) ∂(lawOfDensity (fun y => Real.exp (-V y)))) =
              ∫ y, φ (∑ k, u k * y k) * Real.exp (-V y) := by
            unfold lawOfDensity
            have hmeas_v : AEMeasurable (fun y : Vec n => ENNReal.ofReal (Real.exp (-V y))) volume :=
              (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hV.smooth.continuous.neg).measurable).aemeasurable
            rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas_v
              (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
            refine integral_congr_ae (ae_of_all _ fun y => by
              dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm])
          rw [← hdens]; exact h1.symm
        have hg_mean : (∫ x, g x ∂μ) = 0 := by
          have hp := hg_push id measurable_id; simp only [id] at hp; rw [hp]
          have hrew : (fun y : Vec n => (∑ k, u k * y k) * Real.exp (-V y)) =
              fun y => ∑ k, u k * (y k * Real.exp (-V y)) := by
            ext y; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
          have hint_k : ∀ k : Fin n, Integrable (fun y : Vec n => y k * Real.exp (-V y)) volume := fun k => by
            have h2k : Integrable (fun y : Vec n => (y k) ^ 2 * Real.exp (-V y)) volume := by
              by_contra h; have h1 := hf.cov_eq_id k k; simp only [↓reduceIte, ← sq] at h1; rw [integral_undef h] at h1; norm_num at h1
            exact (hf.integrable.add h2k).mono'
              ((continuous_apply k).mul (Real.continuous_exp.comp hV.smooth.continuous.neg)).aestronglyMeasurable
              (ae_of_all _ fun y => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; dsimp only [Pi.add_apply]
                have hle : |y k| ≤ 1 + (y k) ^ 2 := by nlinarith [sq_nonneg (|y k| - 1), sq_abs (y k)]
                nlinarith [Real.exp_pos (-V y)])
          rw [hrew, integral_finsetSum _ fun k _ => (hint_k k).const_mul (u k)]
          refine Finset.sum_eq_zero fun k _ => by rw [integral_const_mul, hf.mean_zero k, mul_zero]
        have hg_sq : (∫ x, (g x) ^ 2 ∂μ) = 1 := by
          rw [hg_push (fun t => t ^ 2) (measurable_id.pow_const 2)]
          have hrew : (fun y : Vec n => (∑ k, u k * y k) ^ 2 * Real.exp (-V y)) =
              fun y => ∑ k, ∑ l, (u k * u l) * (y k * y l * Real.exp (-V y)) := by
            ext y; rw [sq, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by ring
          have hint_kl : ∀ k l : Fin n, Integrable (fun y : Vec n => y k * y l * Real.exp (-V y)) volume := fun k l => by
            have h2 : ∀ a : Fin n, Integrable (fun y : Vec n => (y a) ^ 2 * Real.exp (-V y)) volume := fun a => by
              by_contra h; have h1 := hf.cov_eq_id a a; simp only [↓reduceIte, ← sq] at h1; rw [integral_undef h] at h1; norm_num at h1
            exact ((h2 k).add (h2 l)).mono'
              ((((continuous_apply k).mul (continuous_apply l)).mul (Real.continuous_exp.comp hV.smooth.continuous.neg))).aestronglyMeasurable
              (ae_of_all _ fun y => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; dsimp only [Pi.add_apply]
                have hle : |y k * y l| ≤ (y k) ^ 2 + (y l) ^ 2 := by
                  rw [abs_mul]; nlinarith [sq_nonneg (|y k| - |y l|), sq_abs (y k), sq_abs (y l)]
                nlinarith [Real.exp_pos (-V y)])
          rw [hrew, (sf_double_integral (fun k l y => (u k * u l) * (y k * y l * Real.exp (-V y)))
            (fun k l => (hint_kl k l).const_mul _)).2]
          simp_rw [integral_const_mul, hf.cov_eq_id]
          calc ∑ k, ∑ l, u k * u l * (if k = l then (1 : ℝ) else 0)
              = ∑ k, (u k) ^ 2 := Finset.sum_congr rfl fun k _ => by
                simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
            _ = 1 := hu1
        have hg_sq_int : Integrable (fun x => (g x) ^ 2) μ := by
          by_contra h; rw [integral_undef h] at hg_sq; norm_num at hg_sq
        have hJ2_int : Integrable (fun x => eucSqNorm (gradVec g x)) μ := by
          have h1 : ∀ k l, Integrable (fun x => symMatFun (J x) (hJ x) (fun y => y ^ 2) k l) μ := fun k l => by
            have hrew : (fun x => symMatFun (J x) (hJ x) (fun y => y ^ 2) k l) =
                fun x => symMatFun (S x) (hS x) (fun s => jFun s ^ 2) k l := by
              ext x; exact congrFun (congrFun (sf_j_calc J hJ x hT.c_min_pos (hT.jac_bounds x).2.1 (fun y => y ^ 2)).symm k) l
            rw [hrew]; exact sf_S_entry_integrable hT (fun s => jFun s ^ 2) (by unfold jFun; fun_prop) k l
          simp_rw [hg_grad]
          exact (sf_double_integral (μ := μ) (fun k l x => u k * symMatFun (J x) (hJ x) (fun y => y ^ 2) k l * u l)
            (fun k l => ((h1 k l).const_mul (u k * u l)).congr (ae_of_all _ fun x => by ring))).1
        have hpoin := hGauss.poincare g hg_c1 hg_sq_int hJ2_int
        rw [hg_mean] at hpoin; simp only [sub_zero] at hpoin; rw [hg_sq] at hpoin
        let V_x : Vec n → ℝ := fun x => ∑ k, (∑ l, (S x - ES) k l * u l) ^ 2
        let B_x : Vec n → ℝ := fun x => ∑ k, ∑ l, u k * symMatFun (J x) (hJ x) (fun y => y ^ 4) k l * u l
        have hBn : ∀ x, 0 ≤ B_x x := fun x => by
          have hq : B_x x = ∑ r, (∑ k, (hJ x).eigenvectorUnitary.val k r * u k) ^ 2 * ((hJ x).eigenvalues r) ^ 4 :=
            sf_sym_quad_form (J x) (hJ x) (fun y => y ^ 4) u
          rw [hq]; exact Finset.sum_nonneg fun r _ => mul_nonneg (sq_nonneg _) (by positivity)
        have hpt_split : ∀ x,
            ∑ k, ∑ l, u k * symMatFun (J x) (hJ x) (fun y => y ^ 2) k l * u l ≤
              1 / 2 + (2 / lam_i) * (Real.sqrt (V_x x) * Real.sqrt (B_x x)) := fun x => by
          let U_x := (hS x).eigenvectorUnitary.val
          let w : Fin n → ℝ := fun r => (∑ k, U_x k r * u k) ^ 2
          have hw_nn : ∀ r, 0 ≤ w r := fun r => sq_nonneg _
          have hw_sum : ∑ r, w r = 1 := by
            rw [show ∑ r, w r = ∑ k, (u k) ^ 2 from sf_unitary_norm_sq (hS x) u, hu1]
          have hS_quad : ∀ φ : ℝ → ℝ, ∑ k, ∑ l, u k * symMatFun (S x) (hS x) φ k l * u l =
              ∑ r, w r * φ ((hS x).eigenvalues r) := fun φ => sf_sym_quad_form (S x) (hS x) φ u
          have hJ_pow_S : ∀ m : ℕ, symMatFun (J x) (hJ x) (fun y => y ^ m) =
              symMatFun (S x) (hS x) (fun s => jFun s ^ m) := fun m =>
            (sf_j_calc J hJ x hT.c_min_pos (hT.jac_bounds x).2.1 (fun y => y ^ m)).symm
          have hES_u : ∀ k, ∑ l, ES k l * u l = lam_i * u k := fun k => by
            have := sf_herm_eigvec ES hES_herm k i; dsimp only [u, u_vec, lam_i]; linarith
          have hdev_eq : V_x x = ∑ r, w r * ((hS x).eigenvalues r - lam_i) ^ 2 := by
            have h1 : ∀ k, ∑ l, (S x - ES) k l * u l = ∑ l, symMatFun (S x) (hS x) (fun s => s - lam_i) k l * u l := fun k => by
              have hsub : symMatFun (S x) (hS x) (fun s => s - lam_i) = S x - lam_i • 1 := by
                rw [← sf_sym_sub (S x) (hS x) (fun s => s) (fun _ => lam_i), sf_spectral, sf_sym_const]
              rw [hsub]; simp_rw [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, hES_u k]
              congr 1; simp [Matrix.smul_apply, Matrix.one_apply, mul_comm]
            dsimp only [V_x]; simp_rw [h1]
            have hsq : ∑ k, (∑ l, symMatFun (S x) (hS x) (fun s => s - lam_i) k l * u l) ^ 2 =
                ∑ k, ∑ l, u k * symMatFun (S x) (hS x) (fun s => (s - lam_i) ^ 2) k l * u l := by
              have hmul : symMatFun (S x) (hS x) (fun s => (s - lam_i) ^ 2) =
                  symMatFun (S x) (hS x) (fun s => s - lam_i) * symMatFun (S x) (hS x) (fun s => s - lam_i) := by
                rw [sf_symMatFun_mul_eq]; congr 1; ext s; ring
              rw [hmul]
              exact sf_herm_sq_quad _ (symMatFun_isHermitian (S x) (hS x) (fun s => s - lam_i)) u
            rw [hsq, hS_quad]
          have hB_eq : B_x x = ∑ r, w r * jFun ((hS x).eigenvalues r) ^ 4 := by
            dsimp only [B_x]; rw [hJ_pow_S 4, hS_quad]
          rw [hJ_pow_S 2, hS_quad, hdev_eq, hB_eq]
          have hterm_le : ∀ r, w r * jFun ((hS x).eigenvalues r) ^ 2 ≤
              (1 / 2) * w r + (2 / lam_i) * (w r * |(hS x).eigenvalues r - lam_i| * jFun ((hS x).eigenvalues r) ^ 2) := fun r => by
            by_cases hs : lam_i / 2 ≤ (hS x).eigenvalues r
            · have hj_le : jFun ((hS x).eigenvalues r) ^ 2 ≤ 1 / 2 := by
                have h1 : jFun ((hS x).eigenvalues r) ≤ c0Const * Real.exp (-(3 / 2 : ℝ)) := by
                  unfold jFun; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) sf_c0_pos.le
                have h2 := pow_le_pow_left₀ (sf_j_pos _).le h1 2
                rw [mul_pow, ← Real.exp_nat_mul] at h2; norm_num at h2
                have hc2 : c0Const ^ 2 ≤ 4 := by nlinarith [sf_c0_pos, sf_c0_le_two]
                have he3 : Real.exp (-3) ≤ 1 / 8 := by
                  rw [Real.exp_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
                  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                  have h3 := pow_le_pow_left₀ (by norm_num) he1 3
                  rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
                have hprod : c0Const ^ 2 * Real.exp (-3) ≤ 4 * (1 / 8) :=
                  mul_le_mul hc2 he3 (Real.exp_pos _).le (by norm_num)
                linarith
              have h1 := mul_le_mul_of_nonneg_left hj_le (hw_nn r)
              have h2 : 0 ≤ (2 / lam_i) * (w r * |(hS x).eigenvalues r - lam_i| * jFun ((hS x).eigenvalues r) ^ 2) := by positivity
              linarith
            · push Not at hs
              have hgap : 1 ≤ (2 / lam_i) * |(hS x).eigenvalues r - lam_i| := by
                have habs : lam_i / 2 < |(hS x).eigenvalues r - lam_i| := by rw [abs_of_neg (by linarith)]; linarith
                have h1 := mul_le_mul_of_nonneg_left habs.le (by positivity : 0 ≤ 2 / lam_i)
                rw [show (2 / lam_i) * (lam_i / 2) = 1 by field_simp [show lam_i ≠ 0 by linarith]] at h1; exact h1
              have h1 := mul_le_mul_of_nonneg_right hgap (mul_nonneg (hw_nn r) (sq_nonneg (jFun ((hS x).eigenvalues r))))
              have h2 : 0 ≤ (1 / 2) * w r := by positivity
              nlinarith
          have hcs_r : ∑ r, w r * |(hS x).eigenvalues r - lam_i| * jFun ((hS x).eigenvalues r) ^ 2 ≤
              Real.sqrt (∑ r, w r * ((hS x).eigenvalues r - lam_i) ^ 2) *
                Real.sqrt (∑ r, w r * jFun ((hS x).eigenvalues r) ^ 4) := by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
              (f := fun r => Real.sqrt (w r) * |(hS x).eigenvalues r - lam_i|)
              (g := fun r => Real.sqrt (w r) * jFun ((hS x).eigenvalues r) ^ 2)
            have hL : ∑ r, (Real.sqrt (w r) * |(hS x).eigenvalues r - lam_i|) * (Real.sqrt (w r) * jFun ((hS x).eigenvalues r) ^ 2) =
                ∑ r, w r * |(hS x).eigenvalues r - lam_i| * jFun ((hS x).eigenvalues r) ^ 2 :=
              Finset.sum_congr rfl fun r _ => by
                calc (Real.sqrt (w r) * |(hS x).eigenvalues r - lam_i|) * (Real.sqrt (w r) * jFun ((hS x).eigenvalues r) ^ 2)
                    = (Real.sqrt (w r) * Real.sqrt (w r)) * |(hS x).eigenvalues r - lam_i| * jFun ((hS x).eigenvalues r) ^ 2 := by ring
                  _ = w r * |(hS x).eigenvalues r - lam_i| * jFun ((hS x).eigenvalues r) ^ 2 := by rw [Real.mul_self_sqrt (hw_nn r)]
            have hR1 : ∑ r, (Real.sqrt (w r) * |(hS x).eigenvalues r - lam_i|) ^ 2 =
                ∑ r, w r * ((hS x).eigenvalues r - lam_i) ^ 2 :=
              Finset.sum_congr rfl fun r _ => by rw [mul_pow, Real.sq_sqrt (hw_nn r), sq_abs]
            have hR2 : ∑ r, (Real.sqrt (w r) * jFun ((hS x).eigenvalues r) ^ 2) ^ 2 =
                ∑ r, w r * jFun ((hS x).eigenvalues r) ^ 4 :=
              Finset.sum_congr rfl fun r _ => by rw [mul_pow, Real.sq_sqrt (hw_nn r)]; ring
            rw [hL, hR1, hR2] at hcs
            apply sf_sq_bound (by positivity)
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun r _ => mul_nonneg (hw_nn r) (sq_nonneg _)),
              Real.sq_sqrt (Finset.sum_nonneg fun r _ => mul_nonneg (hw_nn r) (by positivity))]
            exact hcs
          calc ∑ r, w r * jFun ((hS x).eigenvalues r) ^ 2
              ≤ ∑ r, ((1 / 2) * w r + (2 / lam_i) * (w r * |(hS x).eigenvalues r - lam_i| * jFun ((hS x).eigenvalues r) ^ 2)) :=
                Finset.sum_le_sum fun r _ => hterm_le r
            _ = (1 / 2) * (∑ r, w r) + (2 / lam_i) * ∑ r, w r * |(hS x).eigenvalues r - lam_i| * jFun ((hS x).eigenvalues r) ^ 2 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ 1 / 2 + (2 / lam_i) * (Real.sqrt (∑ r, w r * ((hS x).eigenvalues r - lam_i) ^ 2) *
                  Real.sqrt (∑ r, w r * jFun ((hS x).eigenvalues r) ^ 4)) := by
                rw [hw_sum, mul_one]; linarith [mul_le_mul_of_nonneg_left hcs_r (by positivity : (0 : ℝ) ≤ 2 / lam_i)]
        have hV_int : Integrable V_x μ := by
          have hS_c : ∀ k l, Continuous (fun x => S x k l) := fun k l =>
            (sf_S_continuous hT id continuous_id k l).congr fun x => by rw [sf_symMatFun_id]
          have hcont : Continuous V_x := continuous_finsetSum _ fun k _ =>
            (continuous_finsetSum _ fun l _ => ((hS_c k l).sub continuous_const).mul continuous_const).pow 2
          obtain ⟨M, _, hM⟩ := sf_S_entry_bounded hT id continuous_id
          let C_bd := (n : ℝ) * (∑ l : Fin n, (M + ∑ a : Fin n, ∑ b : Fin n, |ES a b|) * |u l|) ^ 2
          refine (integrable_const C_bd).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          calc ∑ k : Fin n, (∑ l : Fin n, (S x - ES) k l * u l) ^ 2
              ≤ ∑ _k : Fin n, (∑ l : Fin n, (M + ∑ a : Fin n, ∑ b : Fin n, |ES a b|) * |u l|) ^ 2 :=
                Finset.sum_le_sum fun k _ => by
                  rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                  calc |∑ l, (S x - ES) k l * u l|
                      ≤ ∑ l, |(S x - ES) k l * u l| := Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ l, (M + ∑ a, ∑ b, |ES a b|) * |u l| := Finset.sum_le_sum fun l _ => by
                        rw [abs_mul, Matrix.sub_apply]
                        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                        have hx := hM x k l; rw [sf_symMatFun_id] at hx
                        have hES_le : |ES k l| ≤ ∑ a, ∑ b, |ES a b| :=
                          (Finset.single_le_sum (f := fun b => |ES k b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)).trans
                            (Finset.single_le_sum (f := fun a => ∑ b, |ES a b|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))
                        have := abs_sub (S x k l) (ES k l); linarith
            _ = C_bd := by simp [C_bd]
        have hB_int : Integrable B_x μ := by
          have h1 : ∀ k l, Integrable (fun x => symMatFun (J x) (hJ x) (fun y => y ^ 4) k l) μ := fun k l => by
            have hrew : (fun x => symMatFun (J x) (hJ x) (fun y => y ^ 4) k l) =
                fun x => symMatFun (S x) (hS x) (fun s => jFun s ^ 4) k l := by
              ext x; exact congrFun (congrFun (sf_j_calc J hJ x hT.c_min_pos (hT.jac_bounds x).2.1 (fun y => y ^ 4)).symm k) l
            rw [hrew]; exact sf_S_entry_integrable hT (fun s => jFun s ^ 4) (by unfold jFun; fun_prop) k l
          exact (sf_double_integral (μ := μ) (fun k l x => u k * symMatFun (J x) (hJ x) (fun y => y ^ 4) k l * u l)
            (fun k l => ((h1 k l).const_mul (u k * u l)).congr (ae_of_all _ fun x => by ring))).1
        have hVB_int : Integrable (fun x => Real.sqrt (V_x x) * Real.sqrt (B_x x)) μ := by
          refine (hV_int.add hB_int).mono'
            ((Real.continuous_sqrt.comp_aestronglyMeasurable hV_int.aestronglyMeasurable).mul
              (Real.continuous_sqrt.comp_aestronglyMeasurable hB_int.aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]; dsimp only [Pi.add_apply]
          have hVn : 0 ≤ V_x x := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith [sq_nonneg (Real.sqrt (V_x x) - Real.sqrt (B_x x)), Real.sq_sqrt hVn, Real.sq_sqrt (hBn x)]
        have hcs_int := sf_cs_integral (fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _) hBn hV_int hB_int hVB_int
        have hint_split := integral_mono (by simpa only [hg_grad] using hJ2_int)
          ((integrable_const (1 / 2 : ℝ)).add (hVB_int.const_mul (2 / lam_i))) hpt_split
        dsimp only [Pi.add_apply] at hint_split
        rw [integral_add (integrable_const _) (hVB_int.const_mul _), integral_const, probReal_univ, one_smul,
          integral_const_mul] at hint_split
        simp_rw [hg_grad] at hpoin
        have hhalf : 1 / 2 ≤ (2 / lam_i) * (Real.sqrt (∫ x, V_x x ∂μ) * Real.sqrt (∫ x, B_x x ∂μ)) := by
          have := mul_le_mul_of_nonneg_left hcs_int (by positivity : 0 ≤ 2 / lam_i)
          linarith
        have hv_eq : v_vec i = (1 / (n : ℝ)) * ∫ x, V_x x ∂μ := by simp [v_vec, V_x, u, hi]
        have hb_eq : b_vec i = (1 / (n : ℝ)) * ∫ x, B_x x ∂μ := by simp [b_vec, B_x, u, hi]
        rw [hv_eq, hb_eq, hmi_eq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        have hrew : 2 * (Real.sqrt (1 / (n : ℝ)) * Real.sqrt (∫ x, V_x x ∂μ)) / ((1 / (n : ℝ)) * lam_i) *
            (Real.sqrt (1 / (n : ℝ)) * Real.sqrt (∫ x, B_x x ∂μ)) =
            (2 / lam_i) * (Real.sqrt (∫ x, V_x x ∂μ) * Real.sqrt (∫ x, B_x x ∂μ)) := by
          have h1 : (1 / (n : ℝ)) ≠ 0 := by positivity
          have h2 : lam_i ≠ 0 := by linarith
          have hsq : Real.sqrt (1 / (n : ℝ)) * Real.sqrt (1 / (n : ℝ)) = 1 / (n : ℝ) := Real.mul_self_sqrt (by positivity)
          calc 2 * (Real.sqrt (1 / (n : ℝ)) * Real.sqrt (∫ x, V_x x ∂μ)) / ((1 / (n : ℝ)) * lam_i) *
                (Real.sqrt (1 / (n : ℝ)) * Real.sqrt (∫ x, B_x x ∂μ))
              = (Real.sqrt (1 / (n : ℝ)) * Real.sqrt (1 / (n : ℝ))) / (1 / (n : ℝ)) *
                ((2 / lam_i) * (Real.sqrt (∫ x, V_x x ∂μ) * Real.sqrt (∫ x, B_x x ∂μ))) := by field_simp [h1, h2]
            _ = (2 / lam_i) * (Real.sqrt (∫ x, V_x x ∂μ) * Real.sqrt (∫ x, B_x x ∂μ)) := by rw [hsq, div_self h1, one_mul]
        linarith
    · left; simp [m_vec, p_vec, hi]
  · -- `sfMeanSq D ≤ (1/8) * matL2Sq D + K_tot * (κ + ∑ p + ∑ m)`
    let ED := sfMean D
    let B_proj := (1 : Matrix (Fin n) (Fin n) ℝ) - A
    have hsplit_ED : ∑ i : Fin n, ∑ j : Fin n, (ED i j) ^ 2 =
        (∑ i, ∑ j, ((B_proj * ED) i j) ^ 2) + (∑ i, ∑ j, ((A * ED) i j) ^ 2) :=
      sf_proj_frob_split A ED hA_herm hA_sq
    have hD_int_sq : ∀ i j, Integrable (fun x => D x i j) μ ∧ Integrable (fun x => (D x i j) ^ 2) μ := fun i j => by
      have hPS_c : Continuous (fun x => symMatFun (S x) (hS x) PFun i j) :=
        sf_S_continuous hT PFun sf_p_diff.continuous i j
      obtain ⟨M, _, hM⟩ := sf_S_entry_bounded hT PFun sf_p_diff.continuous
      have hPQ_c : Continuous (fun x : Vec n => Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2)) i j) := by
        by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq]
          exact sf_p_diff.continuous.comp (((continuous_apply i).pow 2).div_const 2)
        · simp [Matrix.diagonal_apply_ne _ h]; exact continuous_const
      have hPQ_sq : Integrable (fun x : Vec n => (Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2)) i j) ^ 2) μ := by
        by_cases h : i = j
        · subst h
          have h2 : Integrable (fun x : Vec n => (x i) ^ 2) μ := by simpa [sq_abs] using sf_gauss_pow_int i 2
          have hc_sq : Continuous (fun x : Vec n => (Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2)) i i) ^ 2) :=
            hPQ_c.pow 2
          refine ((integrable_const (80 : ℝ)).add (h2.const_mul 8)).mono'
            hc_sq.aestronglyMeasurable (ae_of_all _ fun x => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Matrix.diagonal_apply_eq, Pi.add_apply]
          have hg := sf_P_growth ((x i) ^ 2 / 2)
          rw [max_eq_left (by positivity : (0 : ℝ) ≤ (x i) ^ 2 / 2)] at hg
          have hj2 : jFun ((x i) ^ 2 / 2) ^ 2 ≤ 4 := by
            have h1 := (sf_j_antitone (by positivity : (0 : ℝ) ≤ (x i) ^ 2 / 2)).trans (by simpa [jFun] using sf_c0_le_two)
            nlinarith [sf_j_pos ((x i) ^ 2 / 2)]
          linarith
        · exact (integrable_const (0 : ℝ)).congr (ae_of_all _ fun x => by simp [Matrix.diagonal_apply_ne _ h])
      have hD2 : Integrable (fun x => (D x i j) ^ 2) μ := by
        refine (((integrable_const (M ^ 2)).add hPQ_sq).const_mul 2).mono' ((hPS_c.sub hPQ_c).pow 2).aestronglyMeasurable
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [D, sfD, Matrix.sub_apply, Pi.add_apply]
        have h1 : (symMatFun (S x) (hS x) PFun i j) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x i j) 2
        nlinarith [sq_nonneg (symMatFun (S x) (hS x) PFun i j + Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2)) i j)]
      have hD1 : Integrable (fun x => D x i j) μ :=
        ((integrable_const (1 : ℝ)).add hD2).mono' (hPS_c.sub hPQ_c).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (|D x i j| - 1), sq_abs (D x i j)])
      exact ⟨hD1, hD2⟩
    -- Part (i): Off-`A` bound `∑ i, ∑ j, ((B_proj * ED) i j)^2 ≤ (1/8) * (n * matL2Sq D) + 3 * exp(2 * (N + 1)) * (n * κ)`
    have hoff_A : ∑ i : Fin n, ∑ j : Fin n, ((B_proj * ED) i j) ^ 2 ≤
        (1 / 8) * (∫ x, ∑ i, ∑ j, (D x i j) ^ 2 ∂μ) +
          3 * Real.exp (2 * (N + 1)) * (∫ x, ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ) := by
      let E0 : Vec n → Matrix (Fin n) (Fin n) ℝ := fun x =>
        Matrix.diagonal (fun k => if (x k) ^ 2 / 2 ≤ 16 then 1 else 0)
      let X1 : Vec n → Matrix (Fin n) (Fin n) ℝ := fun x => (1 - F0 x) * D x * E0 x
      let X2 : Vec n → Matrix (Fin n) (Fin n) ℝ := fun x => F0 x * D x * E0 x
      let X3 : Vec n → Matrix (Fin n) (Fin n) ℝ := fun x => D x * (1 - E0 x)
      have hX_sum : ∀ x, D x = X1 x + X2 x + X3 x := fun x => by
        dsimp only [X1, X2, X3]
        rw [← Matrix.add_mul, ← Matrix.add_mul, sub_add_cancel, Matrix.one_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
      have hE0_meas : ∀ j : Fin n, Measurable (fun x : Vec n => if (x j) ^ 2 / 2 ≤ 16 then (1 : ℝ) else 0) := fun j =>
        Measurable.ite (measurableSet_le (((measurable_pi_apply j).pow_const 2).div_const 2) measurable_const)
          measurable_const measurable_const
      have hX2_int : ∀ i j, Integrable (fun x => X2 x i j) μ := fun i j => by
        obtain ⟨M0, hM0_nn, hM0⟩ := sf_S_entry_bounded hT f0 hf0_cont
        have hmeas : AEStronglyMeasurable (fun x => X2 x i j) μ := by
          have heq : (fun x => X2 x i j) = fun x => (∑ k, F0 x i k * D x k j) * (if (x j) ^ 2 / 2 ≤ 16 then 1 else 0) := by
            ext x; dsimp only [X2, E0]; rw [Matrix.mul_diagonal, Matrix.mul_apply]
          rw [heq]
          exact ((Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
            (sf_S_continuous hT f0 hf0_cont i k).aestronglyMeasurable.mul (hD_int_sq k j).1.aestronglyMeasurable).mul
            (hE0_meas j).aestronglyMeasurable)
        refine ((integrable_finsetSum (Finset.univ : Finset (Fin n)) fun k _ => (hD_int_sq k j).1.abs).const_mul M0).mono' hmeas (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs]; dsimp only [X2, E0]; rw [Matrix.mul_diagonal, Matrix.mul_apply, abs_mul]
        have h1 : |if (x j) ^ 2 / 2 ≤ 16 then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
        have h2 : |∑ k, F0 x i k * D x k j| ≤ M0 * ∑ k, |D x k j| := by
          rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM0 x i k) (abs_nonneg _)
        have hsum_nn : 0 ≤ M0 * ∑ k, |D x k j| := mul_nonneg hM0_nn
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        calc |∑ k, F0 x i k * D x k j| * |if (x j) ^ 2 / 2 ≤ 16 then (1 : ℝ) else 0|
            ≤ |∑ k, F0 x i k * D x k j| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = |∑ k, F0 x i k * D x k j| := mul_one _
          _ ≤ M0 * ∑ k, |D x k j| := h2
      have hX3_int : ∀ i j, Integrable (fun x => X3 x i j) μ := fun i j => by
        have heq : (fun x => X3 x i j) = fun x => D x i j * (if 16 < (x j) ^ 2 / 2 then 1 else 0) := by
          ext x; simp only [X3, E0, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_diagonal]
          by_cases h : (x j) ^ 2 / 2 ≤ 16
          · rw [if_pos h, if_neg (not_lt.mpr h)]; ring
          · rw [if_neg h, if_pos (lt_of_not_ge h)]; ring
        rw [heq]
        refine (hD_int_sq i j).1.abs.mono' ((hD_int_sq i j).1.aestronglyMeasurable.mul
          (Measurable.ite (measurableSet_lt measurable_const (((measurable_pi_apply j).pow_const 2).div_const 2))
            measurable_const measurable_const).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |if 16 < (x j) ^ 2 / 2 then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
        nlinarith [abs_nonneg (D x i j)]
      have hX1_int : ∀ i j, Integrable (fun x => X1 x i j) μ := fun i j => by
        have heq : (fun x => X1 x i j) = fun x => D x i j - X2 x i j - X3 x i j := by
          ext x; have := congrFun (congrFun (hX_sum x) i) j; simp only [Matrix.add_apply] at this; linarith
        rw [heq]; exact ((hD_int_sq i j).1.sub (hX2_int i j)).sub (hX3_int i j)
      have hED_sum : ED = sfMean X1 + sfMean X2 + sfMean X3 := by
        ext i j; simp only [ED, sfMean, Matrix.of_apply, Matrix.add_apply]
        have heq : (fun x => D x i j) = fun x => (X1 x i j + X2 x i j) + X3 x i j := funext fun x => by
          have := congrFun (congrFun (hX_sum x) i) j; simp only [Matrix.add_apply] at this; exact this
        have h12 : Integrable (fun x => X1 x i j + X2 x i j) μ := (hX1_int i j).add (hX2_int i j)
        rw [heq, integral_add h12 (hX3_int i j), integral_add (hX1_int i j) (hX2_int i j)]
      have h3split : ∑ i, ∑ j, ((B_proj * ED) i j) ^ 2 ≤
          3 * (∑ i, ∑ j, ((B_proj * sfMean X1) i j) ^ 2) +
          3 * (∑ i, ∑ j, ((B_proj * sfMean X2) i j) ^ 2) +
          3 * (∑ i, ∑ j, ((B_proj * sfMean X3) i j) ^ 2) := by
        rw [hED_sum, Matrix.mul_add, Matrix.mul_add]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simp only [Matrix.add_apply]
        nlinarith [sq_nonneg ((B_proj * sfMean X1) i j - (B_proj * sfMean X2) i j),
          sq_nonneg ((B_proj * sfMean X1) i j - (B_proj * sfMean X3) i j),
          sq_nonneg ((B_proj * sfMean X2) i j - (B_proj * sfMean X3) i j)]
      -- First term: `‖B_proj * sfMean X1‖_F² ≤ exp(2*(N+1)) * ∫ ‖J - J0‖_F²`
      have hP1 : ∑ i, ∑ j, ((B_proj * sfMean X1) i j) ^ 2 ≤
          Real.exp (2 * (N + 1)) * ∫ x, ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ := by
        have hle_M1 : ∑ i, ∑ j, ((B_proj * sfMean X1) i j) ^ 2 ≤ ∑ i, ∑ j, (sfMean X1 i j) ^ 2 := by
          have h := sf_proj_frob_split A (sfMean X1) hA_herm hA_sq
          have hnn : 0 ≤ ∑ i, ∑ j, ((A * sfMean X1) i j) ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          dsimp only [B_proj]; linarith
        have hX1_sq_pt : ∀ x, ∑ i, ∑ j, (X1 x i j) ^ 2 ≤
            Real.exp (2 * (N + 1)) * ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 := fun x => by
          have hL : ∑ i, ∑ j, (X1 x i j) ^ 2 =
              ∑ j, (if (x j) ^ 2 / 2 ≤ 16 then (1 : ℝ) else 0) *
                ∑ r, ((hS x).eigenvectorUnitary.val j r) ^ 2 *
                  ((1 - f0 ((hS x).eigenvalues r)) * (PFun ((hS x).eigenvalues r) - PFun ((x j) ^ 2 / 2))) ^ 2 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            have hcol : ∀ i, X1 x i j =
                (if (x j) ^ 2 / 2 ≤ 16 then 1 else 0) *
                  symMatFun (S x) (hS x) (fun s => (1 - f0 s) * (PFun s - PFun ((x j) ^ 2 / 2))) i j := fun i => by
              have h1m : 1 - F0 x = symMatFun (S x) (hS x) (fun s => 1 - f0 s) := by
                have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = symMatFun (S x) (hS x) (fun _ => 1) := by
                  rw [sf_sym_const, one_smul]
                dsimp only [F0]; conv_lhs => rw [h1]
                exact sf_sym_sub (S x) (hS x) (fun _ => 1) f0
              have hcolD : ∀ k, D x k j = symMatFun (S x) (hS x) (fun s => PFun s - PFun ((x j) ^ 2 / 2)) k j := fun k => by
                rw [← sf_sym_sub (S x) (hS x) PFun (fun _ => PFun ((x j) ^ 2 / 2)), sf_sym_const]
                by_cases hkj : k = j
                · subst hkj; simp [D, sfD]
                · simp [D, sfD, hkj]
              dsimp only [X1, E0]; rw [Matrix.mul_diagonal, Matrix.mul_apply, mul_comm]
              congr 1
              calc ∑ k, (1 - F0 x) i k * D x k j
                  = ∑ k, symMatFun (S x) (hS x) (fun s => 1 - f0 s) i k *
                      symMatFun (S x) (hS x) (fun s => PFun s - PFun ((x j) ^ 2 / 2)) k j :=
                    Finset.sum_congr rfl fun k _ => by rw [h1m, hcolD k]
                _ = (symMatFun (S x) (hS x) (fun s => 1 - f0 s) *
                      symMatFun (S x) (hS x) (fun s => PFun s - PFun ((x j) ^ 2 / 2))) i j := rfl
                _ = symMatFun (S x) (hS x) (fun s => (1 - f0 s) * (PFun s - PFun ((x j) ^ 2 / 2))) i j := by
                    rw [sf_symMatFun_mul_eq]
            simp_rw [hcol, mul_pow, ← Finset.mul_sum]
            have hsq_if : (if (x j) ^ 2 / 2 ≤ 16 then (1 : ℝ) else 0) ^ 2 = if (x j) ^ 2 / 2 ≤ 16 then 1 else 0 := by
              split_ifs <;> norm_num
            rw [hsq_if]; congr 1
            let g_j : ℝ → ℝ := fun s => (1 - f0 s) * (PFun s - PFun ((x j) ^ 2 / 2))
            have hsym_j := (symMatFun_isHermitian (S x) (hS x) g_j).eq
            have hmul_j : ∑ i, (symMatFun (S x) (hS x) g_j i j) ^ 2 =
                symMatFun (S x) (hS x) (fun s => (g_j s) ^ 2) j j := by
              have h2 : symMatFun (S x) (hS x) g_j * symMatFun (S x) (hS x) g_j =
                  symMatFun (S x) (hS x) (fun s => (g_j s) ^ 2) := by
                rw [sf_symMatFun_mul_eq]; congr 1; ext s; ring
              rw [← h2, Matrix.mul_apply]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hij := congrFun (congrFun hsym_j j) i
              simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at hij
              rw [sq, hij]
            rw [hmul_j, sf_symMatFun_diag_entry]
            refine Finset.sum_congr rfl fun r _ => by dsimp only [g_j]; ring
          have hR : ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 =
              ∑ j, ∑ r, ((hS x).eigenvectorUnitary.val j r) ^ 2 *
                (jFun ((hS x).eigenvalues r) - jFun ((x j) ^ 2 / 2)) ^ 2 := by
            have hJ_eq : J x = symMatFun (S x) (hS x) jFun := by
              have h := sf_j_calc J hJ x hT.c_min_pos (hT.jac_bounds x).2.1 id
              rw [sf_symMatFun_id] at h; exact h.symm
            have hdot := sf_mix_inner_point (S x) (hS x) jFun jFun jFun jFun (fun k => (x k) ^ 2 / 2)
            rw [← hJ_eq] at hdot
            calc ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2
                = ∑ i, ∑ j, (J x i j - Matrix.diagonal (fun k => jFun ((x k) ^ 2 / 2)) i j) *
                    (J x i j - Matrix.diagonal (fun k => jFun ((x k) ^ 2 / 2)) i j) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [J0Mat, sq]
              _ = ∑ j, ∑ r, ((hS x).eigenvectorUnitary.val j r) ^ 2 *
                    (jFun ((hS x).eigenvalues r) - jFun ((x j) ^ 2 / 2)) ^ 2 := by
                  rw [hdot]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
          rw [hL, hR, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hj16
          · rw [one_mul, Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
            conv_rhs => rw [mul_left_comm]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            by_cases hs : (hS x).eigenvalues r ≤ N + 1
            · rw [mul_pow]
              have h1f : (1 - f0 ((hS x).eigenvalues r)) ^ 2 ≤ 1 := by
                have := hf0_bd ((hS x).eigenvalues r); nlinarith
              have hxjN : (x j) ^ 2 / 2 ≤ N + 1 := by dsimp [N]; linarith [hj16]
              have hdiff := sf_p_diff_le_j_diff (N := N + 1) (by dsimp [N]; norm_num) hs hxjN
              calc (1 - f0 ((hS x).eigenvalues r)) ^ 2 * (PFun ((hS x).eigenvalues r) - PFun ((x j) ^ 2 / 2)) ^ 2
                  ≤ 1 * (PFun ((hS x).eigenvalues r) - PFun ((x j) ^ 2 / 2)) ^ 2 :=
                    mul_le_mul_of_nonneg_right h1f (sq_nonneg _)
                _ = (PFun ((hS x).eigenvalues r) - PFun ((x j) ^ 2 / 2)) ^ 2 := one_mul _
                _ ≤ Real.exp (2 * (N + 1)) * (jFun ((hS x).eigenvalues r) - jFun ((x j) ^ 2 / 2)) ^ 2 := hdiff
            · push Not at hs
              have hf1 : f0 ((hS x).eigenvalues r) = 1 := by
                dsimp only [f0]; rw [max_eq_left (by linarith), min_eq_right (by linarith)]
              rw [hf1, sub_self, zero_mul, zero_pow (by decide)]; positivity
          · rw [zero_mul]; exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => by positivity)
        have hJdiff_int : Integrable (fun x => ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2) μ := by
          refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
          have hJ_cont : Continuous (fun x => J x i j - J0Mat n x i j) := by
            have hJ0c : Continuous (fun x : Vec n => J0Mat n x i j) := by
              by_cases h : i = j
              · subst h; simp only [J0Mat, Matrix.diagonal_apply_eq, jFun]; fun_prop
              · simp [J0Mat, h]; exact continuous_const
            exact (sf_jac_cont hT i j).sub hJ0c
          obtain ⟨M, _, hM⟩ := sf_S_entry_bounded hT jFun (by unfold jFun; fun_prop)
          refine (integrable_const ((M + 2) ^ 2)).mono' (hJ_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          have h1 : |J x i j| ≤ M := by
            have hJ_eq : J x = symMatFun (S x) (hS x) jFun := by
              rw [sf_S_eq_log hT jFun x]
              have hfn : ∀ r, jFun (Real.log c0Const - Real.log ((hJ x).eigenvalues r)) = (hJ x).eigenvalues r := fun r => by
                have hpos := hT.c_min_pos.trans_le (sf_jac_eig_bounds hT x r).1
                unfold jFun; rw [neg_sub, Real.exp_sub, Real.exp_log hpos, Real.exp_log sf_c0_pos]; field_simp [sf_c0_pos.ne']
              have h2 : symMatFun (J x) (hJ x) (fun y => jFun (Real.log c0Const - Real.log y)) = symMatFun (J x) (hJ x) id := by
                unfold symMatFun; congr 2; ext a b; simp only [Matrix.diagonal_apply, Function.comp_apply, id]
                split_ifs with h; subst h; exact hfn a; rfl
              rw [h2, sf_symMatFun_id]
            rw [hJ_eq]; exact hM x i j
          have h2 : |J0Mat n x i j| ≤ 2 := by
            by_cases h : i = j
            · subst h; simp only [J0Mat, Matrix.diagonal_apply_eq, abs_of_pos (sf_j_pos _)]
              exact (sf_j_antitone (by positivity : (0 : ℝ) ≤ (x i) ^ 2 / 2)).trans (by simpa [jFun] using sf_c0_le_two)
            · simp [J0Mat, h]
          linarith [abs_sub (J x i j) (J0Mat n x i j)]
        have hX1_sq_int : ∀ i j, Integrable (fun x => (X1 x i j) ^ 2) μ := fun i j =>
          (hJdiff_int.const_mul (Real.exp (2 * (N + 1)))).mono' ((hX1_int i j).aestronglyMeasurable.pow 2)
            (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact ((Finset.single_le_sum (f := fun b => (X1 x i b) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
                (Finset.single_le_sum (f := fun a => ∑ b, (X1 x a b) ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))).trans
                (hX1_sq_pt x))
        calc ∑ i, ∑ j, ((B_proj * sfMean X1) i j) ^ 2
            ≤ ∑ i, ∑ j, (sfMean X1 i j) ^ 2 := hle_M1
          _ ≤ ∑ i, ∑ j, ∫ x, (X1 x i j) ^ 2 ∂μ :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sf_jensen_sq (hX1_int i j) (hX1_sq_int i j)
          _ = ∫ x, ∑ i, ∑ j, (X1 x i j) ^ 2 ∂μ :=
              ((sf_double_integral (μ := μ) (fun i j x => (X1 x i j) ^ 2) hX1_sq_int).2).symm
          _ ≤ ∫ x, Real.exp (2 * (N + 1)) * ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ :=
              integral_mono (sf_double_integral (μ := μ) (fun i j x => (X1 x i j) ^ 2) hX1_sq_int).1
                (hJdiff_int.const_mul _) hX1_sq_pt
          _ = Real.exp (2 * (N + 1)) * ∫ x, ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ := integral_const_mul _ _
      -- Second term: `‖B_proj * sfMean X2‖_F² ≤ (1/32) * ∫ ‖D * E0‖_F²`
      have hP2 : ∑ i, ∑ j, ((B_proj * sfMean X2) i j) ^ 2 ≤
          (1 / 32) * ∫ x, ∑ i, ∑ j, ((D x * E0 x) i j) ^ 2 ∂μ := by
        have hDE0_sq_int : ∀ i j, Integrable (fun x => ((D x * E0 x) i j) ^ 2) μ := fun i j => by
          have heq : (fun x => ((D x * E0 x) i j) ^ 2) = fun x => (D x i j) ^ 2 * (if (x j) ^ 2 / 2 ≤ 16 then 1 else 0) := by
            ext x; simp only [E0, Matrix.mul_diagonal, mul_pow]; congr 1; split_ifs <;> norm_num
          rw [heq]
          exact (hD_int_sq i j).2.mono' (((hD_int_sq i j).2.aestronglyMeasurable).mul (hE0_meas j).aestronglyMeasurable)
            (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num))]
              split_ifs <;> [simp; simp [sq_nonneg]])
        have hcol_j : ∀ j : Fin n, ∑ i, ((B_proj * sfMean X2) i j) ^ 2 ≤
            (1 / 32) * ∫ x, ∑ i, ((D x * E0 x) i j) ^ 2 ∂μ := fun j => by
          let v : Vec n := fun i => (B_proj * sfMean X2) i j
          let w : Vec n := fun k => ∑ i, B_proj i k * v i
          have hsymB : ∀ i k, B_proj i k = B_proj k i := fun i k => by
            have h := congrFun (congrFun hA_herm.eq i) k
            simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at h
            simp [B_proj, Matrix.one_apply, h, eq_comm]
          have hB_le_v : eucSqNorm w ≤ eucSqNorm v := by
            have hw_eq : ∀ k, w k = ∑ i, B_proj k i * v i := fun k => Finset.sum_congr rfl fun i _ => by rw [hsymB i k]
            have hM : eucSqNorm v = eucSqNorm w + ∑ k, (∑ i, A k i * v i) ^ 2 := by
              let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => if b = j then v a else 0
              have hsp := sf_proj_frob_split A M hA_herm hA_sq
              have h1 : ∑ a, ∑ b, (M a b) ^ 2 = eucSqNorm v := by
                unfold eucSqNorm; refine Finset.sum_congr rfl fun a _ => ?_
                simp [M, ite_pow, zero_pow (by decide : 2 ≠ 0)]
              have h2 : ∑ a, ∑ b, ((B_proj * M) a b) ^ 2 = eucSqNorm w := by
                unfold eucSqNorm; refine Finset.sum_congr rfl fun a _ => ?_
                have hb : ∀ b, (B_proj * M) a b = if b = j then w a else 0 := fun b => by
                  rw [Matrix.mul_apply]; split_ifs with hbj
                  · subst hbj; rw [hw_eq a]; exact Finset.sum_congr rfl fun i _ => by simp [M]
                  · exact Finset.sum_eq_zero fun i _ => by simp [M, hbj]
                simp only [hb, ite_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              have h3 : ∑ a, ∑ b, ((A * M) a b) ^ 2 = ∑ k, (∑ i, A k i * v i) ^ 2 := by
                refine Finset.sum_congr rfl fun a _ => ?_
                have hb : ∀ b, (A * M) a b = if b = j then ∑ i, A a i * v i else 0 := fun b => by
                  rw [Matrix.mul_apply]; split_ifs with hbj
                  · subst hbj; exact Finset.sum_congr rfl fun i _ => by simp [M]
                  · exact Finset.sum_eq_zero fun i _ => by simp [M, hbj]
                simp only [hb, ite_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              dsimp only [B_proj] at h2 ⊢; linarith
            linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg (∑ i, A k i * v i)]
          have hw_MF : (∫ x, ∑ k, (∑ l, F0 x k l * w l) ^ 2 ∂μ) ≤ (1 / 32) * eucSqNorm v := by
            have hF0w_eq : ∀ x, ∑ k, (∑ l, F0 x k l * w l) ^ 2 = ∑ a, ∑ b, w a * F0sq x a b * w b := fun x => by
              rw [← hF0_sq x]
              exact sf_herm_sq_quad (F0 x) (symMatFun_isHermitian (S x) (hS x) f0) w
            simp_rw [hF0w_eq]
            rw [(sf_double_integral (μ := μ) (fun a b x => w a * F0sq x a b * w b)
              (fun a b => ((hF0sq_int a b).const_mul (w a * w b)).congr (ae_of_all _ fun x => by ring))).2]
            have hMF_eq : ∑ a, ∑ b, ∫ x, w a * F0sq x a b * w b ∂μ = ∑ a, ∑ b, w a * MF a b * w b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                have hrew : (fun x => w a * F0sq x a b * w b) = fun x => (w a * w b) * F0sq x a b := by ext x; ring
                rw [hrew, integral_const_mul]; dsimp only [MF, sfMean, Matrix.of_apply]; ring
            rw [hMF_eq]
            -- On the range of `B_proj = 1 - A`, all eigenvalues of `MF` are `≤ 1/32`!
            have hBMFB : B_proj * MF * B_proj = symMatFun MF hMF_herm (fun t => if 1 / 32 < t then 0 else t) := by
              have h1B : B_proj = symMatFun MF hMF_herm (fun t => 1 - aInd t) := by
                have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = symMatFun MF hMF_herm (fun _ => 1) := by
                  rw [sf_sym_const, one_smul]
                dsimp only [B_proj, A]; conv_lhs => rw [h1]
                exact sf_sym_sub MF hMF_herm (fun _ => 1) aInd
              calc B_proj * MF * B_proj
                  = symMatFun MF hMF_herm (fun t => 1 - aInd t) * symMatFun MF hMF_herm id *
                      symMatFun MF hMF_herm (fun t => 1 - aInd t) := by rw [← h1B, sf_symMatFun_id]
                _ = symMatFun MF hMF_herm (fun t => if 1 / 32 < t then 0 else t) := by
                      rw [sf_symMatFun_mul_eq, sf_symMatFun_mul_eq]
                      congr 1; ext t; dsimp [aInd]; split_ifs <;> norm_num
            have hquad_B : ∑ a, ∑ b, w a * MF a b * w b = ∑ a, ∑ b, v a * (B_proj * MF * B_proj) a b * v b := by
              have hstep1 : ∑ a, ∑ b, w a * MF a b * w b =
                  ∑ a, ∑ b, ∑ i, ∑ k, v i * (B_proj i a * MF a b * B_proj b k) * v k :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                  dsimp only [w]
                  rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun k _ => by rw [hsymB b k]; ring
              have hstep2 : ∑ i, ∑ k, v i * (B_proj * MF * B_proj) i k * v k =
                  ∑ i, ∑ k, ∑ b, ∑ a, v i * (B_proj i a * MF a b * B_proj b k) * v k :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
                  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
              rw [hstep1, hstep2]
              calc ∑ a, ∑ b, ∑ i, ∑ k, v i * (B_proj i a * MF a b * B_proj b k) * v k
                  = ∑ a, ∑ i, ∑ b, ∑ k, v i * (B_proj i a * MF a b * B_proj b k) * v k :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ i, ∑ a, ∑ b, ∑ k, v i * (B_proj i a * MF a b * B_proj b k) * v k := Finset.sum_comm
                _ = ∑ i, ∑ a, ∑ k, ∑ b, v i * (B_proj i a * MF a b * B_proj b k) * v k :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ i, ∑ k, ∑ a, ∑ b, v i * (B_proj i a * MF a b * B_proj b k) * v k :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ i, ∑ k, ∑ b, ∑ a, v i * (B_proj i a * MF a b * B_proj b k) * v k :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            rw [hquad_B, hBMFB]
            have hdiag_le : ∑ a, ∑ b, v a * symMatFun MF hMF_herm (fun t => if 1 / 32 < t then 0 else t) a b * v b ≤
                (1 / 32) * eucSqNorm v := by
              let U_M := hMF_herm.eigenvectorUnitary.val
              have hq : ∑ a, ∑ b, v a * symMatFun MF hMF_herm (fun t => if 1 / 32 < t then 0 else t) a b * v b =
                  ∑ r, (∑ a, U_M a r * v a) ^ 2 * (if 1 / 32 < hMF_herm.eigenvalues r then 0 else hMF_herm.eigenvalues r) :=
                sf_sym_quad_form MF hMF_herm (fun t => if 1 / 32 < t then 0 else t) v
              have hnorm : ∑ r, (∑ a, U_M a r * v a) ^ 2 = eucSqNorm v :=
                sf_unitary_norm_sq hMF_herm v
              rw [hq, ← hnorm, Finset.mul_sum]
              refine Finset.sum_le_sum fun r _ => ?_
              rw [mul_comm (1 / 32 : ℝ)]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              split_ifs with h <;> linarith
            exact hdiag_le
          have hv_eq_int : eucSqNorm v = ∫ x, ∑ k, (∑ l, F0 x k l * w l) * (D x * E0 x) k j ∂μ := by
            unfold eucSqNorm
            have h1 : ∀ i, v i * v i = ∫ x, ∑ k, v i * (B_proj i k * X2 x k j) ∂μ := fun i => by
              have hvi : v i = ∑ k, B_proj i k * ∫ x, X2 x k j ∂μ := by
                dsimp only [v, sfMean]; rw [Matrix.mul_apply]; simp only [Matrix.of_apply]; rfl
              calc v i * v i = v i * ∑ k, B_proj i k * ∫ x, X2 x k j ∂μ := by rw [← hvi]
                _ = ∑ k, ∫ x, v i * (B_proj i k * X2 x k j) ∂μ := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
                    rw [← mul_assoc, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x => by ring)
                _ = ∫ x, ∑ k, v i * (B_proj i k * X2 x k j) ∂μ :=
                    (integral_finsetSum _ fun k _ => ((hX2_int k j).const_mul (v i * B_proj i k)).congr (ae_of_all _ fun x => by ring)).symm
            calc ∑ i, (v i) ^ 2 = ∑ i, ∫ x, ∑ k, v i * (B_proj i k * X2 x k j) ∂μ :=
                  Finset.sum_congr rfl fun i _ => by rw [sq, h1 i]
              _ = ∫ x, ∑ i, ∑ k, v i * (B_proj i k * X2 x k j) ∂μ :=
                  (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
                    ((hX2_int k j).const_mul (v i * B_proj i k)).congr (ae_of_all _ fun x => by ring)).symm
              _ = ∫ x, ∑ k, (∑ l, F0 x k l * w l) * (D x * E0 x) k j ∂μ := by
                  refine integral_congr_ae (ae_of_all _ fun x => ?_)
                  have hsymF := (symMatFun_isHermitian (S x) (hS x) f0).eq
                  have hX2_eq : ∀ k, X2 x k j = ∑ l, F0 x k l * (D x * E0 x) l j := fun k => by
                    dsimp only [X2]; rw [Matrix.mul_assoc, Matrix.mul_apply]
                  simp_rw [hX2_eq, Finset.mul_sum]
                  calc ∑ i, ∑ k, ∑ l, v i * (B_proj i k * (F0 x k l * (D x * E0 x) l j))
                      = ∑ i, ∑ l, ∑ k, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ l, ∑ i, ∑ k, _ := Finset.sum_comm
                    _ = ∑ l, (∑ k, F0 x l k * w k) * (D x * E0 x) l j := Finset.sum_congr rfl fun l _ => by
                        dsimp only [w]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
                        have hkl := congrFun (congrFun hsymF k) l
                        simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at hkl
                        change F0 x l k = F0 x k l at hkl
                        rw [hkl]; ring
          have hF0w_int : Integrable (fun x => ∑ k, (∑ l, F0 x k l * w l) ^ 2) μ := by
            have hrew : ∀ x, ∑ k, (∑ l, F0 x k l * w l) ^ 2 = ∑ a, ∑ b, w a * F0sq x a b * w b := fun x => by
              rw [← hF0_sq x]
              exact sf_herm_sq_quad (F0 x) (symMatFun_isHermitian (S x) (hS x) f0) w
            simp_rw [hrew]
            exact (sf_double_integral (μ := μ) (fun a b x => w a * F0sq x a b * w b)
              (fun a b => ((hF0sq_int a b).const_mul (w a * w b)).congr (ae_of_all _ fun x => by ring))).1
          have hDE0_col_int : Integrable (fun x => ∑ k, ((D x * E0 x) k j) ^ 2) μ :=
            integrable_finsetSum _ fun k _ => hDE0_sq_int k j
          have hprod_pt : ∀ x, ∑ k, (∑ l, F0 x k l * w l) * (D x * E0 x) k j ≤
              Real.sqrt (∑ k, (∑ l, F0 x k l * w l) ^ 2) * Real.sqrt (∑ k, ((D x * E0 x) k j) ^ 2) := fun x => by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
              (f := fun k => ∑ l, F0 x k l * w l) (g := fun k => (D x * E0 x) k j)
            apply sf_sq_bound (by positivity)
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            exact hcs
          have hrt_int : Integrable (fun x => Real.sqrt (∑ k, (∑ l, F0 x k l * w l) ^ 2) * Real.sqrt (∑ k, ((D x * E0 x) k j) ^ 2)) μ :=
            (hF0w_int.add hDE0_col_int).mono'
              ((Real.continuous_sqrt.comp_aestronglyMeasurable hF0w_int.aestronglyMeasurable).mul
                (Real.continuous_sqrt.comp_aestronglyMeasurable hDE0_col_int.aestronglyMeasurable)) (ae_of_all _ fun x => by
                rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]; dsimp only [Pi.add_apply]
                have h1 : 0 ≤ ∑ k, (∑ l, F0 x k l * w l) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                have h2 : 0 ≤ ∑ k, ((D x * E0 x) k j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                nlinarith [sq_nonneg (Real.sqrt (∑ k, (∑ l, F0 x k l * w l) ^ 2) - Real.sqrt (∑ k, ((D x * E0 x) k j) ^ 2)),
                  Real.sq_sqrt h1, Real.sq_sqrt h2])
          have hinner_int : Integrable (fun x => ∑ k, (∑ l, F0 x k l * w l) * (D x * E0 x) k j) μ := by
            have heq : (fun x => ∑ k, (∑ l, F0 x k l * w l) * (D x * E0 x) k j) =
                fun x => ∑ i, ∑ k, v i * (B_proj i k * X2 x k j) := funext fun x => by
              have hsymF := (symMatFun_isHermitian (S x) (hS x) f0).eq
              have hX2_eq : ∀ k, X2 x k j = ∑ l, F0 x k l * (D x * E0 x) l j := fun k => by
                dsimp only [X2]; rw [Matrix.mul_assoc, Matrix.mul_apply]
              symm; simp_rw [hX2_eq, Finset.mul_sum]
              calc ∑ i, ∑ k, ∑ l, v i * (B_proj i k * (F0 x k l * (D x * E0 x) l j))
                  = ∑ i, ∑ l, ∑ k, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ l, ∑ i, ∑ k, _ := Finset.sum_comm
                _ = ∑ l, (∑ k, F0 x l k * w k) * (D x * E0 x) l j := Finset.sum_congr rfl fun l _ => by
                    dsimp only [w]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
                    have hkl := congrFun (congrFun hsymF k) l
                    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at hkl
                    change F0 x l k = F0 x k l at hkl
                    rw [hkl]; ring
            rw [heq]; exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
              ((hX2_int k j).const_mul (v i * B_proj i k)).congr (ae_of_all _ fun x => by ring)
          have hstep1 : eucSqNorm v ≤ Real.sqrt ((1 / 32) * eucSqNorm v) * Real.sqrt (∫ x, ∑ k, ((D x * E0 x) k j) ^ 2 ∂μ) := by
            calc eucSqNorm v = ∫ x, ∑ k, (∑ l, F0 x k l * w l) * (D x * E0 x) k j ∂μ := hv_eq_int
              _ ≤ ∫ x, Real.sqrt (∑ k, (∑ l, F0 x k l * w l) ^ 2) * Real.sqrt (∑ k, ((D x * E0 x) k j) ^ 2) ∂μ :=
                  integral_mono hinner_int hrt_int hprod_pt
              _ ≤ Real.sqrt (∫ x, ∑ k, (∑ l, F0 x k l * w l) ^ 2 ∂μ) * Real.sqrt (∫ x, ∑ k, ((D x * E0 x) k j) ^ 2 ∂μ) :=
                  sf_cs_integral (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hF0w_int hDE0_col_int hrt_int
              _ ≤ Real.sqrt ((1 / 32) * eucSqNorm v) * Real.sqrt (∫ x, ∑ k, ((D x * E0 x) k j) ^ 2 ∂μ) :=
                  mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hw_MF) (Real.sqrt_nonneg _)
          have hv_sq := pow_le_pow_left₀ (eucSqNorm_nonneg v) hstep1 2
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (eucSqNorm_nonneg v)),
            Real.sq_sqrt (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hv_sq
          change eucSqNorm v ≤ (1 / 32) * ∫ x, ∑ k, ((D x * E0 x) k j) ^ 2 ∂μ
          by_cases hv0 : eucSqNorm v = 0
          · rw [hv0]; exact mul_nonneg (by norm_num) (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          · have hvp : 0 < eucSqNorm v := lt_of_le_of_ne (eucSqNorm_nonneg v) (Ne.symm hv0)
            nlinarith
        calc ∑ i, ∑ j, ((B_proj * sfMean X2) i j) ^ 2
            = ∑ j, ∑ i, ((B_proj * sfMean X2) i j) ^ 2 := Finset.sum_comm
          _ ≤ ∑ j, (1 / 32) * ∫ x, ∑ i, ((D x * E0 x) i j) ^ 2 ∂μ := Finset.sum_le_sum fun j _ => hcol_j j
          _ = (1 / 32) * ∑ j, ∫ x, ∑ i, ((D x * E0 x) i j) ^ 2 ∂μ := (Finset.mul_sum _ _ _).symm
          _ = (1 / 32) * ∫ x, ∑ i, ∑ j, ((D x * E0 x) i j) ^ 2 ∂μ := by
              congr 1
              rw [← integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hDE0_sq_int i j]
              exact integral_congr_ae (ae_of_all _ fun x => Finset.sum_comm)
      -- Third term: `‖B_proj * sfMean X3‖_F² ≤ (1/128) * ∫ ‖D * (1 - E0)‖_F²`
      have hP3 : ∑ i, ∑ j, ((B_proj * sfMean X3) i j) ^ 2 ≤
          (1 / 128) * ∫ x, ∑ i, ∑ j, (X3 x i j) ^ 2 ∂μ := by
        have hle_M3 : ∑ i, ∑ j, ((B_proj * sfMean X3) i j) ^ 2 ≤ ∑ i, ∑ j, (sfMean X3 i j) ^ 2 := by
          have h := sf_proj_frob_split A (sfMean X3) hA_herm hA_sq
          have hnn : 0 ≤ ∑ i, ∑ j, ((A * sfMean X3) i j) ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          dsimp only [B_proj]; linarith
        have hX3_sq_int : ∀ i j, Integrable (fun x => (X3 x i j) ^ 2) μ := fun i j => by
          have heq : (fun x => (X3 x i j) ^ 2) = fun x => (D x i j) ^ 2 * (if 16 < (x j) ^ 2 / 2 then 1 else 0) := by
            ext x; simp only [X3, E0, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_diagonal]
            by_cases h : (x j) ^ 2 / 2 ≤ 16
            · rw [if_pos h, if_neg (not_lt.mpr h)]; ring
            · rw [if_neg h, if_pos (lt_of_not_ge h)]; ring
          rw [heq]
          exact (hD_int_sq i j).2.mono' ((hD_int_sq i j).2.aestronglyMeasurable.mul
            (Measurable.ite (measurableSet_lt measurable_const (((measurable_pi_apply j).pow_const 2).div_const 2))
              measurable_const measurable_const).aestronglyMeasurable) (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num))]
            split_ifs <;> [simp; simp [sq_nonneg]])
        have hentry : ∀ i j, (sfMean X3 i j) ^ 2 ≤ (1 / 128) * ∫ x, (X3 x i j) ^ 2 ∂μ := fun i j => by
          have hrew : ∀ x, |X3 x i j| = Real.sqrt ((X3 x i j) ^ 2) * Real.sqrt (if 16 < (x j) ^ 2 / 2 then (1 : ℝ) else 0) := fun x => by
            rw [Real.sqrt_sq_eq_abs]; simp only [X3, E0, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_diagonal]
            by_cases h : (x j) ^ 2 / 2 ≤ 16
            · rw [if_pos h, if_neg (not_lt.mpr h)]; simp
            · rw [if_neg h, if_pos (lt_of_not_ge h)]; simp
          have hcs := sf_cs_integral (fun _ => sq_nonneg _) (fun x => by split_ifs <;> norm_num)
            (hX3_sq_int i j) (sf_gauss_tail_16 j).1
            ((hX3_int i j).abs.congr (ae_of_all _ fun x => hrew x))
          have habs : |sfMean X3 i j| ≤ ∫ x, |X3 x i j| ∂μ := by
            dsimp only [sfMean, Matrix.of_apply]
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun x => X3 x i j) (μ := μ)
          have h1 : |sfMean X3 i j| ≤ Real.sqrt (∫ x, (X3 x i j) ^ 2 ∂μ) * Real.sqrt (1 / 128) := by
            calc |sfMean X3 i j| ≤ ∫ x, |X3 x i j| ∂μ := habs
              _ = ∫ x, Real.sqrt ((X3 x i j) ^ 2) * Real.sqrt (if 16 < (x j) ^ 2 / 2 then (1 : ℝ) else 0) ∂μ :=
                  integral_congr_ae (ae_of_all _ fun x => hrew x)
              _ ≤ Real.sqrt (∫ x, (X3 x i j) ^ 2 ∂μ) * Real.sqrt (∫ x, (if 16 < (x j) ^ 2 / 2 then (1 : ℝ) else 0) ∂μ) := hcs
              _ ≤ Real.sqrt (∫ x, (X3 x i j) ^ 2 ∂μ) * Real.sqrt (1 / 128) :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sf_gauss_tail_16 j).2) (Real.sqrt_nonneg _)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), Real.sq_sqrt (by norm_num)] at hsq
          linarith
        calc ∑ i, ∑ j, ((B_proj * sfMean X3) i j) ^ 2
            ≤ ∑ i, ∑ j, (sfMean X3 i j) ^ 2 := hle_M3
          _ ≤ ∑ i, ∑ j, (1 / 128) * ∫ x, (X3 x i j) ^ 2 ∂μ :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
          _ = (1 / 128) * ∑ i, ∑ j, ∫ x, (X3 x i j) ^ 2 ∂μ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          _ = (1 / 128) * ∫ x, ∑ i, ∑ j, (X3 x i j) ^ 2 ∂μ := by
              rw [(sf_double_integral (μ := μ) (fun i j x => (X3 x i j) ^ 2) hX3_sq_int).2]
      have hDE0_sum : (∫ x, ∑ i, ∑ j, ((D x * E0 x) i j) ^ 2 ∂μ) + (∫ x, ∑ i, ∑ j, (X3 x i j) ^ 2 ∂μ) =
          ∫ x, ∑ i, ∑ j, (D x i j) ^ 2 ∂μ := by
        have h1 : Integrable (fun x => ∑ i, ∑ j, ((D x * E0 x) i j) ^ 2) μ := by
          refine (sf_double_integral (μ := μ) (fun i j x => ((D x * E0 x) i j) ^ 2) fun i j => ?_).1
          have heq : (fun x => ((D x * E0 x) i j) ^ 2) = fun x => (D x i j) ^ 2 * (if (x j) ^ 2 / 2 ≤ 16 then 1 else 0) := by
            ext x; simp only [E0, Matrix.mul_diagonal, mul_pow]; congr 1; split_ifs <;> norm_num
          rw [heq]
          exact (hD_int_sq i j).2.mono' ((hD_int_sq i j).2.aestronglyMeasurable.mul (hE0_meas j).aestronglyMeasurable)
            (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num))]
              split_ifs <;> [simp; simp [sq_nonneg]])
        have h2 : Integrable (fun x => ∑ i, ∑ j, (X3 x i j) ^ 2) μ := by
          refine (sf_double_integral (μ := μ) (fun i j x => (X3 x i j) ^ 2) fun i j => ?_).1
          have heq : (fun x => (X3 x i j) ^ 2) = fun x => (D x i j) ^ 2 * (if 16 < (x j) ^ 2 / 2 then 1 else 0) := by
            ext x; simp only [X3, E0, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_diagonal]
            by_cases h : (x j) ^ 2 / 2 ≤ 16
            · rw [if_pos h, if_neg (not_lt.mpr h)]; ring
            · rw [if_neg h, if_pos (lt_of_not_ge h)]; ring
          rw [heq]
          exact (hD_int_sq i j).2.mono' ((hD_int_sq i j).2.aestronglyMeasurable.mul
            (Measurable.ite (measurableSet_lt measurable_const (((measurable_pi_apply j).pow_const 2).div_const 2))
              measurable_const measurable_const).aestronglyMeasurable) (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num))]
            split_ifs <;> [simp; simp [sq_nonneg]])
        rw [← integral_add h1 h2]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [X3, E0, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_diagonal]
        split_ifs <;> ring
      have hnn_E0 : 0 ≤ ∫ x, ∑ i, ∑ j, ((D x * E0 x) i j) ^ 2 ∂μ :=
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn_X3 : 0 ≤ ∫ x, ∑ i, ∑ j, (X3 x i j) ^ 2 ∂μ :=
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc ∑ i, ∑ j, ((B_proj * ED) i j) ^ 2
          ≤ 3 * (∑ i, ∑ j, ((B_proj * sfMean X1) i j) ^ 2) +
            3 * (∑ i, ∑ j, ((B_proj * sfMean X2) i j) ^ 2) +
            3 * (∑ i, ∑ j, ((B_proj * sfMean X3) i j) ^ 2) := h3split
        _ ≤ 3 * (Real.exp (2 * (N + 1)) * ∫ x, ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ) +
            3 * ((1 / 32) * ∫ x, ∑ i, ∑ j, ((D x * E0 x) i j) ^ 2 ∂μ) +
            3 * ((1 / 128) * ∫ x, ∑ i, ∑ j, (X3 x i j) ^ 2 ∂μ) := by
              have h1 := mul_le_mul_of_nonneg_left hP1 (by norm_num : (0 : ℝ) ≤ 3)
              have h2 := mul_le_mul_of_nonneg_left hP2 (by norm_num : (0 : ℝ) ≤ 3)
              have h3 := mul_le_mul_of_nonneg_left hP3 (by norm_num : (0 : ℝ) ≤ 3)
              exact add_le_add (add_le_add h1 h2) h3
        _ ≤ (1 / 8) * ((∫ x, ∑ i, ∑ j, ((D x * E0 x) i j) ^ 2 ∂μ) + (∫ x, ∑ i, ∑ j, (X3 x i j) ^ 2 ∂μ)) +
            3 * Real.exp (2 * (N + 1)) * ∫ x, ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ := by
              nlinarith
        _ = (1 / 8) * (∫ x, ∑ i, ∑ j, (D x i j) ^ 2 ∂μ) +
            3 * Real.exp (2 * (N + 1)) * ∫ x, ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ := by
              rw [hDE0_sum]
    -- Part (ii): On-`A` bound `∑ i, ∑ j, ((A * ED) i j)^2 ≤ 752 * A.trace + 32 * (∑ i ∈ I_top, λ_i) + 128 * (n * κ)`
    have hon_A : ∑ i : Fin n, ∑ j : Fin n, ((A * ED) i j) ^ 2 ≤
        752 * A.trace + 32 * (∑ i ∈ I_top, hES_herm.eigenvalues i) +
          128 * (∫ x, ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ) := by
      have hAD_eq : A * ED = sfMean (fun x => A * D x) := by
        ext i j; simp only [ED, sfMean, Matrix.of_apply, Matrix.mul_apply]
        calc ∑ k, A i k * ∫ x, D x k j ∂μ
            = ∑ k, ∫ x, A i k * D x k j ∂μ := Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
          _ = ∫ x, ∑ k, A i k * D x k j ∂μ :=
              (integral_finsetSum _ fun k _ => (hD_int_sq k j).1.const_mul (A i k)).symm
      have hAD_int : ∀ i j, Integrable (fun x => (A * D x) i j) μ ∧ Integrable (fun x => ((A * D x) i j) ^ 2) μ := fun i j => by
        have h1 : Integrable (fun x => (A * D x) i j) μ := by
          simp_rw [Matrix.mul_apply]
          exact integrable_finsetSum _ fun k _ => (hD_int_sq k j).1.const_mul (A i k)
        have h2 : Integrable (fun x => ((A * D x) i j) ^ 2) μ := by
          have hdom : Integrable (fun x => (∑ k, (A i k) ^ 2) * ∑ k, (D x k j) ^ 2) μ :=
            (integrable_finsetSum _ fun k _ => (hD_int_sq k j).2).const_mul _
          refine hdom.mono' (h1.aestronglyMeasurable.pow 2) (ae_of_all _ fun x => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), Matrix.mul_apply]
          exact Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := fun k => A i k) (g := fun k => D x k j)
        exact ⟨h1, h2⟩
      have hjens : ∑ i, ∑ j, ((A * ED) i j) ^ 2 ≤ ∫ x, ∑ i, ∑ j, ((A * D x) i j) ^ 2 ∂μ := by
        rw [hAD_eq]
        calc ∑ i, ∑ j, (sfMean (fun x => A * D x) i j) ^ 2
            ≤ ∑ i, ∑ j, ∫ x, ((A * D x) i j) ^ 2 ∂μ :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sf_jensen_sq (hAD_int i j).1 (hAD_int i j).2
          _ = ∫ x, ∑ i, ∑ j, ((A * D x) i j) ^ 2 ∂μ :=
              ((sf_double_integral (μ := μ) (fun i j x => ((A * D x) i j) ^ 2) (fun i j => (hAD_int i j).2)).2).symm
      have hpt_AD : ∀ x, ∑ i, ∑ j, ((A * D x) i j) ^ 2 ≤
          2 * (∑ i, ∑ j, ((A * symMatFun (S x) (hS x) PFun) i j) ^ 2) +
          2 * (∑ i, ∑ j, ((A * Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2))) i j) ^ 2) := fun x => by
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
        have hsub : (A * D x) i j = (A * symMatFun (S x) (hS x) PFun) i j -
            (A * Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2))) i j := by
          dsimp only [D, sfD]; rw [Matrix.mul_sub]; rfl
        rw [hsub]; nlinarith [sq_nonneg ((A * symMatFun (S x) (hS x) PFun) i j +
          (A * Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2))) i j)]
      -- Bound `‖A * P(Q)‖_F²`
      have hAPQ_eq : ∀ x : Vec n, ∑ i, ∑ j, ((A * Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2))) i j) ^ 2 =
          ∑ j, A j j * (PFun ((x j) ^ 2 / 2)) ^ 2 := fun x => by
        have hsymA : Matrix.transpose A = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA_herm.eq
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [Matrix.mul_diagonal, mul_pow, ← Finset.sum_mul]
        congr 1
        have hAjj : ∑ i, (A i j) ^ 2 = A j j := by
          conv_rhs => rw [← hA_sq]
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hji := congrFun (congrFun hsymA j) i; simp only [Matrix.transpose_apply] at hji; rw [sq, hji]
        exact hAjj
      have hAPQ_int : Integrable (fun x => ∑ i, ∑ j, ((A * Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2))) i j) ^ 2) μ ∧
          (∫ x, ∑ i, ∑ j, ((A * Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2))) i j) ^ 2 ∂μ) ≤ 88 * A.trace := by
        simp_rw [hAPQ_eq]
        have hPj : ∀ j : Fin n, Integrable (fun x : Vec n => (PFun ((x j) ^ 2 / 2)) ^ 2) μ ∧
            (∫ x : Vec n, (PFun ((x j) ^ 2 / 2)) ^ 2 ∂μ) ≤ 88 := fun j => by
          have h2 : Integrable (fun x : Vec n => (x j) ^ 2) μ := by simpa [sq_abs] using sf_gauss_pow_int j 2
          have hpt : ∀ x : Vec n, (PFun ((x j) ^ 2 / 2)) ^ 2 ≤ 80 + 8 * (x j) ^ 2 := fun x => by
            have hg := sf_P_growth ((x j) ^ 2 / 2)
            rw [max_eq_left (by positivity : (0 : ℝ) ≤ (x j) ^ 2 / 2)] at hg
            have hj2 : jFun ((x j) ^ 2 / 2) ^ 2 ≤ 4 := by
              have h1 := (sf_j_antitone (by positivity : (0 : ℝ) ≤ (x j) ^ 2 / 2)).trans (by simpa [jFun] using sf_c0_le_two)
              nlinarith [sf_j_pos ((x j) ^ 2 / 2)]
            linarith
          have hint : Integrable (fun x : Vec n => (PFun ((x j) ^ 2 / 2)) ^ 2) μ :=
            ((integrable_const (80 : ℝ)).add (h2.const_mul 8)).mono'
              ((sf_p_diff.continuous.comp (((continuous_apply j).pow 2).div_const 2)).pow 2).aestronglyMeasurable
              (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x)
          refine ⟨hint, ?_⟩
          have hm := integral_mono hint ((integrable_const (80 : ℝ)).add (h2.const_mul 8)) hpt
          dsimp only [Pi.add_apply] at hm
          rw [integral_add (integrable_const _) (h2.const_mul 8), integral_const, probReal_univ, one_smul,
            integral_const_mul, (sf_gauss_coord_moments hGauss j).1] at hm
          linarith
        have hsum := sf_sum_integral (μ := μ) (fun j x => A j j * (PFun ((x j) ^ 2 / 2)) ^ 2)
          (fun j => (hPj j).1.const_mul (A j j))
        refine ⟨hsum.1, ?_⟩
        rw [hsum.2]
        simp_rw [integral_const_mul]
        have hAnn : ∀ j, 0 ≤ A j j := fun j => by
          have hsymA : Matrix.transpose A = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA_herm.eq
          have : A j j = ∑ i, (A i j) ^ 2 := by
            conv_lhs => rw [← hA_sq]
            rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ => ?_
            have hji := congrFun (congrFun hsymA j) i; simp only [Matrix.transpose_apply] at hji; rw [sq, hji]
          rw [this]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc ∑ j, A j j * ∫ x, (PFun ((x j) ^ 2 / 2)) ^ 2 ∂μ
            ≤ ∑ j, A j j * 88 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hPj j).2 (hAnn j)
          _ = 88 * A.trace := by rw [← Finset.sum_mul, mul_comm]; rfl
      -- Bound `‖A * P(S)‖_F² ≤ 32 * tr(A) + 16 * tr(A * S) + 32 * ‖A * J‖_F²`
      have hAPS_pt : ∀ x, ∑ i, ∑ j, ((A * symMatFun (S x) (hS x) PFun) i j) ^ 2 ≤
          32 * A.trace + 16 * (A * S x).trace + 32 * (∑ i, ∑ j, ((A * J x) i j) ^ 2) := fun x => by
        have hsymA : Matrix.transpose A = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA_herm.eq
        have hsymPS : Matrix.transpose (symMatFun (S x) (hS x) PFun) = symMatFun (S x) (hS x) PFun := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (symMatFun_isHermitian (S x) (hS x) PFun).eq
        have hsymJ : Matrix.transpose (J x) = J x := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hJ x).eq
        have hfrob_A : ∀ M : Matrix (Fin n) (Fin n) ℝ, Matrix.transpose M = M →
            ∑ i, ∑ j, ((A * M) i j) ^ 2 = (A * (M * M)).trace := fun M hM => by
          have h1 : ∑ i, ∑ j, ((A * M) i j) ^ 2 = (Matrix.transpose (A * M) * (A * M)).trace := by
            rw [Matrix.trace, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.diag_apply, Matrix.mul_apply]
            exact Finset.sum_congr rfl fun i _ => by simp [Matrix.transpose_apply, sq]
          rw [h1, Matrix.transpose_mul, hsymA, hM]
          calc (M * A * (A * M)).trace
              = (M * (A * A) * M).trace := by simp only [Matrix.mul_assoc]
            _ = (M * A * M).trace := by rw [hA_sq]
            _ = (A * M * M).trace := by rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
            _ = (A * (M * M)).trace := by simp only [Matrix.mul_assoc]
        have hJ_eq : J x = symMatFun (S x) (hS x) jFun := by
          rw [sf_S_eq_log hT jFun x]
          have hfn : ∀ r, jFun (Real.log c0Const - Real.log ((hJ x).eigenvalues r)) = (hJ x).eigenvalues r := fun r => by
            have hpos := hT.c_min_pos.trans_le (sf_jac_eig_bounds hT x r).1
            unfold jFun; rw [neg_sub, Real.exp_sub, Real.exp_log hpos, Real.exp_log sf_c0_pos]; field_simp [sf_c0_pos.ne']
          have h2 : symMatFun (J x) (hJ x) (fun y => jFun (Real.log c0Const - Real.log y)) = symMatFun (J x) (hJ x) id := by
            unfold symMatFun; congr 2; ext a b; simp only [Matrix.diagonal_apply, Function.comp_apply, id]
            split_ifs with h; subst h; exact hfn a; rfl
          rw [h2, sf_symMatFun_id]
        rw [hfrob_A _ hsymPS, hfrob_A _ hsymJ, sf_symMatFun_mul_eq]
        have hJ2 : J x * J x = symMatFun (S x) (hS x) (fun s => jFun s ^ 2) := by
          rw [hJ_eq, sf_symMatFun_mul_eq]; congr 1; ext s; ring
        rw [hJ2]
        have htr_sym : ∀ φ : ℝ → ℝ, (A * symMatFun (S x) (hS x) φ).trace =
            ∑ r, (Matrix.transpose (hS x).eigenvectorUnitary.val * A * (hS x).eigenvectorUnitary.val) r r *
              φ ((hS x).eigenvalues r) := fun φ => by
          unfold symMatFun
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc]
          calc (Matrix.transpose (hS x).eigenvectorUnitary.val * (A * ((hS x).eigenvectorUnitary.val *
                  Matrix.diagonal (φ ∘ (hS x).eigenvalues)))).trace
              = ((Matrix.transpose (hS x).eigenvectorUnitary.val * A * (hS x).eigenvectorUnitary.val) *
                  Matrix.diagonal (φ ∘ (hS x).eigenvalues)).trace := by simp only [Matrix.mul_assoc]
            _ = _ := by simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
        have htrA_diag : A.trace = ∑ r, (Matrix.transpose (hS x).eigenvectorUnitary.val * A * (hS x).eigenvectorUnitary.val) r r := by
          have h := htr_sym (fun _ => 1)
          have h1 : symMatFun (S x) (hS x) (fun _ => 1) = 1 := by rw [sf_sym_const, one_smul]
          rw [h1, Matrix.mul_one] at h; simpa using h
        have htrAS : (A * S x).trace = ∑ r, (Matrix.transpose (hS x).eigenvectorUnitary.val * A * (hS x).eigenvectorUnitary.val) r r *
            (hS x).eigenvalues r := by
          have h := htr_sym id; rw [sf_symMatFun_id] at h; exact h
        have ha_nn : ∀ r, 0 ≤ (Matrix.transpose (hS x).eigenvectorUnitary.val * A * (hS x).eigenvectorUnitary.val) r r := fun r => by
          rw [← hA_sq]
          have hrew : (Matrix.transpose (hS x).eigenvectorUnitary.val * (A * A) * (hS x).eigenvectorUnitary.val) r r =
              ∑ k, ((A * (hS x).eigenvectorUnitary.val) k r) ^ 2 := by
            have h1 : Matrix.transpose (hS x).eigenvectorUnitary.val * (A * A) * (hS x).eigenvectorUnitary.val =
                Matrix.transpose (A * (hS x).eigenvectorUnitary.val) * (A * (hS x).eigenvectorUnitary.val) := by
              rw [Matrix.transpose_mul, hsymA]; simp only [Matrix.mul_assoc]
            rw [h1, Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => by simp [Matrix.transpose_apply, sq]
          rw [hrew]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [htr_sym, htr_sym, htrA_diag, htrAS]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r _ => ?_
        have hscalar : (PFun ((hS x).eigenvalues r)) ^ 2 ≤
            32 + 16 * (hS x).eigenvalues r + 32 * (jFun ((hS x).eigenvalues r)) ^ 2 := by
          have hg := sf_P_growth ((hS x).eigenvalues r)
          have hmax_le : max ((hS x).eigenvalues r) 0 ≤ (hS x).eigenvalues r + 1 + (jFun ((hS x).eigenvalues r)) ^ 2 := by
            rcases le_total 0 ((hS x).eigenvalues r) with h0 | h0
            · rw [max_eq_left h0]; nlinarith [sq_nonneg (jFun ((hS x).eigenvalues r))]
            · rw [max_eq_right h0]
              have he1 : -(hS x).eigenvalues r ≤ Real.exp (-(hS x).eigenvalues r) := by
                linarith [Real.add_one_le_exp (-(hS x).eigenvalues r)]
              have he2 : Real.exp (-(hS x).eigenvalues r) ≤ 1 + (Real.exp (-(hS x).eigenvalues r)) ^ 2 := by
                nlinarith [sq_nonneg (Real.exp (-(hS x).eigenvalues r) - 1)]
              have hc2 : 1 ≤ c0Const ^ 2 := by
                unfold c0Const; rw [Real.sq_sqrt (by positivity)]; rw [one_le_div Real.pi_pos]; linarith [Real.pi_lt_four]
              have hj2 : (Real.exp (-(hS x).eigenvalues r)) ^ 2 ≤ (jFun ((hS x).eigenvalues r)) ^ 2 := by
                unfold jFun; rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg _) hc2
              linarith
          linarith
        have hmul := mul_le_mul_of_nonneg_left hscalar (ha_nn r)
        linarith
      -- Bound `‖A * J‖_F² ≤ 2 ‖J - J0‖_F² + 8 tr(A)`
      have hAJ_pt : ∀ x, ∑ i, ∑ j, ((A * J x) i j) ^ 2 ≤
          2 * (∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2) + 8 * A.trace := fun x => by
        have h1 : ∑ i, ∑ j, ((A * J x) i j) ^ 2 ≤
            2 * (∑ i, ∑ j, ((A * (J x - J0Mat n x)) i j) ^ 2) + 2 * (∑ i, ∑ j, ((A * J0Mat n x) i j) ^ 2) := by
          rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
          have hadd : (A * J x) i j = (A * (J x - J0Mat n x)) i j + (A * J0Mat n x) i j := by
            have hmat : A * J x = A * (J x - J0Mat n x) + A * J0Mat n x := by
              rw [← Matrix.mul_add, sub_add_cancel]
            rw [hmat, Matrix.add_apply]
          rw [hadd]; nlinarith [sq_nonneg ((A * (J x - J0Mat n x)) i j - (A * J0Mat n x) i j)]
        have h2 : ∑ i, ∑ j, ((A * (J x - J0Mat n x)) i j) ^ 2 ≤ ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 := by
          have h := sf_proj_frob_split A (J x - J0Mat n x) hA_herm hA_sq
          simp only [Matrix.sub_apply] at h
          have hnn : 0 ≤ ∑ i, ∑ j, (((1 - A) * (J x - J0Mat n x)) i j) ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith
        have h3 : ∑ i, ∑ j, ((A * J0Mat n x) i j) ^ 2 ≤ 4 * A.trace := by
          have hsymA : Matrix.transpose A = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA_herm.eq
          rw [Finset.sum_comm]
          have hcol : ∀ j, ∑ i, ((A * J0Mat n x) i j) ^ 2 = A j j * (jFun ((x j) ^ 2 / 2)) ^ 2 := fun j => by
            simp_rw [J0Mat, Matrix.mul_diagonal, mul_pow, ← Finset.sum_mul]
            congr 1; conv_rhs => rw [← hA_sq]
            rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ => ?_
            have hji := congrFun (congrFun hsymA j) i; simp only [Matrix.transpose_apply] at hji; rw [sq, hji]
          simp_rw [hcol]
          have hAnn : ∀ j, 0 ≤ A j j := fun j => by
            have : A j j = ∑ i, (A i j) ^ 2 := by
              conv_lhs => rw [← hA_sq]
              rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ => ?_
              have hji := congrFun (congrFun hsymA j) i; simp only [Matrix.transpose_apply] at hji; rw [sq, hji]
            rw [this]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
          calc ∑ j, A j j * (jFun ((x j) ^ 2 / 2)) ^ 2
              ≤ ∑ j, A j j * 4 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
                have h1 := (sf_j_antitone (by positivity : (0 : ℝ) ≤ (x j) ^ 2 / 2)).trans (by simpa [jFun] using sf_c0_le_two)
                nlinarith [sf_j_pos ((x j) ^ 2 / 2)]) (hAnn j)
            _ = 4 * A.trace := by rw [← Finset.sum_mul, mul_comm]; rfl
        linarith
      -- Integrate `hpt_AD` + `hAPS_pt` + `hAJ_pt`
      have hJdiff_int : Integrable (fun x => ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2) μ := by
        refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
        have hJ_cont : Continuous (fun x => J x i j - J0Mat n x i j) := by
          have hJ0c : Continuous (fun x : Vec n => J0Mat n x i j) := by
            by_cases h : i = j
            · subst h; simp only [J0Mat, Matrix.diagonal_apply_eq, jFun]; fun_prop
            · simp [J0Mat, h]; exact continuous_const
          exact (sf_jac_cont hT i j).sub hJ0c
        obtain ⟨M, _, hM⟩ := sf_S_entry_bounded hT jFun (by unfold jFun; fun_prop)
        refine (integrable_const ((M + 2) ^ 2)).mono' (hJ_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have h1 : |J x i j| ≤ M := by
          have hJ_eq : J x = symMatFun (S x) (hS x) jFun := by
            rw [sf_S_eq_log hT jFun x]
            have hfn : ∀ r, jFun (Real.log c0Const - Real.log ((hJ x).eigenvalues r)) = (hJ x).eigenvalues r := fun r => by
              have hpos := hT.c_min_pos.trans_le (sf_jac_eig_bounds hT x r).1
              unfold jFun; rw [neg_sub, Real.exp_sub, Real.exp_log hpos, Real.exp_log sf_c0_pos]; field_simp [sf_c0_pos.ne']
            have h2 : symMatFun (J x) (hJ x) (fun y => jFun (Real.log c0Const - Real.log y)) = symMatFun (J x) (hJ x) id := by
              unfold symMatFun; congr 2; ext a b; simp only [Matrix.diagonal_apply, Function.comp_apply, id]
              split_ifs with h; subst h; exact hfn a; rfl
            rw [h2, sf_symMatFun_id]
          rw [hJ_eq]; exact hM x i j
        have h2 : |J0Mat n x i j| ≤ 2 := by
          by_cases h : i = j
          · subst h; simp only [J0Mat, Matrix.diagonal_apply_eq, abs_of_pos (sf_j_pos _)]
            exact (sf_j_antitone (by positivity : (0 : ℝ) ≤ (x i) ^ 2 / 2)).trans (by simpa [jFun] using sf_c0_le_two)
          · simp [J0Mat, h]
        linarith [abs_sub (J x i j) (J0Mat n x i j)]
      have hAS_int : Integrable (fun x => (A * S x).trace) μ ∧ (∫ x, (A * S x).trace ∂μ) = (A * ES).trace := by
        have hS_i : ∀ k l, Integrable (fun x => S x k l) μ := fun k l =>
          (sf_S_entry_integrable hT id continuous_id k l).congr (ae_of_all _ fun x => by dsimp only; rw [sf_symMatFun_id])
        have htr : ∀ x, (A * S x).trace = ∑ i, ∑ k, A i k * S x k i := fun x => by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        simp_rw [htr]
        have hd := sf_double_integral (μ := μ) (fun i k x => A i k * S x k i) (fun i k => (hS_i k i).const_mul (A i k))
        refine ⟨hd.1, hd.2.trans ?_⟩
        simp_rw [integral_const_mul]; rfl
      have hcomb_pt : ∀ x, ∑ i, ∑ j, ((A * D x) i j) ^ 2 ≤
          576 * A.trace + 32 * (A * S x).trace + 128 * (∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2) +
          2 * (∑ i, ∑ j, ((A * Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2))) i j) ^ 2) := fun x => by
        linarith [hpt_AD x, hAPS_pt x, hAJ_pt x]
      have hi1 : Integrable (fun x => 576 * A.trace + 32 * (A * S x).trace) μ :=
        (integrable_const (576 * A.trace)).add (hAS_int.1.const_mul 32)
      have hi2 : Integrable (fun x => (576 * A.trace + 32 * (A * S x).trace) +
          128 * (∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2)) μ :=
        hi1.add (hJdiff_int.const_mul 128)
      have hRHS_int : Integrable (fun x => (576 * A.trace + 32 * (A * S x).trace +
          128 * (∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2)) +
          2 * (∑ i, ∑ j, ((A * Matrix.diagonal (fun k => PFun ((x k) ^ 2 / 2))) i j) ^ 2)) μ :=
        hi2.add (hAPQ_int.1.const_mul 2)
      have hm := integral_mono (sf_double_integral (μ := μ) (fun i j x => ((A * D x) i j) ^ 2) (fun i j => (hAD_int i j).2)).1
        hRHS_int hcomb_pt
      rw [integral_add hi2 (hAPQ_int.1.const_mul 2),
        integral_add hi1 (hJdiff_int.const_mul 128),
        integral_add (integrable_const (576 * A.trace)) (hAS_int.1.const_mul 32),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_const_mul,
        hAS_int.2] at hm
      linarith [hjens, hm, hkyfan, hAPQ_int.2]
    -- Final combination: divide `hsplit_ED` by `n`!
    have hsum_p : ∑ i : Fin n, p_vec i = (1 / (n : ℝ)) * A.trace := by
      dsimp only [p_vec]; rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        htrA_eq_card, mul_comm]
    have hsum_m_ge : (1 / (n : ℝ)) * ∑ i ∈ I_top, hES_herm.eigenvalues i ≤ ∑ i : Fin n, m_vec i := by
      dsimp only [m_vec]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => le_max_left _ _
    have hK_ge : 1000 + 8 * Real.exp (2 * (N + 1)) ≤ K_tot := by
      have h1 : 0 ≤ 1000 / c0Const := by have := sf_c0_pos; positivity
      exact (by linarith : 1000 + 8 * Real.exp (2 * (N + 1)) ≤ 1000 + 8 * Real.exp (2 * (N + 1)) + 1000 / c0Const).trans
        (le_max_right _ _)
    have hκ_nn : 0 ≤ κ := sf_mat_nonneg _
    have hp_nn : 0 ≤ ∑ i : Fin n, p_vec i := Finset.sum_nonneg fun i _ => by dsimp [p_vec]; split_ifs <;> positivity
    have hm_nn : 0 ≤ ∑ i : Fin n, m_vec i := Finset.sum_nonneg fun i _ => by dsimp [m_vec]; split_ifs <;> [exact le_max_right _ _; exact le_rfl]
    have hcomb := add_le_add hoff_A hon_A
    rw [← hsplit_ED] at hcomb
    have hdiv := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have hED_eq : (1 / (n : ℝ)) * ∑ i, ∑ j, (ED i j) ^ 2 = sfMeanSq D := rfl
    have hD_eq : (1 / (n : ℝ)) * ∫ x, ∑ i, ∑ j, (D x i j) ^ 2 ∂μ = matL2Sq D := rfl
    have hκ_eq : (1 / (n : ℝ)) * ∫ x, ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ = κ := by
      unfold κ matL2Sq; rfl
    rw [hED_eq] at hdiv
    have hrhs_eq : (1 / (n : ℝ)) * (((1 / 8) * ∫ x, ∑ i, ∑ j, (D x i j) ^ 2 ∂μ +
          3 * Real.exp (2 * (N + 1)) * ∫ x, ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ) +
        (752 * A.trace + 32 * ∑ i ∈ I_top, hES_herm.eigenvalues i +
          128 * ∫ x, ∑ i, ∑ j, (J x i j - J0Mat n x i j) ^ 2 ∂μ)) =
        (1 / 8) * matL2Sq D + (3 * Real.exp (2 * (N + 1)) + 128) * κ +
          752 * (∑ i : Fin n, p_vec i) + 32 * ((1 / (n : ℝ)) * ∑ i ∈ I_top, hES_herm.eigenvalues i) := by
      rw [hsum_p, ← hD_eq, ← hκ_eq]; ring
    rw [hrhs_eq] at hdiv
    have hexp_nn : 0 ≤ Real.exp (2 * (N + 1)) := (Real.exp_pos _).le
    have h1 : (3 * Real.exp (2 * (N + 1)) + 128) * κ ≤ K_tot * κ :=
      mul_le_mul_of_nonneg_right (by linarith) hκ_nn
    have h2 : 752 * (∑ i : Fin n, p_vec i) ≤ K_tot * (∑ i : Fin n, p_vec i) :=
      mul_le_mul_of_nonneg_right (by linarith) hp_nn
    have h3 : 32 * ((1 / (n : ℝ)) * ∑ i ∈ I_top, hES_herm.eigenvalues i) ≤ K_tot * (∑ i : Fin n, m_vec i) :=
      (mul_le_mul_of_nonneg_left hsum_m_ge (by norm_num)).trans (mul_le_mul_of_nonneg_right (by linarith) hm_nn)
    change sfMeanSq D ≤ (1 / 8) * matL2Sq D + K_tot * (κ + (∑ i, p_vec i) + (∑ i, m_vec i))
    have hsum123 : (3 * Real.exp (2 * (N + 1)) + 128) * κ + 752 * (∑ i : Fin n, p_vec i) +
        32 * ((1 / (n : ℝ)) * ∑ i ∈ I_top, hES_herm.eigenvalues i) ≤
        K_tot * (κ + (∑ i : Fin n, p_vec i) + (∑ i : Fin n, m_vec i)) := by
      rw [mul_add K_tot, mul_add K_tot]
      exact add_le_add (add_le_add h1 h2) h3
    calc sfMeanSq D
        ≤ (1 / 8) * matL2Sq D + (3 * Real.exp (2 * (N + 1)) + 128) * κ +
            752 * (∑ i : Fin n, p_vec i) + 32 * ((1 / (n : ℝ)) * ∑ i ∈ I_top, hES_herm.eigenvalues i) := hdiv
      _ = (1 / 8) * matL2Sq D + ((3 * Real.exp (2 * (N + 1)) + 128) * κ +
            752 * (∑ i : Fin n, p_vec i) + 32 * ((1 / (n : ℝ)) * ∑ i ∈ I_top, hES_herm.eigenvalues i)) := by ring
      _ ≤ (1 / 8) * matL2Sq D + K_tot * (κ + (∑ i : Fin n, p_vec i) + (∑ i : Fin n, m_vec i)) :=
            add_le_add le_rfl hsum123


private lemma sf_projection_algebra (K B : ℝ) (hK : 0 < K) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (κ r P M U F X Y : ℝ),
        0 ≤ κ → 0 ≤ r → 0 ≤ U → 0 ≤ F →
        P ≤ K * κ →
        U ≤ 2 * r ^ 2 + P →
        F ≤ 4096 * P + B * κ →
        M ≤ 3 * P + 4 * Real.sqrt U * Real.sqrt F →
        Y ≤ (1 / 8) * X + K * (κ + P + M) →
        Y ≤ (1 / 8) * X + C * (κ + Real.sqrt κ * r) := by
  let L := Real.sqrt ((2 + K) * (4096 * K + B))
  refine ⟨K * (1 + 4 * K + 4 * L), by unfold L; positivity, ?_⟩
  intro κ r P M U F X Y hκ hr hU hF hP hUv hFb hM hY
  have h1 : U ≤ (2 + K) * (r ^ 2 + κ) := by
    nlinarith [mul_nonneg hK.le (sq_nonneg r)]
  have h2 : F ≤ (4096 * K + B) * κ := by
    linarith
  have h3 : Real.sqrt U * Real.sqrt F ≤ L * (κ + Real.sqrt κ * r) := by
    apply sf_sq_bound (by unfold L; positivity)
    rw [mul_pow, Real.sq_sqrt hU, Real.sq_sqrt hF, mul_pow]
    have hL : L ^ 2 = (2 + K) * (4096 * K + B) :=
      Real.sq_sqrt (by positivity)
    rw [hL]
    calc
      U * F ≤ ((2 + K) * (r ^ 2 + κ)) * ((4096 * K + B) * κ) :=
        mul_le_mul h1 h2 hF (by positivity)
      _ = ((2 + K) * (4096 * K + B)) * ((r ^ 2 + κ) * κ) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have he : (Real.sqrt κ * r) ^ 2 = κ * r ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hκ]
        nlinarith [mul_nonneg hκ (mul_nonneg (Real.sqrt_nonneg κ) hr)]
  have h4 : κ + P + M ≤ (1 + 4 * K + 4 * L) * (κ + Real.sqrt κ * r) := by
    have hr' : 0 ≤ Real.sqrt κ * r := by positivity
    have hk' := mul_nonneg hK.le hr'
    linarith
  calc
    Y ≤ (1 / 8) * X + K * (κ + P + M) := hY
    _ ≤ (1 / 8) * X + K * ((1 + 4 * K + 4 * L) * (κ + Real.sqrt κ * r)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left h4 hK.le) _
    _ = _ := by ring

/-- **Lemma 10.1 (`lem:smallrank`, Section 10):**
Small-rank projection control of the mean of `D = P(S) - P(Q)`:
`‖E D‖₂² ≤ (1/8) ‖D‖₂² + C (κ + √κ · ρ)`. -/
theorem lemma_10_1
    (hGauss : GaussianSobolevInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (V : Vec n → ℝ) (α α' : ℝ),
        SmoothStrongPotential V α α' →
        EvenIsotropicLogConcave (fun x => Real.exp (-V x)) →
        ∀ (T : Vec n → Vec n) (c_min c_max : ℝ) (hT : KippMilmanTransport V T c_min c_max),
          let J := jacobianMat T
          let hJ := fun x => (hT.jac_bounds x).1
          let S := SMat J hJ
          let hS := SMat_isHermitian J hJ
          let D := fun x => symMatFun (S x) (hS x) PFun -
            Matrix.diagonal (fun i => PFun ((x i) ^ 2 / 2))
          let ED : Matrix (Fin n) (Fin n) ℝ :=
            Matrix.of fun i j => ∫ x, D x i j ∂(stdGaussianMeasure n)
          let ESQ : Matrix (Fin n) (Fin n) ℝ :=
            Matrix.of fun i j => ∫ x, (S x - QMat n x) i j ∂(stdGaussianMeasure n)
          let κ := matL2Sq (fun x => J x - J0Mat n x)
          let ρ := Real.sqrt (matL2Sq (fun x => S x - QMat n x - ESQ))
          (1 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (ED i j) ^ 2) ≤
            (1 / 8) * matL2Sq D + C * (κ + Real.sqrt κ * ρ) := by
  obtain ⟨K, hK, hproj⟩ := sf_projection_estimates hGauss
  obtain ⟨B, hB, hkin⟩ := lemma_7_1 hGauss
  obtain ⟨C, hC, halg⟩ := sf_projection_algebra K B hK hB
  refine ⟨C, hC, ?_⟩
  intro n hn V α α' hV hf T c_min c_max hT
  let J := jacobianMat T
  let hJ := fun x => (hT.jac_bounds x).1
  let S := SMat J hJ
  let hS := SMat_isHermitian J hJ
  let D := sfD S hS
  let κ := matL2Sq (fun x => J x - J0Mat n x)
  let ρ := Real.sqrt (sfVar S)
  change sfMeanSq D ≤ (1 / 8) * matL2Sq D + C * (κ + Real.sqrt κ * ρ)
  obtain ⟨p, m, v, b, hp, hv, hb, hp', hv', hb', hm, hmean⟩ :=
    hproj n hn V α α' hV hf T c_min c_max hT
  have htail : sfTail J hJ ≤ B * κ :=
    (hkin n hn V α α' hV hf T c_min c_max hT).2.2
  have hρ : ρ ^ 2 = sfVar S := Real.sq_sqrt (sf_var_nonneg S)
  refine halg κ ρ (∑ i, p i) (∑ i, m i) (∑ i, v i) (∑ i, b i)
    (matL2Sq D) (sfMeanSq D) (sf_mat_nonneg _) (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun i _ => hv i) (Finset.sum_nonneg fun i _ => hb i)
    hp' ?_ ?_ (sf_direction_sum p m v b hp hv hb hm) hmean
  · rw [hρ]
    exact hv'
  · exact hb'.trans (add_le_add_right htail _)


private lemma sf_smooth_shortfall (hKM : KippMilmanInputs)
    (hGauss : GaussianSobolevInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (V : Vec n → ℝ) (α α' : ℝ),
        SmoothStrongPotential V α α' →
        EvenIsotropicLogConcave (fun x => Real.exp (-V x)) →
        let f := fun x => Real.exp (-V x)
        (∫ x, eucSqNorm x ∂(lawOfDensity f)) = (n : ℝ) →
        0 < sfQ f → sfQ f ≤ 2 →
        (1 / 2) * Real.log 12 - diffEntropy f / (n : ℝ) ≤ C * shortfallRate (sfQ f) := by
  obtain ⟨B, hB, h7⟩ := lemma_7_1 hGauss
  obtain ⟨G, hG, h8⟩ := lemma_8_1
  obtain ⟨a₀, c, c₁, C, ha₀, hc, hc₁, hC, h9⟩ := lemma_9_1 hGauss
  obtain ⟨A, hA, h10⟩ := lemma_10_1 hGauss
  obtain ⟨R, hR, htrans⟩ := sf_transport_estimates hGauss c B hc hB
  obtain ⟨K, hK, halg⟩ := sf_energy_algebra A C R hA hC hR
  let b := min c₁ 1
  have hb : 0 < b := lt_min hc₁ zero_lt_one
  obtain ⟨F, hF, hcut⟩ := sf_cutoff_algebra a₀ b K G ha₀ hb hK hG
  refine ⟨F, hF, ?_⟩
  intro n hn V α α' hV hf f hmoment hq hq2
  let d := (1 / 2) * Real.log 12 - diffEntropy f / (n : ℝ)
  change d ≤ F * shortfallRate (sfQ f)
  by_cases hd : 0 ≤ d
  · obtain ⟨T, c_min, c_max, hT⟩ := exists_kippMilmanTransport hKM hn hV hf
    let J := jacobianMat T
    let hJ := fun x => (hT.jac_bounds x).1
    let S := SMat J hJ
    let hS := SMat_isHermitian J hJ
    let D := sfD S hS
    let W := fun x => T x - T0Map n x
    let κ := matL2Sq (fun x => J x - J0Mat n x)
    let ρ := Real.sqrt (sfVar S)
    let w := sfWSq W
    have hμ : IsProbabilityMeasure (lawOfDensity f) :=
      isProbabilityMeasure_lawOfDensity hf.nonneg hf.integrable hf.mass
    haveI : IsProbabilityMeasure (stdGaussianMeasure n) := by
      constructor
      have he := hμ.measure_univ
      change lawOfDensity (fun x => Real.exp (-V x)) Set.univ = 1 at he
      rw [← hT.pushforward, Measure.map_apply hT.smooth.continuous.measurable
        MeasurableSet.univ, Set.preimage_univ] at he
      exact he
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hint : Integrable (fun x => eucSqNorm x) (lawOfDensity f) := by
      by_contra h
      rw [integral_undef h] at hmoment
      exact hnR.ne hmoment
    have hgap : w ≤ G * (sfQ f) ^ ((2 : ℝ) / 3) /
        Real.sqrt (Real.log (Real.exp 1 + 1 / sfQ f)) :=
      h8 n hn (lawOfDensity f) T hμ hint hmoment hT.pushforward
        hT.smooth.continuous.measurable hT.brenier_opt hq hq2
    have htail : sfTail J hJ ≤ B * κ :=
      (h7 n hn V α α' hV hf T c_min c_max hT).2.2
    have hmean : sfMeanSq D ≤ (1 / 8) * matL2Sq D +
        A * (κ + Real.sqrt κ * ρ) :=
      h10 n hn V α α' hV hf T c_min c_max hT
    obtain ⟨hD, hW, hWi, hWg, hcost, hvar⟩ :=
      htrans n hn V α α' hV hf T c_min c_max hT
    have hpoin : 2 * (matL2Sq D - sfMeanSq D) ≤ matGradL2Sq D :=
      sf_even_matrix hGauss D hD
    have hpair : sfPair D W ≤
        Real.sqrt (matL2Sq D + matGradL2Sq D) * Real.sqrt w :=
      sf_pairing hGauss D W hD hW hWi hWg
    have hw : 0 ≤ w := by
      unfold w sfWSq
      exact div_nonneg (integral_nonneg fun x => eucSqNorm_nonneg _) hnR.le
    have hκ : 0 ≤ κ := sf_mat_nonneg _
    have hcost' : κ ≤
        2 * R * Real.sqrt (matL2Sq D + matGradL2Sq D) * Real.sqrt w := by
      have h₁ : κ ≤ R * (Real.sqrt (matL2Sq D + matGradL2Sq D) * Real.sqrt w) +
          (B * κ) / (2 * B) :=
        hcost.trans (add_le_add (mul_le_mul_of_nonneg_left hpair hR.le)
          (div_le_div_of_nonneg_right htail (by positivity)))
      rw [show B * κ / (2 * B) = κ / 2 by field_simp] at h₁
      linarith
    refine hcut (sfQ f) w d hq hq2 hw hgap ?_
    intro lo hlo1 hlo0
    obtain ⟨a, ha_mem, hno_atom⟩ := sf_good_cutoff hn hV hf hT lo
    have ha : 1 ≤ a := hlo1.trans ha_mem.1.le
    have ha₀' : a₀ ≤ a := hlo0.trans ha_mem.1.le
    refine ⟨a, ha_mem, ?_⟩
    let z := (c / a) * matGradL2Sq (sfZ S hS a)
    let e := Real.exp (-b * a)
    have ha' : 0 < a := by linarith
    have hz : 0 ≤ z :=
      mul_nonneg (div_nonneg hc.le ha'.le) (sf_grad_nonneg _)
    have he : 0 ≤ e := (Real.exp_pos _).le
    have hc₁' : Real.exp (-c₁ * a) ≤ e := by
      apply Real.exp_le_exp.mpr
      have hbc : b ≤ c₁ := min_le_left _ _
      nlinarith [mul_le_mul_of_nonneg_right hbc ha'.le]
    have haexp : Real.exp (-a) ≤ e := by
      apply Real.exp_le_exp.mpr
      have hb1 : b ≤ 1 := min_le_right _ _
      nlinarith [mul_le_mul_of_nonneg_right hb1 ha'.le]
    have htest : 2 * d + matGradL2Sq D + z ≤
        (4 / 3) * matL2Sq D + C * κ + C * e := by
      have ht : 2 * d + matGradL2Sq D + z ≤
          (4 / 3) * matL2Sq D + C * κ + C * Real.exp (-c₁ * a) :=
        h9 n hn V α α' hV hf T c_min c_max hT a ha₀'
      exact ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left hc₁' hC.le) _)
    have hv : ρ ^ 2 ≤ R * (a * (matL2Sq D + matGradL2Sq D + z) + e) := by
      rw [show ρ ^ 2 = sfVar S from Real.sq_sqrt (sf_var_nonneg S)]
      exact (hvar a ha hno_atom).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right haexp _) hR.le)
    have hk : κ ≤ 2 * R * Real.sqrt (matL2Sq D + matGradL2Sq D + z) *
        Real.sqrt w := by
      refine hcost'.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right hz))
          (by positivity)) (Real.sqrt_nonneg _)
    exact halg d (matL2Sq D) (matGradL2Sq D) z (sfMeanSq D) κ ρ w a e hd
      (sf_mat_nonneg _) (sf_grad_nonneg _) hz hκ (Real.sqrt_nonneg _) hw ha he
      hmean hpoin htest hv hk
  · exact (le_of_not_ge hd).trans (mul_nonneg hF.le (sf_rate_nonneg hq.le))

private lemma sf_rate_tendsto {q : ℝ} {u : ℕ → ℝ}
    (hq : 0 ≤ q) (hu : ∀ m, 0 < u m ∧ u m ≤ 2)
    (ht : Tendsto u atTop (𝓝 q)) :
    Tendsto (fun m => shortfallRate (u m)) atTop (𝓝 (shortfallRate q)) := by
  rcases hq.eq_or_lt with h | h
  · subst q
    rw [show shortfallRate 0 = 0 by simp [shortfallRate]]
    obtain ⟨C, hC, hbound⟩ := sf_rate_bounds 2 (by norm_num)
    have hlim : Tendsto (fun m => C * Real.sqrt (u m)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul ht.sqrt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun m => sf_rate_nonneg (hu m).1.le)
      (fun m => (hbound (u m) (hu m).1.le (hu m).2).1)
  · have hx : 0 < Real.exp 1 + 1 / q := by positivity
    have hL : 0 < Real.log (Real.exp 1 + 1 / q) := by
      have := sf_log_one h
      linarith
    have hc : ContinuousAt (fun x : ℝ =>
        x ^ ((2 : ℝ) / 3) * (Real.log (Real.exp 1 + 1 / x)) ^ ((3 : ℝ) / 2)) q := by
      fun_prop (disch := positivity)
    rw [shortfallRate, if_neg h.ne']
    apply (hc.tendsto.comp ht).congr'
    exact Eventually.of_forall fun m => by
      simp [Function.comp_def, shortfallRate, (hu m).1.ne']

private lemma sf_density_change {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : X → ℝ} (hp : Measurable p) (hn : ∀ x, 0 ≤ p x) (g : X → ℝ) :
    (∫ x, g x ∂(μ.withDensity (fun x => ENNReal.ofReal (p x)))) =
      ∫ x, g x * p x ∂μ :=
  sf_density_change_ae hp.aemeasurable hn g

private lemma sf_cube_coord {n : ℕ} (i : Fin n) :
    (uniformCubeMeasure n).map (fun x => x i) = uniformIntervalMeasure := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have he : (fun x : Vec n => x i) ⁻¹' s =
      Set.pi Set.univ (fun j => if j = i then s else Set.univ) := by
    ext x
    change x i ∈ s ↔ ∀ j ∈ (Set.univ : Set (Fin n)),
      x j ∈ (if j = i then s else Set.univ)
    constructor
    · intro hx j _
      by_cases h : j = i
      · subst j
        simpa using hx
      · simp [h]
    · intro hx
      simpa using hx i (Set.mem_univ i)
  rw [he, uniformCubeMeasure, Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private lemma sf_cube_integral {n : ℕ} (i : Fin n) (g : ℝ → ℝ)
    (hg : Measurable g) :
    (∫ x, g (x i) ∂(uniformCubeMeasure n)) =
      ∫ t : ℝ, g t * uniformIntervalDensity t := by
  have hm : Measurable (fun x : Vec n => x i) := measurable_pi_apply i
  have h := integral_map (μ := uniformCubeMeasure n)
    hm.aemeasurable hg.aestronglyMeasurable
  rw [sf_cube_coord i] at h
  have hp : Measurable uniformIntervalDensity := by
    unfold uniformIntervalDensity
    exact Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
      measurable_const measurable_const
  exact h.symm.trans (sf_density_change hp uniformIntervalDensity_nonneg g)

private lemma sf_second_sum {n : ℕ} (μ : Measure (Vec n))
    (hm : ∀ i : Fin n, (∫ x, (x i) ^ 2 ∂μ) = 1) :
    Integrable (fun x => eucSqNorm x) μ ∧
      (∫ x, eucSqNorm x ∂μ) = (n : ℝ) := by
  have hi : ∀ i : Fin n, Integrable (fun x : Vec n => (x i) ^ 2) μ := by
    intro i
    by_contra h
    have he := hm i
    rw [integral_undef h] at he
    norm_num at he
  have h := sf_sum_integral (μ := μ) (fun i x => (x i) ^ 2) hi
  refine ⟨h.1, h.2.trans ?_⟩
  simp [hm]

private lemma sf_cube_moments (n : ℕ) :
    Integrable (fun x => eucSqNorm x) (uniformCubeMeasure n) ∧
      (∫ x, eucSqNorm x ∂(uniformCubeMeasure n)) = (n : ℝ) ∧
      ∀ i : Fin n, (∫ x, x i ∂(uniformCubeMeasure n)) = 0 := by
  have h2 : ∀ i : Fin n, (∫ x, (x i) ^ 2 ∂(uniformCubeMeasure n)) = 1 := by
    intro i
    exact (sf_cube_integral i (fun t => t ^ 2) (by fun_prop)).trans
      uniformIntervalDensity_moments.2.1
  obtain ⟨hi, he⟩ := sf_second_sum _ h2
  refine ⟨hi, he, ?_⟩
  intro i
  exact (sf_cube_integral i (fun t => t) measurable_id).trans
    uniformIntervalDensity_moments.1

private lemma sf_product_plan {n : ℕ} (P Q : Measure (Vec n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable (fun x => eucSqNorm x) P)
    (hQ : Integrable (fun x => eucSqNorm x) Q) :
    (P.prod Q).map Prod.fst = P ∧
    (P.prod Q).map Prod.snd = Q ∧
    Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) (P.prod Q) := by
  have hfst : (P.prod Q).map Prod.fst = P := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs]
    have he : (Prod.fst : Vec n × Vec n → Vec n) ⁻¹' s = s ×ˢ Set.univ := by
      ext z
      simp
    rw [he, Measure.prod_prod, measure_univ, mul_one]
  have hsnd : (P.prod Q).map Prod.snd = Q := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs]
    have he : (Prod.snd : Vec n × Vec n → Vec n) ⁻¹' s = Set.univ ×ˢ s := by
      ext z
      simp
    rw [he, Measure.prod_prod, measure_univ, one_mul]
  have hi1 : Integrable (fun z : Vec n × Vec n => eucSqNorm z.1) (P.prod Q) := by
    have h : Integrable (fun x => eucSqNorm x) ((P.prod Q).map Prod.fst) := by
      rw [hfst]
      exact hP
    exact h.comp_measurable measurable_fst
  have hi2 : Integrable (fun z : Vec n × Vec n => eucSqNorm z.2) (P.prod Q) := by
    have h : Integrable (fun x => eucSqNorm x) ((P.prod Q).map Prod.snd) := by
      rw [hsnd]
      exact hQ
    exact h.comp_measurable measurable_snd
  have hic : Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2))
      (P.prod Q) := by
    refine ((hi1.add hi2).const_mul 2).mono'
      (measurable_eucSqNorm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (eucSqNorm_nonneg _)]
    exact eucSqNorm_sub_le _ _
  exact ⟨hfst, hsnd, hic⟩

private lemma sf_cost_pos {n : ℕ} (P Q : Measure (Vec n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable (fun x => eucSqNorm x) P)
    (hQ : Integrable (fun x => eucSqNorm x) Q)
    (g : Vec n → ℝ) (hg : Measurable g)
    (hgP : Integrable g P) (hgQ : Integrable g Q)
    (hp : 0 < ∫ x, g x ∂P) (hz : (∫ x, g x ∂Q) = 0)
    (hle : ∀ x y, g x ≤ 2 * (eucSqNorm (x - y) + g y)) :
    0 < w2Sq P Q := by
  obtain ⟨hfst, hsnd, hic⟩ := sf_product_plan P Q hP hQ
  unfold w2Sq w2SqWith
  refine lt_of_lt_of_le (half_pos hp) (le_csInf ?_ ?_)
  · exact ⟨_, P.prod Q, inferInstance, hfst, hsnd, hic, rfl⟩
  · rintro _ ⟨π, hπ, h₁, h₂, hc, rfl⟩
    have hi₁ : Integrable (fun z => g z.1) π := by
      have h : Integrable g (π.map Prod.fst) := by rw [h₁]; exact hgP
      exact h.comp_measurable measurable_fst
    have hi₂ : Integrable (fun z => g z.2) π := by
      have h : Integrable g (π.map Prod.snd) := by rw [h₂]; exact hgQ
      exact h.comp_measurable measurable_snd
    have hm₁ := integral_map (μ := π) measurable_fst.aemeasurable
      hg.aestronglyMeasurable
    have hm₂ := integral_map (μ := π) measurable_snd.aemeasurable
      hg.aestronglyMeasurable
    rw [h₁] at hm₁
    rw [h₂, hz] at hm₂
    have he : (∫ z, g z.1 ∂π) ≤
        ∫ z, 2 * (eucSqNorm (z.1 - z.2) + g z.2) ∂π :=
      integral_mono hi₁ ((hc.add hi₂).const_mul 2) (fun z => hle z.1 z.2)
    rw [integral_const_mul, integral_add hc hi₂] at he
    linarith only [he, hm₁, hm₂]

private lemma sf_smooth_moments {n : ℕ} (hn : 1 ≤ n)
    {f : Vec n → ℝ} (hf : EvenIsotropicLogConcave f)
    (hc : Continuous f) (hp : ∀ x, 0 < f x) :
    (∫ x, eucSqNorm x ∂(lawOfDensity f)) = (n : ℝ) ∧
      0 < sfQ f ∧ sfQ f ≤ 2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  haveI : IsProbabilityMeasure (lawOfDensity f) :=
    isProbabilityMeasure_lawOfDensity hf.nonneg hf.integrable hf.mass
  have h2f : ∀ i : Fin n, (∫ x, (x i) ^ 2 * f x) = 1 := by
    intro i
    simpa [pow_two] using hf.cov_eq_id i i
  have h2 : ∀ i : Fin n, (∫ x, (x i) ^ 2 ∂(lawOfDensity f)) = 1 := by
    intro i
    exact (sf_density_change hc.measurable hf.nonneg
      (fun x => (x i) ^ 2)).trans (h2f i)
  have h0 : ∀ i : Fin n, (∫ x, x i ∂(lawOfDensity f)) = 0 := by
    intro i
    exact (sf_density_change hc.measurable hf.nonneg
      (fun x => x i)).trans (hf.mean_zero i)
  obtain ⟨hi, he⟩ := sf_second_sum _ h2
  obtain ⟨hui, hue, hu0⟩ := sf_cube_moments n
  refine ⟨he, ?_, ?_⟩
  · let i : Fin n := ⟨0, by omega⟩
    let u : ℝ → ℝ := fun t => (max (t - 2) 0) ^ 2
    let g : Vec n → ℝ := fun x => u (x i)
    have hu : Continuous u := by unfold u; fun_prop
    have hg : Continuous g := hu.comp (continuous_apply i)
    have hgn : ∀ x, 0 ≤ g x := fun x => sq_nonneg _
    have hdom : ∀ t, u t ≤ t ^ 2 := by
      intro t
      unfold u
      rcases le_total (t - 2) 0 with h | h
      · rw [max_eq_right h]
        simpa using sq_nonneg t
      · rw [max_eq_left h]
        nlinarith
    have hgint : ∀ μ : Measure (Vec n),
        Integrable (fun x => eucSqNorm x) μ → Integrable g μ := by
      intro μ hμ
      refine hμ.mono' hg.measurable.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hgn x)]
      refine (hdom (x i)).trans ?_
      exact Finset.single_le_sum (f := fun j => (x j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hz : (∫ x, g x ∂(uniformCubeMeasure n)) = 0 := by
      change (∫ x, u (x i) ∂(uniformCubeMeasure n)) = 0
      rw [sf_cube_integral i u hu.measurable]
      have hs : Real.sqrt 3 ≤ 2 := by
        apply sf_sq_bound (by norm_num)
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      have hzero : (fun t => u t * uniformIntervalDensity t) =
          fun _ => (0 : ℝ) := by
        funext t
        unfold uniformIntervalDensity
        split_ifs with h
        · have ht : t ≤ 2 := (le_abs_self t).trans (h.trans hs)
          simp [u, max_eq_right (sub_nonpos.mpr ht)]
        · simp
      rw [hzero, integral_zero]
    have hpos : 0 < ∫ x, g x ∂(lawOfDensity f) := by
      rw [lawOfDensity, sf_density_change hc.measurable hf.nonneg g]
      have hif : Integrable (fun x => (x i) ^ 2 * f x) volume := by
        by_contra h
        have h' := h2f i
        rw [integral_undef h] at h'
        norm_num at h'
      have hgf : Integrable (fun x => g x * f x) volume := by
        refine hif.mono' (hg.mul hc).measurable.aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hgn x) (hf.nonneg x))]
        exact mul_le_mul_of_nonneg_right (hdom (x i)) (hf.nonneg x)
      apply (integral_pos_iff_support_of_nonneg
        (fun x => mul_nonneg (hgn x) (hf.nonneg x)) hgf).mpr
      have ho : IsOpen {x : Vec n | 2 < x i} :=
        isOpen_lt continuous_const (continuous_apply i)
      have hne : {x : Vec n | 2 < x i}.Nonempty := by
        refine ⟨fun _ => 3, ?_⟩
        change (2 : ℝ) < 3
        norm_num
      refine lt_of_lt_of_le (ho.measure_pos volume hne) (measure_mono ?_)
      intro x hx
      change 2 < x i at hx
      change g x * f x ≠ 0
      have hgx : 0 < g x := by
        change 0 < (max (x i - 2) 0) ^ 2
        rw [max_eq_left (sub_nonneg.mpr hx.le)]
        exact pow_pos (sub_pos.mpr hx) _
      exact (mul_pos hgx (hp x)).ne'
    have hle : ∀ x y, g x ≤ 2 * (eucSqNorm (x - y) + g y) := by
      intro x y
      have hcoord : (x i - y i) ^ 2 ≤ eucSqNorm (x - y) :=
        Finset.single_le_sum (f := fun j => ((x - y) j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hmax : max (x i - 2) 0 ≤ |x i - y i| + max (y i - 2) 0 := by
        apply max_le
        · linarith [le_abs_self (x i - y i), le_max_left (y i - 2) (0 : ℝ)]
        · exact add_nonneg (abs_nonneg _) (le_max_right _ _)
      have hs := pow_le_pow_left₀ (le_max_right (x i - 2) (0 : ℝ)) hmax 2
      change (max (x i - 2) 0) ^ 2 ≤
        2 * (eucSqNorm (x - y) + (max (y i - 2) 0) ^ 2)
      nlinarith [sq_nonneg (|x i - y i| - max (y i - 2) 0), sq_abs (x i - y i)]
    exact div_pos (sf_cost_pos _ _ hi hui g hg.measurable
      (hgint _ hi) (hgint _ hui) hpos hz hle) hn'
  · have hw := w2Sq_le_prod_centered (lawOfDensity f) (uniformCubeMeasure n)
      hi hui h0 hu0
    rw [he, hue] at hw
    unfold sfQ
    exact (div_le_iff₀ hn').mpr (by linarith)

private lemma sf_entropy_point {x : ℝ} (hx : 0 < x) :
    |x * Real.log x| ≤ 2 * Real.sqrt x + x ^ 2 := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hl : Real.log (Real.sqrt x) = 1 / 2 * Real.log x := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hx]
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv, hl] at hi
  have he : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by
    rw [← div_eq_mul_inv]
    apply (div_eq_iff hs.ne').mpr
    rw [← pow_two, Real.sq_sqrt hx.le]
  have h₁ := mul_le_mul_of_nonneg_left hi hx.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hx.le
  rw [abs_le]
  constructor <;> linarith [sq_nonneg x]

private lemma sf_entropy_limit {n : ℕ} {p : ℕ → Vec n → ℝ}
    {f D : Vec n → ℝ} (hc : ∀ m, Continuous (p m))
    (hp : ∀ m x, 0 < p m x)
    (hD : Integrable (fun x => 2 * Real.sqrt (D x) + (D x) ^ 2) volume)
    (hlim : ∀ᵐ x ∂volume, (∀ m, p m x ≤ D x) ∧
      Tendsto (fun m => p m x) atTop (𝓝 (f x))) :
    Tendsto (fun m => diffEntropy (p m)) atTop (𝓝 (diffEntropy f)) := by
  suffices h : Tendsto (fun m => ∫ x, p m x * Real.log (p m x))
      atTop (𝓝 (∫ x, f x * Real.log (f x))) from h.neg
  refine tendsto_integral_of_dominated_convergence
    (fun x => 2 * Real.sqrt (D x) + (D x) ^ 2) ?_ hD ?_ ?_
  · intro m
    exact ((hc m).measurable.mul (hc m).measurable.log).aestronglyMeasurable
  · intro m
    filter_upwards [hlim] with x hx
    rw [Real.norm_eq_abs]
    refine (sf_entropy_point (hp m x)).trans ?_
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hx.1 m)) (by norm_num))
      (pow_le_pow_left₀ (hp m x).le (hx.1 m) _)
  · filter_upwards [hlim] with x hx
    have ht := hx.2
    by_cases h : f x = 0
    · rw [h] at ht ⊢
      simp only [zero_mul]
      have hb : Tendsto (fun m => 2 * Real.sqrt (p m x) + (p m x) ^ 2)
          atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul ht.sqrt).add (ht.pow 2)
      have hb' : Tendsto (fun m => -(2 * Real.sqrt (p m x) + (p m x) ^ 2))
          atTop (𝓝 0) := by simpa using hb.neg
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hb' hb
        (fun m => (abs_le.mp (sf_entropy_point (hp m x))).1)
        (fun m => (abs_le.mp (sf_entropy_point (hp m x))).2)
    · exact ht.mul (ht.log h)

private lemma sf_isotropic_second {n : ℕ} {f : Vec n → ℝ}
    (hf : EvenIsotropicLogConcave f) :
    Integrable (fun x => eucSqNorm x) (lawOfDensity f) ∧
      (∫ x, eucSqNorm x ∂(lawOfDensity f)) = (n : ℝ) := by
  apply sf_second_sum
  intro i
  have h := sf_density_change_ae hf.integrable.aestronglyMeasurable.aemeasurable
    hf.nonneg (fun x => (x i) ^ 2)
  refine h.trans ?_
  simpa [pow_two] using hf.cov_eq_id i i

private lemma sf_envelope_bound {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x ≤ 2 * Real.sqrt y + y ^ 2 := by
  have hy := hx.le.trans hxy
  rcases le_total y 1 with h | h
  · have hs : y ≤ Real.sqrt y := by
      apply sf_sq_bound (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hy]
      nlinarith
    linarith [Real.sqrt_nonneg y, sq_nonneg y]
  · nlinarith [Real.sqrt_nonneg y]

private lemma sf_weak_limit {n : ℕ} {p : ℕ → Vec n → ℝ} {f D : Vec n → ℝ}
    (hf : EvenIsotropicLogConcave f)
    (hc : ∀ m, Continuous (p m)) (hp : ∀ m x, 0 < p m x)
    (hD : Integrable (fun x => 2 * Real.sqrt (D x) + (D x) ^ 2) volume)
    (hlim : ∀ᵐ x ∂volume, (∀ m, p m x ≤ D x) ∧
      Tendsto (fun m => p m x) atTop (𝓝 (f x)))
    (φ : BoundedContinuousFunction (Vec n) ℝ) :
    Tendsto (fun m => ∫ x, φ x ∂(lawOfDensity (p m))) atTop
      (𝓝 (∫ x, φ x ∂(lawOfDensity f))) := by
  have h₁ : ∀ m, (∫ x, φ x ∂(lawOfDensity (p m))) =
      ∫ x, φ x * p m x := fun m =>
    sf_density_change (hc m).measurable (fun x => (hp m x).le) φ
  have h₂ : (∫ x, φ x ∂(lawOfDensity f)) = ∫ x, φ x * f x :=
    sf_density_change_ae hf.integrable.aestronglyMeasurable.aemeasurable hf.nonneg φ
  simp only [h₁, h₂]
  refine tendsto_integral_of_dominated_convergence
    (fun x => ‖φ‖ * (2 * Real.sqrt (D x) + (D x) ^ 2))
    ?_ (hD.const_mul ‖φ‖) ?_ ?_
  · intro m
    exact (φ.continuous.mul (hc m)).measurable.aestronglyMeasurable
  · intro m
    filter_upwards [hlim] with x hx
    rw [norm_mul, Real.norm_of_nonneg (hp m x).le]
    exact mul_le_mul (φ.norm_coe_le_norm x)
      (sf_envelope_bound (hp m x) (hx.1 m)) (hp m x).le (norm_nonneg _)
  · filter_upwards [hlim] with x hx
    exact tendsto_const_nhds.mul hx.2

private lemma sf_weighted_distance {n : ℕ} (x y z : Vec n)
    {t : ℝ} (ht : 0 < t) :
    eucSqNorm (x - z) ≤
      (1 + 1 / t) * eucSqNorm (x - y) + (1 + t) * eucSqNorm (y - z) := by
  have hx := eucSqNorm_nonneg (x - y)
  have hy := eucSqNorm_nonneg (y - z)
  have hinner : eucInner (x - y) (y - z) ^ 2 ≤
      (1 / t * eucSqNorm (x - y)) * (t * eucSqNorm (y - z)) := by
    rw [mul_mul_mul_comm, one_div_mul_cancel ht.ne', one_mul]
    exact eucInner_sq_le _ _
  have h := sf_young (by positivity) (by positivity) hinner
  rw [show x - z = (x - y) + (y - z) by abel, eucSqNorm_add]
  linarith

open ProbabilityTheory in
private lemma sf_glue {n : ℕ} (π η : Measure (Vec n × Vec n))
    [IsProbabilityMeasure π] [IsProbabilityMeasure η]
    (he : π.map Prod.snd = η.map Prod.fst) :
    ∃ γ : Measure ((Vec n × Vec n) × Vec n), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = π ∧ γ.map (fun z => (z.1.2, z.2)) = η := by
  let κ := condDistrib Prod.snd Prod.fst η
  have hκ : (π.map Prod.snd) ⊗ₘ κ = η := by
    rw [he]
    have h := compProd_map_condDistrib
      (μ := η) measurable_fst.aemeasurable measurable_snd.aemeasurable
    change (η.map Prod.fst) ⊗ₘ κ = η.map id at h
    simpa using h
  let κ' : Kernel (Vec n × Vec n) (Vec n) := Kernel.prodMkLeft (Vec n) κ
  let γ := π ⊗ₘ κ'
  refine ⟨γ, inferInstance, ?_, ?_⟩
  · exact Measure.fst_compProd π κ'
  · let r : (Vec n × Vec n) × Vec n → Vec n × Vec n :=
      fun z => (z.1.2, z.2)
    have hr : Measurable r := by unfold r; fun_prop
    change γ.map r = η
    ext s hs
    have hm : Measurable (fun y => κ y (Prod.mk y ⁻¹' s)) := by
      first
      | exact Kernel.measurable_kernel_prodMk_left hs
      | exact Kernel.measurable_kernel_prodMk_left κ hs
      | fun_prop
    rw [Measure.map_apply hr hs]
    change (π ⊗ₘ κ') (r ⁻¹' s) = η s
    rw [Measure.compProd_apply (hs.preimage hr)]
    calc
      _ = ∫⁻ y, κ y (Prod.mk y ⁻¹' s) ∂(π.map Prod.snd) := by
        rw [lintegral_map hm measurable_snd] <;> rfl
      _ = η s := by rw [← Measure.compProd_apply hs, hκ]

private lemma sf_cost_affine_inf {n : ℕ} (P Q : Measure (Vec n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable (fun x => eucSqNorm x) P)
    (hQ : Integrable (fun x => eucSqNorm x) Q)
    {a b d : ℝ} (ha : 0 < a)
    (h : ∀ π : Measure (Vec n × Vec n), IsProbabilityMeasure π →
      π.map Prod.fst = P → π.map Prod.snd = Q →
      Integrable (fun z => eucSqNorm (z.1 - z.2)) π →
      d ≤ a * (∫ z, eucSqNorm (z.1 - z.2) ∂π) + b) :
    d ≤ a * w2Sq P Q + b := by
  obtain ⟨h₁, h₂, hi⟩ := sf_product_plan P Q hP hQ
  rw [← sub_le_iff_le_add, ← div_le_iff₀' ha]
  unfold w2Sq w2SqWith
  refine le_csInf ⟨_, P.prod Q, inferInstance, h₁, h₂, hi, rfl⟩ ?_
  rintro _ ⟨π, hπ, hπ₁, hπ₂, hπi, rfl⟩
  rw [div_le_iff₀' ha, sub_le_iff_le_add]
  exact h π hπ hπ₁ hπ₂ hπi

private lemma sf_glued_cost {n : ℕ} (P R Q : Measure (Vec n))
    (π η : Measure (Vec n × Vec n))
    [IsProbabilityMeasure π] [IsProbabilityMeasure η]
    (hπ₁ : π.map Prod.fst = P) (hπ₂ : π.map Prod.snd = R)
    (hη₁ : η.map Prod.fst = R) (hη₂ : η.map Prod.snd = Q)
    (hπi : Integrable (fun z => eucSqNorm (z.1 - z.2)) π)
    (hηi : Integrable (fun z => eucSqNorm (z.1 - z.2)) η)
    {t : ℝ} (ht : 0 < t) :
    w2Sq P Q ≤
      (1 + 1 / t) * (∫ z, eucSqNorm (z.1 - z.2) ∂π) +
      (1 + t) * (∫ z, eucSqNorm (z.1 - z.2) ∂η) := by
  obtain ⟨γ, hγ, hleft, hright⟩ := sf_glue π η (hπ₂.trans hη₁.symm)
  let r : (Vec n × Vec n) × Vec n → Vec n × Vec n :=
    fun z => (z.1.2, z.2)
  let l : (Vec n × Vec n) × Vec n → Vec n × Vec n :=
    fun z => (z.1.1, z.2)
  let g : Vec n × Vec n → ℝ := fun z => eucSqNorm (z.1 - z.2)
  have hr : Measurable r := by unfold r; fun_prop
  have hl : Measurable l := by unfold l; fun_prop
  have hg : Measurable g :=
    measurable_eucSqNorm.comp (measurable_fst.sub measurable_snd)
  change γ.map r = η at hright
  have hi₁ : Integrable (fun z => g z.1) γ := by
    have h : Integrable g (γ.map Prod.fst) := by
      rw [hleft]
      exact hπi
    exact h.comp_measurable measurable_fst
  have hi₂ : Integrable (fun z => g (r z)) γ := by
    have h : Integrable g (γ.map r) := by
      rw [hright]
      exact hηi
    exact h.comp_measurable hr
  have hdom : ∀ z, g (l z) ≤ (1 + 1 / t) * g z.1 + (1 + t) * g (r z) :=
    fun z => sf_weighted_distance z.1.1 z.1.2 z.2 ht
  have hib : Integrable (fun z => (1 + 1 / t) * g z.1 + (1 + t) * g (r z)) γ :=
    (hi₁.const_mul _).add (hi₂.const_mul _)
  have hi : Integrable (fun z => g (l z)) γ := by
    refine hib.mono' (hg.comp hl).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (show 0 ≤ g (l z) from eucSqNorm_nonneg _)]
    exact hdom z
  have hil : Integrable g (γ.map l) :=
    (integrable_map_measure hg.aestronglyMeasurable hl.aemeasurable).mpr hi
  have h₁ : (γ.map l).map Prod.fst = P := by
    rw [Measure.map_map measurable_fst hl]
    change γ.map (Prod.fst ∘ Prod.fst) = P
    rw [← Measure.map_map measurable_fst measurable_fst, hleft, hπ₁]
  have h₂ : (γ.map l).map Prod.snd = Q := by
    rw [Measure.map_map measurable_snd hl]
    change γ.map (Prod.snd ∘ r) = Q
    rw [← Measure.map_map measurable_snd hr, hright, hη₂]
  haveI : IsProbabilityMeasure (γ.map l) :=
    isProbabilityMeasure_map_of_measurable γ hl
  have hw : w2Sq P Q ≤ ∫ z, g z ∂(γ.map l) :=
    w2SqWith_le_of_coupling (sqDist := fun x y : Vec n => eucSqNorm (x - y))
      (fun _ _ => eucSqNorm_nonneg _) (γ.map l) h₁ h₂ hil
  rw [integral_map hl.aemeasurable hg.aestronglyMeasurable] at hw
  have hL := integral_map (μ := γ) measurable_fst.aemeasurable
    hg.aestronglyMeasurable
  have hR := integral_map (μ := γ) hr.aemeasurable hg.aestronglyMeasurable
  rw [hleft] at hL
  rw [hright] at hR
  refine hw.trans ((integral_mono hi hib hdom).trans (le_of_eq ?_))
  rw [integral_add (hi₁.const_mul _) (hi₂.const_mul _),
    integral_const_mul, integral_const_mul, ← hL, ← hR]

private lemma sf_cost_perturb {n : ℕ} (P R Q : Measure (Vec n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] [IsProbabilityMeasure Q]
    (hP : Integrable (fun x => eucSqNorm x) P)
    (hR : Integrable (fun x => eucSqNorm x) R)
    (hQ : Integrable (fun x => eucSqNorm x) Q)
    {t : ℝ} (ht : 0 < t) :
    w2Sq P Q ≤ (1 + 1 / t) * w2Sq P R + (1 + t) * w2Sq R Q := by
  refine sf_cost_affine_inf P R hP hR (by positivity) ?_
  intro π hπ hπ₁ hπ₂ hπi
  rw [add_comm]
  refine sf_cost_affine_inf R Q hR hQ (by positivity) ?_
  intro η hη hη₁ hη₂ hηi
  rw [add_comm]
  exact sf_glued_cost P R Q π η hπ₁ hπ₂ hη₁ hη₂ hπi hηi ht

private lemma sf_cost_limit {n : ℕ} (P : ℕ → Measure (Vec n))
    (R Q : Measure (Vec n))
    [IsProbabilityMeasure R] [IsProbabilityMeasure Q]
    (hP : ∀ m, IsProbabilityMeasure (P m) ∧ Integrable (fun x => eucSqNorm x) (P m))
    (hR : Integrable (fun x => eucSqNorm x) R)
    (hQ : Integrable (fun x => eucSqNorm x) Q)
    (h : Tendsto (fun m => w2Sq (P m) R) atTop (𝓝 0)) :
    Tendsto (fun m => w2Sq (P m) Q) atTop (𝓝 (w2Sq R Q)) := by
  let w := w2Sq R Q
  have hw : 0 ≤ w := w2Sq_nonneg _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  let t := ε / (4 * (w + 1))
  have ht : 0 < t := by unfold t; positivity
  have htw : t * w ≤ ε / 4 := by
    have he : t * (w + 1) = ε / 4 := by
      have hw' : 0 < w + 1 := by positivity
      unfold t
      field_simp
    linarith
  have hlim : Tendsto (fun m => (1 + 1 / t) * w2Sq (P m) R) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 1 + 1 / t)).mul h
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε))] with m hm
  haveI : IsProbabilityMeasure (P m) := (hP m).1
  have h₁ := sf_cost_perturb (P m) R Q (hP m).2 hR hQ ht
  have h₂ := sf_cost_perturb R (P m) Q hR (hP m).2 hQ ht
  have hsymm : w2Sq R (P m) = w2Sq (P m) R :=
    w2SqWith_symm (sqDist := fun x y : Vec n => eucSqNorm (x - y))
      eucSqNorm_sub_comm
      (measurable_eucSqNorm.comp (measurable_fst.sub measurable_snd)) R (P m)
  rw [hsymm] at h₂
  change (1 + 1 / t) * w2Sq (P m) R < ε / 2 at hm
  change w2Sq (P m) Q ≤ (1 + 1 / t) * w2Sq (P m) R + (1 + t) * w at h₁
  change w ≤ (1 + 1 / t) * w2Sq (P m) R + (1 + t) * w2Sq (P m) Q at h₂
  rw [Real.dist_eq, abs_lt]
  change -ε < w2Sq (P m) Q - w ∧ w2Sq (P m) Q - w < ε
  constructor
  · rcases le_total (w2Sq (P m) Q) w with hle | hle
    · have hh := mul_le_mul_of_nonneg_left hle ht.le
      linarith only [hm, h₂, hh, htw, hε]
    · linarith
  · linarith only [hm, h₁, htw, hε]

private lemma sf_q_limit (hW2Conv : VillaniW2Convergence)
    {n : ℕ} {p : ℕ → Vec n → ℝ} {f D : Vec n → ℝ}
    (hf : EvenIsotropicLogConcave f)
    (hiso : ∀ m, EvenIsotropicLogConcave (p m))
    (hc : ∀ m, Continuous (p m)) (hp : ∀ m x, 0 < p m x)
    (hD : Integrable (fun x => 2 * Real.sqrt (D x) + (D x) ^ 2) volume)
    (hlim : ∀ᵐ x ∂volume, (∀ m, p m x ≤ D x) ∧
      Tendsto (fun m => p m x) atTop (𝓝 (f x))) :
    Tendsto (fun m => sfQ (p m)) atTop (𝓝 (sfQ f)) := by
  let P := fun m => lawOfDensity (p m)
  let R := lawOfDensity f
  haveI : IsProbabilityMeasure R :=
    isProbabilityMeasure_lawOfDensity hf.nonneg hf.integrable hf.mass
  have hP : ∀ m, IsProbabilityMeasure (P m) ∧
      Integrable (fun x => eucSqNorm x) (P m) := by
    intro m
    exact ⟨isProbabilityMeasure_lawOfDensity (hiso m).nonneg
      (hiso m).integrable (hiso m).mass, (sf_isotropic_second (hiso m)).1⟩
  have hR : Integrable (fun x => eucSqNorm x) R := (sf_isotropic_second hf).1
  have hmoment : Tendsto (fun m => ∫ x, eucSqNorm x ∂(P m)) atTop
      (𝓝 (∫ x, eucSqNorm x ∂R)) := by
    have he : ∀ m, (∫ x, eucSqNorm x ∂(P m)) = (n : ℝ) :=
      fun m => (sf_isotropic_second (hiso m)).2
    have he' : (∫ x, eucSqNorm x ∂R) = (n : ℝ) := (sf_isotropic_second hf).2
    simp only [he, he']
    exact tendsto_const_nhds
  have hw := hW2Conv P R hP inferInstance hR
    (sf_weak_limit hf hc hp hD hlim) hmoment
  exact (sf_cost_limit P R (uniformCubeMeasure n) hP hR
    (sf_cube_moments n).1 hw).div_const (n : ℝ)

open MeasureTheory.Measure in
private lemma sf_scaled_mass {n : ℕ} {f : Vec n → ℝ}
    (hf : (∫ x, f x) = 1) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Vec n → ℝ, (∫ x, g x) = 1 →
      (∫ x : Vec n, g (a • x)) = C := by
  refine ⟨∫ x : Vec n, f (a • x), ?_, ?_⟩
  · rw [integral_comp_smul, hf]
    simp only [smul_eq_mul, mul_one] <;> positivity
  · intro g hg
    rw [integral_comp_smul, hg, integral_comp_smul, hf]

private lemma sf_log_chord {n : ℕ} {p : Vec n → ℝ}
    (hf : EvenIsotropicLogConcave p) (hp : ∀ x, 0 < p x)
    (x y : Vec n) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (1 - t) * Real.log (p x) + t * Real.log (p y) ≤
      Real.log (p ((1 - t) • x + t • y)) := by
  have hx := hp x
  have hy := hp y
  have h := Real.log_le_log
    (show 0 < p x ^ (1 - t) * p y ^ t by positivity)
    (hf.logConcave x y t ht ht')
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hx, Real.log_rpow hy] at h
  exact h

private lemma sf_log_peak {n : ℕ} {p : Vec n → ℝ}
    (hf : EvenIsotropicLogConcave p) (hp : ∀ x, 0 < p x) (x : Vec n) :
    Real.log (p x) ≤ Real.log (p 0) := by
  have h := sf_log_chord hf hp x (-x) (1 / 2) (by norm_num) (by norm_num)
  rw [hf.even, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    smul_neg, add_neg_cancel] at h
  linarith

private lemma sf_uniform_peak {n : ℕ} {f : Vec n → ℝ}
    {p : ℕ → Vec n → ℝ} (hf : EvenIsotropicLogConcave f)
    (hiso : ∀ m, EvenIsotropicLogConcave (p m))
    (hp : ∀ m x, 0 < p m x)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun m => p m x) atTop (𝓝 (f x))) :
    ∃ B : ℝ, 0 < B ∧ ∀ m, p m 0 ≤ B := by
  classical
  let good : Vec n → Prop := fun x =>
    Tendsto (fun m => p m x) atTop (𝓝 (f x))
  let F : Vec n → ℝ := fun x => if good x then f x else 0
  have hF : (∫ x, F x) = 1 := by
    refine Eq.trans ?_ hf.mass
    apply integral_congr_ae
    filter_upwards [hlim] with x hx
    exact if_pos (show good x from hx)
  obtain ⟨C, hC, hscale⟩ := sf_scaled_mass hF 2 (by norm_num)
  have hex : ∃ x : Vec n, good x ∧ F ((2 : ℝ) • x) ≠ 0 := by
    by_contra h
    have hz : (∫ x : Vec n, F ((2 : ℝ) • x)) = 0 := by
      calc
        _ = ∫ _x : Vec n, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hlim] with x hx
          by_contra hn
          exact h ⟨x, hx, hn⟩
        _ = 0 := by simp
    exact hC.ne (hz.symm.trans (hscale F hF))
  obtain ⟨x, hx, hne⟩ := hex
  let y := (2 : ℝ) • x
  change F y ≠ 0 at hne
  have hy : good y := by
    by_contra h
    exact hne (if_neg h)
  have hfy : f y ≠ 0 := by
    simpa only [F, if_pos hy] using hne
  change Tendsto (fun m => p m x) atTop (𝓝 (f x)) at hx
  change Tendsto (fun m => p m y) atTop (𝓝 (f y)) at hy
  let b := (f x) ^ 2 / f y
  have ht : Tendsto (fun m => (p m x) ^ 2 / p m y) atTop (𝓝 b) :=
    (hx.pow 2).div hy hfy
  have hb : b < |b| + 1 := by linarith [le_abs_self b]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hb))
  let S := ∑ j ∈ Finset.range N, p j 0
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => (hp j 0).le
  refine ⟨|b| + 1 + S, by positivity, ?_⟩
  intro m
  by_cases hm : N ≤ m
  · have h := sf_log_chord (hiso m) (hp m) 0 y (1 / 2)
      (by norm_num) (by norm_num)
    have he : (1 - (1 / 2 : ℝ)) • (0 : Vec n) + (1 / 2 : ℝ) • y = x := by
      unfold y
      rw [smul_zero, zero_add, smul_smul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    rw [he] at h
    have hmul : p m 0 * p m y ≤ (p m x) ^ 2 := by
      have hh := Real.exp_le_exp.mpr
        (show Real.log (p m 0) + Real.log (p m y) ≤
          Real.log (p m x) + Real.log (p m x) by linarith only [h])
      rw [Real.exp_add, Real.exp_add, Real.exp_log (hp m 0),
        Real.exp_log (hp m y), Real.exp_log (hp m x)] at hh
      simpa only [pow_two] using hh
    have hle := (le_div_iff₀ (hp m y)).mpr hmul
    exact hle.trans ((hN m hm).le.trans (le_add_of_nonneg_right hS))
  · have hle : p m 0 ≤ S :=
      Finset.single_le_sum (f := fun j => p j 0)
        (fun j _ => (hp j 0).le) (Finset.mem_range.mpr (by omega))
    exact hle.trans (le_add_of_nonneg_left (by positivity))

private lemma sf_level_radius {n : ℕ} {p : Vec n → ℝ}
    (hf : EvenIsotropicLogConcave p) (hp : ∀ x, 0 < p x)
    {C : ℝ} (hC : 0 < C)
    (hscale : ∀ g : Vec n → ℝ, (∫ x, g x) = 1 →
      (∫ x : Vec n, g ((1 / 2 : ℝ) • x)) = C)
    (x : Vec n) (i : Fin n)
    (hx : Real.log (p 0) - 1 ≤ Real.log (p x)) :
    (x i) ^ 2 ≤ 8 * Real.exp 1 * C + 2 := by
  let w : Vec n → Vec n := fun z => (1 / 2 : ℝ) • (x + z)
  let g : Vec n → ℝ := fun z => (z i) ^ 2 * p z
  let F : Vec n → ℝ := fun z => g (w z)
  have hg : (∫ z, g z) = 1 := by
    simpa [g, pow_two] using hf.cov_eq_id i i
  have hgi : Integrable g volume := by
    by_contra h
    rw [integral_undef h] at hg
    norm_num at hg
  have hF : (∫ z, F z) = C := by
    let G : Vec n → ℝ := fun z => g ((1 / 2 : ℝ) • z)
    change (∫ z : Vec n, G (x + z)) = C
    rw [integral_add_left_eq_self]
    exact hscale g hg
  have hFi : Integrable F volume := by
    by_contra h
    rw [integral_undef h] at hF
    exact hC.ne hF
  have hdom : ∀ z, p z ≤ Real.exp 1 * p (w z) := by
    intro z
    have h := sf_log_chord hf hp x z (1 / 2) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← smul_add] at h
    have hz := sf_log_peak hf hp z
    have hlog : Real.log (p z) ≤ 1 + Real.log (p (w z)) := by
      unfold w
      linarith only [h, hx, hz]
    have he := Real.exp_le_exp.mpr hlog
    rw [Real.exp_add, Real.exp_log (hp z), Real.exp_log (hp (w z))] at he
    exact he
  have hpoint : ∀ z, (x i) ^ 2 * p z ≤
      (8 * Real.exp 1) * F z + 2 * g z := by
    intro z
    have hw : w z i = (x i + z i) / 2 := by
      simp only [w, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hs : (x i) ^ 2 ≤ 8 * (w z i) ^ 2 + 2 * (z i) ^ 2 := by
      rw [hw]
      nlinarith only [sq_nonneg (x i + 2 * z i)]
    have h₁ := mul_le_mul_of_nonneg_right hs (hp z).le
    have h₂ := mul_le_mul_of_nonneg_left (hdom z) (sq_nonneg (w z i))
    unfold F g
    linarith only [h₁, h₂]
  have hint : (∫ z, (x i) ^ 2 * p z) ≤
      ∫ z, (8 * Real.exp 1) * F z + 2 * g z :=
    integral_mono (hf.integrable.const_mul _)
      ((hFi.const_mul _).add (hgi.const_mul _)) hpoint
  rw [integral_const_mul, hf.mass, integral_add (hFi.const_mul _) (hgi.const_mul _),
    integral_const_mul, integral_const_mul, hF, hg] at hint
  linarith only [hint]

private lemma sf_log_decay {n : ℕ} {p : Vec n → ℝ}
    (hf : EvenIsotropicLogConcave p) (hp : ∀ x, 0 < p x)
    {R : ℝ} (hR : 0 < R)
    (hlevel : ∀ y : Vec n, ∀ i : Fin n,
      Real.log (p 0) - 1 ≤ Real.log (p y) → |y i| < R)
    (x : Vec n) (i : Fin n) :
    |x i| ≤ R * (1 + Real.log (p 0) - Real.log (p x)) := by
  have hpeak := sf_log_peak hf hp x
  rcases le_or_gt |x i| R with h | h
  · exact h.trans (le_mul_of_one_le_right hR.le (by linarith))
  have hx : 0 < |x i| := hR.trans h
  let t := R / |x i|
  have ht : 0 < t := div_pos hR hx
  have ht' : t < 1 := (div_lt_one hx).mpr h
  have he : |(t • x) i| = R := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
    exact div_mul_cancel₀ _ hx.ne'
  have hgap : Real.log (p (t • x)) < Real.log (p 0) - 1 := by
    by_contra! hh
    exact (hlevel (t • x) i hh).ne he
  have hc := sf_log_chord hf hp 0 x t ht ht'
  rw [smul_zero, zero_add] at hc
  have hd : 1 ≤ t * (Real.log (p 0) - Real.log (p x)) := by
    linarith only [hgap, hc]
  have hm := mul_le_mul_of_nonneg_left hd hx.le
  have htR : |x i| * t = R := mul_div_cancel₀ _ hx.ne'
  rw [← mul_assoc, htR, mul_one] at hm
  linarith only [hm, hR]

private def sfProfile (n : ℕ) (b : ℝ) (x : Vec n) : ℝ :=
  Real.exp (-(∑ i : Fin n, max (|x i| - 1) 0 / b))

private lemma sf_profile_integrable (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (sfProfile n b) volume := by
  let g : ℝ → ℝ := fun t => Real.exp (-(max (|t| - 1) 0 / b))
  have hg : (∫ t, g t) = 2 * (1 + b) := by
    have he : g = fun t => (2 * (1 + b)) * optRawDensity b t := by
      funext t
      unfold g optRawDensity
      rw [neg_div, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * (1 + b) ≠ 0)]
    rw [he, integral_const_mul, (optRawDensity_formulas hb).2.2.1, mul_one]
  have he : sfProfile n b = fun x => ∏ i : Fin n, g (x i) := by
    funext x
    unfold sfProfile g
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hint : (∫ x, sfProfile n b x) = (2 * (1 + b)) ^ n := by
    rw [he]
    refine (integral_fintype_prod_volume_eq_prod
      (E := fun _ : Fin n => ℝ) (fun _ => g)).trans ?_
    simp [hg]
  by_contra h
  rw [integral_undef h] at hint
  exact (show 0 < (2 * (1 + b)) ^ n by positivity).ne hint

private lemma sf_profile_envelope (n : ℕ) {b K : ℝ} (hb : 0 < b) (hK : 0 < K) :
    Integrable (fun x : Vec n =>
      2 * Real.sqrt (K * (sfProfile n b x) ^ 2) +
        (K * (sfProfile n b x) ^ 2) ^ 2) volume := by
  let G := sfProfile n b
  have hG : Integrable G volume := sf_profile_integrable n hb
  have hc : Continuous G := by
    unfold G sfProfile
    fun_prop
  have hm : Continuous (fun x : Vec n =>
      2 * Real.sqrt (K * (G x) ^ 2) + (K * (G x) ^ 2) ^ 2) := by
    fun_prop
  refine (hG.const_mul (2 * Real.sqrt K + K ^ 2)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with x
  have hg : 0 ≤ G x := (Real.exp_pos _).le
  have hg1 : G x ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    exact Finset.sum_nonneg fun i _ =>
      div_nonneg (le_max_right _ _) hb.le
  have hg2 : (G x) ^ 2 ≤ G x := by nlinarith
  have hg4 : ((G x) ^ 2) ^ 2 ≤ G x := by
    exact (pow_le_pow_left₀ (sq_nonneg _) hg2 2).trans hg2
  change ‖2 * Real.sqrt (K * (G x) ^ 2) + (K * (G x) ^ 2) ^ 2‖ ≤
    (2 * Real.sqrt K + K ^ 2) * G x
  rw [Real.norm_of_nonneg (by positivity), Real.sqrt_mul hK.le,
    Real.sqrt_sq hg, mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hg4 (sq_nonneg K)]

private lemma sf_profile_bound {n : ℕ} {p : Vec n → ℝ}
    (hp : ∀ x, 0 < p x) {R B : ℝ} (hR : 0 < R) (hB : p 0 ≤ B)
    (hn : 1 ≤ n)
    (hdec : ∀ x : Vec n, ∀ i : Fin n,
      |x i| ≤ R * (1 + Real.log (p 0) - Real.log (p x))) (x : Vec n) :
    p x ≤ (Real.exp 1 * B) * (sfProfile n (2 * (n : ℝ) * R) x) ^ 2 := by
  let b := 2 * (n : ℝ) * R
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb : 0 < b := by unfold b; positivity
  let s := ∑ i : Fin n, max (|x i| - 1) 0 / b
  have hs : s ≤ (1 + Real.log (p 0) - Real.log (p x)) / 2 := by
    unfold s
    rw [← Finset.sum_div]
    apply (div_le_iff₀ hb).mpr
    calc
      (∑ i : Fin n, max (|x i| - 1) 0) ≤
          ∑ _i : Fin n, R * (1 + Real.log (p 0) - Real.log (p x)) := by
        apply Finset.sum_le_sum
        intro i _
        exact (max_le (sub_le_self _ zero_le_one) (abs_nonneg _)).trans (hdec x i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold b
        ring
  have hlog : Real.log (p x) ≤
      1 + Real.log (p 0) + (-s + -s) := by linarith only [hs]
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (hp x), Real.exp_add, Real.exp_add, Real.exp_add,
    Real.exp_log (hp 0), ← pow_two] at h
  change p x ≤ (Real.exp 1 * B) * (Real.exp (-s)) ^ 2
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le) (sq_nonneg _))

private lemma sf_uniform_envelope {n : ℕ} (hn : 1 ≤ n)
    {f : Vec n → ℝ} {p : ℕ → Vec n → ℝ}
    (hf : EvenIsotropicLogConcave f)
    (hiso : ∀ m, EvenIsotropicLogConcave (p m))
    (hp : ∀ m x, 0 < p m x)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun m => p m x) atTop (𝓝 (f x))) :
    ∃ D : Vec n → ℝ,
      Integrable (fun x => 2 * Real.sqrt (D x) + (D x) ^ 2) volume ∧
      ∀ x m, p m x ≤ D x := by
  obtain ⟨B, hB, hpeak⟩ := sf_uniform_peak hf hiso hp hlim
  obtain ⟨C, hC, hscale⟩ := sf_scaled_mass hf.mass (1 / 2) (by norm_num)
  let R := Real.sqrt (8 * Real.exp 1 * C + 2) + 1
  have hR : 0 < R := by unfold R; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let b := 2 * (n : ℝ) * R
  have hb : 0 < b := by unfold b; positivity
  let K := Real.exp 1 * B
  have hK : 0 < K := by unfold K; positivity
  refine ⟨fun x => K * (sfProfile n b x) ^ 2,
    sf_profile_envelope n hb hK, ?_⟩
  intro x m
  have hlevel : ∀ y : Vec n, ∀ i : Fin n,
      Real.log (p m 0) - 1 ≤ Real.log (p m y) → |y i| < R := by
    intro y i hy
    have hs := sf_level_radius (hiso m) (hp m) hC hscale y i hy
    have hle : |y i| ≤ Real.sqrt (8 * Real.exp 1 * C + 2) := by
      apply sf_sq_bound (Real.sqrt_nonneg _)
      rw [sq_abs, Real.sq_sqrt (by positivity)]
      exact hs
    unfold R
    linarith only [hle]
  exact sf_profile_bound (hp m) hR (hpeak m) hn
    (sf_log_decay (hiso m) (hp m) hR hlevel) x

private lemma sf_smooth_ae {n : ℕ} (hn : 1 ≤ n)
    {f : Vec n → ℝ} (hf : EvenIsotropicLogConcave f) :
    ∃ V : ℕ → Vec n → ℝ,
      (∀ m, (∃ α β : ℝ, SmoothStrongPotential (V m) α β) ∧
        EvenIsotropicLogConcave (fun x => Real.exp (-V m x))) ∧
      ∀ᵐ x ∂volume, Tendsto (fun m => Real.exp (-V m x)) atTop (𝓝 (f x)) :=
  even_smooth_ae_approx hn hf

private lemma sf_mollification {n : ℕ} (hn : 1 ≤ n)
    {f : Vec n → ℝ} (hf : EvenIsotropicLogConcave f) :
    ∃ (V : ℕ → Vec n → ℝ) (D : Vec n → ℝ),
      (∀ m, (∃ α β : ℝ, SmoothStrongPotential (V m) α β) ∧
        EvenIsotropicLogConcave (fun x => Real.exp (-V m x))) ∧
      Integrable (fun x => 2 * Real.sqrt (D x) + (D x) ^ 2) volume ∧
      (∀ᵐ x ∂volume, (∀ m, Real.exp (-V m x) ≤ D x) ∧
        Tendsto (fun m => Real.exp (-V m x)) atTop (𝓝 (f x))) := by
  obtain ⟨V, hV, hlim⟩ := sf_smooth_ae hn hf
  obtain ⟨D, hD, hbound⟩ := sf_uniform_envelope
    (p := fun m x => Real.exp (-V m x)) hn hf
    (fun m => (hV m).2) (fun m x => Real.exp_pos _) hlim
  refine ⟨V, D, hV, hD, ?_⟩
  filter_upwards [hlim] with x hx
  exact ⟨hbound x, hx⟩

private lemma sf_density_approximation (hW2Conv : VillaniW2Convergence)
    {n : ℕ} (hn : 1 ≤ n) {f : Vec n → ℝ} (hf : EvenIsotropicLogConcave f) :
    ∃ (V : ℕ → Vec n → ℝ) (D : Vec n → ℝ),
      (∀ m, (∃ α β : ℝ, SmoothStrongPotential (V m) α β) ∧
        EvenIsotropicLogConcave (fun x => Real.exp (-V m x))) ∧
      Integrable (fun x => 2 * Real.sqrt (D x) + (D x) ^ 2) volume ∧
      (∀ᵐ x ∂volume, (∀ m, Real.exp (-V m x) ≤ D x) ∧
        Tendsto (fun m => Real.exp (-V m x)) atTop (𝓝 (f x))) ∧
      Tendsto (fun m => sfQ (fun x => Real.exp (-V m x)))
        atTop (𝓝 (sfQ f)) := by
  obtain ⟨V, D, hV, hD, hlim⟩ := sf_mollification hn hf
  refine ⟨V, D, hV, hD, hlim, ?_⟩
  have hc : ∀ m, Continuous (fun x => Real.exp (-V m x)) := by
    intro m
    obtain ⟨α, β, hv⟩ := (hV m).1
    exact Real.continuous_exp.comp hv.smooth.continuous.neg
  exact sf_q_limit hW2Conv hf (fun m => (hV m).2) hc
    (fun m x => Real.exp_pos _) hD hlim

private lemma sf_smooth_approximation (hW2Conv : VillaniW2Convergence)
    {n : ℕ} (hn : 1 ≤ n) {f : Vec n → ℝ} (hf : EvenIsotropicLogConcave f) :
    ∃ V : ℕ → Vec n → ℝ,
      (∀ m, (∃ α β : ℝ, SmoothStrongPotential (V m) α β) ∧
        EvenIsotropicLogConcave (fun x => Real.exp (-V m x)) ∧
        (∫ x, eucSqNorm x ∂(lawOfDensity (fun y => Real.exp (-V m y)))) = (n : ℝ) ∧
        0 < sfQ (fun x => Real.exp (-V m x)) ∧
        sfQ (fun x => Real.exp (-V m x)) ≤ 2) ∧
      Tendsto (fun m => diffEntropy (fun x => Real.exp (-V m x)))
        atTop (𝓝 (diffEntropy f)) ∧
      Tendsto (fun m => sfQ (fun x => Real.exp (-V m x)))
        atTop (𝓝 (sfQ f)) := by
  obtain ⟨V, D, hV, hD, hlim, hq⟩ := sf_density_approximation hW2Conv hn hf
  let p := fun (m : ℕ) (x : Vec n) => Real.exp (-V m x)
  have hc : ∀ m, Continuous (p m) := by
    intro m
    obtain ⟨α, β, hv⟩ := (hV m).1
    exact Real.continuous_exp.comp hv.smooth.continuous.neg
  have hp : ∀ m x, 0 < p m x := fun m x => Real.exp_pos _
  refine ⟨V, ?_, sf_entropy_limit hc hp hD hlim, hq⟩
  intro m
  exact ⟨(hV m).1, (hV m).2, sf_smooth_moments hn (hV m).2 (hc m) (hp m)⟩

/-- **Section 10, eq. (1.2) (`theorem_1_1_shortfall`):**
Combines `lemma_7_1`, `lemma_8_1`, `lemma_9_1`, `lemma_10_1`, even Gaussian Poincaré,
Gaussian divergence pairing, and Gaussian smoothing + whitening approximation. -/
theorem theorem_1_1_shortfall_proof
    (hKM : KippMilmanInputs)
    (hGauss : GaussianSobolevInputs)
    (hW2Conv : VillaniW2Convergence) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (f : Vec n → ℝ),
        EvenIsotropicLogConcave f →
        (1 / 2) * Real.log 12 - diffEntropy f / (n : ℝ) ≤
          C * shortfallRate (w2Sq (lawOfDensity f) (uniformCubeMeasure n) / (n : ℝ)) := by
  obtain ⟨C, hC, hsmooth⟩ := sf_smooth_shortfall hKM hGauss
  refine ⟨C, hC, ?_⟩
  intro n hn f hf
  obtain ⟨V, hV, hent, hq⟩ := sf_smooth_approximation hW2Conv hn hf
  have hq0 : 0 ≤ sfQ f := div_nonneg (w2Sq_nonneg _ _) (by positivity)
  have hr := sf_rate_tendsto hq0 (fun m => (hV m).2.2.2) hq
  have hl : Tendsto (fun m => (1 / 2 : ℝ) * Real.log 12 -
      diffEntropy (fun x => Real.exp (-V m x)) / (n : ℝ)) atTop
      (𝓝 ((1 / 2 : ℝ) * Real.log 12 - diffEntropy f / (n : ℝ))) :=
    tendsto_const_nhds.sub (hent.div_const _)
  have hu : Tendsto (fun m => C * shortfallRate (sfQ (fun x => Real.exp (-V m x))))
      atTop (𝓝 (C * shortfallRate (sfQ f))) :=
    tendsto_const_nhds.mul hr
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards with m
  obtain ⟨⟨α, β, hv⟩, hfm, hm, hp, hb⟩ := hV m
  exact hsmooth n hn (V m) α β hv hfm hm hp hb

private lemma sf_cube_cast {d k : ℕ} (h : d = k) :
    (uniformCubeMeasure k).map (fun x i => x (Fin.cast h i)) = uniformCubeMeasure d := by
  subst d
  change (uniformCubeMeasure k).map id = uniformCubeMeasure k
  simp

private lemma sf_split_zero (k : ℕ) (μ : Measure (Vec (0 + k)))
    [IsProbabilityMeasure μ] :
    splitTargetLaw (n := 0) (k := k) μ = uniformCubeMeasure (0 + k) := by
  let P : Measure (Vec 0) := μ.map (splitLeft (n := 0) (k := k))
  have hm : Measurable (splitLeft (n := 0) (k := k)) := by
    have he : splitLeft (n := 0) (k := k) = fun _ => (0 : Vec 0) := by
      funext x
      exact Subsingleton.elim _ _
    rw [he]
    exact measurable_const
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_map_of_measurable μ hm
  let e : Vec k → Vec (0 + k) := fun x i => x (Fin.cast (Nat.zero_add k) i)
  have he : Measurable e := by
    unfold e
    fun_prop
  have hjoin : (fun z : Vec 0 × Vec k => joinVec z.1 z.2) = e ∘ Prod.snd := by
    funext z i
    have hi : Fin.natAdd 0 (Fin.cast (Nat.zero_add k) i) = i := by
      apply Fin.ext
      simp
    change Fin.append z.1 z.2 i = z.2 (Fin.cast (Nat.zero_add k) i)
    calc
      Fin.append z.1 z.2 i =
          Fin.append z.1 z.2 (Fin.natAdd 0 (Fin.cast (Nat.zero_add k) i)) :=
        congrArg (Fin.append z.1 z.2) hi.symm
      _ = _ := by
        have happ : ∀ (m : ℕ) (x : Vec m) (y : Vec k) (j : Fin k),
            Fin.append x y (Fin.natAdd m j) = y j := by
          intro m x y j
          simp
        exact happ 0 z.1 z.2 (Fin.cast (Nat.zero_add k) i)
  have hmap : (P.prod (uniformCubeMeasure k)).map Prod.snd = uniformCubeMeasure k := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs]
    have hpre : (Prod.snd : Vec 0 × Vec k → Vec k) ⁻¹' s = Set.univ ×ˢ s := by
      ext z
      simp
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  change (P.prod (uniformCubeMeasure k)).map
    (fun z : Vec 0 × Vec k => joinVec z.1 z.2) = _
  rw [hjoin, ← Measure.map_map he measurable_snd, hmap]
  exact sf_cube_cast (Nat.zero_add k)

private lemma sf_sum_zero (k : ℕ) (g : Fin (0 + k) → ℝ) :
    (∑ i : Fin k, g (Fin.natAdd 0 i)) = ∑ i : Fin (0 + k), g i := by
  refine Fintype.sum_equiv (finCongr (Nat.zero_add k).symm)
    (fun i => g (Fin.natAdd 0 i)) g ?_
  intro i
  apply congrArg g
  apply Fin.ext
  simp

private lemma sf_split_bounds
    (hBrenier : VillaniBrenier)
    (hSZ : SongZhangThm61)
    (hW2Conv : VillaniW2Convergence)
    (hVillani : VillaniSectionInputs) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ f : Vec n → ℝ, EvenIsotropicLogConcave f →
        sfQ f ≤ B * avgZeroDeficit f ∧ sfQ f ≤ B * avgFourthGap f := by
  obtain ⟨B, hB, hsplit⟩ := theorem_1_2_proof hBrenier hSZ hW2Conv hVillani
  refine ⟨B, hB, ?_⟩
  have haux : ∀ k : ℕ, 1 ≤ 0 + k → ∀ f : Vec (0 + k) → ℝ,
      EvenIsotropicLogConcave f →
        sfQ f ≤ B * avgZeroDeficit f ∧ sfQ f ≤ B * avgFourthGap f := by
    intro k hk f hf
    have hk' : 1 ≤ k := by omega
    haveI : IsProbabilityMeasure (lawOfDensity f) :=
      isProbabilityMeasure_lawOfDensity hf.nonneg hf.integrable hf.mass
    obtain ⟨hη, hε⟩ := hsplit 0 k hk' f hf.toIsotropicLogConcave
    have hε' := hε (fun i => (marginalDensity_even_peak hf (Fin.natAdd 0 i)).1)
    rw [sf_split_zero k (lawOfDensity f)] at hη hε'
    have hetaSum :
        (∑ i : Fin k, scalarDeficit (marginalDensity f (Fin.natAdd 0 i))) =
          ∑ i : Fin (0 + k), (1 - 1 / (12 * (marginalDensity f i 0) ^ 2)) := by
      refine (sf_sum_zero k (fun i => scalarDeficit (marginalDensity f i))).trans ?_
      apply Finset.sum_congr rfl
      intro i _
      rw [scalarDeficit, (marginalDensity_even_peak hf i).2.2]
    rw [hetaSum] at hη
    rw [sf_sum_zero k (fourthGap f)] at hε'
    have hn : 0 ≤ ((0 + k : ℕ) : ℝ) := by positivity
    constructor
    · unfold sfQ avgZeroDeficit
      calc
        _ ≤ (B * (∑ i : Fin (0 + k),
            (1 - 1 / (12 * (marginalDensity f i 0) ^ 2)))) / ((0 + k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hη hn
        _ = _ := by ring
    · unfold sfQ avgFourthGap
      calc
        _ ≤ (B * (∑ i : Fin (0 + k), fourthGap f i)) / ((0 + k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hε' hn
        _ = _ := by ring
  intro n
  have h := haux n
  rw [Nat.zero_add] at h
  exact h

private lemma sf_zero_deficit_le_one {n : ℕ} (hn : 1 ≤ n) (f : Vec n → ℝ) :
    avgZeroDeficit f ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : (∑ i : Fin n, (1 - 1 / (12 * (marginalDensity f i 0) ^ 2))) ≤
      ∑ _i : Fin n, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact sub_le_self _ (by positivity)
  unfold avgZeroDeficit
  calc
    _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      exact one_div_mul_cancel hn'.ne'

private lemma sf_abs_bound {x y U A R C : ℝ}
    (hy : 0 ≤ y) (hA : 0 ≤ A) (hU : U ≤ C) (hR : A * R ≤ C)
    (hu : x ≤ U * y) (hl : -x ≤ A * (R * y)) :
    |x| ≤ C * y := by
  rw [abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_right hR hy
    linarith
  · exact hu.trans (mul_le_mul_of_nonneg_right hU hy)

private lemma sf_min_bound {x y z C : ℝ}
    (hy : x ≤ C * y) (hz : x ≤ C * z) :
    x ≤ C * min y z := by
  rcases le_total y z with h | h
  · rw [min_eq_left h]
    exact hy
  · rw [min_eq_right h]
    exact hz

/-- **Theorem 1.1 (`th:main`, Section 1):**
Assembles `theorem_1_1_upper_proof`, `theorem_1_1_optimality_proof`,
`theorem_1_1_shortfall_proof`, `theorem_1_2_proof`, `lemma_3_1`, and
`shortfallRate q ≤ C √q` on `0 < q ≤ 2`. -/
theorem theorem_1_1_proof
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
  obtain ⟨U, hU, hu⟩ := theorem_1_1_upper_proof
  obtain ⟨A, hA, hl⟩ := theorem_1_1_shortfall_proof hKM hGauss hW2Conv
  obtain ⟨B, hB, hs⟩ := sf_split_bounds hBrenier hSZ hW2Conv hVillani
  obtain ⟨R, hR, hr⟩ := sf_rate_bounds B hB
  let C := U + A + A * R + A * (R * Real.sqrt B)
  have hC : 0 < C := by unfold C; positivity
  have hUC : U ≤ C := by
    unfold C
    have h₁ : 0 ≤ A * R := by positivity
    have h₂ : 0 ≤ A * (R * Real.sqrt B) := by positivity
    linarith
  have hAC : A ≤ C := by
    unfold C
    have h₁ : 0 ≤ A * R := by positivity
    have h₂ : 0 ≤ A * (R * Real.sqrt B) := by positivity
    linarith
  have hRC : A * R ≤ C := by
    unfold C
    have h₂ : 0 ≤ A * (R * Real.sqrt B) := by positivity
    linarith
  have hBC : A * (R * Real.sqrt B) ≤ C := by
    unfold C
    have h₁ : 0 ≤ A * R := by positivity
    linarith
  refine ⟨C, hC, ?_, theorem_1_1_optimality_proof⟩
  intro n hn f hf
  let q := sfQ f
  let x := diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12
  obtain ⟨hε, hη, huq, huη, huε⟩ := hu n hn f hf
  obtain ⟨hqη, hqε⟩ := hs n hn f hf
  have hq : 0 ≤ q := div_nonneg (w2Sq_nonneg _ _) (by positivity)
  have hqB : q ≤ B := by
    calc
      q ≤ B * avgZeroDeficit f := hqη
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left (sf_zero_deficit_le_one hn f) hB.le
      _ = B := mul_one _
  obtain ⟨hrq, hrq'⟩ := hr q hq hqB
  have hlo : -x ≤ A * shortfallRate q := by
    unfold x
    rw [neg_sub]
    exact hl n hn f hf
  have hqabs : |x| ≤ C * q ^ ((1 : ℝ) / 3) :=
    sf_abs_bound (by positivity) hA.le hUC hRC huq
      (hlo.trans (mul_le_mul_of_nonneg_left hrq' hA.le))
  have hfrom : ∀ y : ℝ, q ≤ B * y → x ≤ U * Real.sqrt y →
      |x| ≤ C * Real.sqrt y := by
    intro y hy hyu
    have hy' : Real.sqrt q ≤ Real.sqrt B * Real.sqrt y := by
      rw [← Real.sqrt_mul hB.le]
      exact Real.sqrt_le_sqrt hy
    apply sf_abs_bound (Real.sqrt_nonneg _) hA.le hUC hBC hyu
    calc
      -x ≤ A * shortfallRate q := hlo
      _ ≤ A * (R * Real.sqrt q) := mul_le_mul_of_nonneg_left hrq hA.le
      _ ≤ A * (R * (Real.sqrt B * Real.sqrt y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy' hR.le) hA.le
      _ = _ := by ring
  have hεabs := hfrom (avgFourthGap f) hqε huε
  have hηabs := hfrom (avgZeroDeficit f) hqη huη
  refine ⟨hε, hη, sf_min_bound hqabs hεabs, sf_min_bound hqabs hηabs, ?_⟩
  exact (hl n hn f hf).trans
    (mul_le_mul_of_nonneg_right hAC (sf_rate_nonneg hq))

end EntropyNearCube.Proofs
