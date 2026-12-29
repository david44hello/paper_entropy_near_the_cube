-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Defs
public import EntropyNearCube.Inputs
public import EntropyNearCube.Proofs.Common

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology BigOperators

namespace EntropyNearCube.Proofs

/-- Gaussian-to-uniform transport constant `c₀ = √(6 / π)`. -/
def c0Const : ℝ := Real.sqrt (6 / Real.pi)

/-- 1D Gaussian-to-uniform increasing map `u₀(x) = c₀ ∫_0^x exp(-t²/2) dt`. -/
def u0Map (x : ℝ) : ℝ := c0Const * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2)

/-- Coordinatewise Gaussian-to-cube transport `T₀(x)_i = u₀(x_i)`. -/
def T0Map (n : ℕ) (x : Vec n) : Vec n := fun i => u0Map (x i)

/-! ### 1D standard Gaussian measure and `stdGaussianMeasure n` factorization -/

private def stdGaussianDensity1D (t : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 2)

private def stdGaussianMeasure1D : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (stdGaussianDensity1D t))

private lemma c0Const_pos_gg : 0 < c0Const := by
  unfold c0Const
  exact Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)

private lemma c0Const_sq_gg : c0Const ^ 2 = 6 / Real.pi := by
  unfold c0Const
  exact Real.sq_sqrt (div_nonneg (by norm_num) Real.pi_pos.le)

private lemma stdGaussianDensity1D_pos (t : ℝ) : 0 < stdGaussianDensity1D t := by
  unfold stdGaussianDensity1D
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

private lemma stdGaussianDensity1D_nonneg (t : ℝ) : 0 ≤ stdGaussianDensity1D t :=
  (stdGaussianDensity1D_pos t).le

private lemma rpow_neg_half_eq_inv_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt a := by
  rw [neg_div, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, one_div]

private lemma integral_exp_neg_sq_div_two :
    (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
  have h := integral_gaussian (1 / 2 : ℝ)
  have heq : (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) = fun t => Real.exp (-t ^ 2 / 2) := by
    ext t; congr 1; ring
  rw [heq] at h
  rw [h]; congr 1; ring

private lemma integrable_exp_neg_sq_div_two :
    Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2)) volume := by
  have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have heq : (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) = fun t => Real.exp (-t ^ 2 / 2) := by
    ext t; congr 1; ring
  rwa [heq] at h

private lemma integrable_stdGaussianDensity1D : Integrable stdGaussianDensity1D volume :=
  integrable_exp_neg_sq_div_two.const_mul _

private lemma integral_stdGaussianDensity1D : (∫ t : ℝ, stdGaussianDensity1D t) = 1 := by
  unfold stdGaussianDensity1D
  rw [integral_const_mul, integral_exp_neg_sq_div_two,
    rpow_neg_half_eq_inv_sqrt (by positivity : 0 < 2 * Real.pi)]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']

private instance : IsProbabilityMeasure stdGaussianMeasure1D := by
  constructor
  rw [stdGaussianMeasure1D, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_stdGaussianDensity1D
      (ae_of_all _ stdGaussianDensity1D_nonneg),
    integral_stdGaussianDensity1D, ENNReal.ofReal_one]

private lemma integrable_sq_stdGaussianDensity1D :
    Integrable (fun t : ℝ => t ^ 2 * stdGaussianDensity1D t) volume := by
  have hdom : Integrable (fun t : ℝ => Real.exp (-(1 / 4 : ℝ) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  refine (hdom.const_mul (4 * (2 * Real.pi) ^ (-(1 : ℝ) / 2))).mono' ?_ (ae_of_all _ fun t => ?_)
  · exact ((continuous_pow 2).mul (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (stdGaussianDensity1D_nonneg t))]
    unfold stdGaussianDensity1D
    have hexp : Real.exp (-t ^ 2 / 2) =
        Real.exp (-(1 / 4 : ℝ) * t ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpoly : t ^ 2 * Real.exp (-(1 / 4 : ℝ) * t ^ 2) ≤ 4 := by
      have h1 : (1 / 4 : ℝ) * t ^ 2 + 1 ≤ Real.exp ((1 / 4 : ℝ) * t ^ 2) := by
        linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * t ^ 2)]
      rw [show -(1 / 4 : ℝ) * t ^ 2 = -((1 / 4 : ℝ) * t ^ 2) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith
    have hc : 0 ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) :=
      (Real.rpow_pos_of_pos (by positivity) _).le
    rw [hexp]
    calc t ^ 2 * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          (Real.exp (-(1 / 4 : ℝ) * t ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)))
        = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (t ^ 2 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) *
            Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by ring
      _ ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * 4 * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
          gcongr
      _ = 4 * (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by ring

private lemma integrable_sq_stdGaussianMeasure1D :
    Integrable (fun t : ℝ => t ^ 2) stdGaussianMeasure1D := by
  unfold stdGaussianMeasure1D
  have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal (stdGaussianDensity1D t)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).measurable
  rw [integrable_withDensity_iff_integrable_smul₀' (f := fun t => ENNReal.ofReal (stdGaussianDensity1D t))
    hmeas.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_sq_stdGaussianDensity1D.congr (ae_of_all _ fun t => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (stdGaussianDensity1D_nonneg t), smul_eq_mul, mul_comm]

private lemma stdGaussianDensity_eq_prod (n : ℕ) (x : Vec n) :
    stdGaussianDensity n x = ∏ i : Fin n, stdGaussianDensity1D (x i) := by
  unfold stdGaussianDensity stdGaussianDensity1D eucSqNorm
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_neg_distrib, ← Finset.sum_div]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  congr 1; ring

private lemma stdGaussianMeasure_eq_pi (n : ℕ) :
    stdGaussianMeasure n = Measure.pi (fun _ : Fin n => stdGaussianMeasure1D) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [stdGaussianMeasure, lawOfDensity, withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind_real : (Set.univ.pi s).indicator (stdGaussianDensity n) =
      fun x => ∏ i : Fin n, (s i).indicator stdGaussianDensity1D (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, stdGaussianDensity_eq_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i, hi⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Set.indicator_of_notMem hi]
  have hint_full : Integrable (stdGaussianDensity n) volume := by
    have heq : stdGaussianDensity n = fun x => ∏ i : Fin n, stdGaussianDensity1D (x i) :=
      funext (stdGaussianDensity_eq_prod n)
    rw [heq]
    simpa [volume_pi] using (Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
      fun _ => integrable_stdGaussianDensity1D)
  have hint_ind : Integrable ((Set.univ.pi s).indicator (stdGaussianDensity n)) volume :=
    hint_full.indicator (MeasurableSet.univ_pi hs)
  have hnn_ind : ∀ x : Vec n, 0 ≤ (Set.univ.pi s).indicator (stdGaussianDensity n) x := fun x =>
    Set.indicator_nonneg (fun y _ => by
      rw [stdGaussianDensity_eq_prod]; exact Finset.prod_nonneg fun i _ => stdGaussianDensity1D_nonneg _) x
  have hofReal_ind : (Set.univ.pi s).indicator (fun x : Vec n => ENNReal.ofReal (stdGaussianDensity n x)) =
      fun x => ENNReal.ofReal ((Set.univ.pi s).indicator (stdGaussianDensity n) x) := by
    ext x; by_cases hx : x ∈ Set.univ.pi s <;> simp [Set.indicator, hx]
  rw [hofReal_ind, ← ofReal_integral_eq_lintegral_ofReal hint_ind (ae_of_all _ hnn_ind), hind_real]
  have hpi : (∫ x : Vec n, ∏ i : Fin n, (s i).indicator stdGaussianDensity1D (x i)) =
      ∏ i : Fin n, ∫ u : ℝ, (s i).indicator stdGaussianDensity1D u := by
    simpa [volume_pi] using (MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin n => (volume : Measure ℝ))
      (fun i u => (s i).indicator stdGaussianDensity1D u))
  rw [hpi, ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun u =>
    Set.indicator_nonneg (fun v _ => stdGaussianDensity1D_nonneg v) u)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [stdGaussianMeasure1D, withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  have hofReal_i : (s i).indicator (fun u : ℝ => ENNReal.ofReal (stdGaussianDensity1D u)) =
      fun u => ENNReal.ofReal ((s i).indicator stdGaussianDensity1D u) := by
    ext u; by_cases hu : u ∈ s i <;> simp [Set.indicator, hu]
  rw [hofReal_i, ← ofReal_integral_eq_lintegral_ofReal (integrable_stdGaussianDensity1D.indicator (hs i))
    (ae_of_all _ fun u => Set.indicator_nonneg (fun v _ => stdGaussianDensity1D_nonneg v) u)]

private instance (n : ℕ) : IsProbabilityMeasure (stdGaussianMeasure n) := by
  rw [stdGaussianMeasure_eq_pi n]; infer_instance

private lemma integrable_eucSqNorm_stdGaussian (n : ℕ) :
    Integrable (fun x : Vec n => eucSqNorm x) (stdGaussianMeasure n) := by
  rw [stdGaussianMeasure_eq_pi n]
  unfold eucSqNorm
  refine integrable_finsetSum _ fun i _ => ?_
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussianMeasure1D) i
  exact hmp.integrable_comp_of_integrable integrable_sq_stdGaussianMeasure1D

/-! ### Properties of `u0Map`, `u0Inv`, and `T0Map` -/

private lemma u0Map_hasDerivAt (x : ℝ) :
    HasDerivAt u0Map (c0Const * Real.exp (-x ^ 2 / 2)) x := by
  unfold u0Map
  have hcont : Continuous (fun t : ℝ => Real.exp (-t ^ 2 / 2)) :=
    Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)
  have hd := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  exact hd.const_mul c0Const

private lemma u0Map_continuous : Continuous u0Map :=
  continuous_iff_continuousAt.mpr fun x => (u0Map_hasDerivAt x).continuousAt

private lemma u0Map_strictMono : StrictMono u0Map :=
  strictMono_of_deriv_pos fun x => by
    rw [(u0Map_hasDerivAt x).deriv]
    exact mul_pos c0Const_pos_gg (Real.exp_pos _)

private lemma integral_Ioi_exp_neg_sq_div_two :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2)) = Real.sqrt (Real.pi / 2) := by
  have hfull := integral_exp_neg_sq_div_two
  have hint := integrable_exp_neg_sq_div_two
  have hsym : (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) = 2 * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) := by
    rw [← integral_add_compl measurableSet_Iic hint, compl_Iic, integral_Iic_eq_integral_Iio]
    have hneg : (∫ t in Iio (0 : ℝ), Real.exp (-t ^ 2 / 2)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) := by
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Iio 0)
      have hpre : (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext y; simp
      rw [hpre] at h; rw [← h]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring_nf
    rw [hneg]; ring
  have hsq : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 * Real.pi) / 2)]
    congr 1; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  linarith

private lemma u0Map_tendsto_atTop : Tendsto u0Map atTop (𝓝 (Real.sqrt 3)) := by
  have hlim : Tendsto (fun x : ℝ => ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2))) :=
    intervalIntegral_tendsto_integral_Ioi 0 integrable_exp_neg_sq_div_two.integrableOn tendsto_id
  have h1 := hlim.const_mul c0Const
  rw [integral_Ioi_exp_neg_sq_div_two] at h1
  have hval : c0Const * Real.sqrt (Real.pi / 2) = Real.sqrt 3 := by
    have hnn : 0 ≤ c0Const * Real.sqrt (Real.pi / 2) :=
      mul_nonneg c0Const_pos_gg.le (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hnn]
    congr 1
    rw [mul_pow, c0Const_sq_gg, Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne']; ring
  rwa [hval] at h1

private lemma u0Map_neg (x : ℝ) : u0Map (-x) = -u0Map x := by
  unfold u0Map
  have h : (∫ t in (0 : ℝ)..(-x), Real.exp (-t ^ 2 / 2)) =
      -(∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2)) := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
      (f := fun t : ℝ => Real.exp (-t ^ 2 / 2))
    simp only [neg_zero, even_two, Even.neg_pow] at h1
    rw [intervalIntegral.integral_symm (-x) 0]
    linarith
  rw [h]; ring

private lemma u0Map_tendsto_atBot : Tendsto u0Map atBot (𝓝 (-Real.sqrt 3)) := by
  have h := (u0Map_tendsto_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, u0Map_neg, neg_neg]

private lemma u0Map_range : Set.range u0Map = Ioo (-Real.sqrt 3) (Real.sqrt 3) := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    constructor
    · have hge := u0Map_strictMono.monotone.le_of_tendsto u0Map_tendsto_atBot x
      refine hge.lt_of_ne' fun heq => ?_
      have hlt := u0Map_strictMono (show x - 1 < x by linarith)
      have hge' := u0Map_strictMono.monotone.le_of_tendsto u0Map_tendsto_atBot (x - 1)
      linarith
    · have hle := u0Map_strictMono.monotone.ge_of_tendsto u0Map_tendsto_atTop x
      refine hle.lt_of_ne fun heq => ?_
      have hlt := u0Map_strictMono (show x < x + 1 by linarith)
      have hle' := u0Map_strictMono.monotone.ge_of_tendsto u0Map_tendsto_atTop (x + 1)
      linarith
  · rintro ⟨ha1, ha2⟩
    rcases (u0Map_tendsto_atBot.eventually (gt_mem_nhds ha1)).exists with ⟨x₁, hx₁⟩
    rcases (u0Map_tendsto_atTop.eventually (lt_mem_nhds ha2)).exists with ⟨x₂, hx₂⟩
    have hle : x₁ ≤ x₂ := by
      by_contra h
      have := u0Map_strictMono (not_le.mp h)
      linarith
    rcases intermediate_value_Icc hle u0Map_continuous.continuousOn ⟨hx₁.le, hx₂.le⟩ with ⟨x, _, hx⟩
    exact ⟨x, hx⟩

private lemma u0Map_pushforward : stdGaussianMeasure1D.map u0Map = uniformIntervalMeasure := by
  have hR : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmeas : Measurable u0Map := u0Map_continuous.measurable
  have hprob : IsProbabilityMeasure (stdGaussianMeasure1D.map u0Map) :=
    isProbabilityMeasure_map_of_measurable _ hmeas
  -- CDF of `stdGaussianMeasure1D` is `(u0Map x + √3) / (2 √3)`
  have hcdf : ∀ x : ℝ, (∫ t in Iic x, stdGaussianDensity1D t) =
      (u0Map x + Real.sqrt 3) / (2 * Real.sqrt 3) := by
    intro x
    have hd : ∀ t ∈ Iic x, HasDerivAt (fun y => (u0Map y + Real.sqrt 3) / (2 * Real.sqrt 3))
        (stdGaussianDensity1D t) t := by
      intro t _
      have h1 := ((u0Map_hasDerivAt t).add_const (Real.sqrt 3)).div_const (2 * Real.sqrt 3)
      convert h1 using 1
      unfold stdGaussianDensity1D
      rw [rpow_neg_half_eq_inv_sqrt (by positivity : 0 < 2 * Real.pi)]
      have hratio : c0Const / (2 * Real.sqrt 3) = 1 / Real.sqrt (2 * Real.pi) := by
        have hnn1 : 0 ≤ c0Const / (2 * Real.sqrt 3) := div_nonneg c0Const_pos_gg.le (by positivity)
        have hnn2 : 0 ≤ 1 / Real.sqrt (2 * Real.pi) := by positivity
        rw [← Real.sqrt_sq hnn1, ← Real.sqrt_sq hnn2]
        congr 1
        rw [div_pow, mul_pow, c0Const_sq_gg, Real.sq_sqrt (by norm_num),
          div_pow, one_pow, Real.sq_sqrt (by positivity)]
        field_simp [Real.pi_pos.ne']; ring
      rw [mul_div_right_comm, hratio]
    have hlim : Tendsto (fun y : ℝ => (u0Map y + Real.sqrt 3) / (2 * Real.sqrt 3)) atBot (𝓝 0) := by
      have h := (u0Map_tendsto_atBot.add (tendsto_const_nhds (x := Real.sqrt 3))).div_const (2 * Real.sqrt 3)
      simpa using h
    have h := integral_Iic_of_hasDerivAt_of_tendsto' hd
      integrable_stdGaussianDensity1D.integrableOn hlim
    simpa using h
  -- Evaluate `uniformIntervalMeasure (Iic a)`
  have hu_Iic : ∀ a : ℝ, (∫ z in Iic a, uniformIntervalDensity z) =
      if a ≤ -Real.sqrt 3 then 0
      else if a ≤ Real.sqrt 3 then (a + Real.sqrt 3) / (2 * Real.sqrt 3)
      else 1 := by
    intro a
    have heq : uniformIntervalDensity =
        (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => 1 / (2 * Real.sqrt 3)) := by
      ext z; simp [uniformIntervalDensity, Set.indicator, abs_le]
    rw [heq, setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
    split_ifs with h1 h2
    · have hsub : Iic a ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) ⊆ {-Real.sqrt 3} := by
        intro z ⟨hz1, hz2⟩; simp only [mem_singleton_iff]; linarith [mem_Iic.mp hz1, hz2.1]
      have hm : volume (Iic a ∩ Icc (-Real.sqrt 3) (Real.sqrt 3)) = 0 :=
        measure_mono_null hsub (measure_singleton _)
      rw [Measure.real, hm]; simp
    · have hinter : Iic a ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) = Icc (-Real.sqrt 3) a := by
        ext z; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨hz1, hz2, _⟩ => ⟨hz2, hz1⟩, fun ⟨hz1, hz2⟩ => ⟨hz2, hz1, hz2.trans h2⟩⟩
      rw [hinter, Real.volume_real_Icc_of_le (by linarith)]
      field_simp [hR.ne']; ring
    · have hinter : Iic a ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) =
          Icc (-Real.sqrt 3) (Real.sqrt 3) := by
        ext z; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨_, hz⟩ => hz, fun ⟨hz1, hz2⟩ => ⟨hz2.trans (le_of_not_ge h2), hz1, hz2⟩⟩
      rw [hinter, Real.volume_real_Icc_of_le (by linarith)]
      field_simp [hR.ne']; ring
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply hmeas measurableSet_Iic, stdGaussianMeasure1D,
    withDensity_apply _ (hmeas measurableSet_Iic), uniformIntervalMeasure,
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal integrable_stdGaussianDensity1D.integrableOn
      (ae_of_all _ stdGaussianDensity1D_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal integrable_uniformIntervalDensity.integrableOn
      (ae_of_all _ uniformIntervalDensity_nonneg),
    hu_Iic]
  congr 1
  by_cases ha1 : a ≤ -Real.sqrt 3
  · rw [if_pos ha1]
    have hemp : u0Map ⁻¹' Iic a = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      have hmem : u0Map x ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3) := by
        rw [← u0Map_range]; exact ⟨x, rfl⟩
      linarith [hmem.1]
    rw [hemp]; simp
  · rw [if_neg ha1]
    by_cases ha2 : a ≤ Real.sqrt 3
    · rw [if_pos ha2]
      by_cases ha_eq : a = Real.sqrt 3
      · subst ha_eq
        have huniv : u0Map ⁻¹' Iic (Real.sqrt 3) = univ := by
          ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
          have hmem : u0Map x ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3) := by
            rw [← u0Map_range]; exact ⟨x, rfl⟩
          exact hmem.2.le
        rw [huniv, setIntegral_univ, integral_stdGaussianDensity1D]
        field_simp [hR.ne']; ring
      · have hmem : a ∈ Set.range u0Map := by
          rw [u0Map_range]; exact ⟨lt_of_not_ge ha1, lt_of_le_of_ne ha2 ha_eq⟩
        rcases hmem with ⟨x₀, hx₀⟩
        have hpre : u0Map ⁻¹' Iic a = Iic x₀ := by
          ext x; simp only [mem_preimage, mem_Iic]; rw [← hx₀, u0Map_strictMono.le_iff_le]
        rw [hpre, hcdf x₀, hx₀]
    · rw [if_neg ha2]
      have huniv : u0Map ⁻¹' Iic a = univ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        have hmem : u0Map x ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3) := by
          rw [← u0Map_range]; exact ⟨x, rfl⟩
        linarith [hmem.2, not_le.mp ha2]
      rw [huniv, setIntegral_univ, integral_stdGaussianDensity1D]

private lemma T0Map_pushforward (n : ℕ) :
    (stdGaussianMeasure n).map (T0Map n) = uniformCubeMeasure n := by
  rw [stdGaussianMeasure_eq_pi n, uniformCubeMeasure]
  have hmeas : Measurable u0Map := u0Map_continuous.measurable
  have hmap := Measure.pi_map_pi (μ := fun _ : Fin n => stdGaussianMeasure1D)
    (f := fun _ : Fin n => u0Map) (fun _ => hmeas.aemeasurable)
  change (Measure.pi fun _ : Fin n => stdGaussianMeasure1D).map (fun x i => u0Map (x i)) = _
  rw [hmap]
  congr 1; funext _; exact u0Map_pushforward

private def u0Inv (a : ℝ) : ℝ :=
  if a ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3) then Function.invFun u0Map a else 0

private lemma u0Inv_u0Map (x : ℝ) : u0Inv (u0Map x) = x := by
  unfold u0Inv
  have hmem : u0Map x ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3) := by
    rw [← u0Map_range]; exact ⟨x, rfl⟩
  rw [if_pos hmem]
  exact Function.leftInverse_invFun u0Map_strictMono.injective x

private lemma u0Map_u0Inv {a : ℝ} (ha : a ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3)) :
    u0Map (u0Inv a) = a := by
  unfold u0Inv
  rw [if_pos ha]
  have hmem : a ∈ Set.range u0Map := by rwa [u0Map_range]
  exact Function.invFun_eq hmem

private lemma u0Inv_measurable : Measurable u0Inv := by
  refine measurable_of_Iic fun c => ?_
  have hset : u0Inv ⁻¹' Iic c =
      (Ioo (-Real.sqrt 3) (Real.sqrt 3) ∩ Iic (u0Map c)) ∪
      (if 0 ≤ c then (Ioo (-Real.sqrt 3) (Real.sqrt 3))ᶜ else ∅) := by
    ext a
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases ha : a ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3)
    · simp only [ha, true_and, not_true_eq_false]
      constructor
      · intro h; left
        have := u0Map_strictMono.monotone h
        rwa [u0Map_u0Inv ha] at this
      · rintro (h | h)
        · rw [← u0Map_u0Inv ha] at h
          exact u0Map_strictMono.le_iff_le.mp h
        · split_ifs at h with hc
          · exact False.elim (h ha)
          · exact False.elim h
    · unfold u0Inv; rw [if_neg ha]
      simp only [ha, false_and, false_or, not_false_eq_true]
      split_ifs with hc
      · simp [hc, ha]
      · simp [hc]
  rw [hset]
  refine (measurableSet_Ioo.inter measurableSet_Iic).union ?_
  split_ifs
  · exact measurableSet_Ioo.compl
  · exact MeasurableSet.empty

private def T0Inv (n : ℕ) (y : Vec n) : Vec n := fun i => u0Inv (y i)

private lemma T0Inv_measurable (n : ℕ) : Measurable (T0Inv n) :=
  measurable_pi_iff.mpr fun i => u0Inv_measurable.comp (measurable_pi_apply i)

private lemma T0Inv_pushforward (n : ℕ) :
    (uniformCubeMeasure n).map (T0Inv n) = stdGaussianMeasure n := by
  have hT0_m : Measurable (T0Map n) :=
    measurable_pi_iff.mpr fun i => u0Map_continuous.measurable.comp (measurable_pi_apply i)
  rw [← T0Map_pushforward n, Measure.map_map (T0Inv_measurable n) hT0_m]
  have hid : T0Inv n ∘ T0Map n = id := by
    ext x i; simp [T0Inv, T0Map, u0Inv_u0Map]
  rw [hid, Measure.map_id]

private lemma uniformIntervalMeasure_ae_Ioo :
    ∀ᵐ a ∂uniformIntervalMeasure, a ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3) := by
  rw [ae_iff]
  unfold uniformIntervalMeasure
  have hs : MeasurableSet (Ioo (-Real.sqrt 3) (Real.sqrt 3))ᶜ := measurableSet_Ioo.compl
  change (volume.withDensity (fun t => ENNReal.ofReal (uniformIntervalDensity t)))
    (Ioo (-Real.sqrt 3) (Real.sqrt 3))ᶜ = 0
  rw [withDensity_apply _ hs]
  have hsub : (Ioo (-Real.sqrt 3) (Real.sqrt 3))ᶜ ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) ⊆
      {-Real.sqrt 3, Real.sqrt 3} := by
    intro a ⟨ha1, ha2⟩
    simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at ha1
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases ha1 with h | h
    · left; linarith [ha2.1]
    · right; linarith [ha2.2]
  have hnull : volume ((Ioo (-Real.sqrt 3) (Real.sqrt 3))ᶜ ∩ Icc (-Real.sqrt 3) (Real.sqrt 3)) = 0 :=
    measure_mono_null hsub (by
      rw [Set.insert_eq]
      exact measure_union_null (measure_singleton _) (measure_singleton _))
  refine (lintegral_eq_zero_iff' ?_).mpr ?_
  · have heq : uniformIntervalDensity =
        (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => 1 / (2 * Real.sqrt 3)) := by
      ext t; simp [uniformIntervalDensity, Set.indicator, abs_le]
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp
      (measurable_const.indicator measurableSet_Icc)).aemeasurable
  · have hae : ∀ᵐ a ∂(volume.restrict (Ioo (-Real.sqrt 3) (Real.sqrt 3))ᶜ),
        a ∉ Icc (-Real.sqrt 3) (Real.sqrt 3) := by
      rw [ae_restrict_iff' hs]
      have h0 : volume {a : ℝ | a ∈ (Ioo (-Real.sqrt 3) (Real.sqrt 3))ᶜ ∧
          a ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)} = 0 := hnull
      rw [ae_iff]
      convert h0 using 2; ext a; simp
    filter_upwards [hae] with a ha
    unfold uniformIntervalDensity
    rw [if_neg (by rwa [abs_le]), ENNReal.ofReal_zero]; rfl

private lemma T0Map_T0Inv_ae (n : ℕ) :
    ∀ᵐ y ∂(uniformCubeMeasure n), T0Map n (T0Inv n y) = y := by
  have hall : ∀ᵐ y ∂(uniformCubeMeasure n), ∀ i : Fin n, y i ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3) := by
    rw [ae_all_iff]
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => uniformIntervalMeasure) i
    exact hmp.quasiMeasurePreserving.ae uniformIntervalMeasure_ae_Ioo
  filter_upwards [hall] with y hy
  ext i
  exact u0Map_u0Inv (hy i)

/-! ### Antiderivative `A(x) = ∫_0^x u0Map t dt` and its two convexity lower bounds -/

private def AFun (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, u0Map t

private lemma AFun_hasDerivAt (x : ℝ) : HasDerivAt AFun (u0Map x) x :=
  intervalIntegral.integral_hasDerivAt_right (u0Map_continuous.intervalIntegrable 0 x)
    (u0Map_continuous.stronglyMeasurableAtFilter volume (𝓝 x)) u0Map_continuous.continuousAt

private lemma AFun_abs_le (x : ℝ) : |AFun x| ≤ Real.sqrt 3 * |x| := by
  unfold AFun
  have hu_bd : ∀ t : ℝ, |u0Map t| ≤ Real.sqrt 3 := fun t => by
    have hmem : u0Map t ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3) := by
      rw [← u0Map_range]; exact ⟨t, rfl⟩
    rw [abs_le]; exact ⟨hmem.1.le, hmem.2.le⟩
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
    (C := Real.sqrt 3) (f := u0Map) (fun t _ => by simpa [Real.norm_eq_abs] using hu_bd t)
  simpa [Real.norm_eq_abs] using hnorm

private lemma AFun_bregman_eq (x y : ℝ) :
    AFun x - AFun y - u0Map y * (x - y) = ∫ t in y..x, (u0Map t - u0Map y) := by
  have h1 : AFun x - AFun y = ∫ t in y..x, u0Map t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => AFun_hasDerivAt t)
      (u0Map_continuous.intervalIntegrable y x)).symm
  have h2 : u0Map y * (x - y) = ∫ _t in y..x, u0Map y := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [h1, h2, ← intervalIntegral.integral_sub (u0Map_continuous.intervalIntegrable y x)
    intervalIntegrable_const]

/-- Global `1 / (2 c₀)` lower bound: `A(x) - A(y) - u₀(y)(x - y) ≥ (u₀(x) - u₀(y))² / (2 c₀)`. -/
private lemma AFun_bregman_ge_u0_sq (x y : ℝ) :
    (u0Map x - u0Map y) ^ 2 / (2 * c0Const) ≤ AFun x - AFun y - u0Map y * (x - y) := by
  rw [AFun_bregman_eq]
  have hc0 := c0Const_pos_gg
  have hftc : (∫ t in y..x, (u0Map t - u0Map y) * Real.exp (-t ^ 2 / 2)) =
      (u0Map x - u0Map y) ^ 2 / (2 * c0Const) := by
    have hd : ∀ t ∈ uIcc y x,
        HasDerivAt (fun t => (u0Map t - u0Map y) ^ 2 / (2 * c0Const))
          ((u0Map t - u0Map y) * Real.exp (-t ^ 2 / 2)) t := by
      intro t _
      have h1 := ((u0Map_hasDerivAt t).sub_const (u0Map y)).pow 2
      have h2 := h1.div_const (2 * c0Const)
      convert h2 using 1; field_simp [hc0.ne']; ring
    have hint : IntervalIntegrable (fun t => (u0Map t - u0Map y) * Real.exp (-t ^ 2 / 2)) volume y x :=
      ((u0Map_continuous.sub continuous_const).mul
        (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).intervalIntegrable y x
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero] at h
    exact h
  rw [← hftc]
  by_cases hyx : y ≤ x
  · refine intervalIntegral.integral_mono_on hyx
      (((u0Map_continuous.sub continuous_const).mul
        (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).intervalIntegrable y x)
      ((u0Map_continuous.sub continuous_const).intervalIntegrable y x) fun t ht => ?_
    have hnn : 0 ≤ u0Map t - u0Map y := sub_nonneg.mpr (u0Map_strictMono.monotone ht.1)
    have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    nlinarith
  · have hxy : x ≤ y := le_of_not_ge hyx
    rw [intervalIntegral.integral_symm x y, intervalIntegral.integral_symm x y, neg_le_neg_iff]
    refine intervalIntegral.integral_mono_on hxy
      ((u0Map_continuous.sub continuous_const).intervalIntegrable x y)
      (((u0Map_continuous.sub continuous_const).mul
        (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).intervalIntegrable x y) fun t ht => ?_
    have hnp : u0Map t - u0Map y ≤ 0 := sub_nonpos.mpr (u0Map_strictMono.monotone ht.2)
    have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    nlinarith

/-- Truncation `clamp M x = max (-M) (min M x)`. -/
private def clampVal (M x : ℝ) : ℝ := max (-M) (min M x)

private lemma clampVal_bounds {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    -M ≤ clampVal M x ∧ clampVal M x ≤ M := by
  unfold clampVal
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampVal_monotone (M : ℝ) : Monotone (clampVal M) :=
  fun _ _ h => max_le_max_left _ (min_le_min_left _ h)

/-- Truncated strong convexity of `A` on `[-√(2 b), √(2 b)]`:
`A(x) - A(y) - u₀(y)(x - y) ≥ (1/2) c₀ exp(-b) (clamp(√(2b), x) - clamp(√(2b), y))²`. -/
private lemma AFun_bregman_ge_clamp_sq {b : ℝ} (hb : 0 < b) (x y : ℝ) :
    (1 / 2) * c0Const * Real.exp (-b) * (clampVal (Real.sqrt (2 * b)) x - clampVal (Real.sqrt (2 * b)) y) ^ 2 ≤
      AFun x - AFun y - u0Map y * (x - y) := by
  let M := Real.sqrt (2 * b)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 = 2 * b := Real.sq_sqrt (by positivity)
  have hslope : ∀ t ∈ Icc (-M) M, c0Const * Real.exp (-b) ≤ deriv u0Map t := by
    intro t ht
    rw [(u0Map_hasDerivAt t).deriv]
    apply mul_le_mul_of_nonneg_left _ c0Const_pos_gg.le
    apply Real.exp_le_exp.mpr
    have ht2 : t ^ 2 ≤ M ^ 2 := by nlinarith [ht.1, ht.2]
    linarith
  have hlip : ∀ a₁ a₂ : ℝ, -M ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ M →
      c0Const * Real.exp (-b) * (a₂ - a₁) ≤ u0Map a₂ - u0Map a₁ := by
    intro a₁ a₂ ha₁ ha12 ha₂
    have h1 : u0Map a₂ - u0Map a₁ = ∫ t in a₁..a₂, c0Const * Real.exp (-t ^ 2 / 2) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => u0Map_hasDerivAt t)
        ((continuous_const.mul (Real.continuous_exp.comp
          ((continuous_pow 2).neg.div_const 2))).intervalIntegrable a₁ a₂)).symm
    rw [h1]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ha12 intervalIntegrable_const
      ((continuous_const.mul (Real.continuous_exp.comp
        ((continuous_pow 2).neg.div_const 2))).intervalIntegrable a₁ a₂)
      fun t ht => by
        have h := hslope t ⟨le_trans ha₁ ht.1, le_trans ht.2 ha₂⟩
        rwa [(u0Map_hasDerivAt t).deriv] at h
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    rw [mul_comm] at hmono
    exact hmono
  rw [AFun_bregman_eq]
  have hx' := clampVal_bounds hM x
  have hy' := clampVal_bounds hM y
  by_cases heq : clampVal M x = clampVal M y
  · rw [heq, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    by_cases hyx : y ≤ x
    · exact intervalIntegral.integral_nonneg hyx fun t ht => sub_nonneg.mpr (u0Map_strictMono.monotone ht.1)
    · rw [intervalIntegral.integral_symm x y]
      have hflip : -(∫ t in x..y, (u0Map t - u0Map y)) = ∫ t in x..y, (u0Map y - u0Map t) := by
        rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun t _ => by ring
      rw [hflip]
      exact intervalIntegral.integral_nonneg (le_of_not_ge hyx) fun t ht =>
        sub_nonneg.mpr (u0Map_strictMono.monotone ht.2)
  · by_cases hyx : y ≤ x
    · have hlt : clampVal M y < clampVal M x :=
        lt_of_le_of_ne (clampVal_monotone M hyx) (Ne.symm heq)
      have hy_le : y ≤ clampVal M y := by
        by_contra h
        have hgt : max (-M) (min M y) < y := not_le.mp h
        have hyM : M < y := by
          have : min M y < y := lt_of_le_of_lt (le_max_right _ _) hgt
          exact (min_lt_iff.mp this).resolve_right (lt_irrefl y)
        have hcx : clampVal M x = M := by
          unfold clampVal; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        have hcy : clampVal M y = M := by
          unfold clampVal; rw [min_eq_left hyM.le, max_eq_right (by linarith)]
        rw [hcx, hcy] at hlt; exact lt_irrefl M hlt
      have hx_ge : clampVal M x ≤ x := by
        by_contra h
        have hlt' : x < max (-M) (min M x) := not_le.mp h
        have hxM : x < -M := by
          by_cases h1 : -M ≤ min M x
          · rw [max_eq_right h1] at hlt'; linarith [min_le_right M x]
          · rw [max_eq_left (le_of_not_ge h1)] at hlt'; exact hlt'
        have hcx : clampVal M x = -M := by
          unfold clampVal; rw [min_eq_right (by linarith), max_eq_left hxM.le]
        have hcy : clampVal M y = -M := by
          unfold clampVal; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hcx, hcy] at hlt; exact lt_irrefl (-M) hlt
      -- Split `[y, x] = [y, cy] ∪ [cy, cx] ∪ [cx, x]`, drop first and third (≥ 0)
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
        ((u0Map_continuous.sub (continuous_const (y := u0Map y))).intervalIntegrable (μ := volume) y (clampVal M y))
        ((u0Map_continuous.sub (continuous_const (y := u0Map y))).intervalIntegrable (μ := volume) (clampVal M y) x)).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
        ((u0Map_continuous.sub (continuous_const (y := u0Map y))).intervalIntegrable (μ := volume) (clampVal M y) (clampVal M x))
        ((u0Map_continuous.sub (continuous_const (y := u0Map y))).intervalIntegrable (μ := volume) (clampVal M x) x)).symm
      dsimp only [Pi.sub_apply] at hsplit1 hsplit2
      have hnn1 : 0 ≤ ∫ t in y..(clampVal M y), (u0Map t - u0Map y) :=
        intervalIntegral.integral_nonneg hy_le fun t ht => sub_nonneg.mpr (u0Map_strictMono.monotone ht.1)
      have hnn3 : 0 ≤ ∫ t in (clampVal M x)..x, (u0Map t - u0Map y) :=
        intervalIntegral.integral_nonneg hx_ge fun t ht =>
          sub_nonneg.mpr (u0Map_strictMono.monotone (hy_le.trans (hlt.le.trans ht.1)))
      have hmid : (1 / 2) * c0Const * Real.exp (-b) * (clampVal M x - clampVal M y) ^ 2 ≤
          ∫ t in (clampVal M y)..(clampVal M x), (u0Map t - u0Map y) := by
        have hmono := intervalIntegral.integral_mono_on (μ := volume) hlt.le
          (f := fun t => c0Const * Real.exp (-b) * (t - clampVal M y))
          (g := fun t => u0Map t - u0Map y)
          ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable
            (clampVal M y) (clampVal M x))
          ((u0Map_continuous.sub continuous_const).intervalIntegrable (clampVal M y) (clampVal M x))
          fun t ht => by
            have h1 := hlip (clampVal M y) t hy'.1 ht.1 (ht.2.trans hx'.2)
            have h2 : u0Map y ≤ u0Map (clampVal M y) := u0Map_strictMono.monotone hy_le
            linarith
        have heval : (∫ t in (clampVal M y)..(clampVal M x),
            c0Const * Real.exp (-b) * (t - clampVal M y)) =
            (1 / 2) * c0Const * Real.exp (-b) * (clampVal M x - clampVal M y) ^ 2 := by
          have hd : ∀ t ∈ uIcc (clampVal M y) (clampVal M x),
              HasDerivAt (fun t => (1 / 2) * c0Const * Real.exp (-b) * (t - clampVal M y) ^ 2)
                (c0Const * Real.exp (-b) * (t - clampVal M y)) t := by
            intro t _
            have h := (((hasDerivAt_id' t).sub_const (clampVal M y)).pow 2).const_mul
              ((1 / 2) * c0Const * Real.exp (-b))
            convert h using 1; ring
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable
              (clampVal M y) (clampVal M x))
          simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at h
          exact h
        linarith
      linarith
    · -- Symmetric case `x < y`
      have hxy : x ≤ y := le_of_not_ge hyx
      have hlt : clampVal M x < clampVal M y :=
        lt_of_le_of_ne (clampVal_monotone M hxy) heq
      have hx_le : x ≤ clampVal M x := by
        by_contra h
        have hgt : clampVal M x < x := not_le.mp h
        have hxM : M < x := by
          have : min M x < x := lt_of_le_of_lt (le_max_right _ _) hgt
          exact (min_lt_iff.mp this).resolve_right (lt_irrefl x)
        have hcx : clampVal M x = M := by
          unfold clampVal; rw [min_eq_left hxM.le, max_eq_right (by linarith)]
        have hcy : clampVal M y = M := by
          unfold clampVal; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        linarith
      have hy_ge : clampVal M y ≤ y := by
        by_contra h
        have hlt' : y < clampVal M y := not_le.mp h
        have hyM : y < -M := by
          unfold clampVal at hlt'
          by_cases h1 : -M ≤ min M y
          · rw [max_eq_right h1] at hlt'; linarith [min_le_right M y]
          · rw [max_eq_left (le_of_not_ge h1)] at hlt'; exact hlt'
        have hcx : clampVal M x = -M := by
          unfold clampVal; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        have hcy : clampVal M y = -M := by
          unfold clampVal; rw [min_eq_right (by linarith), max_eq_left hyM.le]
        linarith
      rw [intervalIntegral.integral_symm x y]
      have hflip : -(∫ t in x..y, (u0Map t - u0Map y)) = ∫ t in x..y, (u0Map y - u0Map t) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ => by ring
      rw [hflip]
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
        (((continuous_const (y := u0Map y)).sub u0Map_continuous).intervalIntegrable (μ := volume) x (clampVal M x))
        (((continuous_const (y := u0Map y)).sub u0Map_continuous).intervalIntegrable (μ := volume) (clampVal M x) y)).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
        (((continuous_const (y := u0Map y)).sub u0Map_continuous).intervalIntegrable (μ := volume) (clampVal M x) (clampVal M y))
        (((continuous_const (y := u0Map y)).sub u0Map_continuous).intervalIntegrable (μ := volume) (clampVal M y) y)).symm
      dsimp only [Pi.sub_apply] at hsplit1 hsplit2
      have hnn1 : 0 ≤ ∫ t in x..(clampVal M x), (u0Map y - u0Map t) :=
        intervalIntegral.integral_nonneg hx_le fun t ht =>
          sub_nonneg.mpr (u0Map_strictMono.monotone (ht.2.trans (hlt.le.trans hy_ge)))
      have hnn3 : 0 ≤ ∫ t in (clampVal M y)..y, (u0Map y - u0Map t) :=
        intervalIntegral.integral_nonneg hy_ge fun t ht =>
          sub_nonneg.mpr (u0Map_strictMono.monotone ht.2)
      have hmid : (1 / 2) * c0Const * Real.exp (-b) * (clampVal M x - clampVal M y) ^ 2 ≤
          ∫ t in (clampVal M x)..(clampVal M y), (u0Map y - u0Map t) := by
        have hmono := intervalIntegral.integral_mono_on (μ := volume) hlt.le
          (f := fun t => c0Const * Real.exp (-b) * (clampVal M y - t))
          (g := fun t => u0Map y - u0Map t)
          ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable
            (clampVal M x) (clampVal M y))
          ((continuous_const.sub u0Map_continuous).intervalIntegrable (clampVal M x) (clampVal M y))
          fun t ht => by
            have h1 := hlip t (clampVal M y) (hx'.1.trans ht.1) ht.2 hy'.2
            have h2 : u0Map (clampVal M y) ≤ u0Map y := u0Map_strictMono.monotone hy_ge
            linarith
        have heval : (∫ t in (clampVal M x)..(clampVal M y),
            c0Const * Real.exp (-b) * (clampVal M y - t)) =
            (1 / 2) * c0Const * Real.exp (-b) * (clampVal M x - clampVal M y) ^ 2 := by
          have hd : ∀ t ∈ uIcc (clampVal M x) (clampVal M y),
              HasDerivAt (fun t => -((1 / 2) * c0Const * Real.exp (-b) * (clampVal M y - t) ^ 2))
                (c0Const * Real.exp (-b) * (clampVal M y - t)) t := by
            intro t _
            have h := ((((hasDerivAt_id' t).const_sub (clampVal M y)).pow 2).const_mul
              ((1 / 2) * c0Const * Real.exp (-b))).neg
            convert h using 1; ring
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable
              (clampVal M x) (clampVal M y))
          simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, neg_zero, zero_sub, neg_neg] at h
          rw [h]; ring
        linarith
      linarith

/-! ### 1D Gaussian truncation tail bound `E[(Z - clamp(√(2b), Z))²] ≤ 2 exp(-b) / b^{3/2}` -/

private lemma gaussian_clamp_tail_bound {b : ℝ} (hb : 1 ≤ b) :
    (∫ t : ℝ, (t - clampVal (Real.sqrt (2 * b)) t) ^ 2 ∂stdGaussianMeasure1D) ≤
      2 * Real.exp (-b) * b ^ (-(3 : ℝ) / 2) := by
  have hb_pos : 0 < b := by linarith
  let M := Real.sqrt (2 * b)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM2 : M ^ 2 = 2 * b := Real.sq_sqrt (by positivity)
  -- Express under Lebesgue measure
  have hmeas_d : Measurable (fun t : ℝ => ENNReal.ofReal (stdGaussianDensity1D t)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).measurable
  unfold stdGaussianMeasure1D
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun t => ENNReal.ofReal (stdGaussianDensity1D t))
    hmeas_d (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hrew : (fun t : ℝ => (ENNReal.ofReal (stdGaussianDensity1D t)).toReal • (t - clampVal M t) ^ 2) =
      fun t => (t - clampVal M t) ^ 2 * stdGaussianDensity1D t := by
    ext t; rw [ENNReal.toReal_ofReal (stdGaussianDensity1D_nonneg t), smul_eq_mul, mul_comm]
  rw [hrew]
  -- Pointwise `(t - clampVal M t)^2 = (max (|t| - M) 0)^2` (even, vanishes on `[-M, M]`)
  have hclamp_eq : ∀ t : ℝ, (t - clampVal M t) ^ 2 = (max (|t| - M) 0) ^ 2 := by
    intro t; unfold clampVal
    by_cases h1 : M ≤ t
    · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        max_eq_left (by linarith)]
    · by_cases h2 : t ≤ -M
      · rw [min_eq_right (by linarith), max_eq_left h2, abs_of_neg (by linarith),
          max_eq_left (by linarith)]; ring
      · rw [min_eq_right (le_of_not_ge h1), max_eq_right (le_of_not_ge h2),
          max_eq_right (by rw [sub_nonpos, abs_le]; exact ⟨le_of_not_ge h2, le_of_not_ge h1⟩)]
        ring
  simp_rw [hclamp_eq]
  have hint : Integrable (fun t : ℝ => (max (|t| - M) 0) ^ 2 * stdGaussianDensity1D t) volume := by
    refine integrable_sq_stdGaussianDensity1D.mono' ?_ (ae_of_all _ fun t => ?_)
    · exact ((((continuous_abs.sub continuous_const).max continuous_const).pow 2).mul
        (continuous_const.mul (Real.continuous_exp.comp
          ((continuous_pow 2).neg.div_const 2)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (stdGaussianDensity1D_nonneg t))]
      have hm : max (|t| - M) 0 ≤ |t| := max_le (by linarith) (abs_nonneg t)
      have hsq : (max (|t| - M) 0) ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]
        exact sq_le_sq' (by linarith [le_max_right (|t| - M) 0, abs_nonneg t]) hm
      exact mul_le_mul_of_nonneg_right hsq (stdGaussianDensity1D_nonneg t)
  -- Evenness: `= 2 * ∫_{Ioi M} (t - M)^2 * stdGaussianDensity1D t`
  have h2 : (∫ t : ℝ, (max (|t| - M) 0) ^ 2 * stdGaussianDensity1D t) =
      2 * ∫ t in Ioi M, (t - M) ^ 2 * stdGaussianDensity1D t := by
    have hsym : (∫ t : ℝ, (max (|t| - M) 0) ^ 2 * stdGaussianDensity1D t) =
        2 * ∫ t in Ioi (0 : ℝ), (max (|t| - M) 0) ^ 2 * stdGaussianDensity1D t := by
      rw [← integral_add_compl measurableSet_Iic hint, compl_Iic, integral_Iic_eq_integral_Iio]
      have hneg : (∫ t in Iio (0 : ℝ), (max (|t| - M) 0) ^ 2 * stdGaussianDensity1D t) =
          ∫ t in Ioi (0 : ℝ), (max (|t| - M) 0) ^ 2 * stdGaussianDensity1D t := by
        have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun t : ℝ => (max (|t| - M) 0) ^ 2 * stdGaussianDensity1D t) (Iio 0)
        have hpre : (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext y; simp
        rw [hpre] at h; rw [← h]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
          unfold stdGaussianDensity1D; rw [abs_neg]; ring_nf
      rw [hneg]; ring
    rw [hsym, ← Ioc_union_Ioi_eq_Ioi hM_pos.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn]
    have hzero : (∫ t in Ioc (0 : ℝ) M, (max (|t| - M) 0) ^ 2 * stdGaussianDensity1D t) = 0 := by
      have hcongr : (∫ t in Ioc (0 : ℝ) M, (max (|t| - M) 0) ^ 2 * stdGaussianDensity1D t) =
          ∫ _t in Ioc (0 : ℝ) M, (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht => by
          rw [abs_of_nonneg ht.1.le, max_eq_right (by linarith [ht.2])]; simp
      rw [hcongr]; simp
    rw [hzero, zero_add]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      have htM : M < t := mem_Ioi.mp ht
      rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  rw [h2]
  -- Shift `t = v + M` (`v > 0`): `exp(-(v+M)^2/2) ≤ exp(-b) * exp(-M v)`
  have hshift : (∫ t in Ioi M, (t - M) ^ 2 * stdGaussianDensity1D t) =
      ∫ v in Ioi (0 : ℝ), v ^ 2 * stdGaussianDensity1D (v + M) := by
    have h := (measurePreserving_add_right volume M).setIntegral_preimage_emb
      (MeasurableEquiv.addRight M).measurableEmbedding
      (fun t : ℝ => (t - M) ^ 2 * stdGaussianDensity1D t) (Ioi M)
    have hpre : ((fun v : ℝ => v + M) ⁻¹' Ioi M) = Ioi (0 : ℝ) := by ext v; simp
    rw [hpre] at h; rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ => by simp
  rw [hshift]
  -- Bound `∫_0^∞ v² exp(-M v) dv = 2 / M³` via FTC
  have hint_exp : IntegrableOn (fun v : ℝ => v ^ 2 * Real.exp (-M * v)) (Ioi 0) volume := by
    have h1 := integrableOn_exp_mul_Ioi (show -(M / 2) < 0 by linarith) 0
    refine (h1.const_mul (8 / M ^ 2)).mono'
      (((continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := mem_Ioi.mp hv
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg v) (Real.exp_nonneg _))]
    have hexp : Real.exp (-M * v) = Real.exp (-(M / 2) * v) * Real.exp (-(M / 2) * v) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpoly : v ^ 2 * Real.exp (-(M / 2) * v) ≤ 8 / M ^ 2 := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (M / 2) * v) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      have hsq : (M * v) ^ 2 / 8 ≤ Real.exp ((M / 2) * v) := by nlinarith
      rw [show -(M / 2) * v = -((M / 2) * v) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hM_pos)]
      nlinarith [sq_nonneg M, sq_nonneg v]
    rw [hexp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
  have hint_eval : (∫ v in Ioi (0 : ℝ), v ^ 2 * Real.exp (-M * v)) = 2 / M ^ 3 := by
    have hd : ∀ v ∈ Ici (0 : ℝ),
        HasDerivAt (fun v => -((v ^ 2 / M + 2 * v / M ^ 2 + 2 / M ^ 3) * Real.exp (-M * v)))
          (v ^ 2 * Real.exp (-M * v)) v := by
      intro v _
      have hp : HasDerivAt (fun v : ℝ => v ^ 2 / M + 2 * v / M ^ 2 + 2 / M ^ 3)
          (2 * v / M + 2 / M ^ 2) v := by
        have h1 : HasDerivAt (fun v : ℝ => v ^ 2 / M) (2 * v / M) v := by
          convert (hasDerivAt_pow 2 v).div_const M using 1; ring
        have h2 : HasDerivAt (fun v : ℝ => 2 * v / M ^ 2) (2 / M ^ 2) v := by
          convert ((hasDerivAt_id' v).const_mul 2).div_const (M ^ 2) using 1; ring
        exact (h1.add h2).add_const (2 / M ^ 3)
      have he : HasDerivAt (fun v : ℝ => Real.exp (-M * v)) (Real.exp (-M * v) * (-M)) v := by
        have h : HasDerivAt (fun v : ℝ => -M * v) (-M) v := by
          simpa using (hasDerivAt_id v).const_mul (-M)
        exact h.exp
      convert (hp.mul he).neg using 1
      field_simp [hM_pos.ne']; ring
    have hlim : Tendsto (fun v : ℝ =>
        -((v ^ 2 / M + 2 * v / M ^ 2 + 2 / M ^ 3) * Real.exp (-M * v))) atTop (𝓝 0) := by
      have hpow : ∀ k : ℕ, Tendsto (fun v : ℝ => v ^ k * Real.exp (-M * v)) atTop (𝓝 0) := fun k => by
        have h1 : Tendsto (fun u : ℝ => u ^ k * Real.exp (-u)) atTop (𝓝 0) := by
          simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
        have h2 : Tendsto (fun v : ℝ => M * v) atTop atTop :=
          Tendsto.const_mul_atTop hM_pos tendsto_id
        have h3 := (h1.comp h2).const_mul (1 / M ^ k)
        rw [mul_zero] at h3
        refine h3.congr fun v => ?_
        simp only [Function.comp_apply, mul_pow, neg_mul]
        field_simp [pow_ne_zero k hM_pos.ne']
      have hsum := (((hpow 2).const_mul (1 / M)).add ((hpow 1).const_mul (2 / M ^ 2))).add
        ((hpow 0).const_mul (2 / M ^ 3))
      have hneg := hsum.neg
      simp only [mul_zero, add_zero, neg_zero] at hneg
      refine hneg.congr fun v => ?_
      simp only [pow_one, pow_zero, one_mul]; ring
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_exp hlim
    have h0 : -((0 ^ 2 / M + 2 * 0 / M ^ 2 + 2 / M ^ 3) * Real.exp (-M * 0)) = -(2 / M ^ 3) := by
      simp
    rw [h0] at hval
    linarith
  have hmono : (∫ v in Ioi (0 : ℝ), v ^ 2 * stdGaussianDensity1D (v + M)) ≤
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-b)) *
        ∫ v in Ioi (0 : ℝ), v ^ 2 * Real.exp (-M * v) := by
    rw [← integral_const_mul]
    have hint_lhs : IntegrableOn (fun v : ℝ => v ^ 2 * stdGaussianDensity1D (v + M)) (Ioi 0) volume := by
      have hmp := (measurePreserving_add_right volume M).integrableOn_comp_preimage
        (MeasurableEquiv.addRight M).measurableEmbedding
        (s := Ioi M) (f := fun t : ℝ => (t - M) ^ 2 * stdGaussianDensity1D t)
      have hpre : ((fun v : ℝ => v + M) ⁻¹' Ioi M) = Ioi (0 : ℝ) := by ext v; simp
      rw [hpre] at hmp
      have hioi : IntegrableOn (fun t : ℝ => (t - M) ^ 2 * stdGaussianDensity1D t) (Ioi M) volume :=
        hint.integrableOn.congr_fun (fun t ht => by
          have htM : M < t := mem_Ioi.mp ht
          dsimp only; rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]) measurableSet_Ioi
      exact (hmp.mpr hioi).congr_fun (fun v _ => by dsimp only [Function.comp_apply]; simp) measurableSet_Ioi
    refine setIntegral_mono_on hint_lhs (hint_exp.const_mul _) measurableSet_Ioi fun v hv => ?_
    unfold stdGaussianDensity1D
    have harg : -(v + M) ^ 2 / 2 ≤ -b + -M * v := by
      have : (v + M) ^ 2 = v ^ 2 + 2 * M * v + M ^ 2 := by ring
      nlinarith [sq_nonneg v]
    have hexp : Real.exp (-(v + M) ^ 2 / 2) ≤ Real.exp (-b) * Real.exp (-M * v) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr harg
    have hc : 0 ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) := (Real.rpow_pos_of_pos (by positivity) _).le
    have hmul := mul_le_mul_of_nonneg_left hexp (mul_nonneg (sq_nonneg v) hc)
    linarith
  rw [hint_eval] at hmono
  have hconst : 2 * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-b) * (2 / M ^ 3)) ≤
      2 * Real.exp (-b) * b ^ (-(3 : ℝ) / 2) := by
    rw [rpow_neg_half_eq_inv_sqrt (by positivity : 0 < 2 * Real.pi)]
    have hM3 : M ^ 3 = Real.sqrt 8 * b ^ ((3 : ℝ) / 2) := by
      have h1 : M ^ 3 = (Real.sqrt (2 * b)) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
      rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hb_pos.le]
      congr 1
      · rw [Real.sqrt_eq_rpow, show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      · congr 1; ring
    have hinv_b : b ^ (-(3 : ℝ) / 2) = 1 / b ^ ((3 : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg hb_pos.le, one_div]
    rw [hM3, hinv_b]
    have hpi8 : 2 ≤ Real.sqrt (2 * Real.pi) * Real.sqrt 8 := by
      rw [← Real.sqrt_mul (by positivity)]
      conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.sqrt_le_sqrt
      nlinarith [Real.pi_gt_three]
    have hfrac : 2 / (Real.sqrt (2 * Real.pi) * Real.sqrt 8) ≤ 1 :=
      (div_le_one (by positivity)).mpr hpi8
    have hrew_l : 2 * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-b) *
        (2 / (Real.sqrt 8 * b ^ ((3 : ℝ) / 2)))) =
        (2 / (Real.sqrt (2 * Real.pi) * Real.sqrt 8)) *
          (2 * Real.exp (-b) * (1 / b ^ ((3 : ℝ) / 2))) := by
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne',
        (Real.rpow_pos_of_pos hb_pos _).ne']
    rw [hrew_l]
    have hnn : 0 ≤ 2 * Real.exp (-b) * (1 / b ^ ((3 : ℝ) / 2)) := by positivity
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfrac hnn
  exact (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hconst

/-! ### Helper: Cauchy–Schwarz for `eucInner` on a measure space and coupling bound -/

private lemma integral_eucInner_le_sqrt_mul_sqrt {n : ℕ} {Ω : Measure (Vec n × Vec n)}
    {u v : Vec n × Vec n → Vec n} (hu : Measurable u) (hv : Measurable v)
    (hiu : Integrable (fun z => eucSqNorm (u z)) Ω)
    (hiv : Integrable (fun z => eucSqNorm (v z)) Ω)
    (hinner : Integrable (fun z => eucInner (u z) (v z)) Ω) :
    (∫ z, eucInner (u z) (v z) ∂Ω) ≤
      Real.sqrt (∫ z, eucSqNorm (u z) ∂Ω) * Real.sqrt (∫ z, eucSqNorm (v z) ∂Ω) := by
  set A := ∫ z, eucSqNorm (u z) ∂Ω
  set B := ∫ z, eucSqNorm (v z) ∂Ω
  have hA_nn : 0 ≤ A := integral_nonneg fun z => eucSqNorm_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun z => eucSqNorm_nonneg _
  have hpoly : ∀ lam : ℝ, 0 < lam →
      (∫ z, eucInner (u z) (v z) ∂Ω) ≤ (lam / 2) * A + (1 / (2 * lam)) * B := by
    intro lam hlam
    have hpt : ∀ z : Vec n × Vec n,
        eucInner (u z) (v z) ≤ (lam / 2) * eucSqNorm (u z) + (1 / (2 * lam)) * eucSqNorm (v z) := by
      intro z
      have h1 := eucInner_sq_le (u z) (v z)
      have h2 : 0 ≤ (Real.sqrt lam * Real.sqrt (eucSqNorm (u z)) -
          (1 / Real.sqrt lam) * Real.sqrt (eucSqNorm (v z))) ^ 2 := sq_nonneg _
      have hsq1 := Real.sq_sqrt hlam.le
      have hsq2 := Real.sq_sqrt (eucSqNorm_nonneg (u z))
      have hsq3 := Real.sq_sqrt (eucSqNorm_nonneg (v z))
      have hinv : Real.sqrt lam * (1 / Real.sqrt lam) = 1 := by
        field_simp [(Real.sqrt_pos.mpr hlam).ne']
      have hinv2 : (1 / Real.sqrt lam) ^ 2 = 1 / lam := by rw [div_pow, one_pow, hsq1]
      have hexp : (Real.sqrt lam * Real.sqrt (eucSqNorm (u z)) -
          (1 / Real.sqrt lam) * Real.sqrt (eucSqNorm (v z))) ^ 2 =
          lam * eucSqNorm (u z) -
            2 * (Real.sqrt (eucSqNorm (u z)) * Real.sqrt (eucSqNorm (v z))) +
            (1 / lam) * eucSqNorm (v z) := by
        calc _ = (Real.sqrt lam) ^ 2 * (Real.sqrt (eucSqNorm (u z))) ^ 2 -
              2 * ((Real.sqrt lam * (1 / Real.sqrt lam)) *
                (Real.sqrt (eucSqNorm (u z)) * Real.sqrt (eucSqNorm (v z)))) +
              (1 / Real.sqrt lam) ^ 2 * (Real.sqrt (eucSqNorm (v z))) ^ 2 := by ring
          _ = _ := by rw [hsq1, hsq2, hsq3, hinv, hinv2, one_mul]
      have h4 : eucInner (u z) (v z) ≤
          Real.sqrt (eucSqNorm (u z)) * Real.sqrt (eucSqNorm (v z)) := by
        rw [← Real.sqrt_mul (eucSqNorm_nonneg _)]
        exact Real.le_sqrt_of_sq_le h1
      have h5 : Real.sqrt (eucSqNorm (u z)) * Real.sqrt (eucSqNorm (v z)) ≤
          (lam / 2) * eucSqNorm (u z) + (1 / (2 * lam)) * eucSqNorm (v z) := by
        have hdiv : (1 / lam) * eucSqNorm (v z) / 2 = (1 / (2 * lam)) * eucSqNorm (v z) := by ring
        linarith
      linarith
    have hmono := integral_mono hinner ((hiu.const_mul (lam / 2)).add (hiv.const_mul (1 / (2 * lam)))) hpt
    have hadd := integral_add (hiu.const_mul (lam / 2)) (hiv.const_mul (1 / (2 * lam)))
    dsimp only [Pi.add_apply] at hmono hadd
    rw [hadd, integral_const_mul, integral_const_mul] at hmono
    exact hmono
  by_cases hA0 : A = 0
  · rw [hA0, Real.sqrt_zero, zero_mul]
    by_contra hpos
    push Not at hpos
    set δ := ∫ z, eucInner (u z) (v z) ∂Ω
    have h1 := hpoly (max 1 (B / δ)) (by positivity)
    rw [hA0, mul_zero, zero_add] at h1
    have h2 : 1 / (2 * max 1 (B / δ)) * B ≤ δ / 2 := by
      have hle : B / δ ≤ max 1 (B / δ) := le_max_right _ _
      have hpos_m : 0 < max 1 (B / δ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [div_le_iff₀ hpos] at hle
      rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · by_cases hB0 : B = 0
    · rw [hB0, Real.sqrt_zero, mul_zero]
      by_contra hpos
      push Not at hpos
      set δ := ∫ z, eucInner (u z) (v z) ∂Ω
      have h1 := hpoly (δ / A) (div_pos hpos (lt_of_le_of_ne hA_nn (Ne.symm hA0)))
      rw [hB0, mul_zero, add_zero] at h1
      have h2 : δ / A / 2 * A = δ / 2 := by field_simp [hA0]
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have h1 := hpoly (Real.sqrt B / Real.sqrt A) (by positivity)
      have h2 : (Real.sqrt B / Real.sqrt A / 2) * A +
          (1 / (2 * (Real.sqrt B / Real.sqrt A))) * B = Real.sqrt A * Real.sqrt B := by
        have hsqA := Real.mul_self_sqrt hA_nn
        have hsqB := Real.mul_self_sqrt hB_nn
        field_simp [(Real.sqrt_pos.mpr hA_pos).ne', (Real.sqrt_pos.mpr hB_pos).ne']
        nlinarith
      linarith

private lemma gaussian_gap_quad_solve {D₀ c r b c0 E : ℝ}
    (hc_nn : 0 ≤ c) (hr_pos : 0 < r) (hb_pos : 0 < b) (hc0 : 0 < c0) (hc0_ge1 : 1 ≤ c0)
    (hD0_nn : 0 ≤ D₀) (hE_nn : 0 ≤ E)
    (hD0_le_cs : D₀ ≤ Real.sqrt c * Real.sqrt E)
    (hE_bound : E ≤ (6 / (c0 * r)) * D₀ + 12 * r * b ^ (-(3 : ℝ) / 2)) :
    D₀ ≤ 12 * c / r + Real.sqrt (c * (12 * r * b ^ (-(3 : ℝ) / 2))) := by
  have hsq := mul_self_le_mul_self hD0_nn hD0_le_cs
  rw [← sq] at hsq
  have hrhs_sq : (Real.sqrt c * Real.sqrt E) * (Real.sqrt c * Real.sqrt E) = c * E := by
    have h1 := Real.mul_self_sqrt hc_nn
    have h2 := Real.mul_self_sqrt hE_nn
    nlinarith
  rw [hrhs_sq] at hsq
  have hD0_quad : D₀ ^ 2 ≤ (6 * c / r) * D₀ + c * (12 * r * b ^ (-(3 : ℝ) / 2)) := by
    have h1 : c * E ≤ c * ((6 / (c0 * r)) * D₀ + 12 * r * b ^ (-(3 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hE_bound hc_nn
    have h2 : c * (6 / (c0 * r)) * D₀ ≤ (6 * c / r) * D₀ := by
      have hinv : 1 / c0 ≤ 1 := (div_le_one hc0).mpr hc0_ge1
      have hrew : c * (6 / (c0 * r)) = (1 / c0) * (6 * c / r) := by
        field_simp [hc0.ne', hr_pos.ne']
      rw [hrew]
      have hnn6 : 0 ≤ 6 * c / r := div_nonneg (mul_nonneg (by norm_num) hc_nn) hr_pos.le
      have hstep : 1 / c0 * (6 * c / r) ≤ 1 * (6 * c / r) :=
        mul_le_mul_of_nonneg_right hinv hnn6
      nlinarith
    have hdist_c : c * ((6 / (c0 * r)) * D₀ + 12 * r * b ^ (-(3 : ℝ) / 2)) =
        c * (6 / (c0 * r)) * D₀ + c * (12 * r * b ^ (-(3 : ℝ) / 2)) := by ring
    linarith
  set B := c * (12 * r * b ^ (-(3 : ℝ) / 2))
  have hB_nn : 0 ≤ B := by positivity
  have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_nn
  have ha_nn : 0 ≤ 6 * c / r := by positivity
  have h12_eq : 12 * c / r = 2 * (6 * c / r) := by ring
  have hrt_nn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
  by_contra hgt; push Not at hgt
  have h1 : (12 * c / r + Real.sqrt B) * D₀ < D₀ ^ 2 := by nlinarith
  have haD : (6 * c / r) * D₀ ≤ (12 * c / r) * D₀ := by nlinarith
  have hrt_lt : Real.sqrt B < D₀ := by linarith
  have hbD : Real.sqrt B ^ 2 ≤ Real.sqrt B * D₀ := by nlinarith
  nlinarith

private lemma gaussian_gap_clamped_bound {n : ℕ} (hn : 1 ≤ n)
    {b D₀ : ℝ} (hb_ge1 : 1 ≤ b)
    {Ω : Measure (Vec n × Vec n)} [IsProbabilityMeasure Ω]
    (hΩ_fst : Ω.map Prod.fst = stdGaussianMeasure n)
    (hΩ_G' : Ω.map (fun z : Vec n × Vec n => T0Inv n z.2) = stdGaussianMeasure n)
    (hG2_Ω : Integrable (fun z : Vec n × Vec n => eucSqNorm z.1) Ω)
    (hG'2_Ω : Integrable (fun z : Vec n × Vec n => eucSqNorm (T0Inv n z.2)) Ω)
    (hG'G_sq_int : Integrable (fun z : Vec n × Vec n => eucSqNorm (T0Inv n z.2 - z.1)) Ω)
    (hbreg_int : Integrable (fun z : Vec n × Vec n =>
      ∑ i : Fin n, (AFun (z.1 i) - AFun (T0Inv n z.2 i) -
        u0Map (T0Inv n z.2 i) * (z.1 i - T0Inv n z.2 i))) Ω)
    (hBreg_eq : (n : ℝ) * D₀ =
      ∫ z, (∑ i : Fin n, (AFun (z.1 i) - AFun (T0Inv n z.2 i) -
        u0Map (T0Inv n z.2 i) * (z.1 i - T0Inv n z.2 i))) ∂Ω) :
    (∫ z, eucSqNorm (T0Inv n z.2 - z.1) ∂Ω) / (n : ℝ) ≤
      (6 / (c0Const * Real.exp (-b))) * D₀ + 12 * Real.exp (-b) * b ^ (-(3 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb_pos : 0 < b := by linarith
  let r := Real.exp (-b)
  have hr_pos : 0 < r := Real.exp_pos _
  have hc0 := c0Const_pos_gg
  have hG'_meas : Measurable (fun z : Vec n × Vec n => T0Inv n z.2) :=
    (T0Inv_measurable n).comp measurable_snd
  let M := Real.sqrt (2 * b)
  have hclamp_cont : Continuous (clampVal M) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_sub_le : ∀ t : ℝ, (t - clampVal M t) ^ 2 ≤ t ^ 2 := fun t => by
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    have habs : |t - clampVal M t| ≤ |t| := by
      unfold clampVal
      by_cases h1 : M ≤ t
      · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · by_cases h2 : t ≤ -M
        · rw [min_eq_right (by linarith), max_eq_left h2, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; linarith
        · rw [min_eq_right (le_of_not_ge h1), max_eq_right (le_of_not_ge h2), sub_self, abs_zero]
          exact abs_nonneg _
    rw [← sq_abs (t - clampVal M t), ← sq_abs t]
    exact sq_le_sq' (by linarith [abs_nonneg (t - clampVal M t), abs_nonneg t]) habs
  have hcont_t : Continuous (fun x : Vec n => ∑ i : Fin n, (x i - clampVal M (x i)) ^ 2) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).sub (hclamp_cont.comp (continuous_apply i))).pow 2
  have htail_G : (∫ z, (∑ i : Fin n, (z.1 i - clampVal M (z.1 i)) ^ 2) ∂Ω) ≤
      (n : ℝ) * (2 * r * b ^ (-(3 : ℝ) / 2)) := by
    rw [← integral_map measurable_fst.aemeasurable hcont_t.aestronglyMeasurable, hΩ_fst,
      stdGaussianMeasure_eq_pi n]
    have hi_int : ∀ i : Fin n, Integrable (fun x : Vec n => (x i - clampVal M (x i)) ^ 2)
        (Measure.pi fun _ : Fin n => stdGaussianMeasure1D) := fun i => by
      refine ((MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussianMeasure1D) i).integrable_comp_of_integrable
        integrable_sq_stdGaussianMeasure1D).mono'
        (((continuous_apply i).sub (hclamp_cont.comp (continuous_apply i))).pow 2).aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hclamp_sub_le (x i))
    rw [integral_finsetSum _ fun i _ => hi_int i]
    calc ∑ i : Fin n, ∫ x : Vec n, (x i - clampVal M (x i)) ^ 2
          ∂(Measure.pi fun _ : Fin n => stdGaussianMeasure1D)
        = ∑ _i : Fin n, ∫ t : ℝ, (t - clampVal M t) ^ 2 ∂stdGaussianMeasure1D := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussianMeasure1D) i
          conv_rhs => rw [← hmp.map_eq]
          exact (integral_map (f := fun t : ℝ => (t - clampVal M t) ^ 2)
            hmp.measurable.aemeasurable ((continuous_id.sub hclamp_cont).pow 2).aestronglyMeasurable).symm
      _ ≤ ∑ _i : Fin n, (2 * r * b ^ (-(3 : ℝ) / 2)) :=
          Finset.sum_le_sum fun _ _ => gaussian_clamp_tail_bound hb_ge1
      _ = (n : ℝ) * (2 * r * b ^ (-(3 : ℝ) / 2)) := by simp [Finset.sum_const, nsmul_eq_mul]
  have htail_G' : (∫ z, (∑ i : Fin n, (T0Inv n z.2 i - clampVal M (T0Inv n z.2 i)) ^ 2) ∂Ω) ≤
      (n : ℝ) * (2 * r * b ^ (-(3 : ℝ) / 2)) := by
    rw [← integral_map hG'_meas.aemeasurable hcont_t.aestronglyMeasurable, hΩ_G',
      ← hΩ_fst, integral_map measurable_fst.aemeasurable hcont_t.aestronglyMeasurable]
    exact htail_G
  have hcl_int : Integrable (fun z : Vec n × Vec n =>
      ∑ i : Fin n, (clampVal M (z.1 i) - clampVal M (T0Inv n z.2 i)) ^ 2) Ω := by
    refine (integrable_const ((n : ℝ) * (2 * M) ^ 2)).mono'
      ((Finset.measurable_sum _ fun i _ =>
        ((hclamp_cont.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).sub
          (hclamp_cont.measurable.comp ((measurable_pi_apply i).comp hG'_meas))).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    calc ∑ i : Fin n, (clampVal M (z.1 i) - clampVal M (T0Inv n z.2 i)) ^ 2
        ≤ ∑ _i : Fin n, (2 * M) ^ 2 := Finset.sum_le_sum fun i _ => by
          have h1 := clampVal_bounds hM0 (z.1 i)
          have h2 := clampVal_bounds hM0 (T0Inv n z.2 i)
          nlinarith
      _ = (n : ℝ) * (2 * M) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hclamp_diff : (∫ z, (∑ i : Fin n, (clampVal M (z.1 i) - clampVal M (T0Inv n z.2 i)) ^ 2) ∂Ω) ≤
      (2 / (c0Const * r)) * ((n : ℝ) * D₀) := by
    have hmono := integral_mono (hcl_int.const_mul ((1 / 2) * c0Const * r)) hbreg_int fun z => by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => AFun_bregman_ge_clamp_sq hb_pos (z.1 i) (T0Inv n z.2 i)
    rw [integral_const_mul, ← hBreg_eq] at hmono
    have hpos_f : 0 < (1 / 2) * c0Const * r := by positivity
    rw [← mul_le_mul_iff_right₀ hpos_f]
    have hrhs : (2 / (c0Const * r)) * ((n : ℝ) * D₀) * ((1 / 2) * c0Const * r) = (n : ℝ) * D₀ := by
      field_simp [hc0.ne', hr_pos.ne']
    linarith
  have htail_G_int : Integrable (fun z : Vec n × Vec n =>
      ∑ i : Fin n, (z.1 i - clampVal M (z.1 i)) ^ 2) Ω :=
    hG2_Ω.mono' (hcont_t.measurable.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Finset.sum_le_sum fun i _ => hclamp_sub_le (z.1 i))
  have htail_G'_int : Integrable (fun z : Vec n × Vec n =>
      ∑ i : Fin n, (T0Inv n z.2 i - clampVal M (T0Inv n z.2 i)) ^ 2) Ω :=
    hG'2_Ω.mono' (hcont_t.measurable.comp hG'_meas).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Finset.sum_le_sum fun i _ => hclamp_sub_le (T0Inv n z.2 i))
  have htri_int := integral_mono hG'G_sq_int
    (((hcl_int.add htail_G_int).add htail_G'_int).const_mul 3) fun z => by
      dsimp only [Pi.add_apply]
      unfold eucSqNorm
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply]
      have hident : T0Inv n z.2 i - z.1 i =
          (T0Inv n z.2 i - clampVal M (T0Inv n z.2 i)) +
            (clampVal M (T0Inv n z.2 i) - clampVal M (z.1 i)) +
            (clampVal M (z.1 i) - z.1 i) := by ring
      rw [hident]
      nlinarith [sq_nonneg ((T0Inv n z.2 i - clampVal M (T0Inv n z.2 i)) -
          (clampVal M (T0Inv n z.2 i) - clampVal M (z.1 i))),
        sq_nonneg ((T0Inv n z.2 i - clampVal M (T0Inv n z.2 i)) -
          (clampVal M (z.1 i) - z.1 i)),
        sq_nonneg ((clampVal M (T0Inv n z.2 i) - clampVal M (z.1 i)) -
          (clampVal M (z.1 i) - z.1 i))]
  have hadd1 := integral_add (hcl_int.add htail_G_int) htail_G'_int
  have hadd2 := integral_add hcl_int htail_G_int
  dsimp only [Pi.add_apply] at htri_int hadd1 hadd2
  rw [integral_const_mul, hadd1, hadd2] at htri_int
  rw [div_le_iff₀ hn_pos]
  have hrhs : ((6 / (c0Const * r)) * D₀ + 12 * r * b ^ (-(3 : ℝ) / 2)) * (n : ℝ) =
      3 * ((2 / (c0Const * r)) * ((n : ℝ) * D₀) + (n : ℝ) * (2 * r * b ^ (-(3 : ℝ) / 2)) +
        (n : ℝ) * (2 * r * b ^ (-(3 : ℝ) / 2))) := by ring
  linarith

private lemma gaussian_gap_coupling_bound {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (Vec n)} {T : Vec n → Vec n}
    (hμ : IsProbabilityMeasure μ)
    (hμ2 : Integrable (fun x => eucSqNorm x) μ)
    (hmap : (stdGaussianMeasure n).map T = μ)
    (hT_meas : Measurable T)
    (hopt : ∀ π : Measure (Vec n × Vec n),
      IsProbabilityMeasure π → π.map Prod.fst = stdGaussianMeasure n → π.map Prod.snd = μ →
      Integrable (fun z => eucInner z.1 z.2) π →
      (∫ z, eucInner z.1 z.2 ∂π) ≤ ∫ x, eucInner x (T x) ∂(stdGaussianMeasure n))
    (hQ2_int : Integrable (fun y : Vec n => eucSqNorm y) (uniformCubeMeasure n))
    {b : ℝ} (hb_ge1 : 1 ≤ b)
    (π_Y : Measure (Vec n × Vec n)) (hπY : IsProbabilityMeasure π_Y)
    (hπY1 : π_Y.map Prod.fst = μ) (hπY2 : π_Y.map Prod.snd = uniformCubeMeasure n)
    (hπY_int : Integrable (fun z => eucSqNorm (z.1 - z.2)) π_Y) :
    let r := Real.exp (-b)
    let c := (∫ z, eucSqNorm (z.1 - z.2) ∂π_Y) / (n : ℝ)
    (∫ x, eucSqNorm (T x - T0Map n x) ∂(stdGaussianMeasure n)) / (n : ℝ) ≤
      2 * c + 8 * (12 * c / r + Real.sqrt (c * (12 * r * b ^ (-(3 : ℝ) / 2)))) := by
  dsimp only
  have : IsProbabilityMeasure π_Y := hπY
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb_pos : 0 < b := by linarith
  let r := Real.exp (-b)
  have hr_pos : 0 < r := Real.exp_pos _
  let c := (∫ z, eucSqNorm (z.1 - z.2) ∂π_Y) / (n : ℝ)
  have hc_nn : 0 ≤ c := div_nonneg (integral_nonneg fun z => eucSqNorm_nonneg _) hn_pos.le
  have hc0 := c0Const_pos_gg
  have hc0_le2 : c0Const ≤ 2 := by
    have hsq : c0Const ^ 2 ≤ 2 := by
      rw [c0Const_sq_gg, div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    nlinarith
  have hc0_ge1 : 1 ≤ c0Const := by
    have hsq : 1 ≤ c0Const ^ 2 := by
      rw [c0Const_sq_gg, le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith
  have hT0_meas : Measurable (T0Map n) :=
    measurable_pi_iff.mpr fun i => u0Map_continuous.measurable.comp (measurable_pi_apply i)
  have hT2_int : Integrable (fun x : Vec n => eucSqNorm (T x)) (stdGaussianMeasure n) :=
    (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable hT_meas.aemeasurable).mp
      (by rwa [hmap])
  have hT02_int : Integrable (fun x : Vec n => eucSqNorm (T0Map n x)) (stdGaussianMeasure n) :=
    (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable hT0_meas.aemeasurable).mp
      (by rwa [T0Map_pushforward])
  let κ : Kernel (Vec n) (Vec n) := π_Y.condKernel
  let Ω : Measure (Vec n × Vec n) := (stdGaussianMeasure n).compProd (κ.comap T hT_meas)
  have hΩ_prob : IsProbabilityMeasure Ω := inferInstance
  have hΩ_fst : Ω.map Prod.fst = stdGaussianMeasure n := by
    change Ω.fst = stdGaussianMeasure n
    exact Measure.fst_compProd (stdGaussianMeasure n) (κ.comap T hT_meas)
  have hΩ_push : Ω.map (fun z : Vec n × Vec n => (T z.1, z.2)) = π_Y := by
    have hpair_m : Measurable (fun z : Vec n × Vec n => (T z.1, z.2)) :=
      (hT_meas.comp measurable_fst).prodMk measurable_snd
    have hdisint : μ.compProd κ = π_Y := by
      have h := π_Y.disintegrate π_Y.condKernel
      rwa [Measure.fst, hπY1] at h
    rw [← hdisint]
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.map_apply hpair_m (hs.prod ht), Measure.compProd_apply_prod hs ht]
    have hpre : (fun z : Vec n × Vec n => (T z.1, z.2)) ⁻¹' (s ×ˢ t) = (T ⁻¹' s) ×ˢ t := by
      ext ⟨g, y⟩; simp
    rw [hpre, Measure.compProd_apply_prod (hT_meas hs) ht]
    simp_rw [Kernel.comap_apply]
    rw [← hmap, setLIntegral_map hs (Kernel.measurable_coe κ ht) hT_meas]
  have hΩ_snd : Ω.map Prod.snd = uniformCubeMeasure n := by
    have hpair_m : Measurable (fun z : Vec n × Vec n => (T z.1, z.2)) :=
      (hT_meas.comp measurable_fst).prodMk measurable_snd
    rw [← hπY2, ← hΩ_push, Measure.map_map measurable_snd hpair_m]; rfl
  have hG2_Ω : Integrable (fun z : Vec n × Vec n => eucSqNorm z.1) Ω :=
    (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (by rw [hΩ_fst]; exact integrable_eucSqNorm_stdGaussian n)
  have hG'_meas : Measurable (fun z : Vec n × Vec n => T0Inv n z.2) :=
    (T0Inv_measurable n).comp measurable_snd
  have hΩ_G' : Ω.map (fun z : Vec n × Vec n => T0Inv n z.2) = stdGaussianMeasure n := by
    change Ω.map (T0Inv n ∘ Prod.snd) = stdGaussianMeasure n
    rw [← Measure.map_map (T0Inv_measurable n) measurable_snd, hΩ_snd, T0Inv_pushforward]
  have hG'2_Ω : Integrable (fun z : Vec n × Vec n => eucSqNorm (T0Inv n z.2)) Ω :=
    (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable hG'_meas.aemeasurable).mp
      (by rw [hΩ_G']; exact integrable_eucSqNorm_stdGaussian n)
  have hY2_Ω : Integrable (fun z : Vec n × Vec n => eucSqNorm z.2) Ω :=
    (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (by rw [hΩ_snd]; exact hQ2_int)
  have hTG2_Ω : Integrable (fun z : Vec n × Vec n => eucSqNorm (T z.1)) Ω :=
    (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable
      (hT_meas.comp measurable_fst).aemeasurable).mp
      (by
        change Integrable (fun x => eucSqNorm x) (Ω.map (T ∘ Prod.fst))
        rw [← Measure.map_map hT_meas measurable_fst, hΩ_fst, hmap]; exact hμ2)
  have hTGY_int : Integrable (fun z : Vec n × Vec n => eucSqNorm (T z.1 - z.2)) Ω := by
    have hpair_m : Measurable (fun z : Vec n × Vec n => (T z.1, z.2)) :=
      (hT_meas.comp measurable_fst).prodMk measurable_snd
    exact (integrable_map_measure (measurable_eucSqNorm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      hpair_m.aemeasurable).mp (by rwa [hΩ_push])
  have hTGY_val : (∫ z, eucSqNorm (T z.1 - z.2) ∂Ω) = ∫ w, eucSqNorm (w.1 - w.2) ∂π_Y := by
    have hpair_m : Measurable (fun z : Vec n × Vec n => (T z.1, z.2)) :=
      (hT_meas.comp measurable_fst).prodMk measurable_snd
    rw [← hΩ_push, integral_map (f := fun w : Vec n × Vec n => eucSqNorm (w.1 - w.2))
      hpair_m.aemeasurable
      (measurable_eucSqNorm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable]
  have hinner_int : ∀ {u v : Vec n × Vec n → Vec n},
      Measurable u → Measurable v →
      Integrable (fun z => eucSqNorm (u z)) Ω → Integrable (fun z => eucSqNorm (v z)) Ω →
      Integrable (fun z => eucInner (u z) (v z)) Ω := by
    intro u v hu hv hiu hiv
    refine ((hiu.add hiv).const_mul (1 / 2)).mono'
      ((Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp hu).mul ((measurable_pi_apply i).comp hv)).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    have hcs := eucInner_sq_le (u z) (v z)
    have hsq : |eucInner (u z) (v z)| ^ 2 ≤ ((eucSqNorm (u z) + eucSqNorm (v z)) / 2) ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (eucSqNorm (u z) - eucSqNorm (v z))]
    have hnn : 0 ≤ (eucSqNorm (u z) + eucSqNorm (v z)) / 2 :=
      div_nonneg (add_nonneg (eucSqNorm_nonneg _) (eucSqNorm_nonneg _)) (by norm_num)
    have hle := le_of_sq_le_sq hsq hnn
    have hhalf : (1 / 2 : ℝ) * (eucSqNorm (u z) + eucSqNorm (v z)) =
        (eucSqNorm (u z) + eucSqNorm (v z)) / 2 := by ring
    dsimp only [Pi.add_apply]
    linarith
  have hae_Y : ∀ᵐ z ∂Ω, T0Map n (T0Inv n z.2) = z.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [hΩ_snd]; exact T0Map_T0Inv_ae n)
  have hcontA : Continuous (fun x : Vec n => ∑ i : Fin n, AFun (x i)) :=
    continuous_finsetSum _ fun i _ =>
      (continuous_iff_continuousAt.mpr fun t => (AFun_hasDerivAt t).continuousAt).comp (continuous_apply i)
  have hA_int_γ : Integrable (fun x : Vec n => ∑ i : Fin n, AFun (x i)) (stdGaussianMeasure n) := by
    refine (((integrable_eucSqNorm_stdGaussian n).add (integrable_const (n : ℝ))).const_mul
      (Real.sqrt 3)).mono' hcontA.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    calc |∑ i : Fin n, AFun (x i)|
        ≤ ∑ i : Fin n, |AFun (x i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, Real.sqrt 3 * |x i| := Finset.sum_le_sum fun i _ => AFun_abs_le _
      _ = Real.sqrt 3 * ∑ i : Fin n, |x i| := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt 3 * (eucSqNorm x + (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          unfold eucSqNorm
          have hn_sum : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
          rw [hn_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          nlinarith [sq_abs (x i), sq_nonneg (|x i| - 1)]
  have hA_G_eq : (∫ z, (∑ i : Fin n, AFun (z.1 i)) ∂Ω) =
      ∫ z, (∑ i : Fin n, AFun (T0Inv n z.2 i)) ∂Ω := by
    rw [← integral_map measurable_fst.aemeasurable hcontA.aestronglyMeasurable, hΩ_fst,
      ← hΩ_G', integral_map hG'_meas.aemeasurable hcontA.aestronglyMeasurable]
  have hAG_int : Integrable (fun z : Vec n × Vec n => ∑ i : Fin n, AFun (z.1 i)) Ω :=
    (integrable_map_measure hcontA.aestronglyMeasurable measurable_fst.aemeasurable).mp (by rwa [hΩ_fst])
  have hAG'_int : Integrable (fun z : Vec n × Vec n => ∑ i : Fin n, AFun (T0Inv n z.2 i)) Ω :=
    (integrable_map_measure hcontA.aestronglyMeasurable hG'_meas.aemeasurable).mp (by rwa [hΩ_G'])
  have hG'G_sq_int : Integrable (fun z : Vec n × Vec n => eucSqNorm (T0Inv n z.2 - z.1)) Ω := by
    refine ((hG'2_Ω.add hG2_Ω).const_mul 2).mono'
      (measurable_eucSqNorm.comp (hG'_meas.sub measurable_fst)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]; exact eucSqNorm_sub_le _ _
  let D₀ : ℝ := (1 / (n : ℝ)) * ∫ z, eucInner (T0Inv n z.2 - z.1) z.2 ∂Ω
  have hbreg_ae : (fun z : Vec n × Vec n =>
      ∑ i : Fin n, (AFun (z.1 i) - AFun (T0Inv n z.2 i) -
        u0Map (T0Inv n z.2 i) * (z.1 i - T0Inv n z.2 i))) =ᵐ[Ω]
      fun z => (∑ i : Fin n, AFun (z.1 i)) - (∑ i : Fin n, AFun (T0Inv n z.2 i)) +
        eucInner (T0Inv n z.2 - z.1) z.2 := by
    filter_upwards [hae_Y] with z hz
    have hcoord : ∀ i : Fin n, u0Map (T0Inv n z.2 i) = z.2 i := fun i => congrFun hz i
    unfold eucInner
    simp_rw [hcoord, Pi.sub_apply, Finset.sum_sub_distrib]
    have hsum_neg : (∑ i : Fin n, z.2 i * (z.1 i - T0Inv n z.2 i)) =
        -(∑ i : Fin n, (T0Inv n z.2 i - z.1 i) * z.2 i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hinn_int := hinner_int (hG'_meas.sub measurable_fst) measurable_snd hG'G_sq_int hY2_Ω
  have hbreg_int : Integrable (fun z : Vec n × Vec n =>
      ∑ i : Fin n, (AFun (z.1 i) - AFun (T0Inv n z.2 i) -
        u0Map (T0Inv n z.2 i) * (z.1 i - T0Inv n z.2 i))) Ω :=
    ((hAG_int.sub hAG'_int).add hinn_int).congr hbreg_ae.symm
  have hBreg_eq : (n : ℝ) * D₀ =
      ∫ z, (∑ i : Fin n, (AFun (z.1 i) - AFun (T0Inv n z.2 i) -
        u0Map (T0Inv n z.2 i) * (z.1 i - T0Inv n z.2 i))) ∂Ω := by
    have h1 : (n : ℝ) * D₀ = ∫ z, eucInner (T0Inv n z.2 - z.1) z.2 ∂Ω := by
      unfold D₀; field_simp [hn_pos.ne']
    rw [h1, integral_congr_ae hbreg_ae]
    have hadd := integral_add (hAG_int.sub hAG'_int) hinn_int
    have hsub := integral_sub hAG_int hAG'_int
    dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
    rw [hadd, hsub, hA_G_eq, sub_self, zero_add]
  have hopt_Ω : (∫ z, eucInner (T0Inv n z.2) (T z.1) ∂Ω) ≤
      ∫ z, eucInner z.1 (T z.1) ∂Ω := by
    let φ_map : Vec n × Vec n → Vec n × Vec n := fun z => (T0Inv n z.2, T z.1)
    have hφ_m : Measurable φ_map := hG'_meas.prodMk (hT_meas.comp measurable_fst)
    let π' := Ω.map φ_map
    have hπ'_prob : IsProbabilityMeasure π' := isProbabilityMeasure_map_of_measurable Ω hφ_m
    have hπ'1 : π'.map Prod.fst = stdGaussianMeasure n := by
      rw [Measure.map_map measurable_fst hφ_m]; exact hΩ_G'
    have hπ'2 : π'.map Prod.snd = μ := by
      rw [Measure.map_map measurable_snd hφ_m]
      change Ω.map (T ∘ Prod.fst) = μ
      rw [← Measure.map_map hT_meas measurable_fst, hΩ_fst, hmap]
    have hinner_m : Measurable (fun w : Vec n × Vec n => eucInner w.1 w.2) :=
      Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp measurable_fst).mul
          ((measurable_pi_apply i).comp measurable_snd)
    have hπ'_int : Integrable (fun w : Vec n × Vec n => eucInner w.1 w.2) π' :=
      (integrable_map_measure hinner_m.aestronglyMeasurable hφ_m.aemeasurable).mpr
        (hinner_int hG'_meas (hT_meas.comp measurable_fst) hG'2_Ω hTG2_Ω)
    have hstep := hopt π' hπ'_prob hπ'1 hπ'2 hπ'_int
    rw [integral_map hφ_m.aemeasurable hinner_m.aestronglyMeasurable] at hstep
    have hrhs_eq : (∫ x, eucInner x (T x) ∂(stdGaussianMeasure n)) =
        ∫ z, eucInner z.1 (T z.1) ∂Ω := by
      have hm : Measurable (fun x : Vec n => eucInner x (T x)) :=
        Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul ((measurable_pi_apply i).comp hT_meas)
      rw [← hΩ_fst, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
    linarith
  have hD0_le_cs : D₀ ≤ Real.sqrt c *
      Real.sqrt ((∫ z, eucSqNorm (T0Inv n z.2 - z.1) ∂Ω) / (n : ℝ)) := by
    have hdiff_le : (∫ z, eucInner (T0Inv n z.2 - z.1) z.2 ∂Ω) ≤
        ∫ z, eucInner (T0Inv n z.2 - z.1) (z.2 - T z.1) ∂Ω := by
      have hi1 := hinner_int (hG'_meas.sub measurable_fst) measurable_snd hG'G_sq_int hY2_Ω
      have hi2 := hinner_int (hG'_meas.sub measurable_fst) (hT_meas.comp measurable_fst) hG'G_sq_int hTG2_Ω
      have hsub_eq : (fun z : Vec n × Vec n => eucInner (T0Inv n z.2 - z.1) (z.2 - T z.1)) =
          fun z => eucInner (T0Inv n z.2 - z.1) z.2 - eucInner (T0Inv n z.2 - z.1) (T z.1) := by
        ext z; unfold eucInner; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
      have hsub_i := integral_sub hi1 hi2
      dsimp only [Pi.sub_apply, Function.comp_apply] at hsub_i
      rw [hsub_eq, hsub_i]
      have hopt_sub : (∫ z, eucInner (T0Inv n z.2 - z.1) (T z.1) ∂Ω) ≤ 0 := by
        have ha := hinner_int hG'_meas (hT_meas.comp measurable_fst) hG'2_Ω hTG2_Ω
        have hb := hinner_int measurable_fst (hT_meas.comp measurable_fst) hG2_Ω hTG2_Ω
        have heq : (fun z : Vec n × Vec n => eucInner (T0Inv n z.2 - z.1) (T z.1)) =
            fun z => eucInner (T0Inv n z.2) (T z.1) - eucInner z.1 (T z.1) := by
          ext z; unfold eucInner; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
        have hsub_ab := integral_sub ha hb
        dsimp only [Pi.sub_apply, Function.comp_apply] at hsub_ab
        rw [heq, hsub_ab]; linarith
      linarith
    have hcs_int : (∫ z, eucInner (T0Inv n z.2 - z.1) (z.2 - T z.1) ∂Ω) ≤
        Real.sqrt (∫ z, eucSqNorm (T0Inv n z.2 - z.1) ∂Ω) *
          Real.sqrt (∫ z, eucSqNorm (T z.1 - z.2) ∂Ω) := by
      have hsub_int : Integrable (fun z : Vec n × Vec n => eucSqNorm (z.2 - T z.1)) Ω :=
        hTGY_int.congr (ae_of_all _ fun z => eucSqNorm_sub_comm _ _)
      have hiL := hinner_int (hG'_meas.sub measurable_fst)
        (measurable_snd.sub (hT_meas.comp measurable_fst)) hG'G_sq_int hsub_int
      have h := integral_eucInner_le_sqrt_mul_sqrt (hG'_meas.sub measurable_fst)
        (measurable_snd.sub (hT_meas.comp measurable_fst)) hG'G_sq_int hsub_int hiL
      dsimp only [Pi.sub_apply, Function.comp_apply] at h
      have hsym : (∫ z, eucSqNorm (z.2 - T z.1) ∂Ω) = ∫ z, eucSqNorm (T z.1 - z.2) ∂Ω :=
        integral_congr_ae (ae_of_all _ fun z => eucSqNorm_sub_comm _ _)
      rwa [hsym] at h
    have hdiv_cs : D₀ ≤ (Real.sqrt (∫ z, eucSqNorm (T0Inv n z.2 - z.1) ∂Ω) *
        Real.sqrt (∫ z, eucSqNorm (T z.1 - z.2) ∂Ω)) / (n : ℝ) := by
      unfold D₀; rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hdiff_le.trans hcs_int) hn_pos.le
    have hrhs_eq : (Real.sqrt (∫ z, eucSqNorm (T0Inv n z.2 - z.1) ∂Ω) *
        Real.sqrt (∫ z, eucSqNorm (T z.1 - z.2) ∂Ω)) / (n : ℝ) =
        Real.sqrt c * Real.sqrt ((∫ z, eucSqNorm (T0Inv n z.2 - z.1) ∂Ω) / (n : ℝ)) := by
      rw [hTGY_val, Real.sqrt_div (integral_nonneg fun z => eucSqNorm_nonneg _),
        Real.sqrt_div (integral_nonneg fun z => eucSqNorm_nonneg _)]
      have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']
      rw [hsqn]
    linarith
  have hG'G_bound : (∫ z, eucSqNorm (T0Inv n z.2 - z.1) ∂Ω) / (n : ℝ) ≤
      (6 / (c0Const * r)) * D₀ + 12 * r * b ^ (-(3 : ℝ) / 2) :=
    gaussian_gap_clamped_bound hn hb_ge1 hΩ_fst hΩ_G' hG2_Ω hG'2_Ω hG'G_sq_int hbreg_int hBreg_eq
  have hD0_nn : 0 ≤ D₀ := by
    have h1 : 0 ≤ (n : ℝ) * D₀ := by
      rw [hBreg_eq]
      refine integral_nonneg fun z => Finset.sum_nonneg fun i _ => ?_
      have := AFun_bregman_ge_u0_sq (z.1 i) (T0Inv n z.2 i)
      have hnn : 0 ≤ (u0Map (z.1 i) - u0Map (T0Inv n z.2 i)) ^ 2 / (2 * c0Const) := by positivity
      linarith
    nlinarith
  have hD0_ub : D₀ ≤ 12 * c / r + Real.sqrt (c * (12 * r * b ^ (-(3 : ℝ) / 2))) :=
    gaussian_gap_quad_solve hc_nn hr_pos hb_pos hc0 hc0_ge1 hD0_nn
      (div_nonneg (integral_nonneg fun z => eucSqNorm_nonneg _) hn_pos.le) hD0_le_cs hG'G_bound
  have hYT0_int : Integrable (fun z : Vec n × Vec n => eucSqNorm (z.2 - T0Map n z.1)) Ω := by
    have hT0_Ω : Integrable (fun z : Vec n × Vec n => eucSqNorm (T0Map n z.1)) Ω :=
      (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable
        (hT0_meas.comp measurable_fst).aemeasurable).mp
        (by
          change Integrable (fun x => eucSqNorm x) (Ω.map (T0Map n ∘ Prod.fst))
          rw [← Measure.map_map hT0_meas measurable_fst, hΩ_fst, T0Map_pushforward]; exact hQ2_int)
    refine ((hY2_Ω.add hT0_Ω).const_mul 2).mono'
      (measurable_eucSqNorm.comp (measurable_snd.sub (hT0_meas.comp measurable_fst))).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]; exact eucSqNorm_sub_le _ _)
  have hYT0_le : (∫ z, eucSqNorm (z.2 - T0Map n z.1) ∂Ω) ≤ 2 * c0Const * ((n : ℝ) * D₀) := by
    rw [hBreg_eq]
    have hmono : (∫ z, eucSqNorm (z.2 - T0Map n z.1) / (2 * c0Const) ∂Ω) ≤
        ∫ z, (∑ i : Fin n, (AFun (z.1 i) - AFun (T0Inv n z.2 i) -
          u0Map (T0Inv n z.2 i) * (z.1 i - T0Inv n z.2 i))) ∂Ω := by
      refine integral_mono_ae (hYT0_int.div_const _) hbreg_int ?_
      filter_upwards [hae_Y] with z hz
      unfold eucSqNorm T0Map
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : u0Map (T0Inv n z.2 i) = z.2 i := congrFun hz i
      have h := AFun_bregman_ge_u0_sq (z.1 i) (T0Inv n z.2 i)
      rw [hi] at h
      simp only [Pi.sub_apply]
      have hsq : (z.2 i - u0Map (z.1 i)) ^ 2 = (u0Map (z.1 i) - z.2 i) ^ 2 := by ring
      rw [hi, hsq]; exact h
    rw [integral_div, div_le_iff₀ (by positivity)] at hmono
    linarith
  have hdiff_int : Integrable (fun x : Vec n => eucSqNorm (T x - T0Map n x)) (stdGaussianMeasure n) :=
    ((hT2_int.add hT02_int).const_mul 2).mono'
      (measurable_eucSqNorm.comp (hT_meas.sub hT0_meas)).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]; exact eucSqNorm_sub_le _ _)
  have htri_final : (∫ x, eucSqNorm (T x - T0Map n x) ∂(stdGaussianMeasure n)) ≤
      2 * (∫ z, eucSqNorm (T z.1 - z.2) ∂Ω) + 2 * (∫ z, eucSqNorm (z.2 - T0Map n z.1) ∂Ω) := by
    have hlift : (∫ x, eucSqNorm (T x - T0Map n x) ∂(stdGaussianMeasure n)) =
        ∫ z, eucSqNorm (T z.1 - T0Map n z.1) ∂Ω := by
      rw [← hΩ_fst, integral_map (f := fun x => eucSqNorm (T x - T0Map n x))
        measurable_fst.aemeasurable
        (measurable_eucSqNorm.comp (hT_meas.sub hT0_meas)).aestronglyMeasurable]
    have hlift_int : Integrable (fun z : Vec n × Vec n => eucSqNorm (T z.1 - T0Map n z.1)) Ω :=
      (integrable_map_measure (measurable_eucSqNorm.comp (hT_meas.sub hT0_meas)).aestronglyMeasurable
        measurable_fst.aemeasurable).mp (by rwa [hΩ_fst])
    rw [hlift]
    have hmono := integral_mono hlift_int ((hTGY_int.add hYT0_int).const_mul 2) fun z => by
      have hsub : T z.1 - T0Map n z.1 = (T z.1 - z.2) + (z.2 - T0Map n z.1) := by abel
      rw [hsub]; exact eucSqNorm_add_le _ _
    have hadd := integral_add hTGY_int hYT0_int
    dsimp only [Pi.add_apply] at hmono
    rw [integral_const_mul, hadd] at hmono
    linarith
  rw [div_le_iff₀ hn_pos]
  have hc_eq : (∫ z, eucSqNorm (T z.1 - z.2) ∂Ω) = (n : ℝ) * c := by
    rw [hTGY_val]; dsimp only [c]; field_simp [hn_pos.ne']
  have h4c0 : 4 * c0Const * D₀ ≤ 8 * (12 * c / r + Real.sqrt (c * (12 * r * b ^ (-(3 : ℝ) / 2)))) := by
    have h1 : 4 * c0Const * D₀ ≤ 8 * D₀ := by nlinarith
    linarith
  nlinarith

/-! ### Main Theorem: Lemma 8.1 (`lem:gap`, Section 8) -/

/-- **Lemma 8.1 (`lem:gap`, Section 8):**
For any optimal Gaussian transport `T` pushing `γ_n` to `μ` (maximizing correlation with the
Gaussian source) and `q = W_2²(μ, U_n) / n > 0`,
`(1/n) ∫ |T(x) - T₀(x)|² dγ_n ≤ C * q^{2/3} / √(log(e + 1/q))`. -/
theorem lemma_8_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (μ : Measure (Vec n)) (T : Vec n → Vec n),
        IsProbabilityMeasure μ →
        Integrable (fun x => eucSqNorm x) μ →
        (∫ x, eucSqNorm x ∂μ) = (n : ℝ) →
        (stdGaussianMeasure n).map T = μ →
        Measurable T →
        (∀ π : Measure (Vec n × Vec n),
          IsProbabilityMeasure π →
          π.map Prod.fst = stdGaussianMeasure n →
          π.map Prod.snd = μ →
          Integrable (fun z => eucInner z.1 z.2) π →
          (∫ z, eucInner z.1 z.2 ∂π) ≤ ∫ x, eucInner x (T x) ∂(stdGaussianMeasure n)) →
        let q := w2Sq μ (uniformCubeMeasure n) / (n : ℝ)
        0 < q → q ≤ 2 →
        (∫ x, eucSqNorm (T x - T0Map n x) ∂(stdGaussianMeasure n)) / (n : ℝ) ≤
          C * q ^ ((2 : ℝ) / 3) / Real.sqrt (Real.log (Real.exp 1 + 1 / q)) := by
  refine ⟨5000, by norm_num, fun n hn μ T hμ hμ2 hμ_tr hmap hT_meas hopt => ?_⟩
  dsimp only
  intro hq_pos hq_le2
  set q := w2Sq μ (uniformCubeMeasure n) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (Real.exp 1 + 1 / q) := by
    apply Real.log_pos
    have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith [div_pos zero_lt_one hq_pos]
  have hT0_meas : Measurable (T0Map n) :=
    measurable_pi_iff.mpr fun i => u0Map_continuous.measurable.comp (measurable_pi_apply i)
  have hT2_int : Integrable (fun x : Vec n => eucSqNorm (T x)) (stdGaussianMeasure n) :=
    (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable hT_meas.aemeasurable).mp
      (by rwa [hmap])
  have hT2_val : (∫ x, eucSqNorm (T x) ∂(stdGaussianMeasure n)) = (n : ℝ) := by
    rw [← integral_map hT_meas.aemeasurable measurable_eucSqNorm.aestronglyMeasurable, hmap, hμ_tr]
  -- `U_n` has integrable second moment equal to `n`
  have hQ2_1 : Integrable (fun t : ℝ => t ^ 2) uniformIntervalMeasure := by
    unfold uniformIntervalMeasure
    have hmeas_u : Measurable (fun t : ℝ => ENNReal.ofReal (uniformIntervalDensity t)) := by
      have heq : uniformIntervalDensity =
          (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => 1 / (2 * Real.sqrt 3)) := by
        ext t; simp [uniformIntervalDensity, Set.indicator, abs_le]
      rw [heq]; exact ENNReal.measurable_ofReal.comp (measurable_const.indicator measurableSet_Icc)
    rw [integrable_withDensity_iff_integrable_smul₀' (f := fun t => ENNReal.ofReal (uniformIntervalDensity t))
      hmeas_u.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hrew : (fun t : ℝ => (ENNReal.ofReal (uniformIntervalDensity t)).toReal • t ^ 2) =
        (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun t => (1 / (2 * Real.sqrt 3)) * t ^ 2) := by
      ext t; rw [ENNReal.toReal_ofReal (uniformIntervalDensity_nonneg t), smul_eq_mul]
      simp [uniformIntervalDensity, Set.indicator, abs_le]
    rw [hrew]
    exact ((continuous_const.mul (continuous_pow 2)).continuousOn.integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  have hQ2_1_val : (∫ t : ℝ, t ^ 2 ∂uniformIntervalMeasure) = 1 := by
    unfold uniformIntervalMeasure
    have hmeas_u : Measurable (fun t : ℝ => ENNReal.ofReal (uniformIntervalDensity t)) := by
      have heq : uniformIntervalDensity =
          (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => 1 / (2 * Real.sqrt 3)) := by
        ext t; simp [uniformIntervalDensity, Set.indicator, abs_le]
      rw [heq]; exact ENNReal.measurable_ofReal.comp (measurable_const.indicator measurableSet_Icc)
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun t => ENNReal.ofReal (uniformIntervalDensity t))
      hmeas_u (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hrew : (fun t : ℝ => (ENNReal.ofReal (uniformIntervalDensity t)).toReal • t ^ 2) =
        fun t => t ^ 2 * uniformIntervalDensity t := by
      ext t; rw [ENNReal.toReal_ofReal (uniformIntervalDensity_nonneg t), smul_eq_mul, mul_comm]
    rw [hrew]; exact uniformIntervalDensity_moments.2.1
  have hQ2_int : Integrable (fun y : Vec n => eucSqNorm y) (uniformCubeMeasure n) := by
    unfold eucSqNorm uniformCubeMeasure
    refine integrable_finsetSum _ fun i _ => ?_
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n => uniformIntervalMeasure) i).integrable_comp_of_integrable hQ2_1
  have hQ2_val : (∫ y : Vec n, eucSqNorm y ∂(uniformCubeMeasure n)) = (n : ℝ) := by
    unfold eucSqNorm uniformCubeMeasure
    have hi : ∀ i : Fin n, Integrable (fun y : Vec n => (y i) ^ 2)
        (Measure.pi fun _ : Fin n => uniformIntervalMeasure) := fun i =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n => uniformIntervalMeasure) i).integrable_comp_of_integrable hQ2_1
    rw [integral_finsetSum _ fun i _ => hi i]
    have heach : ∀ i : Fin n, (∫ y : Vec n, (y i) ^ 2 ∂Measure.pi (fun _ : Fin n => uniformIntervalMeasure)) = 1 := by
      intro i
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => uniformIntervalMeasure) i
      have h1 : (∫ t : ℝ, t ^ 2 ∂uniformIntervalMeasure) =
          ∫ y : Vec n, (y i) ^ 2 ∂Measure.pi (fun _ : Fin n => uniformIntervalMeasure) := by
        conv_lhs => rw [← hmp.map_eq]
        exact integral_map (f := fun t : ℝ => t ^ 2)
          hmp.measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable
      rw [← h1, hQ2_1_val]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hT02_int : Integrable (fun x : Vec n => eucSqNorm (T0Map n x)) (stdGaussianMeasure n) :=
    (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable hT0_meas.aemeasurable).mp
      (by rwa [T0Map_pushforward])
  have hT02_val : (∫ x, eucSqNorm (T0Map n x) ∂(stdGaussianMeasure n)) = (n : ℝ) := by
    rw [← integral_map hT0_meas.aemeasurable measurable_eucSqNorm.aestronglyMeasurable,
      T0Map_pushforward, hQ2_val]
  -- Case 1: Large `q ≥ 1 / 100`
  by_cases hq_big : 1 / 100 ≤ q
  · have hdiff_int : Integrable (fun x : Vec n => eucSqNorm (T x - T0Map n x)) (stdGaussianMeasure n) := by
      refine ((hT2_int.add hT02_int).const_mul 2).mono'
        (measurable_eucSqNorm.comp (hT_meas.sub hT0_meas)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
      exact eucSqNorm_sub_le (T x) (T0Map n x)
    have h4 : (∫ x, eucSqNorm (T x - T0Map n x) ∂(stdGaussianMeasure n)) / (n : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hn_pos]
      have hmono := integral_mono hdiff_int ((hT2_int.add hT02_int).const_mul 2)
        (fun x => eucSqNorm_sub_le (T x) (T0Map n x))
      have hadd := integral_add hT2_int hT02_int
      dsimp only [Pi.add_apply] at hmono
      rw [integral_const_mul, hadd, hT2_val, hT02_val] at hmono
      linarith
    have hq23 : (1 / 100 : ℝ) ≤ q ^ ((2 : ℝ) / 3) := by
      have h1 : (1 / 100 : ℝ) ^ ((2 : ℝ) / 3) ≤ q ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by norm_num) hq_big (by norm_num)
      have h2 : (1 / 100 : ℝ) ^ (1 : ℝ) ≤ (1 / 100 : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h2; linarith
    have hlog_ub : Real.log (Real.exp 1 + 1 / q) ≤ 121 := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.exp 1 + 1 / q)
      have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hinv : 1 / q ≤ 100 := (div_le_iff₀ hq_pos).mpr (by linarith)
      linarith
    have hsqlog : Real.sqrt (Real.log (Real.exp 1 + 1 / q)) ≤ 11 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hrhs : 4 ≤ 5000 * q ^ ((2 : ℝ) / 3) / Real.sqrt (Real.log (Real.exp 1 + 1 / q)) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
      nlinarith
    linarith
  · -- Case 2: Small `0 < q < 1 / 100`
    have hq_sm : q < 1 / 100 := not_le.mp hq_big
    -- Explicit `L = (1/3) log (1/q) > 1.5`, `b = L - (1/2) log L ≥ (3/4) L > 1`, `r = exp(-b) = q^{1/3} √L`
    let L : ℝ := (1 / 3) * Real.log (1 / q)
    have h1q_gt : 100 < 1 / q := (lt_div_iff₀ hq_pos).mpr (by linarith)
    have hlog1q_gt : 4 < Real.log (1 / q) := by
      have h4 : Real.exp 4 < 100 := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have h2 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        have hsq : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
        have h4' : (Real.exp 1) ^ 4 < 81 := by
          have : (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 := by ring
          rw [this]; nlinarith [sq_nonneg (Real.exp 1)]
        linarith
      rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith
    have hL_gt : 4 / 3 < L := by unfold L; linarith
    have hL_pos : 0 < L := by linarith
    have hlogL_le : Real.log L ≤ L / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < L / 2)
      have h2 : Real.log (L / 2) = Real.log L - Real.log 2 := Real.log_div hL_pos.ne' (by norm_num)
      have hlog2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
      linarith
    let b : ℝ := L - (1 / 2) * Real.log L
    have hb_ge_34L : (3 / 4) * L ≤ b := by unfold b; linarith
    have hb_ge1 : 1 ≤ b := by linarith
    have hb_pos : 0 < b := by linarith
    let r : ℝ := Real.exp (-b)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_eq : r = q ^ ((1 : ℝ) / 3) * Real.sqrt L := by
      have h1 : Real.exp (-L) = q ^ ((1 : ℝ) / 3) := by
        dsimp only [L]
        rw [show (1 / q : ℝ) = q⁻¹ from one_div q, Real.log_inv, mul_neg, neg_neg,
          mul_comm, Real.exp_mul, Real.exp_log hq_pos]
      have h2 : Real.exp ((1 / 2 : ℝ) * Real.log L) = Real.sqrt L := by
        rw [mul_comm, Real.exp_mul, Real.exp_log hL_pos, ← Real.sqrt_eq_rpow]
      dsimp only [r, b]
      rw [neg_sub, sub_eq_add_neg, Real.exp_add, h1, h2, mul_comm]
    have hcoupling_bound : ∀ (c_Y : ℝ),
        (∃ π_Y : Measure (Vec n × Vec n),
          IsProbabilityMeasure π_Y ∧
          π_Y.map Prod.fst = μ ∧
          π_Y.map Prod.snd = uniformCubeMeasure n ∧
          Integrable (fun z => eucSqNorm (z.1 - z.2)) π_Y ∧
          c_Y = ∫ z, eucSqNorm (z.1 - z.2) ∂π_Y) →
        let c := c_Y / (n : ℝ)
        (∫ x, eucSqNorm (T x - T0Map n x) ∂(stdGaussianMeasure n)) / (n : ℝ) ≤
          2 * c + 8 * (12 * c / r + Real.sqrt (c * (12 * r * b ^ (-(3 : ℝ) / 2)))) := by
      rintro c_Y ⟨π_Y, hπY, hπY1, hπY2, hπY_int, rfl⟩
      exact gaussian_gap_coupling_bound hn hμ hμ2 hmap hT_meas hopt hQ2_int hb_ge1
        π_Y hπY hπY1 hπY2 hπY_int
    -- Pass to the infimum `c_Y → w2Sq μ (uniformCubeMeasure n)` (`c → q`)
    let S_cost : Set ℝ := { c_Y : ℝ | ∃ π_Y : Measure (Vec n × Vec n),
      IsProbabilityMeasure π_Y ∧ π_Y.map Prod.fst = μ ∧ π_Y.map Prod.snd = uniformCubeMeasure n ∧
      Integrable (fun z => eucSqNorm (z.1 - z.2)) π_Y ∧
      c_Y = ∫ z, eucSqNorm (z.1 - z.2) ∂π_Y }
    have hS_ne : S_cost.Nonempty := by
      let π₀ := μ.prod (uniformCubeMeasure n)
      have hint0 : Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) π₀ := by
        refine ((hμ2.comp_fst (uniformCubeMeasure n)).add (hQ2_int.comp_snd μ) |>.const_mul 2).mono'
          (measurable_eucSqNorm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
          (ae_of_all _ fun z => ?_)
        rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]; exact eucSqNorm_sub_le _ _
      exact ⟨∫ z, eucSqNorm (z.1 - z.2) ∂π₀, π₀, inferInstance,
        by simp [π₀, Measure.map_fst_prod], by simp [π₀, Measure.map_snd_prod], hint0, rfl⟩
    have hLHS_le_q : (∫ x, eucSqNorm (T x - T0Map n x) ∂(stdGaussianMeasure n)) / (n : ℝ) ≤
        2 * q + 8 * (12 * q / r + Real.sqrt (q * (12 * r * b ^ (-(3 : ℝ) / 2)))) := by
      -- For every `ε > 0`, pick `c_Y ∈ S_cost` with `c_Y < w2Sq + n * ε`
      by_contra hgt
      push Not at hgt
      set LHS := (∫ x, eucSqNorm (T x - T0Map n x) ∂(stdGaussianMeasure n)) / (n : ℝ)
      let f_bd : ℝ → ℝ := fun c => 2 * c + 8 * (12 * c / r + Real.sqrt (c * (12 * r * b ^ (-(3 : ℝ) / 2))))
      have hf_cont : Continuous f_bd := by
        unfold f_bd; fun_prop
      have hopen : ∀ᶠ c in 𝓝 q, f_bd c < LHS := hf_cont.continuousAt.eventually (gt_mem_nhds hgt)
      rw [Metric.eventually_nhds_iff] at hopen
      rcases hopen with ⟨ε, hε_pos, hε⟩
      have hlt_inf : w2Sq μ (uniformCubeMeasure n) < w2Sq μ (uniformCubeMeasure n) + (n : ℝ) * ε := by
        linarith [mul_pos hn_pos hε_pos]
      rcases exists_lt_of_csInf_lt hS_ne hlt_inf with ⟨c_Y, hcY_mem, hcY_lt⟩
      have hcY_ge : w2Sq μ (uniformCubeMeasure n) ≤ c_Y :=
        csInf_le ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; exact integral_nonneg fun z => eucSqNorm_nonneg _⟩ hcY_mem
      have hdist : dist (c_Y / (n : ℝ)) q < ε := by
        rw [Real.dist_eq, abs_of_nonneg (by
          unfold q; rw [← sub_div]; exact div_nonneg (by linarith) hn_pos.le)]
        unfold q; rw [← sub_div, div_lt_iff₀ hn_pos]; linarith
      have h1 := hε hdist
      have h2 := hcoupling_bound c_Y hcY_mem
      dsimp only [f_bd] at h1
      linarith
    -- Simplify `2 q + 8 (12 q / r + √(q * 12 r b^{-3/2}))` using `r = q^{1/3} √L`, `b ≥ (3/4) L`, `log(e + 1/q) ≤ 6 L`
    have hlog_le_6L : Real.log (Real.exp 1 + 1 / q) ≤ 6 * L := by
      have he : Real.exp 1 ≤ 1 / q := by
        have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        linarith
      have h1 : Real.exp 1 + 1 / q ≤ 2 * (1 / q) := by linarith
      have h2 : Real.log (Real.exp 1 + 1 / q) ≤ Real.log (2 * (1 / q)) :=
        Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (by positivity)] at h2
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      unfold L; linarith
    have hsq_log : Real.sqrt (Real.log (Real.exp 1 + 1 / q)) ≤ Real.sqrt 6 * Real.sqrt L := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
      exact Real.sqrt_le_sqrt hlog_le_6L
    have hterm_q : q ≤ q ^ ((2 : ℝ) / 3) / Real.sqrt L := by
      have hr_le1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hsplit : q = q ^ ((2 : ℝ) / 3) * q ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hq_pos]; norm_num
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hL_pos)]
      have hmul : q * Real.sqrt L = q ^ ((2 : ℝ) / 3) * r := by
        calc q * Real.sqrt L
            = (q ^ ((2 : ℝ) / 3) * q ^ ((1 : ℝ) / 3)) * Real.sqrt L := by rw [← hsplit]
          _ = q ^ ((2 : ℝ) / 3) * (q ^ ((1 : ℝ) / 3) * Real.sqrt L) := by ring
          _ = q ^ ((2 : ℝ) / 3) * r := by rw [← hr_eq]
      rw [hmul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr_le1 (Real.rpow_nonneg hq_pos.le ((2 : ℝ) / 3))
    have hterm_qr : q / r = q ^ ((2 : ℝ) / 3) / Real.sqrt L := by
      have hsplit : q = q ^ ((2 : ℝ) / 3) * q ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hq_pos]; norm_num
      rw [hr_eq]
      calc q / (q ^ ((1 : ℝ) / 3) * Real.sqrt L)
          = (q ^ ((2 : ℝ) / 3) * q ^ ((1 : ℝ) / 3)) / (q ^ ((1 : ℝ) / 3) * Real.sqrt L) := by rw [← hsplit]
        _ = q ^ ((2 : ℝ) / 3) / Real.sqrt L := by
            field_simp [(Real.rpow_pos_of_pos hq_pos ((1 : ℝ) / 3)).ne', (Real.sqrt_pos.mpr hL_pos).ne']
    have hterm_sqrt : Real.sqrt (q * (12 * r * b ^ (-(3 : ℝ) / 2))) ≤
        6 * (q ^ ((2 : ℝ) / 3) / Real.sqrt L) := by
      have hnn : 0 ≤ 6 * (q ^ ((2 : ℝ) / 3) / Real.sqrt L) := by positivity
      rw [← Real.sqrt_sq hnn]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, div_pow, Real.sq_sqrt hL_pos.le, ← Real.rpow_natCast (q ^ ((2 : ℝ) / 3)) 2,
        ← Real.rpow_mul hq_pos.le]
      have hexp : ((2 : ℝ) / 3) * (2 : ℕ) = (4 : ℝ) / 3 := by norm_num
      rw [hexp, hr_eq]
      have hq43 : q * q ^ ((1 : ℝ) / 3) = q ^ ((4 : ℝ) / 3) := by
        conv_lhs => lhs; rw [← Real.rpow_one q]
        rw [← Real.rpow_add hq_pos]; norm_num
      have hb_pow : b ^ (-(3 : ℝ) / 2) ≤ ((3 / 4) * L) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hb_ge_34L (by norm_num)
      have h34_pow : ((3 / 4 : ℝ) * L) ^ (-(3 : ℝ) / 2) ≤ 2 * L ^ (-(3 : ℝ) / 2) := by
        rw [Real.mul_rpow (by norm_num) hL_pos.le]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL_pos.le _)
        have h1 : ((3 / 4 : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
          have : -(3 : ℝ) / 2 * (2 : ℕ) = -((3 : ℕ) : ℝ) := by norm_num
          rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (-(3 : ℝ) / 2)]
      have hL_comb : Real.sqrt L * L ^ (-(3 : ℝ) / 2) = 1 / L := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]
        have : (1 : ℝ) / 2 + -(3 : ℝ) / 2 = -1 := by norm_num
        rw [this, Real.rpow_neg_one, one_div]
      calc q * (12 * (q ^ ((1 : ℝ) / 3) * Real.sqrt L) * b ^ (-(3 : ℝ) / 2))
          = 12 * (q * q ^ ((1 : ℝ) / 3)) * (Real.sqrt L * b ^ (-(3 : ℝ) / 2)) := by ring
        _ ≤ 12 * q ^ ((4 : ℝ) / 3) * (Real.sqrt L * (2 * L ^ (-(3 : ℝ) / 2))) := by
            rw [hq43]
            gcongr
            exact hb_pow.trans h34_pow
        _ = 24 * q ^ ((4 : ℝ) / 3) * (Real.sqrt L * L ^ (-(3 : ℝ) / 2)) := by ring
        _ = 24 * (q ^ ((4 : ℝ) / 3) / L) := by rw [hL_comb]; ring
        _ ≤ 6 ^ 2 * (q ^ ((4 : ℝ) / 3) / L) := by
            have : 0 ≤ q ^ ((4 : ℝ) / 3) / L := by positivity
            nlinarith
    have hcomb : (∫ x, eucSqNorm (T x - T0Map n x) ∂(stdGaussianMeasure n)) / (n : ℝ) ≤
        146 * (q ^ ((2 : ℝ) / 3) / Real.sqrt L) := by
      have h12qr : 12 * q / r = 12 * (q ^ ((2 : ℝ) / 3) / Real.sqrt L) := by
        rw [mul_div_assoc, hterm_qr]
      linarith
    have hsq6 : Real.sqrt 6 ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hfinal : 146 * (q ^ ((2 : ℝ) / 3) / Real.sqrt L) ≤
        5000 * q ^ ((2 : ℝ) / 3) / Real.sqrt (Real.log (Real.exp 1 + 1 / q)) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
      have h1 : 146 * (q ^ ((2 : ℝ) / 3) / Real.sqrt L) * Real.sqrt (Real.log (Real.exp 1 + 1 / q)) ≤
          146 * (q ^ ((2 : ℝ) / 3) / Real.sqrt L) * (Real.sqrt 6 * Real.sqrt L) :=
        mul_le_mul_of_nonneg_left hsq_log (by positivity)
      have h2 : 146 * (q ^ ((2 : ℝ) / 3) / Real.sqrt L) * (Real.sqrt 6 * Real.sqrt L) =
          146 * Real.sqrt 6 * q ^ ((2 : ℝ) / 3) := by
        field_simp [(Real.sqrt_pos.mpr hL_pos).ne']
      rw [h2] at h1
      nlinarith [Real.rpow_nonneg hq_pos.le ((2 : ℝ) / 3)]
    linarith

end EntropyNearCube.Proofs
