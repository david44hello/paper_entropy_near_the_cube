-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Defs
public import EntropyNearCube.Proofs.Common

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace EntropyNearCube.Proofs

/-- Raw Section 11 test density `f_t(y) = exp(-(|y| - 1)_+ / t) / (2 (1 + t))` for `t > 0`. -/
def optRawDensity (t y : ℝ) : ℝ :=
  Real.exp (-max (|y| - 1) 0 / t) / (2 * (1 + t))

/-- Second moment `s_t² = (1/3 + t + 2t² + 2t³) / (1 + t)` of `optRawDensity t`. -/
def optScaleSq (t : ℝ) : ℝ :=
  (1 / 3 + t + 2 * t ^ 2 + 2 * t ^ 3) / (1 + t)

/-- Standard deviation `s_t = √(optScaleSq t)`. -/
def optScale (t : ℝ) : ℝ := Real.sqrt (optScaleSq t)

/-- Normalized 1D Section 11 test density `g_t(x) = s_t * f_t(s_t * x)` (even, isotropic, log-concave). -/
def optDensity1D (t x : ℝ) : ℝ :=
  optScale t * optRawDensity t (optScale t * x)

/-- Product `n`-dimensional Section 11 test density `∏_i g_t(x_i)`. -/
def optDensityND (n : ℕ) (t : ℝ) (x : Vec n) : ℝ :=
  ∏ i : Fin n, optDensity1D t (x i)

/-! ### Helper integrals for exponential moments on `(0, ∞)` -/

private lemma tendsto_pow_mul_exp_neg_div_atTop (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun u : ℝ => u ^ k * Real.exp (-u / t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun v : ℝ => v ^ k * Real.exp (-v)) atTop (𝓝 0) := by
    simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Tendsto (fun u : ℝ => u / t) atTop atTop :=
    Tendsto.atTop_div_const ht tendsto_id
  have h3 := (h1.comp h2).const_mul (t ^ k)
  rw [mul_zero] at h3
  refine h3.congr fun u => ?_
  simp only [Function.comp_apply, neg_div]
  rw [div_pow]
  have htne : t ^ k ≠ 0 := pow_ne_zero k ht.ne'
  field_simp [htne]

private lemma integrableOn_pow_mul_exp_Ioi (k : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-u / t)) (Ioi 0) volume := by
  have hlim : Tendsto (fun u : ℝ => u ^ k * Real.exp (-u / (2 * t))) atTop (𝓝 0) :=
    tendsto_pow_mul_exp_neg_div_atTop k (by positivity)
  have hbd := Filter.eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  rcases hbd with ⟨R, hR⟩
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (-(1 / (2 * t)) * u)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith [div_pos zero_lt_one (by positivity : 0 < 2 * t)]) 0
  have hcont : ContinuousOn (fun u : ℝ => u ^ k * Real.exp (-u / t)) (Icc 0 (max R 0)) :=
    ((continuous_pow k).mul (Real.continuous_exp.comp (continuous_neg.div_const t))).continuousOn
  have hint1 : IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-u / t)) (Ioc 0 (max R 0)) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-u / t)) (Ioi (max R 0)) volume := by
    refine (h1.mono_set (Ioi_subset_Ioi (le_max_right R 0))).mono' ?_ ?_
    · exact ((continuous_pow k).mul
        (Real.continuous_exp.comp (continuous_neg.div_const t))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have huR : R ≤ u := le_trans (le_max_left R 0) (le_of_lt hu)
      have hu0 : 0 ≤ u := le_trans (le_max_right R 0) (le_of_lt hu)
      have hsmall : |u ^ k * Real.exp (-u / (2 * t))| < 1 := by
        simpa [Real.dist_eq, sub_zero] using hR u huR
      have hexp : Real.exp (-u / t) =
          Real.exp (-u / (2 * t)) * Real.exp (-(1 / (2 * t)) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu0 k) (Real.exp_nonneg _)), hexp,
        ← mul_assoc]
      calc u ^ k * Real.exp (-u / (2 * t)) * Real.exp (-(1 / (2 * t)) * u)
          ≤ 1 * Real.exp (-(1 / (2 * t)) * u) := by
            gcongr
            exact (le_abs_self _).trans hsmall.le
        _ = Real.exp (-(1 / (2 * t)) * u) := one_mul _
  have hunion : Ioi (0 : ℝ) = Ioc 0 (max R 0) ∪ Ioi (max R 0) :=
    (Ioc_union_Ioi_eq_Ioi (le_max_right R 0)).symm
  rw [hunion]
  exact hint1.union hint2

private lemma integral_pow_mul_exp_Ioi (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-u / t)) = (Nat.factorial k : ℝ) * t ^ (k + 1) := by
  induction k with
  | zero =>
    have hderiv : ∀ u ∈ Ici (0 : ℝ),
        HasDerivAt (fun u : ℝ => -t * Real.exp (-u / t)) (u ^ 0 * Real.exp (-u / t)) u := by
      intro u _
      have h1 : HasDerivAt (fun u : ℝ => -u / t) (-1 / t) u := by
        simpa using (hasDerivAt_id u).neg.div_const t
      have h2 := (h1.exp).const_mul (-t)
      convert h2 using 1
      field_simp [ht.ne']
    have htend : Tendsto (fun u : ℝ => -t * Real.exp (-u / t)) atTop (𝓝 0) := by
      have h := (tendsto_pow_mul_exp_neg_div_atTop 0 ht).const_mul (-t)
      simpa using h
    have hint : IntegrableOn (fun u : ℝ => u ^ 0 * Real.exp (-u / t)) (Ioi 0) volume :=
      integrableOn_pow_mul_exp_Ioi 0 ht
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    simpa [Nat.factorial] using hval
  | succ k ih =>
    have hderiv : ∀ u ∈ Ici (0 : ℝ),
        HasDerivAt (fun u : ℝ => -t * (u ^ (k + 1) * Real.exp (-u / t)))
          (u ^ (k + 1) * Real.exp (-u / t) -
            t * ((k + 1 : ℝ) * u ^ k * Real.exp (-u / t))) u := by
      intro u _
      have hp : HasDerivAt (fun u : ℝ => u ^ (k + 1)) ((k + 1 : ℝ) * u ^ k) u := by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) u
      have he : HasDerivAt (fun u : ℝ => Real.exp (-u / t))
          (Real.exp (-u / t) * (-1 / t)) u := by
        have h1 : HasDerivAt (fun u : ℝ => -u / t) (-1 / t) u := by
          simpa using (hasDerivAt_id u).neg.div_const t
        exact h1.exp
      have hmul := (hp.mul he).const_mul (-t)
      convert hmul using 1
      field_simp [ht.ne']
      ring
    have htend : Tendsto (fun u : ℝ => -t * (u ^ (k + 1) * Real.exp (-u / t))) atTop (𝓝 0) := by
      have h := (tendsto_pow_mul_exp_neg_div_atTop (k + 1) ht).const_mul (-t)
      simpa using h
    have hint1 : IntegrableOn (fun u : ℝ => u ^ (k + 1) * Real.exp (-u / t)) (Ioi 0) volume :=
      integrableOn_pow_mul_exp_Ioi (k + 1) ht
    have hint2 : IntegrableOn (fun u : ℝ => t * ((k + 1 : ℝ) * u ^ k * Real.exp (-u / t)))
        (Ioi 0) volume :=
      Integrable.congr ((integrableOn_pow_mul_exp_Ioi k ht).const_mul (t * (k + 1 : ℝ)))
        (ae_of_all _ fun u => by ring)
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) htend
    simp only [zero_pow (Nat.succ_ne_zero k), zero_mul, mul_zero, sub_zero] at hval
    rw [integral_sub hint1 hint2] at hval
    have hpull : (∫ u in Ioi (0 : ℝ), t * ((k + 1 : ℝ) * u ^ k * Real.exp (-u / t))) =
        t * (k + 1 : ℝ) * ∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-u / t) := by
      have : (fun u : ℝ => t * ((k + 1 : ℝ) * u ^ k * Real.exp (-u / t))) =
          fun u => (t * (k + 1 : ℝ)) * (u ^ k * Real.exp (-u / t)) := funext fun u => by ring
      rw [this, integral_const_mul]
    rw [hpull, ih] at hval
    have hgoal : (∫ u in Ioi (0 : ℝ), u ^ (k + 1) * Real.exp (-u / t)) =
        t * (k + 1 : ℝ) * ((Nat.factorial k : ℝ) * t ^ (k + 1)) := by linarith
    rw [hgoal, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma optRawDensity_even (t y : ℝ) : optRawDensity t (-y) = optRawDensity t y := by
  simp [optRawDensity]

private lemma optRawDensity_pos {t : ℝ} (ht : 0 < t) (y : ℝ) : 0 < optRawDensity t y := by
  unfold optRawDensity
  positivity

private lemma optRawDensity_nonneg {t : ℝ} (ht : 0 < t) (y : ℝ) : 0 ≤ optRawDensity t y :=
  (optRawDensity_pos ht y).le

private lemma optRawDensity_on_Ioc {t y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    optRawDensity t y = 1 / (2 * (1 + t)) := by
  unfold optRawDensity
  rw [abs_of_nonneg hy0, max_eq_right (by linarith)]
  simp

private lemma optRawDensity_on_Ioi {t y : ℝ} (hy : 1 ≤ y) :
    optRawDensity t y = Real.exp (-(y - 1) / t) / (2 * (1 + t)) := by
  unfold optRawDensity
  rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]

private lemma integral_even_eq_two_mul_Ioi {g : ℝ → ℝ} (heven : ∀ y, g (-y) = g y)
    (hint : IntegrableOn g (Ioi 0) volume) :
    Integrable g volume ∧ (∫ y : ℝ, g y) = 2 * ∫ y in Ioi (0 : ℝ), g y := by
  have hIio : IntegrableOn g (Iio 0) volume := by
    have hcomp : IntegrableOn (fun y => g (-y)) (Ioi 0) volume :=
      hint.congr_fun (fun y _ => (heven y).symm) measurableSet_Ioi
    have := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Iio 0) (f := g)
    have hpre : (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by
      ext y; simp
    rw [hpre] at this
    exact this.mp hcomp
  have hIic : IntegrableOn g (Iic 0) volume := by
    rwa [integrableOn_Iic_iff_integrableOn_Iio]
  have hint_all : Integrable g volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hint
  refine ⟨hint_all, ?_⟩
  rw [← integral_add_compl measurableSet_Iic hint_all, compl_Iic,
    integral_Iic_eq_integral_Iio]
  have hneg : (∫ y in Iio (0 : ℝ), g y) = ∫ y in Ioi (0 : ℝ), g y := by
    have h := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g (Iio 0)
    have hpre : (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext y; simp
    rw [hpre] at h
    rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ => heven y
  rw [hneg]
  ring

private lemma integral_Ioi_one_shift {g : ℝ → ℝ} :
    (∫ y in Ioi (1 : ℝ), g y) = ∫ u in Ioi (0 : ℝ), g (u + 1) := by
  have h := (measurePreserving_add_right volume (1 : ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding g (Ioi 1)
  have hpre : ((fun u : ℝ => u + 1) ⁻¹' Ioi (1 : ℝ)) = Ioi (0 : ℝ) := by
    ext u; simp
  rw [hpre] at h
  exact h.symm

private lemma integrableOn_Ioi_one_iff_shift {g : ℝ → ℝ} :
    IntegrableOn g (Ioi (1 : ℝ)) volume ↔ IntegrableOn (fun u => g (u + 1)) (Ioi (0 : ℝ)) volume := by
  have h := (measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding (s := Ioi 1) (f := g)
  have hpre : ((fun u : ℝ => u + 1) ⁻¹' Ioi (1 : ℝ)) = Ioi (0 : ℝ) := by
    ext u; simp
  rw [hpre] at h
  exact h.symm

private lemma optRawDensity_even_pow_integrable (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : ℝ => y ^ (2 * m) * optRawDensity t y) volume ∧
    IntegrableOn (fun y : ℝ => y ^ (2 * m) * optRawDensity t y) (Ioc 0 1) volume ∧
    IntegrableOn (fun y : ℝ => y ^ (2 * m) * optRawDensity t y) (Ioi 1) volume := by
  have hIoc : IntegrableOn (fun y : ℝ => y ^ (2 * m) * optRawDensity t y) (Ioc 0 1) volume := by
    have hcongr : EqOn (fun y : ℝ => y ^ (2 * m) * optRawDensity t y)
        (fun y => y ^ (2 * m) * (1 / (2 * (1 + t)))) (Ioc 0 1) :=
      fun y hy => by dsimp only; rw [optRawDensity_on_Ioc hy.1.le hy.2]
    refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioc
    exact ((continuous_pow (2 * m)).mul continuous_const).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hIoi1 : IntegrableOn (fun y : ℝ => y ^ (2 * m) * optRawDensity t y) (Ioi 1) volume := by
    rw [integrableOn_Ioi_one_iff_shift]
    have hcongr : EqOn (fun u : ℝ => (u + 1) ^ (2 * m) * optRawDensity t (u + 1))
        (fun u => (∑ j ∈ Finset.range (2 * m + 1),
          ((Nat.choose (2 * m) j : ℝ) / (2 * (1 + t))) * (u ^ j * Real.exp (-u / t)))) (Ioi 0) := by
      intro u hu
      dsimp only
      rw [optRawDensity_on_Ioi (by linarith [mem_Ioi.mp hu]), add_sub_cancel_right, add_pow]
      simp only [one_pow, mul_one, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioi
    exact integrable_finsetSum _ fun j _ =>
      (integrableOn_pow_mul_exp_Ioi j ht).const_mul _
  have hIoi0 : IntegrableOn (fun y : ℝ => y ^ (2 * m) * optRawDensity t y) (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
    exact hIoc.union hIoi1
  have heven : ∀ y : ℝ, (-y) ^ (2 * m) * optRawDensity t (-y) = y ^ (2 * m) * optRawDensity t y := by
    intro y
    rw [optRawDensity_even, neg_pow, show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num, one_mul]
  exact ⟨(integral_even_eq_two_mul_Ioi heven hIoi0).1, hIoc, hIoi1⟩

/-- Exact mass, moments, peak, and entropy of `optRawDensity t` for `t > 0`. -/
theorem optRawDensity_formulas {t : ℝ} (ht : 0 < t) :
    (∀ y, 0 ≤ optRawDensity t y) ∧
    Integrable (optRawDensity t) volume ∧
    (∫ y : ℝ, optRawDensity t y) = 1 ∧
    (∫ y : ℝ, y ^ 2 * optRawDensity t y) = optScaleSq t ∧
    (∫ y : ℝ, y ^ 4 * optRawDensity t y) =
      (1 / 5 + t + 4 * t ^ 2 + 12 * t ^ 3 + 24 * t ^ 4 + 24 * t ^ 5) / (1 + t) ∧
    -(∫ y : ℝ, optRawDensity t y * Real.log (optRawDensity t y)) =
      Real.log (2 * (1 + t)) + t / (1 + t) := by
  have h1t : 0 < 1 + t := by linarith
  have h0 := optRawDensity_even_pow_integrable 0 ht
  have h2 := optRawDensity_even_pow_integrable 1 ht
  have h4 := optRawDensity_even_pow_integrable 2 ht
  have hint0 : Integrable (optRawDensity t) volume := by simpa using h0.1
  have hI0 := integral_pow_mul_exp_Ioi 0 ht
  have hI1 := integral_pow_mul_exp_Ioi 1 ht
  have hI2 := integral_pow_mul_exp_Ioi 2 ht
  have hI3 := integral_pow_mul_exp_Ioi 3 ht
  have hI4 := integral_pow_mul_exp_Ioi 4 ht
  norm_num [Nat.factorial] at hI0 hI1 hI2 hI3 hI4
  -- Mass
  have hmass : (∫ y : ℝ, optRawDensity t y) = 1 := by
    have hIoi0 : IntegrableOn (optRawDensity t) (Ioi 0) volume := by
      rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
      simpa using h0.2.1.union h0.2.2
    rw [(integral_even_eq_two_mul_Ioi (optRawDensity_even t) hIoi0).2]
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
      setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
        (by simpa using h0.2.1) (by simpa using h0.2.2)]
    have hA : (∫ y in Ioc (0 : ℝ) 1, optRawDensity t y) = 1 / (2 * (1 + t)) := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun y hy => optRawDensity_on_Ioc hy.1.le hy.2,
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
      ring
    have hB : (∫ y in Ioi (1 : ℝ), optRawDensity t y) = t / (2 * (1 + t)) := by
      rw [integral_Ioi_one_shift, setIntegral_congr_fun measurableSet_Ioi fun u hu => by
        rw [optRawDensity_on_Ioi (by linarith [mem_Ioi.mp hu]), add_sub_cancel_right]]
      rw [integral_div, hI0]
    rw [hA, hB]
    field_simp [h1t.ne']
  -- Second moment
  have hmom2 : (∫ y : ℝ, y ^ 2 * optRawDensity t y) = optScaleSq t := by
    have hIoi0 : IntegrableOn (fun y : ℝ => y ^ 2 * optRawDensity t y) (Ioi 0) volume := by
      rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
      exact h2.2.1.union h2.2.2
    have hev2 : ∀ y : ℝ, (-y) ^ 2 * optRawDensity t (-y) = y ^ 2 * optRawDensity t y := by
      intro y; rw [optRawDensity_even]; ring
    rw [(integral_even_eq_two_mul_Ioi hev2 hIoi0).2]
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
      setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi h2.2.1 h2.2.2]
    have hA : (∫ y in Ioc (0 : ℝ) 1, y ^ 2 * optRawDensity t y) = (1 / 3) / (2 * (1 + t)) := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun y hy => by rw [optRawDensity_on_Ioc hy.1.le hy.2]]
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_mul_const, integral_pow]
      ring
    have hB : (∫ y in Ioi (1 : ℝ), y ^ 2 * optRawDensity t y) =
        (t + 2 * t ^ 2 + 2 * t ^ 3) / (2 * (1 + t)) := by
      rw [integral_Ioi_one_shift, setIntegral_congr_fun measurableSet_Ioi fun u hu => by
        rw [optRawDensity_on_Ioi (by linarith [mem_Ioi.mp hu]), add_sub_cancel_right]]
      have hsplit : (fun u : ℝ => (u + 1) ^ 2 * (Real.exp (-u / t) / (2 * (1 + t)))) =
          fun u => (Real.exp (-u / t) + 2 * (u ^ 1 * Real.exp (-u / t)) +
            u ^ 2 * Real.exp (-u / t)) / (2 * (1 + t)) := by
        ext u; ring
      rw [hsplit, integral_div]
      have i0 : IntegrableOn (fun u : ℝ => Real.exp (-u / t)) (Ioi 0) volume := by
        simpa using integrableOn_pow_mul_exp_Ioi 0 ht
      have i1 : IntegrableOn (fun u : ℝ => 2 * (u ^ 1 * Real.exp (-u / t))) (Ioi 0) volume :=
        (integrableOn_pow_mul_exp_Ioi 1 ht).const_mul (2 : ℝ)
      have i2 : IntegrableOn (fun u : ℝ => u ^ 2 * Real.exp (-u / t)) (Ioi 0) volume :=
        integrableOn_pow_mul_exp_Ioi 2 ht
      have hadd1 : (∫ u in Ioi (0 : ℝ), (Real.exp (-u / t) + 2 * (u ^ 1 * Real.exp (-u / t))) +
          u ^ 2 * Real.exp (-u / t)) =
          (∫ u in Ioi (0 : ℝ), Real.exp (-u / t) + 2 * (u ^ 1 * Real.exp (-u / t))) +
          (∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-u / t)) :=
        integral_add (i0.add i1) i2
      have hadd2 : (∫ u in Ioi (0 : ℝ), Real.exp (-u / t) + 2 * (u ^ 1 * Real.exp (-u / t))) =
          (∫ u in Ioi (0 : ℝ), Real.exp (-u / t)) +
          (∫ u in Ioi (0 : ℝ), 2 * (u ^ 1 * Real.exp (-u / t))) :=
        integral_add i0 i1
      rw [hadd1, hadd2, integral_const_mul]
      simp only [pow_one]
      rw [hI0, hI1, hI2]
    rw [hA, hB, optScaleSq]
    field_simp [h1t.ne']
    ring
  -- Fourth moment
  have hmom4 : (∫ y : ℝ, y ^ 4 * optRawDensity t y) =
      (1 / 5 + t + 4 * t ^ 2 + 12 * t ^ 3 + 24 * t ^ 4 + 24 * t ^ 5) / (1 + t) := by
    have hIoi0 : IntegrableOn (fun y : ℝ => y ^ 4 * optRawDensity t y) (Ioi 0) volume := by
      rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
      exact h4.2.1.union h4.2.2
    have hev4 : ∀ y : ℝ, (-y) ^ 4 * optRawDensity t (-y) = y ^ 4 * optRawDensity t y := by
      intro y; rw [optRawDensity_even]; ring
    rw [(integral_even_eq_two_mul_Ioi hev4 hIoi0).2]
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
      setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi h4.2.1 h4.2.2]
    have hA : (∫ y in Ioc (0 : ℝ) 1, y ^ 4 * optRawDensity t y) = (1 / 5) / (2 * (1 + t)) := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun y hy => by rw [optRawDensity_on_Ioc hy.1.le hy.2]]
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_mul_const, integral_pow]
      ring
    have hB : (∫ y in Ioi (1 : ℝ), y ^ 4 * optRawDensity t y) =
        (t + 4 * t ^ 2 + 12 * t ^ 3 + 24 * t ^ 4 + 24 * t ^ 5) / (2 * (1 + t)) := by
      rw [integral_Ioi_one_shift, setIntegral_congr_fun measurableSet_Ioi fun u hu => by
        rw [optRawDensity_on_Ioi (by linarith [mem_Ioi.mp hu]), add_sub_cancel_right]]
      have hsplit : (fun u : ℝ => (u + 1) ^ 4 * (Real.exp (-u / t) / (2 * (1 + t)))) =
          fun u => (Real.exp (-u / t) + 4 * (u ^ 1 * Real.exp (-u / t)) +
            6 * (u ^ 2 * Real.exp (-u / t)) + 4 * (u ^ 3 * Real.exp (-u / t)) +
            u ^ 4 * Real.exp (-u / t)) / (2 * (1 + t)) := by
        ext u; ring
      rw [hsplit, integral_div]
      have i0 : IntegrableOn (fun u : ℝ => Real.exp (-u / t)) (Ioi 0) volume := by
        simpa using integrableOn_pow_mul_exp_Ioi 0 ht
      have i1 : IntegrableOn (fun u : ℝ => 4 * (u ^ 1 * Real.exp (-u / t))) (Ioi 0) volume :=
        (integrableOn_pow_mul_exp_Ioi 1 ht).const_mul (4 : ℝ)
      have i2 : IntegrableOn (fun u : ℝ => 6 * (u ^ 2 * Real.exp (-u / t))) (Ioi 0) volume :=
        (integrableOn_pow_mul_exp_Ioi 2 ht).const_mul (6 : ℝ)
      have i3 : IntegrableOn (fun u : ℝ => 4 * (u ^ 3 * Real.exp (-u / t))) (Ioi 0) volume :=
        (integrableOn_pow_mul_exp_Ioi 3 ht).const_mul (4 : ℝ)
      have i4 : IntegrableOn (fun u : ℝ => u ^ 4 * Real.exp (-u / t)) (Ioi 0) volume :=
        integrableOn_pow_mul_exp_Ioi 4 ht
      have ha4 := integral_add (((i0.add i1).add i2).add i3) i4
      have ha3 := integral_add ((i0.add i1).add i2) i3
      have ha2 := integral_add (i0.add i1) i2
      have ha1 := integral_add i0 i1
      dsimp only [Pi.add_apply] at ha4 ha3 ha2 ha1
      rw [ha4, ha3, ha2, ha1,
        integral_const_mul, integral_const_mul, integral_const_mul]
      simp only [pow_one]
      rw [hI0, hI1, hI2, hI3, hI4]
      ring
    rw [hA, hB]
    field_simp [h1t.ne']; ring
  -- Entropy
  have hent : -(∫ y : ℝ, optRawDensity t y * Real.log (optRawDensity t y)) =
      Real.log (2 * (1 + t)) + t / (1 + t) := by
    have hlog : ∀ y : ℝ, optRawDensity t y * Real.log (optRawDensity t y) =
        -(optRawDensity t y * (max (|y| - 1) 0 / t) +
          optRawDensity t y * Real.log (2 * (1 + t))) := by
      intro y
      unfold optRawDensity
      rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
      ring
    simp_rw [hlog, integral_neg, neg_neg]
    have hpart1_Ioi : IntegrableOn (fun y : ℝ => optRawDensity t y * (max (|y| - 1) 0 / t))
        (Ioi 0) volume := by
      rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
      refine IntegrableOn.union ?_ ?_
      · have h0' : EqOn (fun y : ℝ => optRawDensity t y * (max (|y| - 1) 0 / t))
            (fun _ => (0 : ℝ)) (Ioc 0 1) := by
          intro y hy; dsimp only
          rw [abs_of_nonneg hy.1.le, max_eq_right (by linarith [hy.2]), zero_div, mul_zero]
        exact (integrableOn_zero).congr_fun h0'.symm measurableSet_Ioc
      · rw [integrableOn_Ioi_one_iff_shift]
        have h1' : EqOn (fun u : ℝ => optRawDensity t (u + 1) * (max (|u + 1| - 1) 0 / t))
            (fun u => (1 / (2 * t * (1 + t))) * (u ^ 1 * Real.exp (-u / t))) (Ioi 0) := by
          intro u hu; dsimp only
          have hu0 : 0 < u := mem_Ioi.mp hu
          rw [optRawDensity_on_Ioi (by linarith), add_sub_cancel_right,
            abs_of_nonneg (by linarith), add_sub_cancel_right, max_eq_left hu0.le]
          field_simp [ht.ne', h1t.ne']
        have hbase : IntegrableOn (fun u : ℝ => (1 / (2 * t * (1 + t))) * (u ^ 1 * Real.exp (-u / t)))
            (Ioi 0) volume := (integrableOn_pow_mul_exp_Ioi 1 ht).const_mul _
        exact hbase.congr_fun h1'.symm measurableSet_Ioi
    have hev_p1 : ∀ y : ℝ, optRawDensity t (-y) * (max (|-y| - 1) 0 / t) =
        optRawDensity t y * (max (|y| - 1) 0 / t) := by
      intro y; rw [optRawDensity_even, abs_neg]
    have hp1 := integral_even_eq_two_mul_Ioi hev_p1 hpart1_Ioi
    have hp2 : Integrable (fun y : ℝ => optRawDensity t y * Real.log (2 * (1 + t))) volume :=
      hint0.mul_const _
    rw [integral_add hp1.1 hp2, integral_mul_const, hmass, one_mul, hp1.2]
    have hIoc0 : (∫ y in Ioc (0 : ℝ) 1, optRawDensity t y * (max (|y| - 1) 0 / t)) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun y hy => by
        rw [abs_of_nonneg hy.1.le, max_eq_right (by linarith [hy.2]), zero_div, mul_zero]]
      simp
    have hIoi1_int : IntegrableOn (fun y : ℝ => optRawDensity t y * (max (|y| - 1) 0 / t))
        (Ioi 1) volume :=
      hpart1_Ioi.mono_set (Ioi_subset_Ioi (by norm_num))
    have hIoc1_int : IntegrableOn (fun y : ℝ => optRawDensity t y * (max (|y| - 1) 0 / t))
        (Ioc 0 1) volume :=
      hpart1_Ioi.mono_set (fun y hy => hy.1)
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc1_int hIoi1_int,
      hIoc0, zero_add, integral_Ioi_one_shift]
    rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => by
      have hu0 : 0 < u := mem_Ioi.mp hu
      rw [optRawDensity_on_Ioi (by linarith), add_sub_cancel_right,
        abs_of_nonneg (by linarith), add_sub_cancel_right, max_eq_left hu0.le]]
    have hsimp : (fun u : ℝ => Real.exp (-u / t) / (2 * (1 + t)) * (u / t)) =
        fun u => (1 / (2 * t * (1 + t))) * (u ^ 1 * Real.exp (-u / t)) := by
      ext u; field_simp [ht.ne', h1t.ne']
    rw [hsimp, integral_const_mul]
    simp only [pow_one]
    rw [hI1]
    field_simp [ht.ne', h1t.ne']
    ring
  exact ⟨optRawDensity_nonneg ht, hint0, hmass, hmom2, hmom4, hent⟩

/-! ### 1D normalized density properties -/

private lemma optScaleSq_pos {t : ℝ} (ht : 0 < t) : 0 < optScaleSq t := by
  unfold optScaleSq; positivity

private lemma optScale_pos {t : ℝ} (ht : 0 < t) : 0 < optScale t :=
  Real.sqrt_pos.mpr (optScaleSq_pos ht)

private lemma optScale_sq {t : ℝ} (ht : 0 < t) : (optScale t) ^ 2 = optScaleSq t :=
  Real.sq_sqrt (optScaleSq_pos ht).le

private lemma optRawDensity_logConcave {t : ℝ} (ht : 0 < t) (x y lam : ℝ)
    (h0 : 0 < lam) (h1 : lam < 1) :
    optRawDensity t x ^ (1 - lam) * optRawDensity t y ^ lam ≤
      optRawDensity t ((1 - lam) * x + lam * y) := by
  have h1l : 0 < 1 - lam := sub_pos.mpr h1
  have h1t : 0 < 2 * (1 + t) := by positivity
  unfold optRawDensity
  rw [Real.div_rpow (Real.exp_nonneg _) h1t.le, Real.div_rpow (Real.exp_nonneg _) h1t.le,
    div_mul_div_comm, ← Real.rpow_add h1t, sub_add_cancel, Real.rpow_one,
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ h1t.le
  apply Real.exp_le_exp.mpr
  have hconv : max (|(1 - lam) * x + lam * y| - 1) 0 ≤
      (1 - lam) * max (|x| - 1) 0 + lam * max (|y| - 1) 0 := by
    apply max_le
    · have habs : |(1 - lam) * x + lam * y| ≤ (1 - lam) * |x| + lam * |y| := by
        calc |(1 - lam) * x + lam * y|
            ≤ |(1 - lam) * x| + |lam * y| := abs_add_le _ _
          _ = (1 - lam) * |x| + lam * |y| := by
              rw [abs_mul, abs_mul, abs_of_pos h1l, abs_of_pos h0]
      have hx : |x| - 1 ≤ max (|x| - 1) 0 := le_max_left _ _
      have hy : |y| - 1 ≤ max (|y| - 1) 0 := le_max_left _ _
      nlinarith
    · positivity
  have hdiv : max (|(1 - lam) * x + lam * y| - 1) 0 / t ≤
      ((1 - lam) * max (|x| - 1) 0 + lam * max (|y| - 1) 0) / t :=
    div_le_div_of_nonneg_right hconv ht.le
  have hlhs : -max (|x| - 1) 0 / t * (1 - lam) + -max (|y| - 1) 0 / t * lam =
      -(((1 - lam) * max (|x| - 1) 0 + lam * max (|y| - 1) 0) / t) := by ring
  have hrhs : -max (|(1 - lam) * x + lam * y| - 1) 0 / t =
      -(max (|(1 - lam) * x + lam * y| - 1) 0 / t) := by ring
  rw [hlhs, hrhs]
  linarith

private lemma optDensity1D_props {t : ℝ} (ht : 0 < t) :
    (∀ x, 0 < optDensity1D t x) ∧
    (∀ x, optDensity1D t (-x) = optDensity1D t x) ∧
    Integrable (optDensity1D t) volume ∧
    (∫ x : ℝ, optDensity1D t x) = 1 ∧
    Integrable (fun x : ℝ => x * optDensity1D t x) volume ∧
    (∫ x : ℝ, x * optDensity1D t x) = 0 ∧
    Integrable (fun x : ℝ => x ^ 2 * optDensity1D t x) volume ∧
    (∫ x : ℝ, x ^ 2 * optDensity1D t x) = 1 ∧
    Integrable (fun x : ℝ => x ^ 4 * optDensity1D t x) volume ∧
    (∫ x : ℝ, x ^ 4 * optDensity1D t x) =
      ((1 / 5 + t + 4 * t ^ 2 + 12 * t ^ 3 + 24 * t ^ 4 + 24 * t ^ 5) / (1 + t)) /
        (optScaleSq t) ^ 2 ∧
    Integrable (fun x : ℝ => optDensity1D t x * Real.log (optDensity1D t x)) volume ∧
    -(∫ x : ℝ, optDensity1D t x * Real.log (optDensity1D t x)) =
      Real.log (2 * (1 + t)) + t / (1 + t) - (1 / 2) * Real.log (optScaleSq t) := by
  have hs : 0 < optScale t := optScale_pos ht
  have hs2 : (optScale t) ^ 2 = optScaleSq t := optScale_sq ht
  have hform := optRawDensity_formulas ht
  have hpos : ∀ x, 0 < optDensity1D t x := fun x => mul_pos hs (optRawDensity_pos ht _)
  have hev : ∀ x, optDensity1D t (-x) = optDensity1D t x := fun x => by
    unfold optDensity1D; rw [mul_neg, optRawDensity_even]
  have hint0 : Integrable (optDensity1D t) volume :=
    (hform.2.1.comp_mul_left' hs.ne').const_mul (optScale t)
  have hmass : (∫ x : ℝ, optDensity1D t x) = 1 := by
    unfold optDensity1D
    rw [integral_const_mul, Measure.integral_comp_mul_left (optRawDensity t) (optScale t),
      abs_inv, abs_of_pos hs, smul_eq_mul, hform.2.2.1]
    field_simp [hs.ne']
  have hraw2 : Integrable (fun y : ℝ => y ^ 2 * optRawDensity t y) volume :=
    (optRawDensity_even_pow_integrable 1 ht).1
  have hraw4 : Integrable (fun y : ℝ => y ^ 4 * optRawDensity t y) volume :=
    (optRawDensity_even_pow_integrable 2 ht).1
  have hint2 : Integrable (fun x : ℝ => x ^ 2 * optDensity1D t x) volume := by
    have hcomp := (hraw2.comp_mul_left' hs.ne').const_mul (1 / optScale t)
    refine hcomp.congr (ae_of_all _ fun x => ?_)
    unfold optDensity1D; field_simp [hs.ne']
  have hmom2 : (∫ x : ℝ, x ^ 2 * optDensity1D t x) = 1 := by
    have heq : (fun x : ℝ => x ^ 2 * optDensity1D t x) =
        fun x => (1 / optScale t) * ((optScale t * x) ^ 2 * optRawDensity t (optScale t * x)) := by
      ext x; unfold optDensity1D; field_simp [hs.ne']
    rw [heq, integral_const_mul,
      Measure.integral_comp_mul_left (fun y => y ^ 2 * optRawDensity t y) (optScale t),
      abs_inv, abs_of_pos hs, smul_eq_mul, hform.2.2.2.1, ← hs2]
    field_simp [hs.ne']
  have hint1 : Integrable (fun x : ℝ => x * optDensity1D t x) volume := by
    refine (hint2.add hint0).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (continuous_id.mul (continuous_const.mul
        ((Real.continuous_exp.comp (((continuous_abs.comp (continuous_const.mul continuous_id)).sub
          continuous_const |>.max continuous_const).neg.div_const t)).div_const _))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos x)]
      have h1 : |x| ≤ x ^ 2 + 1 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
      calc |x| * optDensity1D t x
          ≤ (x ^ 2 + 1) * optDensity1D t x := mul_le_mul_of_nonneg_right h1 (hpos x).le
        _ = x ^ 2 * optDensity1D t x + optDensity1D t x := by ring
  have hmom1 : (∫ x : ℝ, x * optDensity1D t x) = 0 := by
    have hneg : (∫ x : ℝ, (-x) * optDensity1D t (-x)) = ∫ x : ℝ, x * optDensity1D t x := by
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x => x * optDensity1D t x)
      simpa using h
    have hneg' : (∫ x : ℝ, (-x) * optDensity1D t (-x)) = -(∫ x : ℝ, x * optDensity1D t x) := by
      simp_rw [hev, neg_mul, integral_neg]
    linarith
  have hint4 : Integrable (fun x : ℝ => x ^ 4 * optDensity1D t x) volume := by
    have hcomp := (hraw4.comp_mul_left' hs.ne').const_mul (1 / (optScale t) ^ 3)
    refine hcomp.congr (ae_of_all _ fun x => ?_)
    unfold optDensity1D; field_simp [hs.ne']
  have hmom4 : (∫ x : ℝ, x ^ 4 * optDensity1D t x) =
      ((1 / 5 + t + 4 * t ^ 2 + 12 * t ^ 3 + 24 * t ^ 4 + 24 * t ^ 5) / (1 + t)) /
        (optScaleSq t) ^ 2 := by
    have heq : (fun x : ℝ => x ^ 4 * optDensity1D t x) =
        fun x => (1 / (optScale t) ^ 3) *
          ((optScale t * x) ^ 4 * optRawDensity t (optScale t * x)) := by
      ext x; unfold optDensity1D; field_simp [hs.ne']
    rw [heq, integral_const_mul,
      Measure.integral_comp_mul_left (fun y => y ^ 4 * optRawDensity t y) (optScale t),
      abs_inv, abs_of_pos hs, smul_eq_mul, hform.2.2.2.2.1, ← hs2]
    field_simp [hs.ne']
  have hraw_ent_int : Integrable (fun y : ℝ => optRawDensity t y * Real.log (optRawDensity t y))
      volume := by
    have hlog : ∀ y : ℝ, optRawDensity t y * Real.log (optRawDensity t y) =
        -(optRawDensity t y * (max (|y| - 1) 0 / t) +
          optRawDensity t y * Real.log (2 * (1 + t))) := by
      intro y; unfold optRawDensity
      rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]; ring
    simp_rw [hlog]
    refine Integrable.neg (Integrable.add ?_ (hform.2.1.mul_const _))
    refine ((hraw2.add hform.2.1).const_mul (1 / t)).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact (((Real.continuous_exp.comp
        (((continuous_abs.sub continuous_const).max continuous_const).neg.div_const t)).div_const _).mul
        (((continuous_abs.sub continuous_const).max continuous_const).div_const t)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (optRawDensity_nonneg ht y)
        (div_nonneg (le_max_right _ _) ht.le))]
      have hm : max (|y| - 1) 0 ≤ y ^ 2 + 1 := by
        apply max_le _ (by positivity)
        nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
      have hnn := optRawDensity_nonneg ht y
      have hdiv : max (|y| - 1) 0 / t ≤ (y ^ 2 + 1) / t := div_le_div_of_nonneg_right hm ht.le
      calc optRawDensity t y * (max (|y| - 1) 0 / t)
          ≤ optRawDensity t y * ((y ^ 2 + 1) / t) := mul_le_mul_of_nonneg_left hdiv hnn
        _ = (1 / t) * (y ^ 2 * optRawDensity t y + optRawDensity t y) := by ring
  have hint_ent : Integrable (fun x : ℝ => optDensity1D t x * Real.log (optDensity1D t x)) volume := by
    have hsplit : (fun x : ℝ => optDensity1D t x * Real.log (optDensity1D t x)) =
        fun x => optDensity1D t x * Real.log (optScale t) +
          optScale t * (optRawDensity t (optScale t * x) *
            Real.log (optRawDensity t (optScale t * x))) := by
      ext x; unfold optDensity1D
      rw [Real.log_mul hs.ne' (optRawDensity_pos ht _).ne']; ring
    rw [hsplit]
    exact (hint0.mul_const _).add ((hraw_ent_int.comp_mul_left' hs.ne').const_mul _)
  have hent : -(∫ x : ℝ, optDensity1D t x * Real.log (optDensity1D t x)) =
      Real.log (2 * (1 + t)) + t / (1 + t) - (1 / 2) * Real.log (optScaleSq t) := by
    have hsplit : (fun x : ℝ => optDensity1D t x * Real.log (optDensity1D t x)) =
        fun x => optDensity1D t x * Real.log (optScale t) +
          optScale t * (optRawDensity t (optScale t * x) *
            Real.log (optRawDensity t (optScale t * x))) := by
      ext x; unfold optDensity1D
      rw [Real.log_mul hs.ne' (optRawDensity_pos ht _).ne']; ring
    rw [hsplit, integral_add (hint0.mul_const _) ((hraw_ent_int.comp_mul_left' hs.ne').const_mul _),
      integral_mul_const, hmass, one_mul, integral_const_mul,
      Measure.integral_comp_mul_left (fun y => optRawDensity t y * Real.log (optRawDensity t y))
        (optScale t), abs_inv, abs_of_pos hs, smul_eq_mul]
    have hcancel : optScale t * ((optScale t)⁻¹ *
        ∫ y : ℝ, optRawDensity t y * Real.log (optRawDensity t y)) =
        ∫ y : ℝ, optRawDensity t y * Real.log (optRawDensity t y) := by
      field_simp [hs.ne']
    rw [hcancel]
    have hls : Real.log (optScale t) = (1 / 2) * Real.log (optScaleSq t) := by
      unfold optScale; rw [Real.log_sqrt (optScaleSq_pos ht).le]; ring
    rw [hls]
    linarith [hform.2.2.2.2.2]
  exact ⟨hpos, hev, hint0, hmass, hint1, hmom1, hint2, hmom2, hint4, hmom4, hint_ent, hent⟩

/-! ### Product density `optDensityND` is `EvenIsotropicLogConcave` -/

private lemma integral_fintype_prod_vec {n : ℕ} (g : Fin n → ℝ → ℝ) :
    (∫ x : Vec n, ∏ i : Fin n, g i (x i)) = ∏ i : Fin n, ∫ u : ℝ, g i u := by
  simpa [volume_pi] using (MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ)) g)

private lemma integrable_fintype_prod_vec {n : ℕ} {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, Integrable (g i) volume) :
    Integrable (fun x : Vec n => ∏ i : Fin n, g i (x i)) volume := by
  simpa [volume_pi] using (Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ)) hg)

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- For `0 < t < 1`, `optDensityND n t` is `EvenIsotropicLogConcave` on `Vec n`. -/
theorem optDensityND_evenIsotropicLogConcave (n : ℕ) {t : ℝ} (ht0 : 0 < t) (_ht1 : t < 1) :
    EvenIsotropicLogConcave (optDensityND n t) := by
  have hp := optDensity1D_props ht0
  have hnn1 : ∀ x, 0 ≤ optDensity1D t x := fun x => (hp.1 x).le
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro x
    exact Finset.prod_nonneg fun i _ => hnn1 (x i)
  · exact integrable_fintype_prod_vec fun _ => hp.2.2.1
  · unfold optDensityND
    rw [integral_fintype_prod_vec]
    simp [hp.2.2.2.1]
  · intro x y lam h0 h1
    unfold optDensityND
    have h1l : 0 < 1 - lam := sub_pos.mpr h1
    rw [finset_prod_rpow _ _ _ (fun i _ => hnn1 _),
      finset_prod_rpow _ _ _ (fun i _ => hnn1 _),
      ← Finset.prod_mul_distrib]
    have hprod_le : ∀ (s : Finset (Fin n)),
        ∏ i ∈ s, (optDensity1D t (x i) ^ (1 - lam) * optDensity1D t (y i) ^ lam) ≤
        ∏ i ∈ s, optDensity1D t (((1 - lam) • x + lam • y) i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        refine mul_le_mul ?_ ih
          (Finset.prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hnn1 _) _) (Real.rpow_nonneg (hnn1 _) _))
          (hnn1 _)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, optDensity1D]
        have hs := optScale_pos ht0
        rw [Real.mul_rpow hs.le (optRawDensity_nonneg ht0 _),
          Real.mul_rpow hs.le (optRawDensity_nonneg ht0 _)]
        have hrearr :
            optScale t ^ (1 - lam) * optRawDensity t (optScale t * x a) ^ (1 - lam) *
              (optScale t ^ lam * optRawDensity t (optScale t * y a) ^ lam) =
            optScale t * (optRawDensity t (optScale t * x a) ^ (1 - lam) *
              optRawDensity t (optScale t * y a) ^ lam) := by
          have : optScale t ^ (1 - lam) * optScale t ^ lam = optScale t := by
            rw [← Real.rpow_add hs, sub_add_cancel, Real.rpow_one]
          calc optScale t ^ (1 - lam) * optRawDensity t (optScale t * x a) ^ (1 - lam) *
                (optScale t ^ lam * optRawDensity t (optScale t * y a) ^ lam)
              = (optScale t ^ (1 - lam) * optScale t ^ lam) *
                (optRawDensity t (optScale t * x a) ^ (1 - lam) *
                  optRawDensity t (optScale t * y a) ^ lam) := by ring
            _ = _ := by rw [this]
        rw [hrearr, show optScale t * ((1 - lam) * x a + lam * y a) =
          (1 - lam) * (optScale t * x a) + lam * (optScale t * y a) by ring]
        exact mul_le_mul_of_nonneg_left (optRawDensity_logConcave ht0 _ _ lam h0 h1) hs.le
    exact hprod_le Finset.univ
  · intro i
    have hrew : (fun x : Vec n => x i * optDensityND n t x) =
        fun x => ∏ j : Fin n, (if j = i then x j * optDensity1D t (x j) else optDensity1D t (x j)) := by
      ext x; unfold optDensityND
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [if_neg (Finset.mem_erase.mp hj).1]
    rw [hrew, integral_fintype_prod_vec (fun j u => if j = i then u * optDensity1D t u else optDensity1D t u)]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hp.2.2.2.2.2.1]
  · intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hrew : (fun x : Vec n => x i * x i * optDensityND n t x) =
          fun x => ∏ l : Fin n, (if l = i then (x l) ^ 2 * optDensity1D t (x l) else optDensity1D t (x l)) := by
        ext x; unfold optDensityND
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have h1 : x i * x i * (optDensity1D t (x i) * ∏ l ∈ Finset.univ.erase i, optDensity1D t (x l)) =
            (x i ^ 2 * optDensity1D t (x i)) * ∏ l ∈ Finset.univ.erase i, optDensity1D t (x l) := by ring
        rw [h1]; congr 1
        refine Finset.prod_congr rfl fun l hl => ?_
        rw [if_neg (Finset.mem_erase.mp hl).1]
      rw [hrew, integral_fintype_prod_vec (fun l u => if l = i then u ^ 2 * optDensity1D t u else optDensity1D t u)]
      refine Finset.prod_eq_one fun l _ => ?_
      split_ifs
      · exact hp.2.2.2.2.2.2.2.1
      · exact hp.2.2.2.1
    · simp only [if_neg hij]
      have hrew : (fun x : Vec n => x i * x j * optDensityND n t x) =
          fun x => ∏ l : Fin n,
            (if l = i then x l * optDensity1D t (x l)
             else if l = j then x l * optDensity1D t (x l)
             else optDensity1D t (x l)) := by
        ext x; unfold optDensityND
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
        simp only [↓reduceIte, if_neg (Ne.symm hij)]
        have h1 : x i * x j * (optDensity1D t (x i) * (optDensity1D t (x j) *
            ∏ l ∈ (Finset.univ.erase i).erase j, optDensity1D t (x l))) =
            (x i * optDensity1D t (x i)) * ((x j * optDensity1D t (x j)) *
            ∏ l ∈ (Finset.univ.erase i).erase j, optDensity1D t (x l)) := by ring
        rw [h1]; congr 2
        refine Finset.prod_congr rfl fun l hl => ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        rw [if_neg hli, if_neg hlj]
      rw [hrew, integral_fintype_prod_vec (fun l u =>
        if l = i then u * optDensity1D t u else if l = j then u * optDensity1D t u else optDensity1D t u)]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hp.2.2.2.2.2.1]
  · intro x
    unfold optDensityND
    refine Finset.prod_congr rfl fun i _ => hp.2.1 (x i)

/-! ### Exact 1D monotone transport from `optDensity1D t` to `uniformIntervalMeasure` -/

/-- Exact CDF `F_t(y)` of `optRawDensity t`. -/
private def optRawCDF (t y : ℝ) : ℝ :=
  if y < -1 then (t / (2 * (1 + t))) * Real.exp ((y + 1) / t)
  else if y ≤ 1 then 1 / 2 + y / (2 * (1 + t))
  else 1 - (t / (2 * (1 + t))) * Real.exp (-(y - 1) / t)

/-- Monotone transport map `S_t(x) = √3 (2 F_t(s_t x) - 1)` pushing `optDensity1D t` to `U`. -/
private def optTransport1D (t x : ℝ) : ℝ :=
  Real.sqrt 3 * (2 * optRawCDF t (optScale t * x) - 1)

private lemma optRawCDF_hasDerivAt {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (optRawCDF t) (optRawDensity t y) y := by
  have h1t : 0 < 1 + t := by linarith
  by_cases hlt : y < -1
  · have hEq : optRawCDF t =ᶠ[𝓝 y] fun z => (t / (2 * (1 + t))) * Real.exp ((z + 1) / t) := by
      filter_upwards [gt_mem_nhds hlt] with z hz
      unfold optRawCDF; rw [if_pos hz]
    have hd : HasDerivAt (fun z : ℝ => (t / (2 * (1 + t))) * Real.exp ((z + 1) / t))
        (optRawDensity t y) y := by
      have h1 : HasDerivAt (fun z : ℝ => (z + 1) / t) (1 / t) y := by
        simpa using ((hasDerivAt_id y).add_const (1 : ℝ)).div_const t
      have h2 := h1.exp.const_mul (t / (2 * (1 + t)))
      convert h2 using 1
      unfold optRawDensity
      rw [abs_of_neg (by linarith), max_eq_left (by linarith)]
      have hexp : -(-y - 1) / t = (y + 1) / t := by ring
      rw [hexp]; field_simp [ht.ne', h1t.ne']
    exact hd.congr_of_eventuallyEq hEq
  · by_cases hgt : 1 < y
    · have hEq : optRawCDF t =ᶠ[𝓝 y] fun z =>
          1 - (t / (2 * (1 + t))) * Real.exp (-(z - 1) / t) := by
        filter_upwards [lt_mem_nhds hgt] with z hz
        unfold optRawCDF; rw [if_neg (by linarith), if_neg (by linarith)]
      have hd : HasDerivAt (fun z : ℝ => 1 - (t / (2 * (1 + t))) * Real.exp (-(z - 1) / t))
          (optRawDensity t y) y := by
        have h1 : HasDerivAt (fun z : ℝ => -(z - 1) / t) (-1 / t) y := by
          simpa using ((hasDerivAt_id y).sub_const (1 : ℝ)).neg.div_const t
        have h2 := (h1.exp.const_mul (t / (2 * (1 + t)))).const_sub 1
        convert h2 using 1
        rw [optRawDensity_on_Ioi hgt.le]
        field_simp [ht.ne', h1t.ne']
      exact hd.congr_of_eventuallyEq hEq
    · by_cases hmid : -1 < y ∧ y < 1
      · have hEq : optRawCDF t =ᶠ[𝓝 y] fun z => 1 / 2 + z / (2 * (1 + t)) := by
          filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with z hz
          unfold optRawCDF; rw [if_neg (by linarith [hz.1]), if_pos hz.2.le]
        have hd : HasDerivAt (fun z : ℝ => 1 / 2 + z / (2 * (1 + t)))
            (optRawDensity t y) y := by
          have h1 : HasDerivAt (fun z : ℝ => 1 / 2 + z / (2 * (1 + t)))
              (1 / (2 * (1 + t))) y := by
            simpa using ((hasDerivAt_id y).div_const (2 * (1 + t))).const_add (1 / 2)
          convert h1 using 1
          unfold optRawDensity
          rw [max_eq_right (by rw [sub_nonpos, abs_le]; constructor <;> linarith [hmid.1, hmid.2])]
          simp
        exact hd.congr_of_eventuallyEq hEq
      · -- Boundary points `y = -1` or `y = 1`: check left and right derivatives equal `1 / (2 (1 + t))`
        have hy_eq : y = -1 ∨ y = 1 := by
          push Not at hlt hgt hmid
          rcases lt_or_eq_of_le hlt with h1 | h1
          · exact Or.inr (le_antisymm hgt (hmid h1))
          · exact Or.inl h1.symm
        rcases hy_eq with rfl | rfl
        · -- `y = -1`
          have hL : HasDerivWithinAt (optRawCDF t) (optRawDensity t (-1)) (Iic (-1)) (-1) := by
            have hEq : EqOn (optRawCDF t)
                (fun z => (t / (2 * (1 + t))) * Real.exp ((z + 1) / t)) (Iic (-1)) := by
              intro z hz
              by_cases hz' : z < -1
              · unfold optRawCDF; rw [if_pos hz']
              · have hze : z = -1 := le_antisymm hz (not_lt.mp hz')
                subst hze; unfold optRawCDF
                rw [if_neg (lt_irrefl _), if_pos (by norm_num)]
                simp only [neg_add_cancel, zero_div, Real.exp_zero, mul_one]
                field_simp [h1t.ne']; ring
            have hd : HasDerivAt (fun z : ℝ => (t / (2 * (1 + t))) * Real.exp ((z + 1) / t))
                (optRawDensity t (-1)) (-1) := by
              have h1 : HasDerivAt (fun z : ℝ => (z + 1) / t) (1 / t) (-1) := by
                simpa using ((hasDerivAt_id (-1 : ℝ)).add_const (1 : ℝ)).div_const t
              have h2 : HasDerivAt (fun z : ℝ => (t / (2 * (1 + t))) * Real.exp ((z + 1) / t))
                  ((t / (2 * (1 + t))) * (Real.exp ((-1 + 1) / t) * (1 / t))) (-1) :=
                h1.exp.const_mul (t / (2 * (1 + t)))
              have hval : (t / (2 * (1 + t))) * (Real.exp ((-1 + 1) / t) * (1 / t)) =
                  optRawDensity t (-1) := by
                unfold optRawDensity; simp only [abs_neg, abs_one, sub_self, max_self, neg_zero,
                  zero_div, Real.exp_zero, neg_add_cancel, mul_one]
                field_simp [ht.ne', h1t.ne']
              rwa [hval] at h2
            exact hd.hasDerivWithinAt.congr hEq (hEq (le_refl _))
          have hR : HasDerivWithinAt (optRawCDF t) (optRawDensity t (-1)) (Ici (-1)) (-1) := by
            have hEq : optRawCDF t =ᶠ[𝓝[≥] (-1 : ℝ)] fun z => 1 / 2 + z / (2 * (1 + t)) := by
              have hmem : Icc (-1 : ℝ) 1 ∈ 𝓝[≥] (-1 : ℝ) :=
                Icc_mem_nhdsGE (by norm_num)
              filter_upwards [hmem] with z hz
              unfold optRawCDF; rw [if_neg (not_lt.mpr hz.1), if_pos hz.2]
            have hd : HasDerivAt (fun z : ℝ => 1 / 2 + z / (2 * (1 + t)))
                (optRawDensity t (-1)) (-1) := by
              have h1 : HasDerivAt (fun z : ℝ => 1 / 2 + z / (2 * (1 + t)))
                  (1 / (2 * (1 + t))) (-1) := by
                simpa using ((hasDerivAt_id (-1 : ℝ)).div_const (2 * (1 + t))).const_add (1 / 2)
              convert h1 using 1
              unfold optRawDensity; simp
            exact hd.hasDerivWithinAt.congr_of_eventuallyEq hEq
              (by unfold optRawCDF; rw [if_neg (lt_irrefl _), if_pos (by norm_num)])
          have hU := hL.union hR
          rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hU
        · -- `y = 1`
          have hL : HasDerivWithinAt (optRawCDF t) (optRawDensity t 1) (Iic 1) 1 := by
            have hEq : optRawCDF t =ᶠ[𝓝[≤] (1 : ℝ)] fun z => 1 / 2 + z / (2 * (1 + t)) := by
              have hmem : Icc (-1 : ℝ) 1 ∈ 𝓝[≤] (1 : ℝ) :=
                Icc_mem_nhdsLE (by norm_num)
              filter_upwards [hmem] with z hz
              unfold optRawCDF; rw [if_neg (not_lt.mpr hz.1), if_pos hz.2]
            have hd : HasDerivAt (fun z : ℝ => 1 / 2 + z / (2 * (1 + t)))
                (optRawDensity t 1) 1 := by
              have h1 : HasDerivAt (fun z : ℝ => 1 / 2 + z / (2 * (1 + t)))
                  (1 / (2 * (1 + t))) 1 := by
                simpa using ((hasDerivAt_id (1 : ℝ)).div_const (2 * (1 + t))).const_add (1 / 2)
              convert h1 using 1
              unfold optRawDensity; simp
            exact hd.hasDerivWithinAt.congr_of_eventuallyEq hEq
              (by unfold optRawCDF; rw [if_neg (by norm_num), if_pos le_rfl])
          have hR : HasDerivWithinAt (optRawCDF t) (optRawDensity t 1) (Ici 1) 1 := by
            have hEq : EqOn (optRawCDF t)
                (fun z => 1 - (t / (2 * (1 + t))) * Real.exp (-(z - 1) / t)) (Ici 1) := by
              intro z hz
              by_cases hz' : z ≤ 1
              · have hze : z = 1 := le_antisymm hz' hz
                subst hze; unfold optRawCDF
                rw [if_neg (by norm_num), if_pos le_rfl]
                simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
                field_simp [h1t.ne']; ring
              · unfold optRawCDF; rw [if_neg (by linarith [mem_Ici.mp hz]), if_neg hz']
            have hd : HasDerivAt (fun z : ℝ => 1 - (t / (2 * (1 + t))) * Real.exp (-(z - 1) / t))
                (optRawDensity t 1) 1 := by
              have h1 : HasDerivAt (fun z : ℝ => -(z - 1) / t) (-1 / t) 1 := by
                simpa using ((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)).neg.div_const t
              have h2 := (h1.exp.const_mul (t / (2 * (1 + t)))).const_sub 1
              have hval : -((t / (2 * (1 + t))) * (Real.exp (-(1 - 1) / t) * (-1 / t))) =
                  optRawDensity t 1 := by
                unfold optRawDensity; simp only [abs_one, sub_self, max_self, neg_zero, zero_div,
                  Real.exp_zero, mul_one]
                field_simp [ht.ne', h1t.ne']
              rwa [hval] at h2
            exact hd.hasDerivWithinAt.congr hEq (hEq (le_refl _))
          have hU := hL.union hR
          rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hU

private lemma optRawCDF_tendsto_atBot {t : ℝ} (ht : 0 < t) :
    Tendsto (optRawCDF t) atBot (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ => (t / (2 * (1 + t))) * Real.exp ((z + 1) / t)) atBot (𝓝 0) := by
    have harg : Tendsto (fun z : ℝ => (z + 1) / t) atBot atBot :=
      Tendsto.atBot_div_const ht (tendsto_id.atBot_add tendsto_const_nhds)
    have h2 := (Real.tendsto_exp_atBot.comp harg).const_mul (t / (2 * (1 + t)))
    simpa using h2
  refine h1.congr' ?_
  filter_upwards [eventually_lt_atBot (-1 : ℝ)] with z hz
  unfold optRawCDF; rw [if_pos hz]

private lemma optRawCDF_tendsto_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (optRawCDF t) atTop (𝓝 1) := by
  have h1 : Tendsto (fun z : ℝ => 1 - (t / (2 * (1 + t))) * Real.exp (-(z - 1) / t))
      atTop (𝓝 1) := by
    have harg : Tendsto (fun z : ℝ => -(z - 1) / t) atTop atBot := by
      have : Tendsto (fun z : ℝ => z - 1) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      exact Tendsto.atBot_div_const ht (tendsto_neg_atTop_atBot.comp this)
    have h2 := ((Real.tendsto_exp_atBot.comp harg).const_mul (t / (2 * (1 + t)))).const_sub 1
    simpa using h2
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  unfold optRawCDF; rw [if_neg (by linarith), if_neg (not_le.mpr hz)]

private lemma optRawCDF_strictMono {t : ℝ} (ht : 0 < t) : StrictMono (optRawCDF t) :=
  strictMono_of_deriv_pos fun y => by
    rw [(optRawCDF_hasDerivAt ht y).deriv]
    exact optRawDensity_pos ht y

private lemma optRawCDF_continuous {t : ℝ} (ht : 0 < t) : Continuous (optRawCDF t) :=
  continuous_iff_continuousAt.mpr fun y => (optRawCDF_hasDerivAt ht y).continuousAt

private lemma optRawCDF_range {t : ℝ} (ht : 0 < t) : Set.range (optRawCDF t) = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨y, rfl⟩
    constructor
    · exact (optRawCDF_strictMono ht).monotone.le_of_tendsto (optRawCDF_tendsto_atBot ht) y |>.lt_of_ne'
        (by
          intro heq
          have hlt := optRawCDF_strictMono ht (show y - 1 < y by linarith)
          have hge := (optRawCDF_strictMono ht).monotone.le_of_tendsto (optRawCDF_tendsto_atBot ht) (y - 1)
          linarith)
    · exact (optRawCDF_strictMono ht).monotone.ge_of_tendsto (optRawCDF_tendsto_atTop ht) y |>.lt_of_ne
        (by
          intro heq
          have hlt := optRawCDF_strictMono ht (show y < y + 1 by linarith)
          have hle := (optRawCDF_strictMono ht).monotone.ge_of_tendsto (optRawCDF_tendsto_atTop ht) (y + 1)
          linarith)
  · rintro ⟨hu0, hu1⟩
    have hbot := (optRawCDF_tendsto_atBot ht).eventually (gt_mem_nhds hu0)
    have htop := (optRawCDF_tendsto_atTop ht).eventually (lt_mem_nhds hu1)
    rcases hbot.exists with ⟨a, ha⟩
    rcases htop.exists with ⟨b, hb⟩
    have hab : a ≤ b := by
      by_contra h
      have hba : b < a := not_le.mp h
      have := optRawCDF_strictMono ht hba
      linarith
    have hivt := intermediate_value_Icc hab (optRawCDF_continuous ht).continuousOn
    rcases hivt ⟨ha.le, hb.le⟩ with ⟨y, _, hy⟩
    exact ⟨y, hy⟩

private lemma integral_Iic_optRawDensity {t : ℝ} (ht : 0 < t) (b : ℝ) :
    (∫ y in Iic b, optRawDensity t y) = optRawCDF t b := by
  have hint : IntegrableOn (optRawDensity t) (Iic b) volume :=
    (optRawDensity_formulas ht).2.1.integrableOn
  have h := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun y _ => optRawCDF_hasDerivAt ht y) hint (optRawCDF_tendsto_atBot ht)
  simpa using h

private lemma integral_Iic_uniformIntervalDensity (a : ℝ) :
    (∫ z in Iic a, uniformIntervalDensity z) =
      if a ≤ -Real.sqrt 3 then 0
      else if a ≤ Real.sqrt 3 then (a + Real.sqrt 3) / (2 * Real.sqrt 3)
      else 1 := by
  have hR : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have heq : uniformIntervalDensity =
      (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => 1 / (2 * Real.sqrt 3)) := by
    ext z; simp [uniformIntervalDensity, Set.indicator, abs_le]
  rw [heq, setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
  split_ifs with h1 h2
  · have hsub : Iic a ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) ⊆ {-Real.sqrt 3} := by
      intro z ⟨hz1, hz2⟩
      simp only [mem_singleton_iff]
      linarith [mem_Iic.mp hz1, hz2.1]
    have hm : volume (Iic a ∩ Icc (-Real.sqrt 3) (Real.sqrt 3)) = 0 :=
      measure_mono_null hsub (measure_singleton _)
    rw [Measure.real, hm]; simp
  · have hinter : Iic a ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) = Icc (-Real.sqrt 3) a := by
      ext z; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨hz1, hz2, _⟩; exact ⟨hz2, hz1⟩
      · rintro ⟨hz1, hz2⟩; exact ⟨hz2, hz1, hz2.trans h2⟩
    rw [hinter, Real.volume_real_Icc_of_le (by linarith)]
    field_simp [hR.ne']; ring
  · have hinter : Iic a ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) =
        Icc (-Real.sqrt 3) (Real.sqrt 3) := by
      ext z; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨_, hz⟩; exact hz
      · rintro ⟨hz1, hz2⟩; exact ⟨hz2.trans (le_of_not_ge h2), hz1, hz2⟩
    rw [hinter, Real.volume_real_Icc_of_le (by linarith)]
    field_simp [hR.ne']; ring

private lemma optTransport1D_pushforward {t : ℝ} (ht : 0 < t) :
    (volume.withDensity (fun x => ENNReal.ofReal (optDensity1D t x))).map (optTransport1D t) =
      uniformIntervalMeasure := by
  have hs := optScale_pos ht
  have hR : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcont : Continuous (optTransport1D t) :=
    continuous_const.mul (((continuous_const.mul ((optRawCDF_continuous ht).comp
      (continuous_const.mul continuous_id))).sub continuous_const))
  have hmeas : Measurable (optTransport1D t) := hcont.measurable
  have hstrict : StrictMono (optTransport1D t) := by
    intro x₁ x₂ hx
    unfold optTransport1D
    have h1 := optRawCDF_strictMono ht (mul_lt_mul_of_pos_left hx hs)
    nlinarith
  have hrange : Set.range (optTransport1D t) = Ioo (-Real.sqrt 3) (Real.sqrt 3) := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      have hmem : optRawCDF t (optScale t * x) ∈ Ioo (0 : ℝ) 1 := by
        rw [← optRawCDF_range ht]; exact ⟨optScale t * x, rfl⟩
      unfold optTransport1D
      constructor <;> nlinarith [hmem.1, hmem.2]
    · rintro ⟨ha1, ha2⟩
      have hu : (a / Real.sqrt 3 + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by
        constructor
        · have : -1 < a / Real.sqrt 3 := by rw [lt_div_iff₀ hR]; linarith
          linarith
        · have : a / Real.sqrt 3 < 1 := by rw [div_lt_iff₀ hR]; linarith
          linarith
      rw [← optRawCDF_range ht] at hu
      rcases hu with ⟨y, hy⟩
      refine ⟨y / optScale t, ?_⟩
      unfold optTransport1D
      rw [mul_div_cancel₀ _ hs.ne', hy]
      field_simp [hR.ne']
      ring
  have hp := optDensity1D_props ht
  have hprob_src : IsProbabilityMeasure
      (volume.withDensity (fun x => ENNReal.ofReal (optDensity1D t x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp.2.2.1 (ae_of_all _ fun x => (hp.1 x).le),
      hp.2.2.2.1, ENNReal.ofReal_one]
  have hprob_map : IsProbabilityMeasure
      ((volume.withDensity (fun x => ENNReal.ofReal (optDensity1D t x))).map (optTransport1D t)) :=
    isProbabilityMeasure_map_of_measurable _ hmeas
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply hmeas measurableSet_Iic, withDensity_apply _ (hmeas measurableSet_Iic),
    uniformIntervalMeasure, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hp.2.2.1.integrableOn (ae_of_all _ fun x => (hp.1 x).le),
    ← ofReal_integral_eq_lintegral_ofReal integrable_uniformIntervalDensity.integrableOn
      (ae_of_all _ uniformIntervalDensity_nonneg),
    integral_Iic_uniformIntervalDensity]
  congr 1
  by_cases ha1 : a ≤ -Real.sqrt 3
  · rw [if_pos ha1]
    have hemp : optTransport1D t ⁻¹' Iic a = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      have hmem : optTransport1D t x ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3) := by
        rw [← hrange]; exact ⟨x, rfl⟩
      linarith [hmem.1]
    rw [hemp]; simp
  · rw [if_neg ha1]
    by_cases ha2 : a ≤ Real.sqrt 3
    · rw [if_pos ha2]
      by_cases ha_eq : a = Real.sqrt 3
      · subst ha_eq
        have huniv : optTransport1D t ⁻¹' Iic (Real.sqrt 3) = univ := by
          ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
          have hmem : optTransport1D t x ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3) := by
            rw [← hrange]; exact ⟨x, rfl⟩
          exact hmem.2.le
        rw [huniv, setIntegral_univ, hp.2.2.2.1]
        field_simp [hR.ne']; ring
      · have hmem : a ∈ Set.range (optTransport1D t) := by
          rw [hrange]; exact ⟨lt_of_not_ge ha1, lt_of_le_of_ne ha2 ha_eq⟩
        rcases hmem with ⟨x₀, hx₀⟩
        have hpre : optTransport1D t ⁻¹' Iic a = Iic x₀ := by
          ext x; simp only [mem_preimage, mem_Iic]
          rw [← hx₀, hstrict.le_iff_le]
        rw [hpre]
        have hchg : (∫ x in Iic x₀, optDensity1D t x) =
            ∫ y in Iic (optScale t * x₀), optRawDensity t y := by
          unfold optDensity1D
          rw [integral_const_mul, ← integral_indicator measurableSet_Iic,
            ← integral_indicator measurableSet_Iic]
          have hind : (fun x : ℝ => (Iic x₀).indicator (fun z => optRawDensity t (optScale t * z)) x) =
              fun x => (Iic (optScale t * x₀)).indicator (optRawDensity t) (optScale t * x) := by
            ext x
            simp only [Set.indicator, mem_Iic]
            split_ifs with h1 h2 h2
            · rfl
            · exfalso; exact h2 (mul_le_mul_of_nonneg_left h1 hs.le)
            · exfalso; exact h1 (le_of_mul_le_mul_left h2 hs)
            · rfl
          rw [hind, Measure.integral_comp_mul_left
            ((Iic (optScale t * x₀)).indicator (optRawDensity t)) (optScale t),
            abs_inv, abs_of_pos hs, smul_eq_mul]
          field_simp [hs.ne']
        rw [hchg, integral_Iic_optRawDensity ht]
        have hcdf : optRawCDF t (optScale t * x₀) = (a + Real.sqrt 3) / (2 * Real.sqrt 3) := by
          unfold optTransport1D at hx₀
          field_simp [hR.ne']
          linarith
        exact hcdf
    · rw [if_neg ha2]
      have huniv : optTransport1D t ⁻¹' Iic a = univ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        have hmem : optTransport1D t x ∈ Ioo (-Real.sqrt 3) (Real.sqrt 3) := by
          rw [← hrange]; exact ⟨x, rfl⟩
        linarith [hmem.2, not_le.mp ha2]
      rw [huniv, setIntegral_univ, hp.2.2.2.1]

private lemma optRawCDF_neg {t : ℝ} (ht : 0 < t) (y : ℝ) :
    optRawCDF t (-y) = 1 - optRawCDF t y := by
  unfold optRawCDF
  split_ifs with h1 h2 h3 h4 h5 h6
  · linarith
  · linarith
  · have : (-y + 1) / t = -(y - 1) / t := by ring
    rw [this]; ring
  · linarith
  · ring
  · have hy : y = 1 := by linarith
    subst hy; simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
    have h1t : 0 < 1 + t := by linarith
    field_simp [h1t.ne']; ring
  · have : -(-y - 1) / t = (y + 1) / t := by ring
    rw [this]
  · have hy : y = -1 := by linarith
    subst hy; simp only [neg_neg, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
    have h1t : 0 < 1 + t := by linarith
    field_simp [h1t.ne']; ring
  · linarith

private lemma optTransport1D_cost_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Integrable (fun x : ℝ => (x - optTransport1D t x) ^ 2 * optDensity1D t x) volume ∧
    (∫ x : ℝ, (x - optTransport1D t x) ^ 2 * optDensity1D t x) ≤ 600 * t ^ 3 := by
  have hs := optScale_pos ht0
  have hs2 := optScale_sq ht0
  have hR : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hR2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR_le : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h1t : 0 < 1 + t := by linarith
  -- Bound `optScaleSq t ≥ 1/3`, so `√(3 s_t²) ≥ 1` and `s_t ≥ 1/√3`
  have hs2_ge : 1 / 3 ≤ optScaleSq t := by
    unfold optScaleSq
    rw [le_div_iff₀ h1t]
    nlinarith
  have h3s2_ge : 1 ≤ 3 * optScaleSq t := by linarith
  have hRs_ge : 1 ≤ Real.sqrt 3 * optScale t := by
    have hsq : (Real.sqrt 3 * optScale t) ^ 2 = 3 * optScaleSq t := by
      rw [mul_pow, hR2, hs2]
    nlinarith [mul_pos hR hs]
  have hs_inv_le : 1 / optScale t ≤ Real.sqrt 3 := by
    rw [div_le_iff₀ hs]; linarith
  -- Bound `|1/s_t - √3/(1+t)| ≤ 8 t²`
  have hinner_bd : |1 / optScale t - Real.sqrt 3 / (1 + t)| ≤ 8 * t ^ 2 := by
    have hnum : 1 / optScale t - Real.sqrt 3 / (1 + t) =
        Real.sqrt 3 * ((1 + t) ^ 2 - 3 * optScaleSq t) /
          ((1 + t) * (Real.sqrt 3 * optScale t) * ((1 + t) + Real.sqrt 3 * optScale t)) := by
      have hsq : (Real.sqrt 3 * optScale t) ^ 2 = 3 * optScaleSq t := by
        rw [mul_pow, hR2, hs2]
      have hden : (1 + t) + Real.sqrt 3 * optScale t ≠ 0 := by positivity
      field_simp [hs.ne', h1t.ne', hR.ne', hden]
      nlinarith [hR2, hs2]
    have hdiff : (1 + t) ^ 2 - 3 * optScaleSq t = -(3 * t ^ 2 + 5 * t ^ 3) / (1 + t) := by
      unfold optScaleSq; field_simp [h1t.ne']; ring
    rw [hnum, hdiff, abs_div, abs_mul, abs_of_pos hR, abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < 3 * t ^ 2 + 5 * t ^ 3), abs_of_pos h1t,
      abs_of_pos (by positivity : 0 < (1 + t) * (Real.sqrt 3 * optScale t) *
        ((1 + t) + Real.sqrt 3 * optScale t))]
    have hden_ge : 2 ≤ (1 + t) * (Real.sqrt 3 * optScale t) * ((1 + t) + Real.sqrt 3 * optScale t) := by
      have h1 : 1 ≤ (1 + t) * (Real.sqrt 3 * optScale t) := by nlinarith
      have h2 : 2 ≤ (1 + t) + Real.sqrt 3 * optScale t := by linarith
      nlinarith
    have htop_le : Real.sqrt 3 * ((3 * t ^ 2 + 5 * t ^ 3) / (1 + t)) ≤ 16 * t ^ 2 := by
      have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      have hfrac : (3 * t ^ 2 + 5 * t ^ 3) / (1 + t) ≤ 8 * t ^ 2 := by
        rw [div_le_iff₀ h1t]; nlinarith [sq_nonneg t]
      have hfrac_nn : 0 ≤ (3 * t ^ 2 + 5 * t ^ 3) / (1 + t) := by positivity
      nlinarith [sq_nonneg t]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg t]
  -- Bound `|1/s_t - √3| ≤ 14 t`
  have houter_bd : |1 / optScale t - Real.sqrt 3| ≤ 14 * t := by
    have hnum : 1 / optScale t - Real.sqrt 3 =
        Real.sqrt 3 * (1 - 3 * optScaleSq t) /
          ((Real.sqrt 3 * optScale t) * (1 + Real.sqrt 3 * optScale t)) := by
      have hden : 1 + Real.sqrt 3 * optScale t ≠ 0 := by positivity
      field_simp [hs.ne', hR.ne', hden]
      nlinarith [hR2, hs2]
    have hdiff : 1 - 3 * optScaleSq t = -(2 * t + 6 * t ^ 2 + 6 * t ^ 3) / (1 + t) := by
      unfold optScaleSq; field_simp [h1t.ne']; ring
    rw [hnum, hdiff, abs_div, abs_mul, abs_of_pos hR, abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * t + 6 * t ^ 2 + 6 * t ^ 3), abs_of_pos h1t,
      abs_of_pos (by positivity : 0 < (Real.sqrt 3 * optScale t) * (1 + Real.sqrt 3 * optScale t))]
    have hden_ge : 2 ≤ (Real.sqrt 3 * optScale t) * (1 + Real.sqrt 3 * optScale t) := by
      nlinarith
    have htop_le : Real.sqrt 3 * ((2 * t + 6 * t ^ 2 + 6 * t ^ 3) / (1 + t)) ≤ 28 * t := by
      have ht2 : t ^ 2 ≤ t := by nlinarith
      have ht3 : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
      have hfrac : (2 * t + 6 * t ^ 2 + 6 * t ^ 3) / (1 + t) ≤ 14 * t := by
        rw [div_le_iff₀ h1t]; nlinarith [ht0, ht1, ht2, ht3]
      have hfrac_nn : 0 ≤ (2 * t + 6 * t ^ 2 + 6 * t ^ 3) / (1 + t) := by positivity
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- Change of variables to `y = optScale t * x`
  let g : ℝ → ℝ := fun y => (y / optScale t - Real.sqrt 3 * (2 * optRawCDF t y - 1)) ^ 2 *
    optRawDensity t y
  have hg_cont : Continuous g := by
    refine (((continuous_id.div_const _).sub (continuous_const.mul
      ((continuous_const.mul (optRawCDF_continuous ht0)).sub continuous_const))).pow 2).mul ?_
    unfold optRawDensity
    exact (Real.continuous_exp.comp
      (((continuous_abs.sub continuous_const).max continuous_const).neg.div_const t)).div_const _
  have hg_even : ∀ y, g (-y) = g y := by
    intro y
    change (-y / optScale t - Real.sqrt 3 * (2 * optRawCDF t (-y) - 1)) ^ 2 * optRawDensity t (-y) = _
    rw [optRawCDF_neg ht0 y, optRawDensity_even]
    ring
  have hIoc_bd : ∀ y ∈ Ioc (0 : ℝ) 1, g y ≤ 64 * t ^ 3 * optRawDensity t y := by
    intro y hy
    have hcdf : optRawCDF t y = 1 / 2 + y / (2 * (1 + t)) := by
      unfold optRawCDF; rw [if_neg (by linarith [hy.1]), if_pos hy.2]
    have hsub : y / optScale t - Real.sqrt 3 * (2 * optRawCDF t y - 1) =
        y * (1 / optScale t - Real.sqrt 3 / (1 + t)) := by
      rw [hcdf]; field_simp [hs.ne', h1t.ne']; ring
    change (y / optScale t - Real.sqrt 3 * (2 * optRawCDF t y - 1)) ^ 2 * optRawDensity t y ≤ _
    rw [hsub, mul_pow]
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    have hsq : (1 / optScale t - Real.sqrt 3 / (1 + t)) ^ 2 ≤ 64 * t ^ 3 := by
      have habs : |1 / optScale t - Real.sqrt 3 / (1 + t)| ^ 2 ≤ (8 * t ^ 2) ^ 2 := by
        nlinarith [abs_nonneg (1 / optScale t - Real.sqrt 3 / (1 + t)), sq_nonneg t]
      rw [sq_abs] at habs
      have ht4 : t ^ 4 ≤ t ^ 3 := by
        have : t ^ 4 = t * t ^ 3 := by ring
        nlinarith [pow_nonneg ht0.le 3]
      have h64 : (8 * t ^ 2) ^ 2 = 64 * t ^ 4 := by ring
      linarith
    have hnn := optRawDensity_nonneg ht0 y
    have hmul1 : y ^ 2 * (1 / optScale t - Real.sqrt 3 / (1 + t)) ^ 2 ≤ 1 * (64 * t ^ 3) :=
      mul_le_mul hy2 hsq (sq_nonneg _) zero_le_one
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 hnn
    linarith
  have hIoi_bd : ∀ u ∈ Ioi (0 : ℝ),
      g (u + 1) ≤ (8 * u ^ 2 + 512 * t ^ 2) * (Real.exp (-u / t) / (2 * (1 + t))) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hcdf : optRawCDF t (u + 1) = 1 - (t / (2 * (1 + t))) * Real.exp (-u / t) := by
      unfold optRawCDF; rw [if_neg (by linarith), if_neg (by linarith), add_sub_cancel_right]
    have hdens : optRawDensity t (u + 1) = Real.exp (-u / t) / (2 * (1 + t)) := by
      rw [optRawDensity_on_Ioi (by linarith), add_sub_cancel_right]
    change ((u + 1) / optScale t - Real.sqrt 3 * (2 * optRawCDF t (u + 1) - 1)) ^ 2 *
      optRawDensity t (u + 1) ≤ _
    rw [hcdf, hdens]
    have hrew : (u + 1) / optScale t - Real.sqrt 3 *
        (2 * (1 - t / (2 * (1 + t)) * Real.exp (-u / t)) - 1) =
        u / optScale t + (1 / optScale t - Real.sqrt 3) +
          Real.sqrt 3 * (t / (1 + t)) * Real.exp (-u / t) := by
      field_simp [hs.ne', h1t.ne']; ring
    rw [hrew]
    have hexp_le : Real.exp (-u / t) ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [div_nonpos_iff]; right; exact ⟨by linarith, ht0.le⟩)
    have ht_le : t / (1 + t) ≤ t := div_le_self ht0.le (by linarith)
    have h3 : |Real.sqrt 3 * (t / (1 + t)) * Real.exp (-u / t)| ≤ 2 * t := by
      rw [abs_of_nonneg (by positivity)]
      have h3a : Real.sqrt 3 * (t / (1 + t)) ≤ 2 * t := by
        have : 0 ≤ t / (1 + t) := by positivity
        nlinarith
      nlinarith [Real.exp_nonneg (-u / t)]
    have h1 : |u / optScale t| ≤ 2 * u := by
      rw [abs_of_nonneg (by positivity), div_eq_mul_inv, ← one_div]
      nlinarith
    have htri : |u / optScale t + (1 / optScale t - Real.sqrt 3) +
        Real.sqrt 3 * (t / (1 + t)) * Real.exp (-u / t)| ≤ 2 * u + 16 * t := by
      have := abs_add_le (u / optScale t + (1 / optScale t - Real.sqrt 3))
        (Real.sqrt 3 * (t / (1 + t)) * Real.exp (-u / t))
      have := abs_add_le (u / optScale t) (1 / optScale t - Real.sqrt 3)
      linarith
    have hsq : (u / optScale t + (1 / optScale t - Real.sqrt 3) +
        Real.sqrt 3 * (t / (1 + t)) * Real.exp (-u / t)) ^ 2 ≤ 8 * u ^ 2 + 512 * t ^ 2 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (2 * u - 16 * t), abs_nonneg (u / optScale t + (1 / optScale t - Real.sqrt 3) +
        Real.sqrt 3 * (t / (1 + t)) * Real.exp (-u / t))]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have hg_Ioc : IntegrableOn g (Ioc 0 1) volume :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hg_Ioi1 : IntegrableOn g (Ioi 1) volume := by
    rw [integrableOn_Ioi_one_iff_shift]
    have hdom : IntegrableOn (fun u : ℝ => (8 * u ^ 2 + 512 * t ^ 2) *
        (Real.exp (-u / t) / (2 * (1 + t)))) (Ioi 0) volume := by
      have hrew : (fun u : ℝ => (8 * u ^ 2 + 512 * t ^ 2) *
          (Real.exp (-u / t) / (2 * (1 + t)))) =
          fun u => (8 / (2 * (1 + t))) * (u ^ 2 * Real.exp (-u / t)) +
            (512 * t ^ 2 / (2 * (1 + t))) * (u ^ 0 * Real.exp (-u / t)) := by
        ext u; ring
      rw [hrew]
      exact ((integrableOn_pow_mul_exp_Ioi 2 ht0).const_mul _).add
        ((integrableOn_pow_mul_exp_Ioi 0 ht0).const_mul _)
    refine hdom.mono' (hg_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (optRawDensity_nonneg ht0 _))]
    exact hIoi_bd u hu
  have hg_Ioi0 : IntegrableOn g (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
    exact hg_Ioc.union hg_Ioi1
  have hg_int := integral_even_eq_two_mul_Ioi hg_even hg_Ioi0
  have hint_x : Integrable (fun x : ℝ => (x - optTransport1D t x) ^ 2 * optDensity1D t x) volume := by
    have hcomp := (hg_int.1.comp_mul_left' hs.ne').const_mul (optScale t)
    refine hcomp.congr (ae_of_all _ fun x => ?_)
    simp only [g, optTransport1D, optDensity1D]
    rw [mul_div_cancel_left₀ x hs.ne']; ring
  refine ⟨hint_x, ?_⟩
  have heq_int : (∫ x : ℝ, (x - optTransport1D t x) ^ 2 * optDensity1D t x) = ∫ y : ℝ, g y := by
    have hfun : (fun x : ℝ => (x - optTransport1D t x) ^ 2 * optDensity1D t x) =
        fun x => optScale t * g (optScale t * x) := by
      ext x; simp only [g, optTransport1D, optDensity1D]
      rw [mul_div_cancel_left₀ x hs.ne']; ring
    rw [hfun, integral_const_mul, Measure.integral_comp_mul_left g (optScale t),
      abs_inv, abs_of_pos hs, smul_eq_mul]
    field_simp [hs.ne']
  rw [heq_int, hg_int.2, ← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hg_Ioc hg_Ioi1]
  have h1_le : ∫ y in Ioc (0 : ℝ) 1, g y ≤ 32 * t ^ 3 := by
    have hrhs0 : IntegrableOn (optRawDensity t) (Ioc 0 1) volume :=
      Integrable.congr (optRawDensity_even_pow_integrable 0 ht0).2.1
        (ae_of_all _ fun y => by simp)
    have hrhs : IntegrableOn (fun y : ℝ => 64 * t ^ 3 * optRawDensity t y) (Ioc 0 1) volume :=
      hrhs0.const_mul (64 * t ^ 3)
    have hle := setIntegral_mono_on hg_Ioc hrhs measurableSet_Ioc hIoc_bd
    have hraw_ioc : ∫ y in Ioc (0 : ℝ) 1, optRawDensity t y = 1 / (2 * (1 + t)) := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun y hy => optRawDensity_on_Ioc hy.1.le hy.2,
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
      ring
    rw [integral_const_mul, hraw_ioc] at hle
    have hinv : 1 / (2 * (1 + t)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht0.le 3
    nlinarith
  have h2_le : ∫ y in Ioi (1 : ℝ), g y ≤ 264 * t ^ 3 := by
    rw [integral_Ioi_one_shift]
    have hdom_int : IntegrableOn (fun u : ℝ => (8 * u ^ 2 + 512 * t ^ 2) *
        (Real.exp (-u / t) / (2 * (1 + t)))) (Ioi 0) volume := by
      have hrew : (fun u : ℝ => (8 * u ^ 2 + 512 * t ^ 2) *
          (Real.exp (-u / t) / (2 * (1 + t)))) =
          fun u => (8 / (2 * (1 + t))) * (u ^ 2 * Real.exp (-u / t)) +
            (512 * t ^ 2 / (2 * (1 + t))) * (u ^ 0 * Real.exp (-u / t)) := by
        ext u; ring
      rw [hrew]
      exact ((integrableOn_pow_mul_exp_Ioi 2 ht0).const_mul _).add
        ((integrableOn_pow_mul_exp_Ioi 0 ht0).const_mul _)
    have hle := setIntegral_mono_on (integrableOn_Ioi_one_iff_shift.mp hg_Ioi1) hdom_int
      measurableSet_Ioi hIoi_bd
    have hrew : (fun u : ℝ => (8 * u ^ 2 + 512 * t ^ 2) *
        (Real.exp (-u / t) / (2 * (1 + t)))) =
        fun u => (8 / (2 * (1 + t))) * (u ^ 2 * Real.exp (-u / t)) +
          (512 * t ^ 2 / (2 * (1 + t))) * (u ^ 0 * Real.exp (-u / t)) := by
      ext u; ring
    have hadd_dom := integral_add
      ((integrableOn_pow_mul_exp_Ioi 2 ht0).const_mul (8 / (2 * (1 + t))))
      ((integrableOn_pow_mul_exp_Ioi 0 ht0).const_mul (512 * t ^ 2 / (2 * (1 + t))))
    rw [hrew, hadd_dom, integral_const_mul, integral_const_mul,
      integral_pow_mul_exp_Ioi 2 ht0, integral_pow_mul_exp_Ioi 0 ht0] at hle
    have hval : 8 / (2 * (1 + t)) * ((Nat.factorial 2 : ℝ) * t ^ (2 + 1)) +
        512 * t ^ 2 / (2 * (1 + t)) * ((Nat.factorial 0 : ℝ) * t ^ (0 + 1)) =
        264 * t ^ 3 / (1 + t) := by
      norm_num [Nat.factorial]; field_simp [h1t.ne']; ring
    rw [hval] at hle
    have hdiv : 264 * t ^ 3 / (1 + t) ≤ 264 * t ^ 3 :=
      div_le_self (by positivity) (by linarith)
    linarith
  have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht0.le 3
  linarith

/-! ### Product measure identity for `lawOfDensity (optDensityND n t)` -/

private lemma lawOfDensity_optDensityND_eq_pi (n : ℕ) {t : ℝ} (ht : 0 < t) :
    lawOfDensity (optDensityND n t) =
      Measure.pi (fun _ : Fin n => volume.withDensity (fun u => ENNReal.ofReal (optDensity1D t u))) := by
  have hp := optDensity1D_props ht
  have hprob1 : IsProbabilityMeasure
      (volume.withDensity (fun u => ENNReal.ofReal (optDensity1D t u))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp.2.2.1 (ae_of_all _ fun u => (hp.1 u).le),
      hp.2.2.2.1, ENNReal.ofReal_one]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [lawOfDensity, withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod : ∀ x : Vec n, ENNReal.ofReal (optDensityND n t x) =
      ∏ i : Fin n, ENNReal.ofReal (optDensity1D t (x i)) := by
    intro x; unfold optDensityND
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (hp.1 _).le]
  have hind : (Set.univ.pi s).indicator (fun x : Vec n => ENNReal.ofReal (optDensityND n t x)) =
      fun x => ∏ i : Fin n, (s i).indicator (fun u => ENNReal.ofReal (optDensity1D t u)) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, hprod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i, hi⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Set.indicator_of_notMem hi]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind_real : (Set.univ.pi s).indicator (optDensityND n t) =
      fun x => ∏ i : Fin n, (s i).indicator (optDensity1D t) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      unfold optDensityND
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i, hi⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Set.indicator_of_notMem hi]
  have hint_prod : Integrable ((Set.univ.pi s).indicator (optDensityND n t)) volume :=
    (integrable_fintype_prod_vec fun _ => hp.2.2.1).indicator (MeasurableSet.univ_pi hs)
  have hnn_ind : ∀ x : Vec n, 0 ≤ (Set.univ.pi s).indicator (optDensityND n t) x := fun x =>
    Set.indicator_nonneg (fun y _ => Finset.prod_nonneg fun i _ => (hp.1 (y i)).le) x
  have hofReal_ind : (Set.univ.pi s).indicator (fun x : Vec n => ENNReal.ofReal (optDensityND n t x)) =
      fun x => ENNReal.ofReal ((Set.univ.pi s).indicator (optDensityND n t) x) := by
    ext x; by_cases hx : x ∈ Set.univ.pi s <;> simp [Set.indicator, hx]
  rw [hofReal_ind, ← ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ hnn_ind),
    hind_real, integral_fintype_prod_vec (fun i u => (s i).indicator (optDensity1D t) u),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun u =>
      Set.indicator_nonneg (fun v _ => (hp.1 v).le) u)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  have hofReal_i : (s i).indicator (fun u : ℝ => ENNReal.ofReal (optDensity1D t u)) =
      fun u => ENNReal.ofReal ((s i).indicator (optDensity1D t) u) := by
    ext u; by_cases hu : u ∈ s i <;> simp [Set.indicator, hu]
  rw [hofReal_i, ← ofReal_integral_eq_lintegral_ofReal (hp.2.2.1.indicator (hs i))
    (ae_of_all _ fun u => Set.indicator_nonneg (fun v _ => (hp.1 v).le) u)]

/-! ### Asymptotic order estimates for `optDensityND` -/

/-- Exact asymptotic orders for `optDensityND n t` as `t → 0+`:
entropy excess `≥ c₁ t`, `W_2² / n ≤ C₂ t³`, `avgFourthGap ≤ C₃ t²`, `avgZeroDeficit ≤ C₄ t²`. -/
theorem optDensityND_orders (n : ℕ) (hn : 1 ≤ n) :
    ∃ (t₀ c₁ C₂ C₃ C₄ : ℝ), 0 < t₀ ∧ 0 < c₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧
      ∀ t : ℝ, 0 < t → t < t₀ →
        c₁ * t ≤ diffEntropy (optDensityND n t) / (n : ℝ) - (1 / 2) * Real.log 12 ∧
        w2Sq (lawOfDensity (optDensityND n t)) (uniformCubeMeasure n) / (n : ℝ) ≤ C₂ * t ^ 3 ∧
        avgFourthGap (optDensityND n t) ≤ C₃ * t ^ 2 ∧
        avgZeroDeficit (optDensityND n t) ≤ C₄ * t ^ 2 := by
  refine ⟨1 / 10, 1 / 2, 600, 800, 8, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  intro t ht0 ht1
  have ht_lt1 : t < 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1t : 0 < 1 + t := by linarith
  have hp := optDensity1D_props ht0
  have hnn1 : ∀ x, 0 ≤ optDensity1D t x := fun x => (hp.1 x).le
  -- 1. Entropy excess
  have hent_n : diffEntropy (optDensityND n t) =
      (n : ℝ) * (Real.log (2 * (1 + t)) + t / (1 + t) - (1 / 2) * Real.log (optScaleSq t)) := by
    unfold diffEntropy
    have hlog : ∀ x : Vec n, optDensityND n t x * Real.log (optDensityND n t x) =
        ∑ i : Fin n, ∏ j : Fin n,
          (if j = i then optDensity1D t (x j) * Real.log (optDensity1D t (x j))
           else optDensity1D t (x j)) := by
      intro x; unfold optDensityND
      rw [Real.log_prod fun i _ => (hp.1 (x i)).ne', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have : optDensity1D t (x i) * (∏ j ∈ Finset.univ.erase i, optDensity1D t (x j)) *
          Real.log (optDensity1D t (x i)) =
          (optDensity1D t (x i) * Real.log (optDensity1D t (x i))) *
            ∏ j ∈ Finset.univ.erase i, optDensity1D t (x j) := by ring
      rw [this]; congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [if_neg (Finset.mem_erase.mp hj).1]
    simp_rw [hlog]
    have hint_i : ∀ i : Fin n, Integrable (fun x : Vec n => ∏ j : Fin n,
        (if j = i then optDensity1D t (x j) * Real.log (optDensity1D t (x j))
         else optDensity1D t (x j))) volume := fun i => by
      refine integrable_fintype_prod_vec (g := fun j u =>
        if j = i then optDensity1D t u * Real.log (optDensity1D t u) else optDensity1D t u) fun j => ?_
      split_ifs
      · exact hp.2.2.2.2.2.2.2.2.2.2.1
      · exact hp.2.2.1
    rw [integral_finsetSum _ fun i _ => hint_i i]
    have heach : ∀ i : Fin n,
        (∫ x : Vec n, ∏ j : Fin n,
          (if j = i then optDensity1D t (x j) * Real.log (optDensity1D t (x j))
           else optDensity1D t (x j))) =
        ∫ u : ℝ, optDensity1D t u * Real.log (optDensity1D t u) := fun i => by
      rw [integral_fintype_prod_vec (fun j u =>
        if j = i then optDensity1D t u * Real.log (optDensity1D t u) else optDensity1D t u),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have h1 : ∏ j ∈ Finset.univ.erase i, ∫ u : ℝ,
          (if j = i then optDensity1D t u * Real.log (optDensity1D t u) else optDensity1D t u) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        simp_rw [if_neg (Finset.mem_erase.mp hj).1]
        exact hp.2.2.2.1
      rw [h1, mul_one]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_neg, hp.2.2.2.2.2.2.2.2.2.2.2]
  have hent_lb : 1 / 2 * t ≤ diffEntropy (optDensityND n t) / (n : ℝ) - (1 / 2) * Real.log 12 := by
    rw [hent_n, mul_div_cancel_left₀ _ hn_pos.ne']
    have hlog12 : (1 / 2 : ℝ) * Real.log 12 = Real.log 2 + (1 / 2) * Real.log 3 := by
      have : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast; ring
    have hlog2 : Real.log (2 * (1 + t)) = Real.log 2 + Real.log (1 + t) :=
      Real.log_mul (by norm_num) h1t.ne'
    have hlog3s : Real.log 3 + Real.log (optScaleSq t) = Real.log (3 * optScaleSq t) :=
      (Real.log_mul (by norm_num) (optScaleSq_pos ht0).ne').symm
    have h3s_eq : 3 * optScaleSq t = 1 + (2 * t + 6 * t ^ 2 + 6 * t ^ 3) / (1 + t) := by
      unfold optScaleSq; field_simp [h1t.ne']; ring
    have hlog_ub : Real.log (3 * optScaleSq t) ≤ (2 * t + 6 * t ^ 2 + 6 * t ^ 3) / (1 + t) := by
      rw [h3s_eq]
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (2 * t + 6 * t ^ 2 + 6 * t ^ 3) / (1 + t))
      linarith
    have hlog_lb : t / (1 + t) ≤ Real.log (1 + t) := by
      have h := Real.one_sub_inv_le_log_of_pos h1t
      have heq : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [h1t.ne']; ring
      linarith
    have hsimp : t / (1 + t) - (1 / 2) * ((2 * t + 6 * t ^ 2 + 6 * t ^ 3) / (1 + t)) = -3 * t ^ 2 := by
      field_simp [h1t.ne']; ring
    have hfinal : 1 / 2 * t ≤ t / (1 + t) - 3 * t ^ 2 := by
      have hfrac : (10 / 11 : ℝ) * t ≤ t / (1 + t) := by
        rw [le_div_iff₀ h1t]; nlinarith
      nlinarith
    linarith
  -- 2. Wasserstein upper bound
  have hw2_ub : w2Sq (lawOfDensity (optDensityND n t)) (uniformCubeMeasure n) / (n : ℝ) ≤
      600 * t ^ 3 := by
    let P := lawOfDensity (optDensityND n t)
    have hprobP : IsProbabilityMeasure P :=
      isProbabilityMeasure_lawOfDensity
        (fun x => Finset.prod_nonneg fun i _ => hnn1 (x i))
        (integrable_fintype_prod_vec fun _ => hp.2.2.1)
        (by unfold optDensityND; rw [integral_fintype_prod_vec]; simp [hp.2.2.2.1])
    let S : Vec n → Vec n := fun x i => optTransport1D t (x i)
    have hS1_meas : Measurable (optTransport1D t) :=
      (continuous_const.mul (((continuous_const.mul ((optRawCDF_continuous ht0).comp
        (continuous_const.mul continuous_id))).sub continuous_const))).measurable
    have hS_meas : Measurable S := measurable_pi_iff.mpr fun i => hS1_meas.comp (measurable_pi_apply i)
    have hpair_meas : Measurable (fun x : Vec n => (x, S x)) := measurable_id.prodMk hS_meas
    let π := P.map (fun x : Vec n => (x, S x))
    have hprob_π : IsProbabilityMeasure π := isProbabilityMeasure_map_of_measurable P hpair_meas
    have hπ1 : π.map Prod.fst = P := by
      rw [Measure.map_map measurable_fst hpair_meas]; exact Measure.map_id
    have hπ2 : π.map Prod.snd = uniformCubeMeasure n := by
      rw [Measure.map_map measurable_snd hpair_meas]
      change P.map S = uniformCubeMeasure n
      unfold P uniformCubeMeasure
      rw [lawOfDensity_optDensityND_eq_pi n ht0]
      have hprob1 : ∀ _ : Fin n, IsProbabilityMeasure
          (volume.withDensity (fun u => ENNReal.ofReal (optDensity1D t u))) := fun _ => ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hp.2.2.1 (ae_of_all _ fun u => (hp.1 u).le),
          hp.2.2.2.1, ENNReal.ofReal_one]⟩
      have hmap := Measure.pi_map_pi (μ := fun _ : Fin n =>
        volume.withDensity (fun u => ENNReal.ofReal (optDensity1D t u)))
        (f := fun _ : Fin n => optTransport1D t) (fun _ => hS1_meas.aemeasurable)
      change (Measure.pi fun _ : Fin n =>
        volume.withDensity (fun u => ENNReal.ofReal (optDensity1D t u))).map
          (fun x i => optTransport1D t (x i)) = Measure.pi (fun _ : Fin n => uniformIntervalMeasure)
      rw [hmap]
      congr 1; funext _; exact optTransport1D_pushforward ht0
    have hcost1 := optTransport1D_cost_le ht0 ht_lt1
    have hcost_i_int : ∀ i : Fin n, Integrable (fun x : Vec n =>
        (x i - optTransport1D t (x i)) ^ 2 * optDensityND n t x) volume := fun i => by
      have hrew : (fun x : Vec n => (x i - optTransport1D t (x i)) ^ 2 * optDensityND n t x) =
          fun x => ∏ j : Fin n,
            (if j = i then (x j - optTransport1D t (x j)) ^ 2 * optDensity1D t (x j)
             else optDensity1D t (x j)) := by
        ext x; unfold optDensityND
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [if_neg (Finset.mem_erase.mp hj).1]
      rw [hrew]
      refine integrable_fintype_prod_vec (g := fun j u =>
        if j = i then (u - optTransport1D t u) ^ 2 * optDensity1D t u else optDensity1D t u) fun j => ?_
      split_ifs
      · exact hcost1.1
      · exact hp.2.2.1
    have hdens_meas : Measurable (fun x : Vec n => ENNReal.ofReal (optDensityND n t x)) :=
      ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
        ((continuous_const.mul ((Real.continuous_exp.comp
          (((continuous_abs.comp (continuous_const.mul continuous_id)).sub continuous_const |>.max
            continuous_const).neg.div_const t)).div_const _)).measurable).comp
          (measurable_pi_apply i))
    have hcost_P : Integrable (fun x : Vec n => eucSqNorm (x - S x)) P := by
      unfold P lawOfDensity
      rw [integrable_withDensity_iff_integrable_smul₀' (f := fun x => ENNReal.ofReal (optDensityND n t x))
        hdens_meas.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hrew : (fun x : Vec n => (ENNReal.ofReal (optDensityND n t x)).toReal • eucSqNorm (x - S x)) =
          fun x => ∑ i : Fin n, (x i - optTransport1D t (x i)) ^ 2 * optDensityND n t x := by
        ext x
        have hnn_x : 0 ≤ optDensityND n t x := Finset.prod_nonneg fun i _ => hnn1 (x i)
        rw [ENNReal.toReal_ofReal hnn_x, smul_eq_mul, eucSqNorm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply, S]; ring
      rw [hrew]
      exact integrable_finsetSum _ fun i _ => hcost_i_int i
    have hcost_meas : Measurable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) :=
      measurable_eucSqNorm.comp (measurable_fst.sub measurable_snd)
    have hcost_π : Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) π :=
      (integrable_map_measure hcost_meas.aestronglyMeasurable hpair_meas.aemeasurable).mpr hcost_P
    have hle : w2Sq P (uniformCubeMeasure n) ≤ ∫ x, eucSqNorm (x - S x) ∂P := by
      calc w2Sq P (uniformCubeMeasure n)
          ≤ ∫ z, eucSqNorm (z.1 - z.2) ∂π :=
            w2SqWith_le_of_coupling (fun x y => eucSqNorm_nonneg _) π hπ1 hπ2 hcost_π
        _ = ∫ x, eucSqNorm (x - S x) ∂P :=
            integral_map hpair_meas.aemeasurable hcost_meas.aestronglyMeasurable
    have hint_P_eq : (∫ x, eucSqNorm (x - S x) ∂P) =
        (n : ℝ) * ∫ u : ℝ, (u - optTransport1D t u) ^ 2 * optDensity1D t u := by
      unfold P lawOfDensity
      rw [integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (optDensityND n t x))
        hdens_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hrew : (fun x : Vec n => (ENNReal.ofReal (optDensityND n t x)).toReal • eucSqNorm (x - S x)) =
          fun x => ∑ i : Fin n, (x i - optTransport1D t (x i)) ^ 2 * optDensityND n t x := by
        ext x
        have hnn_x : 0 ≤ optDensityND n t x := Finset.prod_nonneg fun i _ => hnn1 (x i)
        rw [ENNReal.toReal_ofReal hnn_x, smul_eq_mul, eucSqNorm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply, S]; ring
      rw [hrew, integral_finsetSum _ fun i _ => hcost_i_int i]
      have heach : ∀ i : Fin n, (∫ x : Vec n, (x i - optTransport1D t (x i)) ^ 2 * optDensityND n t x) =
          ∫ u : ℝ, (u - optTransport1D t u) ^ 2 * optDensity1D t u := fun i => by
        have hrew' : (fun x : Vec n => (x i - optTransport1D t (x i)) ^ 2 * optDensityND n t x) =
            fun x => ∏ j : Fin n,
              (if j = i then (x j - optTransport1D t (x j)) ^ 2 * optDensity1D t (x j)
               else optDensity1D t (x j)) := by
          ext x; unfold optDensityND
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [if_neg (Finset.mem_erase.mp hj).1]
        rw [hrew', integral_fintype_prod_vec (fun j u =>
          if j = i then (u - optTransport1D t u) ^ 2 * optDensity1D t u else optDensity1D t u),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have h1 : ∏ j ∈ Finset.univ.erase i, ∫ u : ℝ,
            (if j = i then (u - optTransport1D t u) ^ 2 * optDensity1D t u else optDensity1D t u) = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          simp_rw [if_neg (Finset.mem_erase.mp hj).1]
          exact hp.2.2.2.1
        rw [h1, mul_one]
      simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_le_iff₀ hn_pos]
    calc w2Sq P (uniformCubeMeasure n)
        ≤ (n : ℝ) * ∫ u : ℝ, (u - optTransport1D t u) ^ 2 * optDensity1D t u := by
          rwa [← hint_P_eq]
      _ ≤ (n : ℝ) * (600 * t ^ 3) := mul_le_mul_of_nonneg_left hcost1.2 hn_pos.le
      _ = 600 * t ^ 3 * (n : ℝ) := by ring
  -- 3. Fourth-moment gap upper bound
  have h4_ub : avgFourthGap (optDensityND n t) ≤ 800 * t ^ 2 := by
    have heach : ∀ i : Fin n, fourthGap (optDensityND n t) i ≤ 800 * t ^ 2 := fun i => by
      unfold fourthGap
      have hrew : (fun x : Vec n => (x i) ^ 4 * optDensityND n t x) =
          fun x => ∏ j : Fin n,
            (if j = i then (x j) ^ 4 * optDensity1D t (x j) else optDensity1D t (x j)) := by
        ext x; unfold optDensityND
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [if_neg (Finset.mem_erase.mp hj).1]
      rw [hrew, integral_fintype_prod_vec (fun j u =>
        if j = i then u ^ 4 * optDensity1D t u else optDensity1D t u),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have h1 : ∏ j ∈ Finset.univ.erase i, ∫ u : ℝ,
          (if j = i then u ^ 4 * optDensity1D t u else optDensity1D t u) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        simp_rw [if_neg (Finset.mem_erase.mp hj).1]
        exact hp.2.2.2.1
      rw [h1, mul_one, hp.2.2.2.2.2.2.2.2.2.1]
      have hden_pos : 0 < (1 / 3 + t + 2 * t ^ 2 + 2 * t ^ 3) ^ 2 := by positivity
      have hdiff : ((1 / 5 + t + 4 * t ^ 2 + 12 * t ^ 3 + 24 * t ^ 4 + 24 * t ^ 5) / (1 + t)) /
          (optScaleSq t) ^ 2 - 9 / 5 =
          (4 * t ^ 2 + 32 * t ^ 3 + 108 * t ^ 4 + 168 * t ^ 5 + 84 * t ^ 6) /
            (5 * (1 / 3 + t + 2 * t ^ 2 + 2 * t ^ 3) ^ 2) := by
        unfold optScaleSq
        field_simp [h1t.ne', (show 1 / 3 + t + 2 * t ^ 2 + 2 * t ^ 3 ≠ 0 by positivity)]
        ring
      rw [hdiff, div_le_iff₀ (by positivity)]
      have hnum_le : 4 * t ^ 2 + 32 * t ^ 3 + 108 * t ^ 4 + 168 * t ^ 5 + 84 * t ^ 6 ≤ 400 * t ^ 2 := by
        have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
        have ht4 : t ^ 4 ≤ t ^ 2 := by
          have : t ^ 4 = t * t ^ 3 := by ring
          nlinarith [pow_nonneg ht0.le 3]
        have ht5 : t ^ 5 ≤ t ^ 2 := by
          have : t ^ 5 = t * t ^ 4 := by ring
          nlinarith [pow_nonneg ht0.le 4]
        have ht6 : t ^ 6 ≤ t ^ 2 := by
          have : t ^ 6 = t * t ^ 5 := by ring
          nlinarith [pow_nonneg ht0.le 5]
        nlinarith [sq_nonneg t]
      have hden_ge : 5 / 9 ≤ 5 * (1 / 3 + t + 2 * t ^ 2 + 2 * t ^ 3) ^ 2 := by
        have : 1 / 3 ≤ 1 / 3 + t + 2 * t ^ 2 + 2 * t ^ 3 := by
          have : 0 ≤ t + 2 * t ^ 2 + 2 * t ^ 3 := by positivity
          linarith
        nlinarith
      nlinarith
    unfold avgFourthGap
    calc (1 / (n : ℝ)) * ∑ i : Fin n, fourthGap (optDensityND n t) i
        ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (800 * t ^ 2) := by
          gcongr; exact heach _
      _ = 800 * t ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  -- 4. Zero-density deficit upper bound
  have h0_ub : avgZeroDeficit (optDensityND n t) ≤ 8 * t ^ 2 := by
    have hmarg : ∀ i : Fin n, marginalDensity (optDensityND n t) i 0 = optDensity1D t 0 := fun i => by
      unfold marginalDensity optDensityND
      have hrew : (fun y : {j : Fin n // j ≠ i} → ℝ =>
          ∏ j : Fin n, optDensity1D t (insertCoord i 0 y j)) =
          fun y => optDensity1D t 0 * ∏ j : {j : Fin n // j ≠ i}, optDensity1D t (y j) := by
        ext y
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        · simp [insertCoord]
        · have hsub : ∏ j ∈ Finset.univ.erase i, optDensity1D t (insertCoord i 0 y j) =
              ∏ j : {j : Fin n // j ≠ i}, optDensity1D t (insertCoord i 0 y j.1) := by
            rw [← Finset.prod_attach (Finset.univ.erase i)]
            refine Finset.prod_bij (fun a _ => ⟨a.1, (Finset.mem_erase.mp a.2).1⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a₁ _ a₂ _ h => Subtype.ext (congrArg (fun z : {j : Fin n // j ≠ i} => z.1) h))
              (fun b _ => ⟨⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩,
                Finset.mem_attach _ _, rfl⟩)
              (fun _ _ => rfl)
          refine hsub.trans (Finset.prod_congr rfl fun j _ => ?_)
          simp [insertCoord, j.2]
      rw [hrew, integral_const_mul]
      have hpi : (∫ y : {j : Fin n // j ≠ i} → ℝ, ∏ j : {j : Fin n // j ≠ i}, optDensity1D t (y j)) =
          ∏ _j : {j : Fin n // j ≠ i}, ∫ u : ℝ, optDensity1D t u := by
        simpa [volume_pi] using (MeasureTheory.integral_fintype_prod_eq_prod
          (μ := fun _ : {j : Fin n // j ≠ i} => (volume : Measure ℝ))
          (fun _ => optDensity1D t))
      rw [hpi]
      simp [hp.2.2.2.1]
    have hval : 1 - 1 / (12 * (optDensity1D t 0) ^ 2) ≤ 8 * t ^ 2 := by
      have hp0 : optDensity1D t 0 = optScale t / (2 * (1 + t)) := by
        unfold optDensity1D optRawDensity; simp; field_simp [h1t.ne']
      rw [hp0, div_pow, optScale_sq ht0]
      have hnum_pos : 0 < 1 + 3 * t + 6 * t ^ 2 + 6 * t ^ 3 := by positivity
      have hrew : 1 - 1 / (12 * (optScaleSq t / (2 * (1 + t)) ^ 2)) =
          (3 * t ^ 2 + 5 * t ^ 3) / (1 + 3 * t + 6 * t ^ 2 + 6 * t ^ 3) := by
        unfold optScaleSq
        field_simp [h1t.ne', hnum_pos.ne']
        ring
      rw [hrew, div_le_iff₀ hnum_pos]
      have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      have hstep : 3 * t ^ 2 + 5 * t ^ 3 ≤ 8 * t ^ 2 := by linarith
      have hge1 : 1 ≤ 1 + 3 * t + 6 * t ^ 2 + 6 * t ^ 3 := by
        have : 0 ≤ 3 * t + 6 * t ^ 2 + 6 * t ^ 3 := by positivity
        linarith
      nlinarith [sq_nonneg t]
    unfold avgZeroDeficit
    simp_rw [hmarg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcancel : (1 / (n : ℝ)) * ((n : ℝ) * (1 - 1 / (12 * (optDensity1D t 0) ^ 2))) =
        1 - 1 / (12 * (optDensity1D t 0) ^ 2) := by field_simp [hn_pos.ne']
    rw [hcancel]
    exact hval
  exact ⟨hent_lb, hw2_ub, h4_ub, h0_ub⟩

/-- **Section 11 (`theorem_1_1_optimality`):** optimality of exponents `1/3` on `q` and `1/2`
on `ε` and `η` in every dimension `n ≥ 1` (in particular `n = 1`), with witnesses having
entropy strictly above `(1/2) log 12`. -/
theorem theorem_1_1_optimality_proof :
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
  intro n hn
  rcases optDensityND_orders n hn with
    ⟨t₀, c₁, C₂, C₃, C₄, ht₀, hc₁, hC₂, hC₃, hC₄, hord⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro α C hα hC
    have hα_pos : 0 < α := by linarith
    have hexp : 0 < 3 * α - 1 := by linarith
    have hA : 0 < C * C₂ ^ α := mul_pos hC (Real.rpow_pos_of_pos hC₂ α)
    let t_star := min (min t₀ 1) ((c₁ / (2 * (C * C₂ ^ α))) ^ (1 / (3 * α - 1)))
    have ht_star_pos : 0 < t_star := by
      apply lt_min (lt_min ht₀ zero_lt_one)
      exact Real.rpow_pos_of_pos (by positivity) _
    let t := t_star / 2
    have ht_pos : 0 < t := by positivity
    have ht_lt_t₀ : t < t₀ := by
      have : t < t_star := half_lt_self ht_star_pos
      have : t_star ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have ht_lt_1 : t < 1 := by
      have : t < t_star := half_lt_self ht_star_pos
      have : t_star ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hspec := hord t ht_pos ht_lt_t₀
    refine ⟨optDensityND n t, optDensityND_evenIsotropicLogConcave n ht_pos ht_lt_1, ?_, ?_⟩
    · linarith [mul_pos hc₁ ht_pos]
    · have hpos_ent : 0 < diffEntropy (optDensityND n t) / (n : ℝ) - (1 / 2) * Real.log 12 := by
        linarith [mul_pos hc₁ ht_pos]
      rw [abs_of_pos hpos_ent]
      have hq_nn : 0 ≤ w2Sq (lawOfDensity (optDensityND n t)) (uniformCubeMeasure n) / (n : ℝ) :=
        div_nonneg (w2Sq_nonneg _ _) hn_pos.le
      have hrpow_le : (w2Sq (lawOfDensity (optDensityND n t)) (uniformCubeMeasure n) / (n : ℝ)) ^ α ≤
          (C₂ * t ^ 3) ^ α := Real.rpow_le_rpow hq_nn hspec.2.1 hα_pos.le
      have hpow_eq : (C₂ * t ^ 3) ^ α = C₂ ^ α * t ^ (3 * α) := by
        rw [Real.mul_rpow hC₂.le (pow_nonneg ht_pos.le 3), ← Real.rpow_natCast t 3,
          ← Real.rpow_mul ht_pos.le]
        norm_num
      have ht_bound : t ^ (3 * α - 1) < c₁ / (C * C₂ ^ α) := by
        have hlt : t < (c₁ / (2 * (C * C₂ ^ α))) ^ (1 / (3 * α - 1)) :=
          (half_lt_self ht_star_pos).trans_le (min_le_right _ _)
        have h1 : t ^ (3 * α - 1) < ((c₁ / (2 * (C * C₂ ^ α))) ^ (1 / (3 * α - 1))) ^ (3 * α - 1) :=
          Real.rpow_lt_rpow ht_pos.le hlt hexp
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp.ne', Real.rpow_one] at h1
        have hhalf : c₁ / (2 * (C * C₂ ^ α)) < c₁ / (C * C₂ ^ α) := by
          have : c₁ / (2 * (C * C₂ ^ α)) = (c₁ / (C * C₂ ^ α)) / 2 := by ring
          rw [this]; exact half_lt_self (by positivity)
        linarith
      have hmul : C * (C₂ ^ α * t ^ (3 * α)) < c₁ * t := by
        have hsplit : t ^ (3 * α) = t * t ^ (3 * α - 1) := by
          conv_lhs => rw [show 3 * α = 1 + (3 * α - 1) by ring]
          rw [Real.rpow_add ht_pos, Real.rpow_one]
        rw [hsplit]
        have h2 : C * C₂ ^ α * t ^ (3 * α - 1) < c₁ := by
          rwa [lt_div_iff₀' hA] at ht_bound
        nlinarith
      calc C * (w2Sq (lawOfDensity (optDensityND n t)) (uniformCubeMeasure n) / (n : ℝ)) ^ α
          ≤ C * (C₂ * t ^ 3) ^ α := mul_le_mul_of_nonneg_left hrpow_le hC.le
        _ = C * (C₂ ^ α * t ^ (3 * α)) := by rw [hpow_eq]
        _ < c₁ * t := hmul
        _ ≤ diffEntropy (optDensityND n t) / (n : ℝ) - (1 / 2) * Real.log 12 := hspec.1
  · intro β C hβ hC
    have hβ_pos : 0 < β := by linarith
    have hexp : 0 < 2 * β - 1 := by linarith
    let M := max C₃ C₄
    have hM_pos : 0 < M := lt_of_lt_of_le hC₃ (le_max_left _ _)
    have hA : 0 < C * M ^ β := mul_pos hC (Real.rpow_pos_of_pos hM_pos β)
    let t_star := min (min t₀ 1) ((c₁ / (2 * (C * M ^ β))) ^ (1 / (2 * β - 1)))
    have ht_star_pos : 0 < t_star := by
      apply lt_min (lt_min ht₀ zero_lt_one)
      exact Real.rpow_pos_of_pos (by positivity) _
    let t := t_star / 2
    have ht_pos : 0 < t := by positivity
    have ht_lt_t₀ : t < t₀ :=
      (half_lt_self ht_star_pos).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have ht_lt_1 : t < 1 :=
      (half_lt_self ht_star_pos).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hspec := hord t ht_pos ht_lt_t₀
    have hpos_ent : 0 < diffEntropy (optDensityND n t) / (n : ℝ) - (1 / 2) * Real.log 12 := by
      linarith [mul_pos hc₁ ht_pos]
    have hpow_lt : C * (M * t ^ 2) ^ β < c₁ * t := by
      rw [Real.mul_rpow hM_pos.le (sq_nonneg t), ← Real.rpow_natCast t 2,
        ← Real.rpow_mul ht_pos.le]
      have hcast : ((2 : ℕ) : ℝ) * β = 2 * β := by norm_num
      rw [hcast]
      have ht_bound : t ^ (2 * β - 1) < c₁ / (C * M ^ β) := by
        have hlt : t < (c₁ / (2 * (C * M ^ β))) ^ (1 / (2 * β - 1)) :=
          (half_lt_self ht_star_pos).trans_le (min_le_right _ _)
        have h1 : t ^ (2 * β - 1) < ((c₁ / (2 * (C * M ^ β))) ^ (1 / (2 * β - 1))) ^ (2 * β - 1) :=
          Real.rpow_lt_rpow ht_pos.le hlt hexp
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp.ne', Real.rpow_one] at h1
        have hhalf : c₁ / (2 * (C * M ^ β)) < c₁ / (C * M ^ β) := by
          have : c₁ / (2 * (C * M ^ β)) = (c₁ / (C * M ^ β)) / 2 := by ring
          rw [this]; exact half_lt_self (by positivity)
        linarith
      have hsplit : t ^ (2 * β) = t * t ^ (2 * β - 1) := by
        conv_lhs => rw [show 2 * β = 1 + (2 * β - 1) by ring]
        rw [Real.rpow_add ht_pos, Real.rpow_one]
      rw [hsplit]
      have h2 : C * M ^ β * t ^ (2 * β - 1) < c₁ := by rwa [lt_div_iff₀' hA] at ht_bound
      nlinarith
    -- Nonnegativity of `avgFourthGap` and `avgZeroDeficit` for `optDensityND n t`
    have h4_nn : 0 ≤ avgFourthGap (optDensityND n t) := by
      -- Directly from the explicit formula (numerator `4t² + ... ≥ 0`)
      have hp := optDensity1D_props ht_pos
      unfold avgFourthGap
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
      unfold fourthGap
      have hrew : (fun x : Vec n => (x i) ^ 4 * optDensityND n t x) =
          fun x => ∏ j : Fin n,
            (if j = i then (x j) ^ 4 * optDensity1D t (x j) else optDensity1D t (x j)) := by
        ext x; unfold optDensityND
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [if_neg (Finset.mem_erase.mp hj).1]
      rw [hrew, integral_fintype_prod_vec (fun j u =>
        if j = i then u ^ 4 * optDensity1D t u else optDensity1D t u),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have h1 : ∏ j ∈ Finset.univ.erase i, ∫ u : ℝ,
          (if j = i then u ^ 4 * optDensity1D t u else optDensity1D t u) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        simp_rw [if_neg (Finset.mem_erase.mp hj).1]
        exact hp.2.2.2.1
      rw [h1, mul_one, hp.2.2.2.2.2.2.2.2.2.1]
      have h1t : 0 < 1 + t := by linarith
      have hdiff : ((1 / 5 + t + 4 * t ^ 2 + 12 * t ^ 3 + 24 * t ^ 4 + 24 * t ^ 5) / (1 + t)) /
          (optScaleSq t) ^ 2 - 9 / 5 =
          (4 * t ^ 2 + 32 * t ^ 3 + 108 * t ^ 4 + 168 * t ^ 5 + 84 * t ^ 6) /
            (5 * (1 / 3 + t + 2 * t ^ 2 + 2 * t ^ 3) ^ 2) := by
        unfold optScaleSq
        field_simp [h1t.ne', (show 1 / 3 + t + 2 * t ^ 2 + 2 * t ^ 3 ≠ 0 by positivity)]
        ring
      rw [hdiff]; positivity
    have h0_nn : 0 ≤ avgZeroDeficit (optDensityND n t) := by
      have hp := optDensity1D_props ht_pos
      unfold avgZeroDeficit
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
      have hmarg : marginalDensity (optDensityND n t) i 0 = optDensity1D t 0 := by
        unfold marginalDensity optDensityND
        have hrew : (fun y : {j : Fin n // j ≠ i} → ℝ =>
            ∏ j : Fin n, optDensity1D t (insertCoord i 0 y j)) =
            fun y => optDensity1D t 0 * ∏ j : {j : Fin n // j ≠ i}, optDensity1D t (y j) := by
          ext y
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · simp [insertCoord]
          · have hsub : ∏ j ∈ Finset.univ.erase i, optDensity1D t (insertCoord i 0 y j) =
                ∏ j : {j : Fin n // j ≠ i}, optDensity1D t (insertCoord i 0 y j.1) := by
              rw [← Finset.prod_attach (Finset.univ.erase i)]
              refine Finset.prod_bij (fun a _ => ⟨a.1, (Finset.mem_erase.mp a.2).1⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun a₁ _ a₂ _ h => Subtype.ext (congrArg (fun z : {j : Fin n // j ≠ i} => z.1) h))
                (fun b _ => ⟨⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩,
                  Finset.mem_attach _ _, rfl⟩)
                (fun _ _ => rfl)
            refine hsub.trans (Finset.prod_congr rfl fun j _ => ?_)
            simp [insertCoord, j.2]
        rw [hrew, integral_const_mul]
        have hpi : (∫ y : {j : Fin n // j ≠ i} → ℝ, ∏ j : {j : Fin n // j ≠ i}, optDensity1D t (y j)) =
            ∏ _j : {j : Fin n // j ≠ i}, ∫ u : ℝ, optDensity1D t u := by
          simpa [volume_pi] using (MeasureTheory.integral_fintype_prod_eq_prod
            (μ := fun _ : {j : Fin n // j ≠ i} => (volume : Measure ℝ))
            (fun _ => optDensity1D t))
        rw [hpi]; simp [hp.2.2.2.1]
      rw [hmarg]
      have h1t : 0 < 1 + t := by linarith
      have hp0 : optDensity1D t 0 = optScale t / (2 * (1 + t)) := by
        unfold optDensity1D optRawDensity; simp; field_simp [h1t.ne']
      rw [hp0, div_pow, optScale_sq ht_pos]
      have hrew : 1 - 1 / (12 * (optScaleSq t / (2 * (1 + t)) ^ 2)) =
          (3 * t ^ 2 + 5 * t ^ 3) / (1 + 3 * t + 6 * t ^ 2 + 6 * t ^ 3) := by
        unfold optScaleSq
        field_simp [h1t.ne', (show 1 + 3 * t + 6 * t ^ 2 + 6 * t ^ 3 ≠ 0 by positivity)]
        ring
      rw [hrew]; positivity
    refine ⟨optDensityND n t, optDensityND_evenIsotropicLogConcave n ht_pos ht_lt_1, hpos_ent, ?_, ?_⟩
    · rw [abs_of_pos hpos_ent]
      have hle : avgFourthGap (optDensityND n t) ≤ M * t ^ 2 :=
        hspec.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t))
      calc C * (avgFourthGap (optDensityND n t)) ^ β
          ≤ C * (M * t ^ 2) ^ β :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h4_nn hle hβ_pos.le) hC.le
        _ < c₁ * t := hpow_lt
        _ ≤ diffEntropy (optDensityND n t) / (n : ℝ) - (1 / 2) * Real.log 12 := hspec.1
    · rw [abs_of_pos hpos_ent]
      have hle : avgZeroDeficit (optDensityND n t) ≤ M * t ^ 2 :=
        hspec.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg t))
      calc C * (avgZeroDeficit (optDensityND n t)) ^ β
          ≤ C * (M * t ^ 2) ^ β :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0_nn hle hβ_pos.le) hC.le
        _ < c₁ * t := hpow_lt
        _ ≤ diffEntropy (optDensityND n t) / (n : ℝ) - (1 / 2) * Real.log 12 := hspec.1

end EntropyNearCube.Proofs
