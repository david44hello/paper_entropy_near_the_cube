-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Defs

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace EntropyNearCube

/-- `uniformIntervalDensity` is nonnegative everywhere. -/
theorem uniformIntervalDensity_nonneg (t : ℝ) : 0 ≤ uniformIntervalDensity t := by
  unfold uniformIntervalDensity
  split_ifs
  · positivity
  · exact le_rfl

/-- `uniformIntervalDensity` is even. -/
theorem uniformIntervalDensity_even (t : ℝ) :
    uniformIntervalDensity (-t) = uniformIntervalDensity t := by
  simp [uniformIntervalDensity]

/-- `uniformIntervalDensity` is log-concave pointwise. -/
theorem uniformIntervalDensity_logConcave (x y t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    uniformIntervalDensity x ^ (1 - t) * uniformIntervalDensity y ^ t ≤
      uniformIntervalDensity ((1 - t) * x + t * y) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  unfold uniformIntervalDensity
  split_ifs with hx hy hxy hxy
  · rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
  · exfalso
    apply hxy
    calc |((1 - t) * x + t * y)|
        ≤ |(1 - t) * x| + |t * y| := abs_add_le _ _
      _ = (1 - t) * |x| + t * |y| := by
          rw [abs_mul, abs_mul, abs_of_pos h1t, abs_of_pos ht0]
      _ ≤ (1 - t) * Real.sqrt 3 + t * Real.sqrt 3 := by
          gcongr
      _ = Real.sqrt 3 := by ring
  · rw [Real.zero_rpow ht0.ne', mul_zero]; positivity
  · rw [Real.zero_rpow ht0.ne', mul_zero]
  · rw [Real.zero_rpow h1t.ne', zero_mul]; positivity
  · rw [Real.zero_rpow h1t.ne', zero_mul]
  · rw [Real.zero_rpow h1t.ne', zero_mul]; positivity
  · rw [Real.zero_rpow h1t.ne', zero_mul]

/-- The integral of `uniformIntervalDensity` over `ℝ` equals `1`. -/
theorem integral_uniformIntervalDensity : ∫ t : ℝ, uniformIntervalDensity t = 1 := by
  have hR : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have heq : uniformIntervalDensity =
      (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => 1 / (2 * Real.sqrt 3)) := by
    ext t
    simp [uniformIntervalDensity, Set.indicator, abs_le]
  rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by linarith)]
  field_simp [hR.ne']
  ring

/-- `uniformIntervalDensity` is integrable on `ℝ`. -/
theorem integrable_uniformIntervalDensity : Integrable uniformIntervalDensity volume := by
  have heq : uniformIntervalDensity =
      (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => 1 / (2 * Real.sqrt 3)) := by
    ext t
    simp [uniformIntervalDensity, Set.indicator, abs_le]
  rw [heq]
  exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

/-- Concrete non-vacuous witness: `uniformIntervalDensity` has mean 0, variance 1,
fourth moment `9/5`, peak `1/(2√3)`, and entropy `(1/2) log 12`. -/
theorem uniformIntervalDensity_moments :
    (∫ t : ℝ, t * uniformIntervalDensity t) = 0 ∧
    (∫ t : ℝ, t ^ 2 * uniformIntervalDensity t) = 1 ∧
    (∫ t : ℝ, t ^ 4 * uniformIntervalDensity t) = 9 / 5 := by
  have hR : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hR2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR3 : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ, hR2]
  have hR5 : (Real.sqrt 3) ^ 5 = 9 * Real.sqrt 3 := by
    calc (Real.sqrt 3) ^ 5 = ((Real.sqrt 3) ^ 2) ^ 2 * Real.sqrt 3 := by ring
      _ = 9 * Real.sqrt 3 := by rw [hR2]; norm_num
  have hrew : ∀ (p : ℕ), (∫ t : ℝ, t ^ p * uniformIntervalDensity t) =
      (∫ t in (-Real.sqrt 3)..(Real.sqrt 3), t ^ p) / (2 * Real.sqrt 3) := by
    intro p
    have heq : (fun t : ℝ => t ^ p * uniformIntervalDensity t) =
        (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator
          (fun t => t ^ p * (1 / (2 * Real.sqrt 3))) := by
      ext t; simp [uniformIntervalDensity, Set.indicator, abs_le]
    rw [heq, integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -Real.sqrt 3 ≤ Real.sqrt 3),
      intervalIntegral.integral_mul_const]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hrew 1
    simp only [pow_one] at h1
    rw [h1, integral_id]
    ring
  · rw [hrew 2, integral_pow]
    have hneg : (-Real.sqrt 3) ^ 3 = -(Real.sqrt 3) ^ 3 := by ring
    rw [hneg, hR3]
    field_simp [hR.ne']
    ring
  · rw [hrew 4, integral_pow]
    have hneg : (-Real.sqrt 3) ^ 5 = -(Real.sqrt 3) ^ 5 := by ring
    rw [hneg, hR5]
    field_simp [hR.ne']
    ring

/-- Concrete non-vacuous witness: `uniformCubeDensity 1` is an `EvenIsotropicLogConcave`
density on `Vec 1` with `avgFourthGap = 0` and `diffEntropy = (1/2) log 12`. -/
theorem uniformCubeDensity_one_witness :
    EvenIsotropicLogConcave (uniformCubeDensity 1) ∧
    avgFourthGap (uniformCubeDensity 1) = 0 ∧
    diffEntropy (uniformCubeDensity 1) = (1 / 2) * Real.log 12 := by
  have hR : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hf_eq : ∀ x : Vec 1, uniformCubeDensity 1 x = uniformIntervalDensity (x 0) := by
    intro x; simp [uniformCubeDensity]
  have hint_eq : ∀ (g : ℝ → ℝ),
      (∫ x : Vec 1, g (x 0)) = ∫ t : ℝ, g t := by
    intro g
    exact hmp.integral_comp' (g := g)
  have hmom := uniformIntervalDensity_moments
  refine ⟨⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro x; rw [hf_eq]; exact uniformIntervalDensity_nonneg _
  · have : uniformCubeDensity 1 = fun x => uniformIntervalDensity (x 0) := funext hf_eq
    rw [this]
    exact hmp.integrable_comp_of_integrable integrable_uniformIntervalDensity
  · simp_rw [hf_eq, hint_eq]
    exact integral_uniformIntervalDensity
  · intro x y t ht0 ht1
    simp only [hf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact uniformIntervalDensity_logConcave (x 0) (y 0) t ht0 ht1
  · intro i; fin_cases i
    simpa [hf_eq] using (hint_eq (fun t => t * uniformIntervalDensity t)).trans hmom.1
  · intro i j; fin_cases i; fin_cases j
    simp only [↓reduceIte]
    have hsq : (fun x : Vec 1 => x ⟨0, Nat.zero_lt_one⟩ * x ⟨0, Nat.zero_lt_one⟩ *
        uniformCubeDensity 1 x) =
        fun x : Vec 1 => (x 0) ^ 2 * uniformIntervalDensity (x 0) :=
      funext fun x => by rw [hf_eq]; change x 0 * x 0 * _ = _; ring
    rw [hsq]
    exact (hint_eq (fun t => t ^ 2 * uniformIntervalDensity t)).trans hmom.2.1
  · intro x; rw [hf_eq, hf_eq]; exact uniformIntervalDensity_even _
  · unfold avgFourthGap fourthGap
    simp only [Nat.cast_one, div_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hf_eq]
    rw [hint_eq (fun t => t ^ 4 * uniformIntervalDensity t), hmom.2.2, sub_self, mul_zero]
  · unfold diffEntropy
    have hfun : (fun x : Vec 1 => uniformCubeDensity 1 x * Real.log (uniformCubeDensity 1 x)) =
        fun x : Vec 1 => uniformIntervalDensity (x 0) * Real.log (uniformIntervalDensity (x 0)) :=
      funext fun x => by rw [hf_eq]
    rw [hfun, hint_eq (fun t => uniformIntervalDensity t * Real.log (uniformIntervalDensity t))]
    have heq : (fun t : ℝ => uniformIntervalDensity t * Real.log (uniformIntervalDensity t)) =
        (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator
          (fun _ => (1 / (2 * Real.sqrt 3)) * Real.log (1 / (2 * Real.sqrt 3))) := by
      ext t
      unfold uniformIntervalDensity
      split_ifs with h
      · rw [Set.indicator_of_mem (by rwa [Set.mem_Icc, ← abs_le])]
      · rw [Set.indicator_of_notMem (by rwa [Set.mem_Icc, ← abs_le]), zero_mul]
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith)]
    have hmul : (Real.sqrt 3 - -Real.sqrt 3) * (1 / (2 * Real.sqrt 3)) = 1 := by
      field_simp [hR.ne']; ring
    rw [← mul_assoc, hmul, one_mul, one_div, Real.log_inv, neg_neg]
    have h12 : (12 : ℝ) = (2 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h12, Real.log_pow]
    push_cast; ring

end EntropyNearCube
