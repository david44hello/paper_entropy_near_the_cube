-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Defs
public import EntropyNearCube.Proofs.Common
public import EntropyNearCube.Proofs.ScalarMarginal

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace EntropyNearCube.Proofs

/-! ### Every log-concave probability density is pointwise bounded -/

private lemma logConcaveDensity_bounded {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : Vec n, f x ≤ M := by
  -- Find δ > 0 with volume {x | δ ≤ f x} > 0
  have hpos_set : 0 < volume {x : Vec n | 0 < f x} := by
    by_contra h
    have h0 : volume {x : Vec n | 0 < f x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
    have hae : f =ᵐ[volume] 0 := by
      filter_upwards [ae_iff.mpr (show volume {x : Vec n | ¬ f x = 0} = 0 by
        have hsub : {x : Vec n | ¬ f x = 0} ⊆ {x : Vec n | 0 < f x} := fun x hx =>
          lt_of_le_of_ne (hf.nonneg x) (Ne.symm hx)
        exact measure_mono_null hsub h0)] with x hx
      exact hx
    have hint0 : (∫ x : Vec n, f x) = 0 := by
      rw [integral_congr_ae hae]; simp
    linarith [hf.mass]
  have hunion : {x : Vec n | 0 < f x} = ⋃ k : ℕ, {x : Vec n | (1 : ℝ) / ((k : ℝ) + 1) ≤ f x} := by
    ext x; simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hx
      rcases exists_nat_one_div_lt hx with ⟨k, hk⟩
      exact ⟨k, hk.le⟩
    · rintro ⟨k, hk⟩
      exact lt_of_lt_of_le (by positivity) hk
  have hex_k : ∃ k : ℕ, 0 < volume {x : Vec n | (1 : ℝ) / ((k : ℝ) + 1) ≤ f x} := by
    by_contra h
    push_neg at h
    have h0 : volume {x : Vec n | 0 < f x} = 0 := by
      rw [hunion]
      exact measure_iUnion_null fun k => nonpos_iff_eq_zero.mp (h k)
    exact hpos_set.ne' h0
  rcases hex_k with ⟨k, hk_pos⟩
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let f' := hf.integrable.aestronglyMeasurable.mk f
  have hf'_meas : Measurable f' := hf.integrable.aestronglyMeasurable.measurable_mk
  have hf'_ae : f =ᵐ[volume] f' := hf.integrable.aestronglyMeasurable.ae_eq_mk
  let S : Set (Vec n) := {x : Vec n | δ ≤ f' x}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const hf'_meas
  have hS_ae_eq : (S : Set (Vec n)) =ᵐ[volume] {x : Vec n | δ ≤ f x} := by
    filter_upwards [hf'_ae] with x hx
    exact show (δ ≤ f' x) ↔ (δ ≤ f x) by rw [hx]
  have hS_pos : 0 < volume S := by
    rwa [measure_congr hS_ae_eq]
  have hS_fin : volume S ≠ ⊤ := by
    have hle : ENNReal.ofReal δ * volume S ≤ ∫⁻ x, ENNReal.ofReal (f x) := by
      calc ENNReal.ofReal δ * volume S
          = ∫⁻ _ in S, ENNReal.ofReal δ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in S, ENNReal.ofReal (f x) := by
            refine setLIntegral_mono_ae' hS_meas ?_
            filter_upwards [hf'_ae] with x hx hxS
            exact ENNReal.ofReal_le_ofReal (hx ▸ hxS)
        _ ≤ ∫⁻ x, ENNReal.ofReal (f x) := setLIntegral_le_lintegral S _
    have hlint_eq : (∫⁻ x, ENNReal.ofReal (f x)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
        hf.mass, ENNReal.ofReal_one]
    rw [hlint_eq] at hle
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ_pos).ne'] at hle
    exact ENNReal.top_ne_one (top_unique hle).symm
  have hvol_pos : 0 < (volume S).toReal := ENNReal.toReal_pos hS_pos.ne' hS_fin
  let M : ℝ := ((2 : ℝ) ^ n / (Real.sqrt δ * (volume S).toReal)) ^ 2
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun y => ?_⟩
  -- For any y, compare ∫_S f((1/2)•x + (1/2)•y) dx with 2^n ∫ f = 2^n
  let g : Vec n → ℝ := fun x => f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
  have hg_int : Integrable g volume := by
    have h1 : Integrable (fun z : Vec n => f (z + (1 / 2 : ℝ) • y)) volume :=
      hf.integrable.comp_add_right _
    have h2 : Integrable (fun x : Vec n => f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) volume := by
      have hscale := h1.comp_smul (show (1 / 2 : ℝ) ≠ 0 by norm_num)
      exact hscale
    exact h2
  have hg_val : (∫ x : Vec n, g x) = (2 : ℝ) ^ n := by
    have h1 : (∫ x : Vec n, f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) =
        |(1 / 2 : ℝ) ^ n|⁻¹ * ∫ z : Vec n, f (z + (1 / 2 : ℝ) • y) := by
      have h := Measure.integral_comp_smul (μ := (volume : Measure (Vec n)))
        (fun z => f (z + (1 / 2 : ℝ) • y)) (1 / 2 : ℝ)
      simpa [Module.finrank_pi, Fintype.card_fin, abs_pow, smul_eq_mul] using h
    have h2 : (∫ z : Vec n, f (z + (1 / 2 : ℝ) • y)) = 1 := by
      rw [integral_add_right_eq_self f ((1 / 2 : ℝ) • y), hf.mass]
    rw [show (∫ x : Vec n, g x) = ∫ x : Vec n, f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) from rfl,
      h1, h2, mul_one, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ n)]
    rw [one_div, inv_pow, inv_inv]
  have hlower : Real.sqrt δ * Real.sqrt (f y) * (volume S).toReal ≤ ∫ x : Vec n, g x := by
    have hconst_int : IntegrableOn (fun _ : Vec n => Real.sqrt δ * Real.sqrt (f y)) S volume :=
      integrableOn_const (hs := hS_fin)
    have hmono : (∫ _ in S, Real.sqrt δ * Real.sqrt (f y)) ≤ ∫ x in S, g x := by
      refine setIntegral_mono_on_ae hconst_int hg_int.integrableOn hS_meas ?_
      filter_upwards [hf'_ae] with x hx hxS
      have hx' : δ ≤ f x := hx ▸ hxS
      have hlc := hf.logConcave x y (1 / 2) (by norm_num) (by norm_num)
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hlc
      exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx') (Real.sqrt_nonneg _)).trans hlc
    have hle_all : (∫ x in S, g x) ≤ ∫ x : Vec n, g x :=
      setIntegral_le_integral hg_int (ae_of_all _ fun x => hf.nonneg _)
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono
    linarith
  rw [hg_val] at hlower
  have hsqrt_le : Real.sqrt (f y) ≤ (2 : ℝ) ^ n / (Real.sqrt δ * (volume S).toReal) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg (f y)) hsqrt_le
  rw [Real.mul_self_sqrt (hf.nonneg y), ← sq] at hsq
  exact hsq

/-- Gibbs / relative entropy upper bound against an unnormalized exponential potential `exp(-V)`:
if `∫ exp(-V) = Z^n` and `∫ V * f ≤ n * c`, then `diffEntropy f / n ≤ log Z + c`. -/
theorem entropy_upper_from_potential {n : ℕ} (hn : 1 ≤ n) {f : Vec n → ℝ}
    (hf : LogConcaveDensity f) (V : Vec n → ℝ) {Z c : ℝ}
    (hZ : 0 < Z) (hV_meas : Measurable V)
    (hZ_eq : (∫ x : Vec n, Real.exp (-V x)) = Z ^ n)
    (hVf_int : Integrable (fun x => V x * f x) volume)
    (hVf_le : (∫ x, V x * f x) ≤ (n : ℝ) * c) :
    diffEntropy f / (n : ℝ) ≤ Real.log Z + c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hZn_pos : 0 < Z ^ n := pow_pos hZ n
  have hexp_int : Integrable (fun x : Vec n => Real.exp (-V x)) volume := by
    by_contra hnot
    have h0 : (∫ x : Vec n, Real.exp (-V x)) = 0 := integral_undef hnot
    linarith
  let g : Vec n → ℝ := fun x => Real.exp (-V x) / Z ^ n
  have hg_pos : ∀ x, 0 < g x := fun x => div_pos (Real.exp_pos _) hZn_pos
  have hg_int : Integrable g volume := hexp_int.div_const (Z ^ n)
  have hg_mass : (∫ x : Vec n, g x) = 1 := by
    unfold g; rw [integral_div, hZ_eq, div_self hZn_pos.ne']
  -- Pointwise Gibbs inequality: `-f x * log (f x) ≤ V x * f x + (n * log Z) * f x + g x - f x`
  have hpt : ∀ x : Vec n,
      -(f x * Real.log (f x)) ≤ V x * f x + ((n : ℝ) * Real.log Z) * f x + g x - f x := by
    intro x
    by_cases hfx : f x = 0
    · simp [hfx, (hg_pos x).le]
    · have hfx_pos : 0 < f x := lt_of_le_of_ne (hf.nonneg x) (Ne.symm hfx)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hg_pos x) hfx_pos)
      have hmul : f x * Real.log (g x / f x) ≤ g x - f x := by
        have := mul_le_mul_of_nonneg_left hlog hfx_pos.le
        have hrhs : f x * (g x / f x - 1) = g x - f x := by field_simp [hfx_pos.ne']
        linarith
      have hlg : Real.log (g x) = -V x - (n : ℝ) * Real.log Z := by
        unfold g
        rw [Real.log_div (Real.exp_pos _).ne' hZn_pos.ne', Real.log_exp, Real.log_pow]
      rw [Real.log_div (hg_pos x).ne' hfx_pos.ne', hlg] at hmul
      linarith
  -- Integrability of `f x * log (f x)` using boundedness of `f` + `hpt`
  rcases logConcaveDensity_bounded hf with ⟨M, hM_pos, hM_bd⟩
  have hflog_int : Integrable (fun x : Vec n => f x * Real.log (f x)) volume := by
    let B : Vec n → ℝ := fun x =>
      max (Real.log M) 0 * f x + |V x * f x| + |(n : ℝ) * Real.log Z| * f x + g x
    have hB_int : Integrable B volume :=
      (((hf.integrable.const_mul _).add hVf_int.abs).add (hf.integrable.const_mul _)).add hg_int
    refine hB_int.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (hf.integrable.aestronglyMeasurable).mul
        (Real.measurable_log.comp_aemeasurable
          hf.integrable.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_le]
      have hfx_nn := hf.nonneg x
      have hub : f x * Real.log (f x) ≤ max (Real.log M) 0 * f x := by
        by_cases hfx : f x = 0
        · simp [hfx]
        · have hfx_pos : 0 < f x := lt_of_le_of_ne hfx_nn (Ne.symm hfx)
          have hl : Real.log (f x) ≤ max (Real.log M) 0 :=
            (Real.log_le_log hfx_pos (hM_bd x)).trans (le_max_left _ _)
          nlinarith
      have hlb : -(f x * Real.log (f x)) ≤ |V x * f x| + |(n : ℝ) * Real.log Z| * f x + g x := by
        have h1 := hpt x
        have h2 : V x * f x ≤ |V x * f x| := le_abs_self _
        have h3 : (n : ℝ) * Real.log Z * f x ≤ |(n : ℝ) * Real.log Z| * f x :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hfx_nn
        linarith
      have hnn1 : 0 ≤ max (Real.log M) 0 * f x := mul_nonneg (le_max_right _ _) hfx_nn
      have hnn2 : 0 ≤ |V x * f x| := abs_nonneg _
      have hnn3 : 0 ≤ |(n : ℝ) * Real.log Z| * f x := mul_nonneg (abs_nonneg _) hfx_nn
      have hnn4 : 0 ≤ g x := (hg_pos x).le
      constructor <;> dsimp only [B] <;> linarith
  -- Integrate `hpt`
  have hrhs_int : Integrable (fun x : Vec n =>
      V x * f x + ((n : ℝ) * Real.log Z) * f x + g x - f x) volume :=
    ((hVf_int.add (hf.integrable.const_mul _)).add hg_int).sub hf.integrable
  have hint_le : (∫ x : Vec n, -(f x * Real.log (f x))) ≤
      ∫ x : Vec n, (V x * f x + ((n : ℝ) * Real.log Z) * f x + g x - f x) :=
    integral_mono hflog_int.neg hrhs_int hpt
  rw [integral_neg] at hint_le
  let c1 : ℝ := (n : ℝ) * Real.log Z
  have hsub := integral_sub ((hVf_int.add (hf.integrable.const_mul c1)).add hg_int) hf.integrable
  have hadd1 := integral_add (hVf_int.add (hf.integrable.const_mul c1)) hg_int
  have hadd2 := integral_add hVf_int (hf.integrable.const_mul c1)
  dsimp only [Pi.add_apply, Pi.sub_apply] at hsub hadd1 hadd2
  rw [hsub, hadd1, hadd2, integral_const_mul, hf.mass, hg_mass, mul_one] at hint_le
  unfold diffEntropy
  rw [div_le_iff₀ hn_pos]
  linarith

/-! ### 1D exponential partition function integrals for linear and quadratic outer potentials -/

private lemma integral_exp_neg_linear_outer {lam : ℝ} (hlam : 0 < lam) :
    (∫ t : ℝ, Real.exp (-(lam * max (|t| - Real.sqrt 3) 0))) =
      2 * Real.sqrt 3 + 2 / lam := by
  have hR : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have heven : ∀ t : ℝ, Real.exp (-(lam * max (|-t| - Real.sqrt 3) 0)) =
      Real.exp (-(lam * max (|t| - Real.sqrt 3) 0)) := fun t => by rw [abs_neg]
  have hIoc : IntegrableOn (fun t : ℝ => Real.exp (-(lam * max (|t| - Real.sqrt 3) 0)))
      (Ioc 0 (Real.sqrt 3)) volume := by
    have hEq : EqOn (fun t : ℝ => Real.exp (-(lam * max (|t| - Real.sqrt 3) 0)))
        (fun _ => (1 : ℝ)) (Ioc 0 (Real.sqrt 3)) := by
      intro t ht; dsimp only
      rw [abs_of_nonneg ht.1.le, max_eq_right (by linarith [ht.2]), mul_zero, neg_zero, Real.exp_zero]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun hEq.symm measurableSet_Ioc
  have hIoiR_shift : IntegrableOn (fun u : ℝ => Real.exp (-(lam * u))) (Ioi 0) volume := by
    have h := integrableOn_exp_mul_Ioi (show -lam < 0 by linarith) 0
    simpa [neg_mul] using h
  have hIoiR : IntegrableOn (fun t : ℝ => Real.exp (-(lam * max (|t| - Real.sqrt 3) 0)))
      (Ioi (Real.sqrt 3)) volume := by
    have hmp := (measurePreserving_add_right volume (Real.sqrt 3)).integrableOn_comp_preimage
      (MeasurableEquiv.addRight (Real.sqrt 3)).measurableEmbedding
      (s := Ioi (Real.sqrt 3)) (f := fun t : ℝ => Real.exp (-(lam * max (|t| - Real.sqrt 3) 0)))
    have hpre : ((fun u : ℝ => u + Real.sqrt 3) ⁻¹' Ioi (Real.sqrt 3)) = Ioi (0 : ℝ) := by
      ext u; simp
    rw [hpre] at hmp
    refine hmp.mp (hIoiR_shift.congr_fun (fun u hu => ?_) measurableSet_Ioi)
    dsimp only [Function.comp_apply]
    have hu0 : 0 < u := mem_Ioi.mp hu
    rw [abs_of_nonneg (by linarith), add_sub_cancel_right, max_eq_left hu0.le]
  have hIoi0 : IntegrableOn (fun t : ℝ => Real.exp (-(lam * max (|t| - Real.sqrt 3) 0)))
      (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hR.le]
    exact hIoc.union hIoiR
  have hIio0 : IntegrableOn (fun t : ℝ => Real.exp (-(lam * max (|t| - Real.sqrt 3) 0)))
      (Iio 0) volume := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (s := Iio 0) (f := fun t : ℝ => Real.exp (-(lam * max (|t| - Real.sqrt 3) 0)))
    have hpre : (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext y; simp
    rw [hpre] at hmp
    exact hmp.mp (hIoi0.congr_fun (fun y _ => (heven y).symm) measurableSet_Ioi)
  have hint_all : Integrable (fun t : ℝ => Real.exp (-(lam * max (|t| - Real.sqrt 3) 0))) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (hIio0.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi0
  have h2 : (∫ t : ℝ, Real.exp (-(lam * max (|t| - Real.sqrt 3) 0))) =
      2 * ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * max (|t| - Real.sqrt 3) 0)) := by
    rw [← integral_add_compl measurableSet_Iic hint_all, compl_Iic, integral_Iic_eq_integral_Iio]
    have hneg : (∫ t in Iio (0 : ℝ), Real.exp (-(lam * max (|t| - Real.sqrt 3) 0))) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * max (|t| - Real.sqrt 3) 0)) := by
      have h := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun t : ℝ => Real.exp (-(lam * max (|t| - Real.sqrt 3) 0))) (Iio 0)
      have hpre : (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext y; simp
      rw [hpre] at h; rw [← h]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ => heven y
    rw [hneg]; ring
  rw [h2, ← Ioc_union_Ioi_eq_Ioi hR.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc hIoiR]
  have hA : (∫ t in Ioc (0 : ℝ) (Real.sqrt 3), Real.exp (-(lam * max (|t| - Real.sqrt 3) 0))) =
      Real.sqrt 3 := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      rw [abs_of_nonneg ht.1.le, max_eq_right (by linarith [ht.2]), mul_zero, neg_zero, Real.exp_zero],
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hR.le]
    ring
  have hB : (∫ t in Ioi (Real.sqrt 3), Real.exp (-(lam * max (|t| - Real.sqrt 3) 0))) = 1 / lam := by
    have hshift := (measurePreserving_add_right volume (Real.sqrt 3)).setIntegral_preimage_emb
      (MeasurableEquiv.addRight (Real.sqrt 3)).measurableEmbedding
      (fun t : ℝ => Real.exp (-(lam * max (|t| - Real.sqrt 3) 0))) (Ioi (Real.sqrt 3))
    have hpre : ((fun u : ℝ => u + Real.sqrt 3) ⁻¹' Ioi (Real.sqrt 3)) = Ioi (0 : ℝ) := by
      ext u; simp
    rw [hpre] at hshift
    rw [← hshift, setIntegral_congr_fun measurableSet_Ioi fun u hu => by
      have hu0 : 0 < u := mem_Ioi.mp hu
      rw [abs_of_nonneg (by linarith), add_sub_cancel_right, max_eq_left hu0.le]]
    have hval := integral_exp_mul_Ioi (show -lam < 0 by linarith) 0
    simp only [mul_zero, Real.exp_zero, neg_neg] at hval
    convert hval using 1
    · exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [neg_mul]
    · ring
  rw [hA, hB]; ring

private lemma integral_exp_neg_quad_outer {lam : ℝ} (hlam : 0 < lam) :
    (∫ t : ℝ, Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2))) =
      2 * Real.sqrt 3 + Real.sqrt (Real.pi / lam) := by
  have hR : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have heven : ∀ t : ℝ, Real.exp (-(lam * (max (|-t| - Real.sqrt 3) 0) ^ 2)) =
      Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2)) := fun t => by rw [abs_neg]
  have hIoc : IntegrableOn (fun t : ℝ => Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2)))
      (Ioc 0 (Real.sqrt 3)) volume := by
    have hEq : EqOn (fun t : ℝ => Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2)))
        (fun _ => (1 : ℝ)) (Ioc 0 (Real.sqrt 3)) := by
      intro t ht; dsimp only
      rw [abs_of_nonneg ht.1.le, max_eq_right (by linarith [ht.2])]
      simp
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun hEq.symm measurableSet_Ioc
  have hgauss_int : Integrable (fun u : ℝ => Real.exp (-lam * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq hlam
  have hIoiR_shift : IntegrableOn (fun u : ℝ => Real.exp (-(lam * u ^ 2))) (Ioi 0) volume := by
    simpa [neg_mul] using hgauss_int.integrableOn (s := Ioi 0)
  have hIoiR : IntegrableOn (fun t : ℝ => Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2)))
      (Ioi (Real.sqrt 3)) volume := by
    have hmp := (measurePreserving_add_right volume (Real.sqrt 3)).integrableOn_comp_preimage
      (MeasurableEquiv.addRight (Real.sqrt 3)).measurableEmbedding
      (s := Ioi (Real.sqrt 3)) (f := fun t : ℝ => Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2)))
    have hpre : ((fun u : ℝ => u + Real.sqrt 3) ⁻¹' Ioi (Real.sqrt 3)) = Ioi (0 : ℝ) := by
      ext u; simp
    rw [hpre] at hmp
    refine hmp.mp (hIoiR_shift.congr_fun (fun u hu => ?_) measurableSet_Ioi)
    dsimp only [Function.comp_apply]
    have hu0 : 0 < u := mem_Ioi.mp hu
    rw [abs_of_nonneg (by linarith), add_sub_cancel_right, max_eq_left hu0.le]
  have hIoi0 : IntegrableOn (fun t : ℝ => Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2)))
      (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hR.le]
    exact hIoc.union hIoiR
  have hIio0 : IntegrableOn (fun t : ℝ => Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2)))
      (Iio 0) volume := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (s := Iio 0) (f := fun t : ℝ => Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2)))
    have hpre : (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext y; simp
    rw [hpre] at hmp
    exact hmp.mp (hIoi0.congr_fun (fun y _ => (heven y).symm) measurableSet_Ioi)
  have hint_all : Integrable (fun t : ℝ => Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2))) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (hIio0.congr_set_ae Iio_ae_eq_Iic.symm).union hIoi0
  have h2 : (∫ t : ℝ, Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2))) =
      2 * ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2)) := by
    rw [← integral_add_compl measurableSet_Iic hint_all, compl_Iic, integral_Iic_eq_integral_Iio]
    have hneg : (∫ t in Iio (0 : ℝ), Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2))) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2)) := by
      have h := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun t : ℝ => Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2))) (Iio 0)
      have hpre : (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext y; simp
      rw [hpre] at h; rw [← h]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ => heven y
    rw [hneg]; ring
  rw [h2, ← Ioc_union_Ioi_eq_Ioi hR.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc hIoiR]
  have hA : (∫ t in Ioc (0 : ℝ) (Real.sqrt 3), Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2))) =
      Real.sqrt 3 := by
    have hcongr : (∫ t in Ioc (0 : ℝ) (Real.sqrt 3),
        Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2))) =
        ∫ _t in Ioc (0 : ℝ) (Real.sqrt 3), (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        rw [abs_of_nonneg ht.1.le, max_eq_right (by linarith [ht.2])]; simp
    rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hR.le]
    ring
  have hB : (∫ t in Ioi (Real.sqrt 3), Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2))) =
      Real.sqrt (Real.pi / lam) / 2 := by
    have hshift := (measurePreserving_add_right volume (Real.sqrt 3)).setIntegral_preimage_emb
      (MeasurableEquiv.addRight (Real.sqrt 3)).measurableEmbedding
      (fun t : ℝ => Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2))) (Ioi (Real.sqrt 3))
    have hpre : ((fun u : ℝ => u + Real.sqrt 3) ⁻¹' Ioi (Real.sqrt 3)) = Ioi (0 : ℝ) := by
      ext u; simp
    rw [hpre] at hshift
    rw [← hshift, setIntegral_congr_fun measurableSet_Ioi fun u hu => by
      have hu0 : 0 < u := mem_Ioi.mp hu
      rw [abs_of_nonneg (by linarith), add_sub_cancel_right, max_eq_left hu0.le]]
    have hfull : (∫ u : ℝ, Real.exp (-lam * u ^ 2)) = Real.sqrt (Real.pi / lam) :=
      integral_gaussian lam
    have hsym : (∫ u : ℝ, Real.exp (-lam * u ^ 2)) =
        2 * ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u ^ 2) := by
      rw [← integral_add_compl measurableSet_Iic hgauss_int, compl_Iic, integral_Iic_eq_integral_Iio]
      have hneg : (∫ u in Iio (0 : ℝ), Real.exp (-lam * u ^ 2)) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u ^ 2) := by
        have h := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun u : ℝ => Real.exp (-lam * u ^ 2)) (Iio 0)
        have hpre' : (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext y; simp
        rw [hpre'] at h; rw [← h]
        exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring_nf
      rw [hneg]; ring
    have heq : (∫ u in Ioi (0 : ℝ), Real.exp (-(lam * u ^ 2))) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-lam * u ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [neg_mul]
    rw [heq]; linarith
  rw [hA, hB]; ring

/-! ### Coordinate marginal integral identity on `Vec n` -/

private lemma integral_coord_mul_eq_marginal {n : ℕ} {f : Vec n → ℝ}
    (_hf : LogConcaveDensity f) (i : Fin n) {g : ℝ → ℝ}
    (hg : Integrable (fun x : Vec n => g (x i) * f x) volume) :
    (∫ x : Vec n, g (x i) * f x) = ∫ t : ℝ, g t * marginalDensity f i t := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun j => j = i))
      volume volume := by
    convert volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun j => j = i)
  have hmp1 : MeasurePreserving
      (MeasurableEquiv.piUnique (fun _ : {j : Fin n // j = i} => ℝ)) volume volume :=
    volume_preserving_piUnique (fun _ : {j : Fin n // j = i} => ℝ)
  let eqv : Vec n ≃ᵐ ℝ × ({j : Fin n // j ≠ i} → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun j => j = i)).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piUnique (fun _ : {j : Fin n // j = i} => ℝ))
        (MeasurableEquiv.refl _))
  have hmp_eqv : MeasurePreserving eqv volume volume :=
    (hmp1.prod (MeasurePreserving.id volume)).comp hmp
  have hsymm_eq : ∀ (p : ℝ × ({j : Fin n // j ≠ i} → ℝ)),
      eqv.symm p = insertCoord i p.1 p.2 := by
    intro ⟨t, y⟩
    ext j
    change (Equiv.piEquivPiSubtypeProd (fun j => j = i) (fun _ : Fin n => ℝ)).symm
      (fun _ => t, y) j = insertCoord i t y j
    by_cases hji : j = i
    · subst hji; simp [Equiv.piEquivPiSubtypeProd, insertCoord]
    · simp [Equiv.piEquivPiSubtypeProd, insertCoord, hji]
  have hint_prod : Integrable (fun p : ℝ × ({j : Fin n // j ≠ i} → ℝ) =>
      g p.1 * f (insertCoord i p.1 p.2)) volume := by
    have h1 := (hmp_eqv.symm.integrable_comp_of_integrable hg)
    refine h1.congr (ae_of_all _ fun p => ?_)
    have hpi : eqv.symm p i = p.1 := by rw [hsymm_eq]; simp [insertCoord]
    simp only [Function.comp_apply, hpi, hsymm_eq]
  calc (∫ x : Vec n, g (x i) * f x)
      = ∫ p : ℝ × ({j : Fin n // j ≠ i} → ℝ), g (eqv.symm p i) * f (eqv.symm p)
          ∂volume :=
        (hmp_eqv.symm.integral_comp' (g := fun x => g (x i) * f x)).symm
    _ = ∫ p : ℝ × ({j : Fin n // j ≠ i} → ℝ), g p.1 * f (insertCoord i p.1 p.2)
          ∂volume := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        dsimp only
        rw [hsymm_eq]; simp [insertCoord]
    _ = ∫ t : ℝ, ∫ y : {j : Fin n // j ≠ i} → ℝ, g t * f (insertCoord i t y) := by
        simpa [Measure.volume_eq_prod] using integral_prod _ hint_prod
    _ = ∫ t : ℝ, g t * marginalDensity f i t := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        rw [integral_const_mul]; rfl

/-! ### Main Section 7 upper bounds (`theorem_1_1_upper_proof`) -/

/-- **Section 7 (Upper bounds of Theorem 1.1):**
For every even isotropic log-concave density `f` on `ℝⁿ` (`n ≥ 1`),
`0 ≤ avgFourthGap f`, `0 ≤ avgZeroDeficit f`,
`diffEntropy f / n - (1/2) log 12 ≤ C q^{1/3}`,
`diffEntropy f / n - (1/2) log 12 ≤ C √η`, and
`diffEntropy f / n - (1/2) log 12 ≤ C √ε`. -/
theorem theorem_1_1_upper_proof :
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
  rcases lemma_3_1 with ⟨C31, hC31_pos, h31⟩
  let C : ℝ := max 2 (2 * Real.sqrt C31)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hn f hf => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hR : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlog12 : Real.log (2 * Real.sqrt 3) = (1 / 2 : ℝ) * Real.log 12 := by
    have h12 : (12 : ℝ) = (2 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h12, Real.log_pow]; push_cast; ring
  -- Per-coordinate properties from `ScalarMarginal`
  have hmarg_sc : ∀ i : Fin n, ScalarLogConcave (marginalDensity f i) :=
    fun i => (marginalDensity_scalarLogConcave hf.toIsotropicLogConcave i).1
  have hmarg_4 : ∀ i : Fin n,
      (∫ z : ℝ, z ^ 4 * marginalDensity f i z) = ∫ x : Vec n, (x i) ^ 4 * f x :=
    fun i => (marginalDensity_scalarLogConcave hf.toIsotropicLogConcave i).2
  have hmarg_ev : ∀ i : Fin n,
      (∀ t, marginalDensity f i (-t) = marginalDensity f i t) ∧
      0 < marginalDensity f i 0 ∧
      densitySup (marginalDensity f i) = marginalDensity f i 0 :=
    fun i => marginalDensity_even_peak hf i
  have hdef_eq : ∀ i : Fin n,
      scalarDeficit (marginalDensity f i) = 1 - 1 / (12 * (marginalDensity f i 0) ^ 2) := by
    intro i; unfold scalarDeficit; rw [(hmarg_ev i).2.2]
  have h4_coord : ∀ i : Fin n,
      0 ≤ fourthGap f i ∧ scalarDeficit (marginalDensity f i) ≤ C31 * fourthGap f i := by
    intro i
    have h := h31 (marginalDensity f i) (hmarg_sc i) (hmarg_ev i).1
    unfold fourthGap; rwa [← hmarg_4 i]
  have h0_coord : ∀ i : Fin n,
      0 ≤ 1 - 1 / (12 * (marginalDensity f i 0) ^ 2) ∧
      2 * Real.sqrt 3 * (∫ z : ℝ, max (|z| - Real.sqrt 3) 0 * marginalDensity f i z) ≤
        1 - 1 / (12 * (marginalDensity f i 0) ^ 2) := by
    intro i
    have h := scalar_deficit_identity (hmarg_sc i)
    rw [hdef_eq i] at h
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  -- 1. `0 ≤ avgFourthGap f`
  have h4_nn : 0 ≤ avgFourthGap f :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (h4_coord i).1)
  -- 2. `0 ≤ avgZeroDeficit f`
  have h0_nn : 0 ≤ avgZeroDeficit f :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (h0_coord i).1)
  -- Integrability of `(x i)^2 * f x` for each `i`
  have hx2_int : ∀ i : Fin n, Integrable (fun x : Vec n => (x i) ^ 2 * f x) volume := by
    intro i
    by_contra hnot
    have h0 : (∫ x : Vec n, (x i) ^ 2 * f x) = 0 := integral_undef hnot
    have h1 := hf.cov_eq_id i i
    simp only [↓reduceIte] at h1
    have heq : (fun x : Vec n => x i * x i * f x) = fun x => (x i) ^ 2 * f x :=
      funext fun x => by ring
    rw [heq] at h1
    linarith
  -- Integrability of `max (|x i| - √3) 0 * f x` and `(max (|x i| - √3) 0)^2 * f x`
  have hlin_int : ∀ i : Fin n,
      Integrable (fun x : Vec n => max (|x i| - Real.sqrt 3) 0 * f x) volume := by
    intro i
    refine ((hx2_int i).add hf.integrable).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (((continuous_abs.comp (continuous_apply i)).sub continuous_const |>.max
        continuous_const).aestronglyMeasurable).mul hf.integrable.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hf.nonneg x))]
      have hm : max (|x i| - Real.sqrt 3) 0 ≤ (x i) ^ 2 + 1 := by
        apply max_le _ (by positivity)
        nlinarith [sq_abs (x i), sq_nonneg (|x i| - 1), hR]
      have hfx := hf.nonneg x
      calc max (|x i| - Real.sqrt 3) 0 * f x
          ≤ ((x i) ^ 2 + 1) * f x := mul_le_mul_of_nonneg_right hm hfx
        _ = (x i) ^ 2 * f x + f x := by ring
  have hquad_int : ∀ i : Fin n,
      Integrable (fun x : Vec n => (max (|x i| - Real.sqrt 3) 0) ^ 2 * f x) volume := by
    intro i
    refine (hx2_int i).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((((continuous_abs.comp (continuous_apply i)).sub continuous_const |>.max
        continuous_const).pow 2).aestronglyMeasurable).mul hf.integrable.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.nonneg x))]
      have hm : max (|x i| - Real.sqrt 3) 0 ≤ |x i| := by
        apply max_le (by linarith) (abs_nonneg _)
      have hsq : (max (|x i| - Real.sqrt 3) 0) ^ 2 ≤ (x i) ^ 2 := by
        rw [← sq_abs (x i)]
        exact sq_le_sq' (by linarith [le_max_right (|x i| - Real.sqrt 3) 0, abs_nonneg (x i)]) hm
      exact mul_le_mul_of_nonneg_right hsq (hf.nonneg x)
  -- 3. Upper bound via `avgZeroDeficit f` (and hence `avgFourthGap f`)
  have h_lin_bound : ∀ lam : ℝ, 0 < lam →
      diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12 ≤
        1 / (Real.sqrt 3 * lam) + lam * (avgZeroDeficit f / (2 * Real.sqrt 3)) := by
    intro lam hlam
    let V : Vec n → ℝ := fun x => lam * ∑ i : Fin n, max (|x i| - Real.sqrt 3) 0
    have hV_meas : Measurable V :=
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        ((continuous_abs.comp (continuous_apply i)).sub continuous_const).max
          continuous_const)).measurable
    let Z : ℝ := 2 * Real.sqrt 3 + 2 / lam
    have hZ_pos : 0 < Z := by positivity
    have hZ_eq : (∫ x : Vec n, Real.exp (-V x)) = Z ^ n := by
      have hprod : (fun x : Vec n => Real.exp (-V x)) =
          fun x => ∏ i : Fin n, Real.exp (-(lam * max (|x i| - Real.sqrt 3) 0)) := by
        ext x; unfold V
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      rw [hprod]
      have hpi : (∫ x : Vec n, ∏ i : Fin n, Real.exp (-(lam * max (|x i| - Real.sqrt 3) 0))) =
          ∏ _i : Fin n, ∫ t : ℝ, Real.exp (-(lam * max (|t| - Real.sqrt 3) 0)) := by
        simpa [volume_pi] using (MeasureTheory.integral_fintype_prod_eq_prod
          (μ := fun _ : Fin n => (volume : Measure ℝ))
          (fun (_ : Fin n) (t : ℝ) => Real.exp (-(lam * max (|t| - Real.sqrt 3) 0))))
      rw [hpi]
      simp_rw [integral_exp_neg_linear_outer hlam, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rfl
    have hVf_int : Integrable (fun x : Vec n => V x * f x) volume := by
      have hrew : (fun x : Vec n => V x * f x) =
          fun x => ∑ i : Fin n, lam * (max (|x i| - Real.sqrt 3) 0 * f x) := by
        ext x; unfold V; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hrew]
      exact integrable_finsetSum _ fun i _ => (hlin_int i).const_mul lam
    have hVf_le : (∫ x : Vec n, V x * f x) ≤
        (n : ℝ) * (lam * (avgZeroDeficit f / (2 * Real.sqrt 3))) := by
      have hrew : (fun x : Vec n => V x * f x) =
          fun x => ∑ i : Fin n, lam * (max (|x i| - Real.sqrt 3) 0 * f x) := by
        ext x; unfold V; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, integral_finsetSum _ fun i _ => (hlin_int i).const_mul lam]
      simp_rw [integral_const_mul, ← Finset.mul_sum]
      have hsum_le : (∑ i : Fin n, ∫ x : Vec n, max (|x i| - Real.sqrt 3) 0 * f x) ≤
          (∑ i : Fin n, (1 - 1 / (12 * (marginalDensity f i 0) ^ 2))) / (2 * Real.sqrt 3) := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_coord_mul_eq_marginal hf.toLogConcaveDensity i
          (g := fun t => max (|t| - Real.sqrt 3) 0) (hlin_int i),
          le_div_iff₀' (by positivity)]
        exact (h0_coord i).2
      have hmul := mul_le_mul_of_nonneg_left hsum_le hlam.le
      have hrhs : lam * ((∑ i : Fin n, (1 - 1 / (12 * (marginalDensity f i 0) ^ 2))) /
          (2 * Real.sqrt 3)) = (n : ℝ) * (lam * (avgZeroDeficit f / (2 * Real.sqrt 3))) := by
        unfold avgZeroDeficit; field_simp [hn_pos.ne', hR.ne']
      linarith
    have hgibbs := entropy_upper_from_potential hn hf.toLogConcaveDensity V hZ_pos hV_meas
      hZ_eq hVf_int hVf_le
    have hlogZ : Real.log Z ≤ (1 / 2) * Real.log 12 + 1 / (Real.sqrt 3 * lam) := by
      have hZ_fac : Z = (2 * Real.sqrt 3) * (1 + 1 / (Real.sqrt 3 * lam)) := by
        unfold Z; field_simp [hR.ne', hlam.ne']
      rw [hZ_fac, Real.log_mul (by positivity) (by positivity), hlog12]
      have hlog_le := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (Real.sqrt 3 * lam))
      linarith
    linarith
  have hub_eta : diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12 ≤
      2 * Real.sqrt (avgZeroDeficit f) := by
    by_cases hη : avgZeroDeficit f = 0
    · rw [hη, Real.sqrt_zero, mul_zero]
      by_contra hpos
      push_neg at hpos
      set δ := diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12
      have hbd := h_lin_bound (2 / (Real.sqrt 3 * δ)) (by positivity)
      rw [hη, zero_div, mul_zero, add_zero] at hbd
      have hcancel : 1 / (Real.sqrt 3 * (2 / (Real.sqrt 3 * δ))) = δ / 2 := by
        field_simp [hR.ne', hpos.ne']
      rw [hcancel] at hbd
      linarith
    · have hη_pos : 0 < avgZeroDeficit f := lt_of_le_of_ne h0_nn (Ne.symm hη)
      let lam := 1 / Real.sqrt (avgZeroDeficit f)
      have hbd := h_lin_bound lam (by positivity)
      have hterm1 : 1 / (Real.sqrt 3 * lam) ≤ Real.sqrt (avgZeroDeficit f) := by
        have h1 : 1 / (Real.sqrt 3 * lam) = Real.sqrt (avgZeroDeficit f) / Real.sqrt 3 := by
          unfold lam; field_simp [hR.ne', (Real.sqrt_pos.mpr hη_pos).ne']
        rw [h1, div_le_iff₀ hR]
        have hR_ge1 : 1 ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg (avgZeroDeficit f)]
      have hterm2 : lam * (avgZeroDeficit f / (2 * Real.sqrt 3)) ≤ Real.sqrt (avgZeroDeficit f) := by
        have h2 : lam * (avgZeroDeficit f / (2 * Real.sqrt 3)) =
            Real.sqrt (avgZeroDeficit f) / (2 * Real.sqrt 3) := by
          unfold lam
          have hsq := Real.mul_self_sqrt h0_nn
          field_simp [hR.ne', (Real.sqrt_pos.mpr hη_pos).ne']
          linarith
        rw [h2, div_le_iff₀ (by positivity)]
        have hR_ge1 : 1 ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg (avgZeroDeficit f)]
      linarith
  -- 4. Upper bound via `avgFourthGap f`
  have hub_eps : diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12 ≤
      C * Real.sqrt (avgFourthGap f) := by
    have hη_le_ε : avgZeroDeficit f ≤ C31 * avgFourthGap f := by
      unfold avgZeroDeficit avgFourthGap
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hn_pos.le)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← hdef_eq i]
      exact (h4_coord i).2
    calc diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12
        ≤ 2 * Real.sqrt (avgZeroDeficit f) := hub_eta
      _ ≤ 2 * Real.sqrt (C31 * avgFourthGap f) := by gcongr
      _ = (2 * Real.sqrt C31) * Real.sqrt (avgFourthGap f) := by
          rw [Real.sqrt_mul hC31_pos.le]; ring
      _ ≤ C * Real.sqrt (avgFourthGap f) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  -- 5. Upper bound via `q^{1/3}` using quadratic outer potential
  let q := w2Sq (lawOfDensity f) (uniformCubeMeasure n) / (n : ℝ)
  have hq_nn : 0 ≤ q := div_nonneg (w2Sq_nonneg _ _) hn_pos.le
  have hprobP : IsProbabilityMeasure (lawOfDensity f) :=
    isProbabilityMeasure_lawOfDensity hf.nonneg hf.integrable hf.mass
  have hP2 : Integrable (fun x : Vec n => eucSqNorm x) (lawOfDensity f) := by
    unfold lawOfDensity
    rw [integrable_withDensity_iff_integrable_smul₀' (f := fun x => ENNReal.ofReal (f x))
      (ENNReal.measurable_ofReal.comp_aemeasurable
        hf.integrable.aestronglyMeasurable.aemeasurable)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hrew : (fun x : Vec n => (ENNReal.ofReal (f x)).toReal • eucSqNorm x) =
        fun x => ∑ i : Fin n, (x i) ^ 2 * f x := by
      ext x
      rw [ENNReal.toReal_ofReal (hf.nonneg x), smul_eq_mul, eucSqNorm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    exact integrable_finsetSum _ fun i _ => hx2_int i
  have hQ2_1 : Integrable (fun t : ℝ => t ^ 2) uniformIntervalMeasure := by
    unfold uniformIntervalMeasure
    have hmeas_u : Measurable (fun t : ℝ => ENNReal.ofReal (uniformIntervalDensity t)) := by
      have heq : uniformIntervalDensity =
          (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => 1 / (2 * Real.sqrt 3)) := by
        ext t; simp [uniformIntervalDensity, Set.indicator, abs_le]
      rw [heq]
      exact ENNReal.measurable_ofReal.comp (measurable_const.indicator measurableSet_Icc)
    rw [integrable_withDensity_iff_integrable_smul₀' hmeas_u.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hrew : (fun t : ℝ => (ENNReal.ofReal (uniformIntervalDensity t)).toReal • t ^ 2) =
        (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun t => (1 / (2 * Real.sqrt 3)) * t ^ 2) := by
      ext t
      rw [ENNReal.toReal_ofReal (uniformIntervalDensity_nonneg t), smul_eq_mul]
      simp [uniformIntervalDensity, Set.indicator, abs_le]
    rw [hrew]
    exact ((continuous_const.mul (continuous_pow 2)).continuousOn.integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  have hQ2 : Integrable (fun y : Vec n => eucSqNorm y) (uniformCubeMeasure n) := by
    unfold eucSqNorm uniformCubeMeasure
    refine integrable_finsetSum _ fun i _ => ?_
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => uniformIntervalMeasure) i
    exact hmp.integrable_comp_of_integrable hQ2_1
  have hQ_ae_box : ∀ᵐ y ∂(uniformCubeMeasure n), ∀ i : Fin n, |y i| ≤ Real.sqrt 3 := by
    rw [ae_all_iff]
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => uniformIntervalMeasure) i
    have h1 : ∀ᵐ t ∂uniformIntervalMeasure, |t| ≤ Real.sqrt 3 := by
      rw [ae_iff]
      unfold uniformIntervalMeasure
      have hmeas_s : MeasurableSet {t : ℝ | ¬ |t| ≤ Real.sqrt 3} :=
        (isClosed_le continuous_abs continuous_const).measurableSet.compl
      rw [withDensity_apply _ hmeas_s]
      refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
      · have heq : uniformIntervalDensity =
            (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => 1 / (2 * Real.sqrt 3)) := by
          ext t; simp [uniformIntervalDensity, Set.indicator, abs_le]
        rw [heq]
        exact (ENNReal.measurable_ofReal.comp
          (measurable_const.indicator measurableSet_Icc)).aemeasurable
      · filter_upwards [ae_restrict_mem hmeas_s] with t ht
        unfold uniformIntervalDensity
        rw [if_neg ht, ENNReal.ofReal_zero]; rfl
    exact hmp.quasiMeasurePreserving.ae h1
  have hquad_le_w2 : (∫ x : Vec n, (∑ i : Fin n, (max (|x i| - Real.sqrt 3) 0) ^ 2) * f x) ≤
      w2Sq (lawOfDensity f) (uniformCubeMeasure n) := by
    let Φ : Vec n → ℝ := fun x => ∑ i : Fin n, (max (|x i| - Real.sqrt 3) 0) ^ 2
    have hΦ_cont : Continuous Φ := continuous_finsetSum _ fun i _ =>
      (((continuous_abs.comp (continuous_apply i)).sub continuous_const).max continuous_const).pow 2
    have hΦ_le_sq : ∀ x : Vec n, Φ x ≤ eucSqNorm x := fun x => by
      unfold Φ eucSqNorm
      refine Finset.sum_le_sum fun i _ => ?_
      have hm : max (|x i| - Real.sqrt 3) 0 ≤ |x i| := max_le (by linarith) (abs_nonneg _)
      rw [← sq_abs (x i)]
      exact sq_le_sq' (by linarith [le_max_right (|x i| - Real.sqrt 3) 0, abs_nonneg (x i)]) hm
    have hΦ_P_int : Integrable Φ (lawOfDensity f) := by
      refine hP2.mono' hΦ_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact hΦ_le_sq x
    have hLHS_eq : (∫ x : Vec n, Φ x * f x) = ∫ x : Vec n, Φ x ∂(lawOfDensity f) := by
      unfold lawOfDensity
      rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun x => ENNReal.ofReal (f x))
        (ENNReal.measurable_ofReal.comp_aemeasurable
          hf.integrable.aestronglyMeasurable.aemeasurable)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hf.nonneg x), smul_eq_mul, mul_comm]
    rw [hLHS_eq]
    unfold w2Sq w2SqWith
    refine le_csInf ?_ ?_
    · -- Nonemptiness via independent coupling `P.prod Q`
      let π₀ := (lawOfDensity f).prod (uniformCubeMeasure n)
      have hπ₀_int : Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) π₀ := by
        refine ((hP2.comp_fst (uniformCubeMeasure n)).add
          (hQ2.comp_snd (lawOfDensity f)) |>.const_mul 2).mono'
          (measurable_eucSqNorm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
          (ae_of_all _ fun z => ?_)
        rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
        exact eucSqNorm_sub_le z.1 z.2
      exact ⟨∫ z, eucSqNorm (z.1 - z.2) ∂π₀, π₀, inferInstance,
        by simp [π₀, Measure.map_fst_prod], by simp [π₀, Measure.map_snd_prod], hπ₀_int, rfl⟩
    · rintro c ⟨π, hπ, h1, h2, hint, rfl⟩
      have : IsProbabilityMeasure π := hπ
      have hΦ_fst : (∫ x : Vec n, Φ x ∂(lawOfDensity f)) = ∫ z : Vec n × Vec n, Φ z.1 ∂π := by
        rw [← h1, integral_map measurable_fst.aemeasurable hΦ_cont.aestronglyMeasurable]
      have hΦ_π_int : Integrable (fun z : Vec n × Vec n => Φ z.1) π := by
        refine (integrable_map_measure hΦ_cont.aestronglyMeasurable measurable_fst.aemeasurable).mp ?_
        rwa [h1]
      have hae_snd : ∀ᵐ z ∂π, ∀ i : Fin n, |z.2 i| ≤ Real.sqrt 3 :=
        ae_of_ae_map measurable_snd.aemeasurable (by rwa [h2])
      rw [hΦ_fst]
      refine integral_mono_ae hΦ_π_int hint ?_
      filter_upwards [hae_snd] with z hz
      unfold Φ eucSqNorm
      refine Finset.sum_le_sum fun i _ => ?_
      have hsub : max (|z.1 i| - Real.sqrt 3) 0 ≤ |z.1 i - z.2 i| := by
        apply max_le _ (abs_nonneg _)
        have htri := abs_sub_abs_le_abs_sub (z.1 i) (z.2 i)
        linarith [hz i]
      simp only [Pi.sub_apply]
      rw [← sq_abs (z.1 i - z.2 i)]
      exact sq_le_sq' (by linarith [le_max_right (|z.1 i| - Real.sqrt 3) 0, abs_nonneg (z.1 i - z.2 i)]) hsub
  have hub_q : diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12 ≤ C * q ^ ((1 : ℝ) / 3) := by
    have h_quad_bound : ∀ lam : ℝ, 0 < lam →
        diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12 ≤
          1 / Real.sqrt lam + lam * q := by
      intro lam hlam
      let V : Vec n → ℝ := fun x => lam * ∑ i : Fin n, (max (|x i| - Real.sqrt 3) 0) ^ 2
      have hV_meas : Measurable V :=
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (((continuous_abs.comp (continuous_apply i)).sub continuous_const).max
            continuous_const).pow 2)).measurable
      let Z : ℝ := 2 * Real.sqrt 3 + Real.sqrt (Real.pi / lam)
      have hZ_pos : 0 < Z := by positivity
      have hZ_eq : (∫ x : Vec n, Real.exp (-V x)) = Z ^ n := by
        have hprod : (fun x : Vec n => Real.exp (-V x)) =
            fun x => ∏ i : Fin n, Real.exp (-(lam * (max (|x i| - Real.sqrt 3) 0) ^ 2)) := by
          ext x; unfold V
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
        rw [hprod]
        have hpi : (∫ x : Vec n, ∏ i : Fin n, Real.exp (-(lam * (max (|x i| - Real.sqrt 3) 0) ^ 2))) =
            ∏ _i : Fin n, ∫ t : ℝ, Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2)) := by
          have h := MeasureTheory.integral_fintype_prod_eq_prod
            (μ := fun _ : Fin n => (volume : Measure ℝ))
            (fun (_ : Fin n) (t : ℝ) => Real.exp (-(lam * (max (|t| - Real.sqrt 3) 0) ^ 2)))
          simpa [volume_pi] using h
        rw [hpi]
        simp_rw [integral_exp_neg_quad_outer hlam, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rfl
      have hVf_int : Integrable (fun x : Vec n => V x * f x) volume := by
        have hrew : (fun x : Vec n => V x * f x) =
            fun x => ∑ i : Fin n, lam * ((max (|x i| - Real.sqrt 3) 0) ^ 2 * f x) := by
          ext x; unfold V; rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hrew]
        exact integrable_finsetSum _ fun i _ => (hquad_int i).const_mul lam
      have hVf_le : (∫ x : Vec n, V x * f x) ≤ (n : ℝ) * (lam * q) := by
        have hrew : (fun x : Vec n => V x * f x) =
            fun x => lam * ((∑ i : Fin n, (max (|x i| - Real.sqrt 3) 0) ^ 2) * f x) := by
          ext x; unfold V; ring
        rw [hrew, integral_const_mul]
        have hnq : (n : ℝ) * (lam * q) = lam * w2Sq (lawOfDensity f) (uniformCubeMeasure n) := by
          unfold q; field_simp [hn_pos.ne']
        rw [hnq]
        exact mul_le_mul_of_nonneg_left hquad_le_w2 hlam.le
      have hgibbs := entropy_upper_from_potential hn hf.toLogConcaveDensity V hZ_pos hV_meas
        hZ_eq hVf_int hVf_le
      have hlogZ : Real.log Z ≤ (1 / 2) * Real.log 12 + 1 / Real.sqrt lam := by
        have hZ_fac : Z = (2 * Real.sqrt 3) * (1 + Real.sqrt (Real.pi / lam) / (2 * Real.sqrt 3)) := by
          unfold Z; field_simp [hR.ne']
        rw [hZ_fac, Real.log_mul (by positivity) (by positivity), hlog12]
        have hlog_le := Real.log_le_sub_one_of_pos
          (by positivity : 0 < 1 + Real.sqrt (Real.pi / lam) / (2 * Real.sqrt 3))
        have hconst : Real.sqrt (Real.pi / lam) / (2 * Real.sqrt 3) ≤ 1 / Real.sqrt lam := by
          rw [Real.sqrt_div Real.pi_pos.le, div_right_comm, div_le_div_iff₀ (by positivity)
            (Real.sqrt_pos.mpr hlam)]
          have hpi_le : Real.pi ≤ 12 := le_trans Real.pi_le_four (by norm_num)
          have hsq : Real.sqrt Real.pi ≤ 2 * Real.sqrt 3 := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 3)]
            apply Real.sqrt_le_sqrt
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
          have hrat : Real.sqrt Real.pi / (2 * Real.sqrt 3) ≤ 1 :=
            (div_le_one (by positivity)).mpr hsq
          nlinarith [Real.sqrt_nonneg lam]
        linarith
      linarith
    by_cases hq0 : q = 0
    · rw [hq0, Real.zero_rpow (by norm_num), mul_zero]
      by_contra hpos
      push_neg at hpos
      set δ := diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12
      have hbd := h_quad_bound ((2 / δ) ^ 2) (by positivity)
      rw [hq0, mul_zero, add_zero, Real.sqrt_sq (by positivity)] at hbd
      have hcancel : 1 / (2 / δ) = δ / 2 := by field_simp [hpos.ne']
      rw [hcancel] at hbd
      linarith
    · have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      let lam := q ^ (-(2 : ℝ) / 3)
      have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hq_pos _
      have hbd := h_quad_bound lam hlam_pos
      have hterm1 : 1 / Real.sqrt lam = q ^ ((1 : ℝ) / 3) := by
        unfold lam
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq_pos.le, one_div, ← Real.rpow_neg hq_pos.le]
        congr 1; ring
      have hterm2 : lam * q = q ^ ((1 : ℝ) / 3) := by
        unfold lam
        conv_lhs => rhs; rw [← Real.rpow_one q]
        rw [← Real.rpow_add hq_pos]
        congr 1; ring
      rw [hterm1, hterm2] at hbd
      calc diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12
          ≤ 2 * q ^ ((1 : ℝ) / 3) := by linarith
        _ ≤ C * q ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hq_nn _)
  refine ⟨h4_nn, h0_nn, hub_q, ?_, hub_eps⟩
  exact hub_eta.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

end EntropyNearCube.Proofs
