-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Defs
public import EntropyNearCube.Inputs
public import EntropyNearCube.Proofs.Common
public import EntropyNearCube.Proofs.Kinetic
public import EntropyNearCube.Proofs.TwoTestsScalar

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff BigOperators

namespace EntropyNearCube.Proofs

private def stdGaussianDensity1D (t : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))

/-! ### Part 1: Scalar Bounds from `section_9_scalar_identities` -/

private lemma tt_c0_pos : 0 < c0Const := by
  unfold c0Const; positivity

private lemma tt_c0_sq : c0Const ^ 2 = 6 / Real.pi := by
  unfold c0Const; exact Real.sq_sqrt (by positivity)

private lemma tt_M_pos (s : ℝ) : 0 < MFun s := by
  obtain ⟨_, _, h, _⟩ := section_9_scalar_identities
  exact (h s).2.2.2.2.1

private lemma tt_conservation (s : ℝ) :
    2 * jFun s * kFun s + 2 * s * (tFun s) ^ 2 = 3 := by
  obtain ⟨_, _, h, _⟩ := section_9_scalar_identities
  exact (h s).2.2.1

private lemma tt_P_deriv (s : ℝ) : HasDerivAt PFun (Real.sqrt (MFun s)) s := by
  obtain ⟨_, _, h, _⟩ := section_9_scalar_identities
  have he := (h s).2.2.2.2.2.1
  have hn : deriv PFun s ≠ 0 := by rw [he]; exact (Real.sqrt_pos.2 (tt_M_pos s)).ne'
  rw [← he]; exact (differentiableAt_of_deriv_ne_zero hn).hasDerivAt

private lemma tt_P_mono : Monotone PFun :=
  monotone_of_deriv_nonneg (fun s => (tt_P_deriv s).differentiableAt)
    fun s => by rw [(tt_P_deriv s).deriv]; exact Real.sqrt_nonneg _

private lemma tt_exp_cont (s : ℝ) : Continuous (fun v : ℝ => Real.exp (-s * v ^ 2)) := by fun_prop

private lemma tt_k_integrand_cont (s : ℝ) :
    Continuous (fun v : ℝ => Real.exp (-s * v ^ 2) / (1 + v ^ 2)) :=
  (tt_exp_cont s).div (by fun_prop) (by intro v; positivity)

private lemma tt_k_pos (s : ℝ) : 0 < kFun s := by
  unfold kFun
  refine mul_pos tt_c0_pos ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hlow : (0 : ℝ) < ∫ _v in Ioc (0 : ℝ) 1, (Real.exp (-|s|) / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_mul]
    positivity
  refine lt_of_lt_of_le hlow (setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    ((tt_k_integrand_cont s).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    measurableSet_Ioc fun v hv => ?_)
  have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
  have h1 : Real.exp (-|s|) ≤ Real.exp (-s * v ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [neg_abs_le s, le_abs_self s, sq_nonneg v])
  exact div_le_div₀ (Real.exp_pos _).le h1 (by positivity) (by nlinarith)

private lemma tt_k_nonneg (s : ℝ) : 0 ≤ kFun s := (tt_k_pos s).le

private lemma tt_k_lt_t (s : ℝ) : kFun s < tFun s := by
  unfold kFun tFun
  refine mul_lt_mul_of_pos_left ?_ tt_c0_pos
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hsub : (∫ v in Ioc (0 : ℝ) 1, Real.exp (-s * v ^ 2)) -
      (∫ v in Ioc (0 : ℝ) 1, Real.exp (-s * v ^ 2) / (1 + v ^ 2)) =
      ∫ v in Ioc (0 : ℝ) 1, (Real.exp (-s * v ^ 2) * v ^ 2 / (1 + v ^ 2)) := by
    rw [← integral_sub ((tt_exp_cont s).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((tt_k_integrand_cont s).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
    field_simp [show (1 : ℝ) + v ^ 2 ≠ 0 by positivity]; ring
  suffices hpos : 0 < ∫ v in Ioc (0 : ℝ) 1, (Real.exp (-s * v ^ 2) * v ^ 2 / (1 + v ^ 2)) by linarith
  have hsub_set : Ioc (1 / 2 : ℝ) 1 ⊆ Ioc (0 : ℝ) 1 := fun v hv => ⟨by linarith [hv.1], hv.2⟩
  have hcont_g : Continuous (fun v : ℝ => Real.exp (-s * v ^ 2) * v ^ 2 / (1 + v ^ 2)) :=
    ((tt_exp_cont s).mul (continuous_pow 2)).div (by fun_prop) (by intro v; positivity)
  have h1 : (0 : ℝ) < ∫ _v in Ioc (1 / 2 : ℝ) 1, (Real.exp (-|s|) / 8) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by norm_num)]
    positivity
  have h2 : (∫ _v in Ioc (1 / 2 : ℝ) 1, (Real.exp (-|s|) / 8)) ≤
      ∫ v in Ioc (1 / 2 : ℝ) 1, (Real.exp (-s * v ^ 2) * v ^ 2 / (1 + v ^ 2)) :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hcont_g.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun v hv => by
      have hv2_ge : (1 / 4 : ℝ) ≤ v ^ 2 := by nlinarith [hv.1]
      have hv2_le : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
      have he : Real.exp (-|s|) ≤ Real.exp (-s * v ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [neg_abs_le s, le_abs_self s, sq_nonneg v])
      have hnum : Real.exp (-|s|) / 4 ≤ Real.exp (-s * v ^ 2) * v ^ 2 := by
        calc Real.exp (-|s|) / 4 = Real.exp (-|s|) * (1 / 4) := by ring
          _ ≤ Real.exp (-s * v ^ 2) * v ^ 2 := mul_le_mul he hv2_ge (by norm_num) (Real.exp_pos _).le
      calc Real.exp (-|s|) / 8 = (Real.exp (-|s|) / 4) / 2 := by ring
        _ ≤ (Real.exp (-s * v ^ 2) * v ^ 2) / (1 + v ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
  have h3 := setIntegral_mono_set
    (hcont_g.continuousOn.integrableOn_Icc (μ := volume) |>.mono_set Ioc_subset_Icc_self)
    (ae_of_all _ fun v => by positivity) (Eventually.of_forall fun _ h => hsub_set h)
  linarith

private lemma tt_k_le_t (s : ℝ) : kFun s ≤ tFun s := (tt_k_lt_t s).le

private lemma tt_t_le_two_k (s : ℝ) : tFun s ≤ 2 * kFun s := by
  unfold tFun kFun
  rw [mul_left_comm (2 : ℝ) c0Const]
  refine mul_le_mul_of_nonneg_left ?_ tt_c0_pos.le
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((tt_exp_cont s).intervalIntegrable _ _) ((continuous_const.mul (tt_k_integrand_cont s)).intervalIntegrable _ _)
    fun v hv => ?_
  have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1 + v ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_left hv2 (Real.exp_pos (-s * v ^ 2)).le]

private lemma tt_k_hasDeriv (s : ℝ) : HasDerivAt kFun (kFun s - tFun s) s := by
  obtain ⟨_, _, h, _⟩ := section_9_scalar_identities
  have he := (h s).1
  have hne : deriv kFun s ≠ 0 := by rw [he]; linarith [tt_k_lt_t s]
  rw [← he]; exact (differentiableAt_of_deriv_ne_zero hne).hasDerivAt

private lemma tt_F_hasDeriv (s : ℝ) : HasDerivAt FFun (FFun s - MFun s) s := by
  have h := ((tt_k_hasDeriv s).pow 2).div_const 3
  change HasDerivAt (fun x => kFun x ^ 2 / 3) (FFun s - MFun s) s
  convert h using 1
  unfold FFun MFun; ring

private lemma tt_t_continuous : Continuous tFun := by
  rw [Metric.continuous_iff]
  intro s ε hε
  let L : ℝ := c0Const * Real.exp (|s| + 1) + 1
  have hL_pos : 0 < L := by dsimp [L]; have := tt_c0_pos; positivity
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL_pos), fun r hr => ?_⟩
  rw [Real.dist_eq] at hr ⊢
  have h1 : |r - s| < 1 := lt_of_lt_of_le hr (min_le_left _ _)
  have h2 : |r - s| < ε / L := lt_of_lt_of_le hr (min_le_right _ _)
  unfold tFun
  rw [← mul_sub, ← intervalIntegral.integral_sub ((tt_exp_cont r).intervalIntegrable _ _)
    ((tt_exp_cont s).intervalIntegrable _ _), abs_mul, abs_of_pos tt_c0_pos]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := Real.exp (|s| + 1) * |r - s|)
    (f := fun v => Real.exp (-r * v ^ 2) - Real.exp (-s * v ^ 2)) fun v hv => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
      rw [Real.norm_eq_abs]
      have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
      have hsr : |(-r * v ^ 2) - (-s * v ^ 2)| ≤ |r - s| := by
        rw [show -r * v ^ 2 - -s * v ^ 2 = -(r - s) * v ^ 2 by ring, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg v)]
        exact mul_le_of_le_one_right (abs_nonneg _) hv2
      have hmax : max (-r * v ^ 2) (-s * v ^ 2) ≤ |s| + 1 := by
        refine max_le ?_ ?_
        · have hr' : |r| ≤ |s| + 1 := by linarith [abs_sub_abs_le_abs_sub r s]
          nlinarith [neg_abs_le r, le_abs_self r, sq_nonneg v]
        · nlinarith [neg_abs_le s, le_abs_self s, sq_nonneg v]
      -- MVT for `exp`: `|exp a - exp b| ≤ exp (max a b) * |a - b|`
      have hexp_lip : ∀ a b : ℝ, |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a - b| := fun a b => by
        wlog hab : a ≤ b generalizing a b
        · rw [abs_sub_comm, max_comm, abs_sub_comm a b]; exact this b a (le_of_not_ge hab)
        rw [max_eq_right hab, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
          abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => Real.hasDerivAt_exp t) (Real.continuous_exp.intervalIntegrable (μ := volume) a b)
        rw [← hftc]
        have hle := intervalIntegral.integral_mono_on hab (Real.continuous_exp.intervalIntegrable (μ := volume) a b)
          intervalIntegrable_const fun t ht => Real.exp_le_exp.mpr ht.2
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
      exact (hexp_lip _ _).trans (mul_le_mul (Real.exp_le_exp.mpr hmax) hsr (abs_nonneg _) (Real.exp_pos _).le)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos zero_lt_one, mul_one] at hnorm
  calc c0Const * |∫ v in (0 : ℝ)..1, (Real.exp (-r * v ^ 2) - Real.exp (-s * v ^ 2))|
      ≤ c0Const * (Real.exp (|s| + 1) * |r - s|) := mul_le_mul_of_nonneg_left hnorm tt_c0_pos.le
    _ < L * (ε / L) := by
        have h1' : c0Const * Real.exp (|s| + 1) * |r - s| ≤ L * |r - s| :=
          mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (abs_nonneg _)
        have h2' := mul_lt_mul_of_pos_left h2 hL_pos
        linarith
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private lemma tt_M_continuous : Continuous MFun := by
  unfold MFun
  have hk_cont : Continuous kFun :=
    continuous_iff_continuousAt.mpr fun s => (tt_k_hasDeriv s).continuousAt
  exact (((continuous_const.mul hk_cont).mul tt_t_continuous).sub (hk_cont.pow 2)).div_const 3

private lemma tt_t_hasDeriv_of_pos {s : ℝ} (hs : 0 < s) :
    HasDerivAt tFun ((jFun s - tFun s) / (2 * s)) s := by
  obtain ⟨_, _, h, _⟩ := section_9_scalar_identities
  have h2 := (h s).2.1
  have hlt : jFun s < tFun s := by
    unfold jFun tFun
    refine mul_lt_mul_of_pos_left ?_ tt_c0_pos
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h1 : Real.exp (-s) = ∫ _v in Ioc (0 : ℝ) 1, Real.exp (-s) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, one_mul]
    rw [h1]
    have hsub : (∫ v in Ioc (0 : ℝ) 1, Real.exp (-s * v ^ 2)) - (∫ _v in Ioc (0 : ℝ) 1, Real.exp (-s)) =
        ∫ v in Ioc (0 : ℝ) 1, (Real.exp (-s * v ^ 2) - Real.exp (-s)) :=
      (integral_sub ((tt_exp_cont s).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))).symm
    suffices hpos : 0 < ∫ v in Ioc (0 : ℝ) 1, (Real.exp (-s * v ^ 2) - Real.exp (-s)) by linarith
    have hsub_set : Ioc (0 : ℝ) (1 / 2) ⊆ Ioc (0 : ℝ) 1 := fun v hv => ⟨hv.1, by linarith [hv.2]⟩
    have hlow : (0 : ℝ) < ∫ _v in Ioc (0 : ℝ) (1 / 2), (Real.exp (-s / 4) - Real.exp (-s)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by norm_num)]
      have : Real.exp (-s) < Real.exp (-s / 4) := Real.exp_lt_exp.mpr (by linarith)
      positivity
    have hle1 : (∫ _v in Ioc (0 : ℝ) (1 / 2), (Real.exp (-s / 4) - Real.exp (-s))) ≤
        ∫ v in Ioc (0 : ℝ) (1 / 2), (Real.exp (-s * v ^ 2) - Real.exp (-s)) :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (((tt_exp_cont s).sub continuous_const).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun v hv => by
        have hv2 : v ^ 2 ≤ 1 / 4 := by nlinarith [hv.1, hv.2]
        have : Real.exp (-s / 4) ≤ Real.exp (-s * v ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
        linarith
    have hle2 := setIntegral_mono_set
      (((tt_exp_cont s).sub continuous_const).continuousOn.integrableOn_Icc (μ := volume) |>.mono_set Ioc_subset_Icc_self)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
          exact sub_nonneg.mpr (Real.exp_le_exp.mpr (show -s ≤ -s * v ^ 2 by nlinarith)))
      (Eventually.of_forall fun _ h => hsub_set h)
    dsimp only [Pi.sub_apply] at hle2
    linarith
  have hd_eq : deriv tFun s = (jFun s - tFun s) / (2 * s) :=
    eq_div_of_mul_eq (by positivity) (by linarith)
  have hne : deriv tFun s ≠ 0 := by rw [hd_eq]; exact div_ne_zero (by linarith) (by positivity)
  rw [← hd_eq]; exact (differentiableAt_of_deriv_ne_zero hne).hasDerivAt

private lemma tt_k_antitone : Antitone kFun := by
  intro s t hst; unfold kFun
  refine mul_le_mul_of_nonneg_left ?_ tt_c0_pos.le
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((tt_k_integrand_cont t).intervalIntegrable _ _) ((tt_k_integrand_cont s).intervalIntegrable _ _)
    fun v _ => div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hst) (sq_nonneg v))) (by positivity)

private lemma tt_gap_integral (s : ℝ) :
    tFun s - kFun s = c0Const * ∫ v in (0 : ℝ)..1, (Real.exp (-s * v ^ 2) - Real.exp (-s * v ^ 2) / (1 + v ^ 2)) := by
  unfold tFun kFun
  rw [intervalIntegral.integral_sub ((tt_exp_cont s).intervalIntegrable _ _) ((tt_k_integrand_cont s).intervalIntegrable _ _), mul_sub]

private lemma tt_gap_antitone : Antitone (fun s => tFun s - kFun s) := by
  intro s t hst; change tFun t - kFun t ≤ tFun s - kFun s
  rw [tt_gap_integral t, tt_gap_integral s]
  refine mul_le_mul_of_nonneg_left ?_ tt_c0_pos.le
  refine intervalIntegral.integral_mono_on (by norm_num)
    (((tt_exp_cont t).sub (tt_k_integrand_cont t)).intervalIntegrable _ _)
    (((tt_exp_cont s).sub (tt_k_integrand_cont s)).intervalIntegrable _ _) fun v _ => ?_
  have he : Real.exp (-t * v ^ 2) ≤ Real.exp (-s * v ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hst) (sq_nonneg v))
  have hd : 0 ≤ 1 - 1 / (1 + v ^ 2) := sub_nonneg.mpr (div_le_self zero_le_one (by nlinarith [sq_nonneg v]))
  simpa only [mul_sub, mul_one, mul_one_div] using mul_le_mul_of_nonneg_right he hd

private lemma tt_M_antitone : Antitone MFun := by
  intro s t hst
  have hk := tt_k_antitone hst
  have hg : tFun t - kFun t ≤ tFun s - kFun s := tt_gap_antitone hst
  have hkt := tt_k_le_t t; have hkn := tt_k_nonneg t
  have hm := mul_le_mul hk (show 2 * tFun t - kFun t ≤ 2 * tFun s - kFun s by linarith)
    (by linarith) (tt_k_nonneg s)
  unfold MFun; nlinarith only [hm]

private lemma tt_F_nonneg (s : ℝ) : 0 ≤ FFun s := by unfold FFun; positivity

private lemma tt_F_le_M (s : ℝ) : FFun s ≤ MFun s := by
  have h := mul_le_mul_of_nonneg_left (tt_k_le_t s) (tt_k_nonneg s); unfold FFun MFun; nlinarith only [h]

private lemma tt_M_le_t_sq (s : ℝ) : MFun s ≤ (tFun s) ^ 2 / 3 := by
  unfold MFun; nlinarith only [sq_nonneg (kFun s - tFun s)]

private lemma tt_t_sq_le_M (s : ℝ) : (tFun s) ^ 2 / 4 ≤ MFun s := by
  have h₁ : 0 ≤ 2 * kFun s - tFun s := sub_nonneg.mpr (tt_t_le_two_k s)
  have h₂ : 0 ≤ 3 * tFun s - 2 * kFun s := by linarith [tt_k_le_t s, tt_k_nonneg s]
  unfold MFun; nlinarith only [mul_nonneg h₁ h₂]

private lemma tt_M_upper {s : ℝ} (hs : 0 < s) : MFun s ≤ 1 / (2 * s) := by
  have hj : 0 ≤ jFun s := by unfold jFun; exact mul_nonneg tt_c0_pos.le (Real.exp_pos _).le
  have hjk := mul_nonneg hj (tt_k_nonneg s)
  exact (tt_M_le_t_sq s).trans ((le_div_iff₀ (by positivity : 0 < 2 * s)).2 (by nlinarith only [tt_conservation s, hjk]))

private lemma tt_k_upper {s : ℝ} (hs : 0 ≤ s) : kFun s ≤ c0Const :=
  (tt_k_antitone hs).trans ((tt_k_le_t 0).trans (by simp [tFun]))

private lemma tt_M_lower {s : ℝ} (hs : 0 < s) (hs' : 6 * c0Const ^ 2 ≤ s) : 1 / (3 * s) ≤ MFun s := by
  have hc := tt_c0_pos; have hk := tt_k_upper hs.le
  have hjk : jFun s * kFun s ≤ 1 / 6 := by
    rw [show jFun s * kFun s = c0Const * kFun s / Real.exp s by rw [jFun, Real.exp_neg]; ring]
    exact (div_le_iff₀ (Real.exp_pos s)).2 (by nlinarith only [Real.add_one_le_exp s, hs', mul_le_mul_of_nonneg_left hk hc.le])
  exact ((div_le_iff₀ (by positivity : 0 < 3 * s)).2 (by nlinarith only [tt_conservation s, hjk])).trans (tt_t_sq_le_M s)

private def ttThreshold : ℝ := max 48 (12 * c0Const ^ 2)
private lemma tt_threshold_pos : 0 < ttThreshold := by unfold ttThreshold; positivity
private lemma tt_large {a : ℝ} (ha : ttThreshold ≤ a) : 48 ≤ a := le_trans (le_max_left _ _) ha

private lemma tt_half_lower {a : ℝ} (ha : ttThreshold ≤ a) : 1 / (3 * (a / 2)) ≤ MFun (a / 2) :=
  tt_M_lower (by linarith [tt_large ha]) (by linarith [le_trans (le_max_right 48 (12 * c0Const ^ 2)) ha])

private lemma tt_half_upper {a : ℝ} (ha : ttThreshold ≤ a) : MFun (a / 2) ≤ 1 / a := by
  have h := tt_M_upper (s := a / 2) (by linarith [tt_large ha])
  rwa [show 2 * (a / 2) = a by ring] at h

private lemma tt_M_gap {a s : ℝ} (ha : ttThreshold ≤ a) (hs : a ≤ s) : MFun s + (1 / 6) / a ≤ MFun (a / 2) := by
  have ha₀ : 0 < a := lt_of_lt_of_le tt_threshold_pos ha
  calc MFun s + (1 / 6) / a ≤ 1 / (2 * a) + (1 / 6) / a := add_le_add_left ((tt_M_antitone hs).trans (tt_M_upper ha₀)) _
    _ = 1 / (3 * (a / 2)) := by ring
    _ ≤ MFun (a / 2) := tt_half_lower ha

private def ttCap (b s : ℝ) : ℝ :=
  if s ≤ b then FFun s + (MFun b - FFun b) * Real.exp (s - b) else MFun b

private lemma tt_cap_nonneg (b s : ℝ) : 0 ≤ ttCap b s := by
  unfold ttCap; split_ifs
  · exact add_nonneg (tt_F_nonneg s) (mul_nonneg (sub_nonneg.mpr (tt_F_le_M b)) (Real.exp_pos _).le)
  · exact (tt_M_pos b).le

private lemma tt_cap_excess (b s : ℝ) : ttCap b s - FFun s ≤ MFun b * Real.exp (min (s - b) 0) := by
  unfold ttCap; split_ifs with h
  · rw [min_eq_left (sub_nonpos.mpr h)]
    nlinarith only [mul_nonneg (tt_F_nonneg b) (Real.exp_pos (s - b)).le]
  · rw [min_eq_right (sub_nonneg.mpr (le_of_not_ge h)), Real.exp_zero, mul_one]
    exact sub_le_self _ (tt_F_nonneg s)

private lemma tt_cap_excess_uniform {a : ℝ} (ha : ttThreshold ≤ a) (s : ℝ) : ttCap (a / 2) s - FFun s ≤ 1 / a := by
  refine (tt_cap_excess _ _).trans ?_
  have he : Real.exp (min (s - a / 2) 0) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (min_le_right _ _)
  exact (mul_le_of_le_one_right (tt_M_pos _).le he).trans (tt_half_upper ha)

private lemma tt_separation {a u s : ℝ} (ha : ttThreshold ≤ a) (hu : u ≤ a / 8) (hs : a / 4 ≤ s) :
    a / 96 ≤ (PFun s - PFun u) ^ 2 := by
  have ha₀ : 0 < a := lt_of_lt_of_le tt_threshold_pos ha
  have hu' : u < a / 4 := by linarith
  have hd : Differentiable ℝ PFun := fun r => (tt_P_deriv r).differentiableAt
  obtain ⟨v, hv, he⟩ := exists_deriv_eq_slope PFun hu' hd.continuous.continuousOn hd.differentiableOn
  have hq : deriv PFun v = (PFun (a / 4) - PFun u) / (a / 4 - u) := by simpa [slope_def_field] using he
  rw [(tt_P_deriv v).deriv] at hq
  have hprod := (eq_div_iff (sub_ne_zero.mpr hu'.ne')).mp hq
  have hmv : 1 / (3 * (a / 2)) ≤ MFun v := (tt_half_lower ha).trans (tt_M_antitone (by linarith [hv.2]))
  have hlen : (a / 8) ^ 2 ≤ (a / 4 - u) ^ 2 := by nlinarith [show 0 ≤ a / 8 by positivity]
  have hmon : PFun (a / 4) - PFun u ≤ PFun s - PFun u := by linarith [tt_P_mono hs]
  have hnn : 0 ≤ PFun (a / 4) - PFun u := sub_nonneg.mpr (tt_P_mono hu'.le)
  calc a / 96 = (1 / (3 * (a / 2))) * (a / 8) ^ 2 := by field_simp; ring
    _ ≤ MFun v * (a / 4 - u) ^ 2 := mul_le_mul hmv hlen (sq_nonneg _) (tt_M_pos v).le
    _ = (PFun (a / 4) - PFun u) ^ 2 := by rw [← hprod, mul_pow, Real.sq_sqrt (tt_M_pos v).le]
    _ ≤ (PFun s - PFun u) ^ 2 := by nlinarith

private def ttTail (u : ℝ) : ℝ := 1 + Real.exp (u / 2)
private lemma tt_tail_nonneg (u : ℝ) : 0 ≤ ttTail u := by unfold ttTail; positivity

private lemma tt_excess {a : ℝ} (ha : ttThreshold ≤ a) (s u : ℝ) :
    ttCap (a / 2) s - FFun s ≤ (1 / 12) * (PFun s - PFun u) ^ 2 + Real.exp (-(1 / 16) * a) * ttTail u := by
  have ha₁ := tt_large ha; have ha₀ : 0 < a := by linarith
  have ha₂ : 1 / a ≤ 1 := (div_le_iff₀ ha₀).2 (by linarith)
  have hsq : 0 ≤ (1 / 12 : ℝ) * (PFun s - PFun u) ^ 2 := by positivity
  have htail : 0 ≤ Real.exp (-(1 / 16) * a) * ttTail u := mul_nonneg (Real.exp_pos _).le (tt_tail_nonneg u)
  by_cases hs : s < a / 4
  · refine (tt_cap_excess _ _).trans ?_
    have hM := (tt_half_upper ha).trans ha₂
    have he : Real.exp (min (s - a / 2) 0) ≤ Real.exp (-(1 / 16) * a) :=
      Real.exp_le_exp.mpr ((min_le_left _ _).trans (by linarith))
    have ht : 1 ≤ ttTail u := by unfold ttTail; linarith [Real.exp_pos (u / 2)]
    calc MFun (a / 2) * Real.exp (min (s - a / 2) 0) ≤ 1 * Real.exp (-(1 / 16) * a) :=
          mul_le_mul hM he (Real.exp_pos _).le zero_le_one
      _ ≤ Real.exp (-(1 / 16) * a) * ttTail u := by rw [one_mul]; exact le_mul_of_one_le_right (Real.exp_pos _).le ht
      _ ≤ _ := le_add_of_nonneg_left hsq
  · by_cases hu : u ≤ a / 8
    · have hsep := tt_separation ha hu (le_of_not_gt hs)
      have hsmall : 1 / a ≤ (1 / 12) * (PFun s - PFun u) ^ 2 :=
        (div_le_iff₀ ha₀).2 (by nlinarith [mul_le_mul_of_nonneg_right hsep ha₀.le])
      exact (tt_cap_excess_uniform ha s).trans (hsmall.trans (le_add_of_nonneg_right htail))
    · have he : 1 ≤ Real.exp (-(1 / 16) * a) * Real.exp (u / 2) := by
        have h0 : Real.exp 0 ≤ Real.exp (-(1 / 16) * a + u / 2) := Real.exp_le_exp.mpr (by linarith)
        rwa [Real.exp_zero, Real.exp_add] at h0
      have ht : Real.exp (u / 2) ≤ ttTail u := by unfold ttTail; linarith
      exact (tt_cap_excess_uniform ha s).trans (ha₂.trans ((he.trans (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)).trans (le_add_of_nonneg_left hsq)))

private def ttBu (u r : ℝ) : ℝ := 2 * r + FFun r + 2 * kFun u * jFun r

private def ttRef (s u : ℝ) : ℝ :=
  FFun u + (deriv (ttBu u) u / deriv PFun u) * (PFun s - PFun u) -
    2 * (s - u) - 2 * kFun u * (jFun s - jFun u)

private lemma tt_scalar_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ a : ℝ, ttThreshold ≤ a → ∀ s u : ℝ, 0 ≤ u →
        ttCap (a / 2) s ≤
          ttRef s u + (4 / 3) * (PFun s - PFun u) ^ 2 +
            C * (jFun s - jFun u) ^ 2 + Real.exp (-(1 / 16) * a) * ttTail u := by
  obtain ⟨C, hC, _, hcost⟩ := section_9_scalar_identities
  refine ⟨C, hC, fun a ha s u hu => ?_⟩
  have hc : ttBu u s - ttBu u u - (deriv (ttBu u) u / deriv PFun u) * (PFun s - PFun u) ≤
      (5 / 4) * (PFun s - PFun u) ^ 2 + C * (jFun s - jFun u) ^ 2 := hcost u s hu
  have he := tt_excess ha s u
  unfold ttRef; unfold ttBu at hc ⊢; linarith only [hc, he]

/-! ### Part 2: Cap Calculus & Ramp Contraction -/

private def ttLog (y : ℝ) : ℝ := Real.log c0Const - Real.log y
private def ttCut (a s : ℝ) : ℝ := min (max ((s - a) / a) 0) 1
private def ttRamp (a s : ℝ) : ℝ := Real.sqrt ((1 / 6) / a) * ∫ v in (0 : ℝ)..s, ttCut a v

private lemma tt_cut_cont (a : ℝ) : Continuous (ttCut a) := by unfold ttCut; fun_prop
private lemma tt_cut_nonneg (a s : ℝ) : 0 ≤ ttCut a s := le_min (le_max_right _ _) zero_le_one
private lemma tt_cut_le_one (a s : ℝ) : ttCut a s ≤ 1 := min_le_right _ _

private lemma tt_cut_zero {a s : ℝ} (ha : 0 < a) (hs : s ≤ a) : ttCut a s = 0 := by
  unfold ttCut
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) ha.le), min_eq_left zero_le_one]

private lemma tt_cut_one {a s : ℝ} (ha : 0 < a) (hs : 2 * a ≤ s) : ttCut a s = 1 := by
  have h1 : 1 ≤ (s - a) / a := (le_div_iff₀ ha).mpr (by linarith)
  unfold ttCut; rw [max_eq_left (by linarith), min_eq_right h1]

private lemma tt_ramp_deriv (a s : ℝ) : HasDerivAt (ttRamp a) (Real.sqrt ((1 / 6) / a) * ttCut a s) s := by
  have h := tt_cut_cont a
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    ⟨Set.univ, Filter.univ_mem, h.aestronglyMeasurable⟩ h.continuousAt).const_mul _

private lemma tt_ramp_c1 (a : ℝ) : ContDiff ℝ 1 (ttRamp a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (tt_ramp_deriv a s).differentiableAt, ?_⟩
  rw [show deriv (ttRamp a) = fun s => Real.sqrt ((1 / 6) / a) * ttCut a s from
    funext fun s => (tt_ramp_deriv a s).deriv]
  exact continuous_const.mul (tt_cut_cont a)

private lemma tt_log_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt ttLog (-y⁻¹) y := by
  have h : HasDerivAt (fun z : ℝ => Real.log c0Const - Real.log z) (0 - y⁻¹) y :=
    (hasDerivAt_const y (Real.log c0Const)).sub (Real.hasDerivAt_log hy.ne')
  change HasDerivAt (fun z : ℝ => Real.log c0Const - Real.log z) (-y⁻¹) y
  simpa only [zero_sub] using h

private lemma tt_log_c1 : ContDiffOn ℝ 1 ttLog (Ioi 0) :=
  contDiffOn_const.sub (contDiffOn_id.log fun _ hy => ne_of_gt hy)

private lemma tt_cap_hasDeriv (b s : ℝ) :
    HasDerivAt (ttCap b) (if s ≤ b then FFun s - MFun s + (MFun b - FFun b) * Real.exp (s - b) else 0) s := by
  let h1 : ℝ → ℝ := fun r => FFun r + (MFun b - FFun b) * Real.exp (r - b)
  have hh1 : ∀ r, HasDerivAt h1 (FFun r - MFun r + (MFun b - FFun b) * Real.exp (r - b)) r := fun r => by
    have he : HasDerivAt (fun t => Real.exp (t - b)) (Real.exp (r - b)) r := by
      simpa using ((hasDerivAt_id' r).sub_const b).exp
    exact (tt_F_hasDeriv r).add (he.const_mul (MFun b - FFun b))
  rcases lt_trichotomy s b with hlt | rfl | hgt
  · rw [if_pos hlt.le]
    refine (hh1 s).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hlt] with r hr
    simp [ttCap, hr.le, h1]
  · simp only [le_refl, ↓reduceIte, sub_self, Real.exp_zero, mul_one,
      show FFun s - MFun s + (MFun s - FFun s) = 0 by ring]
    have hL : HasDerivWithinAt (ttCap s) 0 (Iic s) s := by
      have h0 : FFun s - MFun s + (MFun s - FFun s) * Real.exp (s - s) = 0 := by simp
      have hw := (hh1 s).hasDerivWithinAt (s := Iic s)
      rw [h0] at hw
      exact hw.congr (fun r hr => by simp [ttCap, show r ≤ s from hr, h1]) (by simp [ttCap, h1])
    have hR : HasDerivWithinAt (ttCap s) 0 (Ici s) s := by
      have hw := hasDerivWithinAt_const s (Ici s) (MFun s)
      refine hw.congr (fun r hr => ?_) (by simp [ttCap])
      rcases (show s ≤ r from hr).eq_or_lt with rfl | hgt'
      · simp [ttCap]
      · simp [ttCap, not_le.mpr hgt']
    have hun := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hun
  · rw [if_neg (not_le.mpr hgt)]
    refine (hasDerivAt_const s (MFun b)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with r hr
    simp [ttCap, not_le.mpr hr]

private lemma tt_cap_calculus (b : ℝ) :
    Continuous MFun ∧
    ContDiffOn ℝ 1 (fun y => ttCap b (ttLog y)) (Ioi 0) ∧
    ConvexOn ℝ (Ioi 0) (fun y => y * ttCap b (ttLog y)) ∧
    ∀ y > 0, deriv (fun z => z * ttCap b (ttLog z)) y = MFun (min (ttLog y) b) := by
  have hcap_c1 : ContDiff ℝ 1 (ttCap b) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s => (tt_cap_hasDeriv b s).differentiableAt, ?_⟩
    have hd_eq : deriv (ttCap b) = fun s =>
        if s ≤ b then FFun s - MFun s + (MFun b - FFun b) * Real.exp (s - b) else 0 :=
      funext fun s => (tt_cap_hasDeriv b s).deriv
    rw [hd_eq]
    have hF_cont : Continuous FFun := continuous_iff_continuousAt.mpr fun s => (tt_F_hasDeriv s).continuousAt
    have h1_cont : Continuous (fun s => FFun s - MFun s + (MFun b - FFun b) * Real.exp (s - b)) :=
      (hF_cont.sub tt_M_continuous).add (continuous_const.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const)))
    refine Continuous.if_le h1_cont continuous_const continuous_id continuous_const fun s hs => ?_
    subst hs; simp
  have hcomp_c1 : ContDiffOn ℝ 1 (fun y => ttCap b (ttLog y)) (Ioi 0) := hcap_c1.comp_contDiffOn tt_log_c1
  have hg_deriv : ∀ y > 0, HasDerivAt (fun z => z * ttCap b (ttLog z)) (MFun (min (ttLog y) b)) y := fun y hy => by
    have hc : HasDerivAt (fun z => ttCap b (ttLog z))
        ((if ttLog y ≤ b then FFun (ttLog y) - MFun (ttLog y) + (MFun b - FFun b) * Real.exp (ttLog y - b) else 0) * -y⁻¹) y :=
      (tt_cap_hasDeriv b (ttLog y)).comp y (tt_log_deriv hy)
    have hp : HasDerivAt (fun z => z * ttCap b (ttLog z))
        (1 * ttCap b (ttLog y) + y * ((if ttLog y ≤ b then FFun (ttLog y) - MFun (ttLog y) + (MFun b - FFun b) * Real.exp (ttLog y - b) else 0) * -y⁻¹)) y :=
      (hasDerivAt_id' y).mul hc
    convert hp using 1
    by_cases h : ttLog y ≤ b
    · rw [if_pos h, min_eq_left h]
      unfold ttCap; rw [if_pos h]
      field_simp [hy.ne']; ring
    · rw [if_neg h, min_eq_right (le_of_not_ge h)]
      unfold ttCap; rw [if_neg h]; ring
  have hg_conv : ConvexOn ℝ (Ioi 0) (fun y => y * ttCap b (ttLog y)) := by
    have hmono : MonotoneOn (deriv (fun y => y * ttCap b (ttLog y))) (interior (Ioi 0)) := by
      intro y₁ hy₁ y₂ hy₂ h12
      rw [(hg_deriv y₁ (interior_subset hy₁)).deriv, (hg_deriv y₂ (interior_subset hy₂)).deriv]
      have hlog_le : ttLog y₂ ≤ ttLog y₁ := by
        unfold ttLog; linarith [Real.log_le_log (interior_subset hy₁) h12]
      exact tt_M_antitone (min_le_min_right b hlog_le)
    exact hmono.convexOn_of_deriv (convex_Ioi 0) (continuousOn_id.mul hcomp_c1.continuousOn)
      (fun y hy => (hg_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
  exact ⟨tt_M_continuous, hcomp_c1, hg_conv, fun y hy => (hg_deriv y hy).deriv⟩

private lemma tt_P_c1 : ContDiff ℝ 1 PFun := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (tt_P_deriv s).differentiableAt, ?_⟩
  rw [show deriv PFun = fun s => Real.sqrt (MFun s) from funext fun s => (tt_P_deriv s).deriv]
  exact tt_M_continuous.sqrt

private lemma tt_slope_budget {a : ℝ} (ha : ttThreshold ≤ a) (s : ℝ) :
    MFun s + ((1 / 6) / a) * (ttCut a s) ^ 2 ≤ MFun (min s (a / 2)) := by
  have ha₀ : 0 < a := lt_of_lt_of_le tt_threshold_pos ha
  by_cases hs : s ≤ a
  · rw [tt_cut_zero ha₀ hs, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
    exact tt_M_antitone (min_le_left _ _)
  · have hsa : a ≤ s := le_of_not_ge hs
    have hcut : (ttCut a s) ^ 2 ≤ 1 := by nlinarith [tt_cut_nonneg a s, tt_cut_le_one a s]
    rw [min_eq_right (by linarith : a / 2 ≤ s)]
    linarith only [mul_le_mul_of_nonneg_left hcut (by positivity : 0 ≤ (1 / 6 : ℝ) / a), tt_M_gap ha hsa]

private lemma tt_deriv_budget {a : ℝ} (ha : ttThreshold ≤ a) (y : ℝ) (hy : 0 < y) :
    (deriv (fun z => PFun (ttLog z)) y) ^ 2 + (deriv (fun z => ttRamp a (ttLog z)) y) ^ 2 ≤
      deriv (fun z => z * ttCap (a / 2) (ttLog z)) y / y ^ 2 := by
  have ha₀ : 0 < a := lt_of_lt_of_le tt_threshold_pos ha
  have hp : HasDerivAt (fun z => PFun (ttLog z)) (Real.sqrt (MFun (ttLog y)) * (-y⁻¹)) y :=
    (tt_P_deriv (ttLog y)).comp y (tt_log_deriv hy)
  have hr : HasDerivAt (fun z => ttRamp a (ttLog z)) (Real.sqrt ((1 / 6) / a) * ttCut a (ttLog y) * (-y⁻¹)) y :=
    (tt_ramp_deriv a (ttLog y)).comp y (tt_log_deriv hy)
  rw [hp.deriv, hr.deriv, (tt_cap_calculus (a / 2)).2.2.2 y hy]
  simp only [mul_pow, neg_sq, inv_pow, Real.sq_sqrt (tt_M_pos _).le,
    Real.sq_sqrt (by positivity : 0 ≤ (1 / 6 : ℝ) / a)]
  rw [← add_mul, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (tt_slope_budget ha _) (sq_nonneg y)

private abbrev TTMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private def ttSq {n : ℕ} (B : TTMat n) : ℝ := ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2

private def ttMix {n : ℕ} (A : TTMat n) (hA : A.IsHermitian) (x : Vec n) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ r : Fin n, (hA.eigenvectorUnitary.val i r) ^ 2 * f (hA.eigenvalues r) ((x i) ^ 2 / 2)

private lemma tt_orthogonal {n : ℕ} {A : TTMat n} (hA : A.IsHermitian) :
    let U := hA.eigenvectorUnitary.val
    Matrix.transpose U * U = 1 ∧ U * Matrix.transpose U = 1 := by
  let U := hA.eigenvectorUnitary.val
  have ht : star U = Matrix.transpose U := by ext i j; simp
  change Matrix.transpose U * U = 1 ∧ U * Matrix.transpose U = 1
  rw [← ht]; exact ⟨hA.eigenvectorUnitary.property.1, hA.eigenvectorUnitary.property.2⟩

private lemma tt_spectral_id {n : ℕ} (A : TTMat n) (hA : A.IsHermitian) : symMatFun A hA id = A := by
  unfold symMatFun
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.spectral_theorem.symm

private lemma tt_spectral_mul {n : ℕ} (A : TTMat n) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    symMatFun A hA f * hA.eigenvectorUnitary.val =
      hA.eigenvectorUnitary.val * Matrix.diagonal (fun i => f (hA.eigenvalues i)) := by
  unfold symMatFun; rw [Matrix.mul_assoc, (tt_orthogonal hA).1, Matrix.mul_one]

private lemma tt_spectral_comp {n : ℕ} (A : TTMat n) (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    symMatFun (symMatFun A hA f) (symMatFun_isHermitian A hA f) g = symMatFun A hA (fun y => g (f y)) := by
  let B := symMatFun A hA f
  let hB : B.IsHermitian := symMatFun_isHermitian A hA f
  let U := hA.eigenvectorUnitary.val
  let W := hB.eigenvectorUnitary.val
  let d := fun i => f (hA.eigenvalues i)
  let e := hB.eigenvalues
  have hu' : U * Matrix.transpose U = 1 := (tt_orthogonal hA).2
  have hw : Matrix.transpose W * W = 1 := (tt_orthogonal hB).1
  have hw' : W * Matrix.transpose W = 1 := (tt_orthogonal hB).2
  have hb : B * U = U * Matrix.diagonal d := tt_spectral_mul A hA f
  have hb' : Matrix.transpose W * B = Matrix.diagonal e * Matrix.transpose W := by
    have hdec : W * Matrix.diagonal e * Matrix.transpose W = B := tt_spectral_id B hB
    calc Matrix.transpose W * B = Matrix.transpose W * (W * Matrix.diagonal e * Matrix.transpose W) :=
          congrArg (Matrix.transpose W * ·) hdec.symm
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hw, Matrix.one_mul]
  have hde : Matrix.diagonal e * (Matrix.transpose W * U) = (Matrix.transpose W * U) * Matrix.diagonal d := by
    rw [← Matrix.mul_assoc, ← hb', Matrix.mul_assoc, hb, ← Matrix.mul_assoc]
  have hfg : Matrix.diagonal (fun i => g (e i)) * (Matrix.transpose W * U) =
      (Matrix.transpose W * U) * Matrix.diagonal (fun i => g (d i)) := by
    ext i j
    have hij := congrArg (fun M : TTMat n => M i j) hde
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hz : (Matrix.transpose W * U) i j = 0
    · simp [hz]
    · rw [mul_right_cancel₀ hz (hij.trans (mul_comm _ _)), mul_comm]
  change W * Matrix.diagonal (fun i => g (e i)) * Matrix.transpose W =
    U * Matrix.diagonal (fun i => g (d i)) * Matrix.transpose U
  calc _ = W * Matrix.diagonal (fun i => g (e i)) * Matrix.transpose W * (U * Matrix.transpose U) := by
          rw [hu', Matrix.mul_one]
    _ = W * (Matrix.diagonal (fun i => g (e i)) * (Matrix.transpose W * U)) * Matrix.transpose U := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hfg]; simp only [← Matrix.mul_assoc, hw', Matrix.one_mul]

private lemma tt_sq_mul {n : ℕ} (B U : TTMat n) (hu : U * Matrix.transpose U = 1) :
    ttSq (B * U) = ttSq B := by
  have h : B * U * Matrix.transpose (B * U) = B * Matrix.transpose B := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hu, Matrix.one_mul]
  have ht := congrArg Matrix.trace h
  have htr : ∀ M : TTMat n, (M * Matrix.transpose M).trace = ttSq M := fun M => by
    simp [Matrix.trace, ttSq, Matrix.mul_apply, sq]
  rwa [htr, htr] at ht

private lemma tt_sq_mul_left {n : ℕ} (U B : TTMat n) (hu : Matrix.transpose U * U = 1) :
    ttSq (U * B) = ttSq B := by
  have h : Matrix.transpose (U * B) * (U * B) = Matrix.transpose B * B := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.transpose U), hu, Matrix.one_mul]
  have ht := congrArg Matrix.trace h
  have htr : ∀ M : TTMat n, (Matrix.transpose M * M).trace = ttSq M := fun M => by
    unfold Matrix.trace ttSq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_apply, sq]
  rwa [htr, htr] at ht

/-- **Spectral Contraction Inequality:**
If `|φ u - φ v| ≤ |ψ u - ψ v|` for all `u, v`, then `‖φ(A) - φ(B)‖_F² ≤ ‖ψ(A) - ψ(B)‖_F²`
for any two real symmetric matrices `A, B`. -/
private lemma tt_spectral_contraction {n : ℕ} (A B : TTMat n) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (φ ψ : ℝ → ℝ) (hlip : ∀ u v, |φ u - φ v| ≤ |ψ u - ψ v|) :
    ttSq (symMatFun A hA φ - symMatFun B hB φ) ≤ ttSq (symMatFun A hA ψ - symMatFun B hB ψ) := by
  let U := hA.eigenvectorUnitary.val
  let V := hB.eigenvectorUnitary.val
  have hrot : ∀ (f : ℝ → ℝ), ttSq (symMatFun A hA f - symMatFun B hB f) =
      ∑ r : Fin n, ∑ s : Fin n, (Matrix.transpose U * V) r s ^ 2 * (f (hA.eigenvalues r) - f (hB.eigenvalues s)) ^ 2 := fun f => by
    rw [← tt_sq_mul _ V (tt_orthogonal hB).2,
      ← tt_sq_mul_left (Matrix.transpose U) _ (by rw [Matrix.transpose_transpose]; exact (tt_orthogonal hA).2)]
    have hmat : Matrix.transpose U * ((symMatFun A hA f - symMatFun B hB f) * V) =
        Matrix.diagonal (fun r => f (hA.eigenvalues r)) * (Matrix.transpose U * V) -
        (Matrix.transpose U * V) * Matrix.diagonal (fun s => f (hB.eigenvalues s)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, tt_spectral_mul B hB f]
      congr 1
      · unfold symMatFun
        calc Matrix.transpose U * (U * Matrix.diagonal (fun r => f (hA.eigenvalues r)) * Matrix.transpose U * V)
            = (Matrix.transpose U * U) * Matrix.diagonal (fun r => f (hA.eigenvalues r)) * (Matrix.transpose U * V) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun r => f (hA.eigenvalues r)) * (Matrix.transpose U * V) := by
              rw [(tt_orthogonal hA).1, Matrix.one_mul]
      · simp only [Matrix.mul_assoc]; rfl
    rw [hmat]; unfold ttSq
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  rw [hrot φ, hrot ψ]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← sq_abs (φ (hA.eigenvalues r) - φ (hB.eigenvalues s)),
    ← sq_abs (ψ (hA.eigenvalues r) - ψ (hB.eigenvalues s))]
  exact pow_le_pow_left₀ (abs_nonneg _) (hlip _ _) 2

private lemma tt_mix_sq {n : ℕ} (A : TTMat n) (hA : A.IsHermitian) (x : Vec n) (f g : ℝ → ℝ) :
    ttMix A hA x (fun s u => (f s - g u) ^ 2) =
      ttSq (symMatFun A hA f - Matrix.diagonal (fun i => g ((x i) ^ 2 / 2))) := by
  rw [← tt_sq_mul _ _ (tt_orthogonal hA).2, Matrix.sub_mul, tt_spectral_mul]
  unfold ttMix ttSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring

private lemma tt_mix_left {n : ℕ} (A : TTMat n) (hA : A.IsHermitian) (x : Vec n) (f : ℝ → ℝ) :
    ttMix A hA x (fun s _ => f s) = (symMatFun A hA f).trace := by
  unfold ttMix symMatFun Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring

private lemma tt_mix_right {n : ℕ} (A : TTMat n) (hA : A.IsHermitian) (x : Vec n) (f : ℝ → ℝ) :
    ttMix A hA x (fun _ u => f u) = ∑ i : Fin n, f ((x i) ^ 2 / 2) := by
  unfold ttMix
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : ∑ r : Fin n, (hA.eigenvectorUnitary.val i r) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, pow_two] using congrArg (fun M : TTMat n => M i i) (tt_orthogonal hA).2
  rw [← Finset.sum_mul, hr, one_mul]

private lemma tt_mix_bound {n : ℕ} (A : TTMat n) (hA : A.IsHermitian) (x : Vec n) (a C : ℝ)
    (hc : ∀ s u : ℝ, 0 ≤ u →
      ttCap (a / 2) s ≤ ttRef s u + (4 / 3) * (PFun s - PFun u) ^ 2 +
        C * (jFun s - jFun u) ^ 2 + Real.exp (-(1 / 16) * a) * ttTail u) :
    (symMatFun A hA (ttCap (a / 2))).trace ≤
      ttMix A hA x ttRef +
        (4 / 3) * ttSq (symMatFun A hA PFun - Matrix.diagonal (fun i => PFun ((x i) ^ 2 / 2))) +
        C * ttSq (symMatFun A hA jFun - J0Mat n x) +
        Real.exp (-(1 / 16) * a) * ∑ i : Fin n, ttTail ((x i) ^ 2 / 2) := by
  unfold J0Mat
  rw [← tt_mix_left A hA x, ← tt_mix_sq A hA x PFun PFun,
    ← tt_mix_sq A hA x jFun jFun, ← tt_mix_right A hA x ttTail]
  simp only [ttMix, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => ?_
  have h := mul_le_mul_of_nonneg_left (hc (hA.eigenvalues r) ((x i) ^ 2 / 2) (by positivity))
    (sq_nonneg (hA.eigenvectorUnitary.val i r))
  linarith only [h]

private lemma tt_trace_nonneg {n : ℕ} (A : TTMat n) (hA : A.IsHermitian) (x : Vec n) (b : ℝ) :
    0 ≤ (symMatFun A hA (ttCap b)).trace := by
  rw [← tt_mix_left A hA x]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (tt_cap_nonneg _ _)

private lemma tt_eigenvalue_pos {n : ℕ} {A : TTMat n} (hA : A.IsHermitian) {m : ℝ} (hm : 0 < m)
    (hlo : matLE (m • (1 : TTMat n)) A) (r : Fin n) : 0 < hA.eigenvalues r := by
  let U := hA.eigenvectorUnitary.val
  have hu : Matrix.transpose U * U = 1 := (tt_orthogonal hA).1
  have hd : A * U = U * Matrix.diagonal hA.eigenvalues := by
    have h := tt_spectral_mul A hA id; rwa [tt_spectral_id] at h
  have he (B : TTMat n) : (∑ i : Fin n, ∑ j : Fin n, U i r * B i j * U j r) = (Matrix.transpose U * (B * U)) r r := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hl := hlo (fun i => U i r)
  rw [he, he, hd, ← Matrix.mul_assoc (Matrix.transpose U) U, hu, Matrix.one_mul, Matrix.diagonal_apply_eq] at hl
  have hmU : (m • (1 : TTMat n)) * U = m • U := by rw [smul_mul_assoc, one_mul]
  rw [hmU, mul_smul_comm, hu] at hl
  exact hm.trans_le (by simpa using hl)

private lemma tt_j_log {y : ℝ} (hy : 0 < y) : jFun (ttLog y) = y := by
  unfold jFun ttLog; rw [neg_sub, Real.exp_sub, Real.exp_log hy, Real.exp_log tt_c0_pos]
  field_simp [tt_c0_pos.ne']

private lemma tt_j_spectral {n : ℕ} {A : TTMat n} (hA : A.IsHermitian) {m : ℝ} (hm : 0 < m)
    (hlo : matLE (m • (1 : TTMat n)) A) :
    symMatFun (symMatFun A hA ttLog) (symMatFun_isHermitian A hA ttLog) jFun = A := by
  rw [tt_spectral_comp]
  have he : (fun i => jFun (ttLog (hA.eigenvalues i))) = hA.eigenvalues :=
    funext fun i => tt_j_log (tt_eigenvalue_pos hA hm hlo i)
  calc _ = symMatFun A hA id := by unfold symMatFun; rw [he]; rfl
    _ = A := tt_spectral_id A hA

private def ttPField {n : ℕ} (S : Vec n → TTMat n) (hS : ∀ x, (S x).IsHermitian) (x : Vec n) : TTMat n :=
  symMatFun (S x) (hS x) PFun

private def ttDField {n : ℕ} (S : Vec n → TTMat n) (hS : ∀ x, (S x).IsHermitian) (x : Vec n) : TTMat n :=
  ttPField S hS x - Matrix.diagonal (fun i => PFun ((x i) ^ 2 / 2))

private def ttZField {n : ℕ} (S : Vec n → TTMat n) (hS : ∀ x, (S x).IsHermitian) (a : ℝ) (x : Vec n) : TTMat n :=
  symMatFun (S x) (hS x) (fun s => max (s - 2 * a) 0)

private def ttCapTrace {n : ℕ} (S : Vec n → TTMat n) (hS : ∀ x, (S x).IsHermitian) (a : ℝ) (x : Vec n) : ℝ :=
  (symMatFun (S x) (hS x) (ttCap (a / 2))).trace

private lemma tt_ramp_energy {n : ℕ} (hn : 1 ≤ n)
    {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    {a : ℝ} (ha : ttThreshold ≤ a) :
    let J := jacobianMat T
    let hJ := fun x => (hT.jac_bounds x).1
    let S := SMat J hJ
    let hS := SMat_isHermitian J hJ
    ((1 / 6) / a) * matGradL2Sq (ttZField S hS a) ≤
      matGradL2Sq (fun x => symMatFun (S x) (hS x) (ttRamp a)) := by
  let J := jacobianMat T
  let hJ := fun x => (hT.jac_bounds x).1
  let S := SMat J hJ
  let hS := SMat_isHermitian J hJ
  let Z := ttZField S hS a
  let R := fun x => symMatFun (S x) (hS x) (ttRamp a)
  have ha₀ : 0 < a := lt_of_lt_of_le tt_threshold_pos ha
  -- Scalar contraction: `√((1/6)/a) * |max (u - 2a) 0 - max (v - 2a) 0| ≤ |ttRamp a u - ttRamp a v|`
  have hlip : ∀ u v : ℝ,
      |Real.sqrt ((1 / 6) / a) * max (u - 2 * a) 0 - Real.sqrt ((1 / 6) / a) * max (v - 2 * a) 0| ≤
        |ttRamp a u - ttRamp a v| := by
    have hord : ∀ u v : ℝ, v ≤ u →
        Real.sqrt ((1 / 6) / a) * (max (u - 2 * a) 0 - max (v - 2 * a) 0) ≤ ttRamp a u - ttRamp a v := by
      intro u v hvu
      unfold ttRamp
      rw [← mul_sub, intervalIntegral.integral_interval_sub_left
        ((tt_cut_cont a).intervalIntegrable 0 u) ((tt_cut_cont a).intervalIntegrable 0 v)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      by_cases hu : u ≤ 2 * a
      · have hv : v ≤ 2 * a := hvu.trans hu
        rw [max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hv), sub_self]
        exact intervalIntegral.integral_nonneg hvu fun r _ => tt_cut_nonneg a r
      · push Not at hu
        let w : ℝ := max v (2 * a)
        have hvw : v ≤ w := le_max_left _ _
        have hwu : w ≤ u := max_le hvu hu.le
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((tt_cut_cont a).intervalIntegrable (μ := volume) v w)
          ((tt_cut_cont a).intervalIntegrable (μ := volume) w u)]
        have h1 : 0 ≤ ∫ r in v..w, ttCut a r :=
          intervalIntegral.integral_nonneg hvw fun r _ => tt_cut_nonneg a r
        have h2 : ∫ r in w..u, ttCut a r = u - w := by
          have hcongr : ∫ r in w..u, ttCut a r = ∫ _r in w..u, (1 : ℝ) :=
            intervalIntegral.integral_congr fun r hr => by
              rw [uIcc_of_le hwu] at hr
              exact tt_cut_one ha₀ ((le_max_right v (2 * a)).trans hr.1)
          rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
        have hdiff : max (u - 2 * a) 0 - max (v - 2 * a) 0 = u - w := by
          rw [max_eq_left (by linarith : 0 ≤ u - 2 * a)]
          rcases le_total v (2 * a) with hv | hv
          · rw [max_eq_right (sub_nonpos.mpr hv), show w = 2 * a from max_eq_right hv]; ring
          · rw [max_eq_left (sub_nonneg.mpr hv), show w = v from max_eq_left hv]; ring
        linarith
    intro u v
    rcases le_total v u with hvu | huv
    · have h1 := hord u v hvu
      have hnn1 : 0 ≤ Real.sqrt ((1 / 6) / a) * max (u - 2 * a) 0 - Real.sqrt ((1 / 6) / a) * max (v - 2 * a) 0 := by
        rw [← mul_sub]; exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (max_le_max (sub_le_sub_right hvu _) le_rfl))
      have hnn2 : 0 ≤ ttRamp a u - ttRamp a v := by linarith
      rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]; linarith
    · rw [abs_sub_comm, abs_sub_comm (ttRamp a u)]
      have h1 := hord v u huv
      have hnn1 : 0 ≤ Real.sqrt ((1 / 6) / a) * max (v - 2 * a) 0 - Real.sqrt ((1 / 6) / a) * max (u - 2 * a) 0 := by
        rw [← mul_sub]; exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (max_le_max (sub_le_sub_right huv _) le_rfl))
      have hnn2 : 0 ≤ ttRamp a v - ttRamp a u := by linarith
      rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]; linarith
  -- Pointwise gradient domination at every `x` and `k`!
  have hR_cd : ∀ i j, ContDiff ℝ 1 (fun x => R x i j) := by
    have hcomp : ∀ x, R x = symMatFun (J x) (hJ x) (fun y => ttRamp a (ttLog y)) := fun x =>
      tt_spectral_comp (J x) (hJ x) ttLog (ttRamp a)
    have hc := (symMatFun_contDiff_one_and_deriv hT (fun y => ttRamp a (ttLog y))
      ((tt_ramp_c1 a).comp_contDiffOn tt_log_c1)).1
    intro i j
    have heq : (fun x => R x i j) = fun x => symMatFun (J x) (hJ x) (fun y => ttRamp a (ttLog y)) i j :=
      funext fun x => congrFun (congrFun (hcomp x) i) j
    rw [heq]; exact hc i j
  have hpt : ∀ x k, ((1 / 6) / a) * ∑ i : Fin n, ∑ j : Fin n, (matPartialDeriv Z k x i j) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, (matPartialDeriv R k x i j) ^ 2 := by
    intro x k
    -- For every `t ≠ 0`, `((1/6)/a) * ∑_{i,j} ((Z(x + t e_k) - Z(x))/t)² ≤ ∑_{i,j} ((R(x + t e_k) - R(x))/t)²`
    have hdiff_t : ∀ t : ℝ, t ≠ 0 →
        ((1 / 6) / a) * ∑ i : Fin n, ∑ j : Fin n, ((Z (x + t • stdBasis k) i j - Z x i j) / t) ^ 2 ≤
          ∑ i : Fin n, ∑ j : Fin n, ((R (x + t • stdBasis k) i j - R x i j) / t) ^ 2 := fun t ht => by
      have hsc := tt_spectral_contraction (S (x + t • stdBasis k)) (S x) (hS _) (hS _)
        (fun s => Real.sqrt ((1 / 6) / a) * max (s - 2 * a) 0) (ttRamp a) hlip
      have hZ_scale : ∀ y, symMatFun (S y) (hS y) (fun s => Real.sqrt ((1 / 6) / a) * max (s - 2 * a) 0) =
          Real.sqrt ((1 / 6) / a) • Z y := fun y => by
        dsimp only [Z, ttZField]; unfold symMatFun
        have hd : Matrix.diagonal (fun i => Real.sqrt ((1 / 6) / a) * max ((hS y).eigenvalues i - 2 * a) 0) =
            Real.sqrt ((1 / 6) / a) • Matrix.diagonal (fun i => max ((hS y).eigenvalues i - 2 * a) 0) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul]
      rw [hZ_scale, hZ_scale] at hsc
      have hLHS : ttSq (Real.sqrt ((1 / 6) / a) • Z (x + t • stdBasis k) - Real.sqrt ((1 / 6) / a) • Z x) =
          ((1 / 6) / a) * ∑ i : Fin n, ∑ j : Fin n, (Z (x + t • stdBasis k) i j - Z x i j) ^ 2 := by
        unfold ttSq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← mul_sub, mul_pow,
          Real.sq_sqrt (by positivity : 0 ≤ (1 / 6 : ℝ) / a)]
      rw [hLHS] at hsc
      have hdiv := div_le_div_of_nonneg_right hsc (sq_nonneg t)
      have hL2 : ((1 / 6) / a) * (∑ i : Fin n, ∑ j : Fin n, (Z (x + t • stdBasis k) i j - Z x i j) ^ 2) / t ^ 2 =
          ((1 / 6) / a) * ∑ i : Fin n, ∑ j : Fin n, ((Z (x + t • stdBasis k) i j - Z x i j) / t) ^ 2 := by
        rw [mul_div_assoc, Finset.sum_div]; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => (div_pow _ _ 2).symm
      have hR2 : ttSq (R (x + t • stdBasis k) - R x) / t ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, ((R (x + t • stdBasis k) i j - R x i j) / t) ^ 2 := by
        unfold ttSq; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => (div_pow _ _ 2).symm
      rwa [hL2, hR2] at hdiv
    -- RHS tends to `∑_{i,j} (matPartialDeriv R k x i j)²` as `t → 0`
    have hR_lim : Tendsto (fun t : ℝ => ∑ i : Fin n, ∑ j : Fin n, ((R (x + t • stdBasis k) i j - R x i j) / t) ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (∑ i : Fin n, ∑ j : Fin n, (matPartialDeriv R k x i j) ^ 2)) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      have hfd := ((hR_cd i j).differentiable (by simp) x).hasFDerivAt
      have hl : HasDerivAt (fun t : ℝ => x + t • stdBasis k) (stdBasis k) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (stdBasis k)).const_add x
      have hx0 : x + (0 : ℝ) • stdBasis k = x := by simp
      have hd : HasDerivAt (fun t : ℝ => R (x + t • stdBasis k) i j) (matPartialDeriv R k x i j) 0 := by
        simpa [Function.comp_def, matPartialDeriv, partialDeriv] using
          (show HasFDerivAt (fun y => R y i j) (fderiv ℝ (fun y => R y i j) x) (x + (0 : ℝ) • stdBasis k) by rwa [hx0]).comp_hasDerivAt 0 hl
      have hsl := hasDerivAt_iff_tendsto_slope.mp hd
      have hsl' : Tendsto (fun t : ℝ => (R (x + t • stdBasis k) i j - R x i j) / t) (𝓝[≠] 0) (𝓝 (matPartialDeriv R k x i j)) :=
        hsl.congr fun t => by simp [slope_def_field]
      exact hsl'.pow 2
    -- For each `i, j` and `δ > 0`, eventually `((Z (x + t e_k) i j - Z x i j) / t)^2 ≥ (matPartialDeriv Z k x i j)^2 - δ`!
    have hZ_ev : ∀ (i j : Fin n) (δ : ℝ), 0 < δ →
        ∀ᶠ t in 𝓝[≠] (0 : ℝ), (matPartialDeriv Z k x i j) ^ 2 - δ ≤ ((Z (x + t • stdBasis k) i j - Z x i j) / t) ^ 2 := by
      intro i j δ hδ
      by_cases hdiff : DifferentiableAt ℝ (fun y => Z y i j) x
      · have hl : HasDerivAt (fun t : ℝ => x + t • stdBasis k) (stdBasis k) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (stdBasis k)).const_add x
        have hx0 : x + (0 : ℝ) • stdBasis k = x := by simp
        have hfd := hdiff.hasFDerivAt
        have hd : HasDerivAt (fun t : ℝ => Z (x + t • stdBasis k) i j) (matPartialDeriv Z k x i j) 0 := by
          simpa [Function.comp_def, matPartialDeriv, partialDeriv] using
            (show HasFDerivAt (fun y => Z y i j) (fderiv ℝ (fun y => Z y i j) x) (x + (0 : ℝ) • stdBasis k) by rwa [hx0]).comp_hasDerivAt 0 hl
        have hsl : Tendsto (fun t : ℝ => ((Z (x + t • stdBasis k) i j - Z x i j) / t) ^ 2)
            (𝓝[≠] 0) (𝓝 ((matPartialDeriv Z k x i j) ^ 2)) :=
          ((hasDerivAt_iff_tendsto_slope.mp hd).congr fun t => by simp [slope_def_field]).pow 2
        filter_upwards [hsl.eventually (Ioi_mem_nhds (by linarith : (matPartialDeriv Z k x i j) ^ 2 - δ < (matPartialDeriv Z k x i j) ^ 2))] with t ht
        exact ht.le
      · have h0 : matPartialDeriv Z k x i j = 0 := by
          unfold matPartialDeriv partialDeriv; rw [Matrix.of_apply, fderiv_zero_of_not_differentiableAt hdiff]; simp
        rw [h0, zero_pow (by norm_num : 2 ≠ 0)]
        exact Eventually.of_forall fun t => by linarith [sq_nonneg ((Z (x + t • stdBasis k) i j - Z x i j) / t)]
    -- Combine via `le_of_forall_pos_le_add`!
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hcoeff_pos : 0 < (1 / 6 : ℝ) / a := by positivity
    let δ : ℝ := ε / (((1 / 6) / a) * ((n : ℝ) * (n : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    have hall_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        ∀ i j : Fin n, (matPartialDeriv Z k x i j) ^ 2 - δ ≤ ((Z (x + t • stdBasis k) i j - Z x i j) / t) ^ 2 := by
      have : ∀ i : Fin n, ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ j : Fin n,
          (matPartialDeriv Z k x i j) ^ 2 - δ ≤ ((Z (x + t • stdBasis k) i j - Z x i j) / t) ^ 2 := fun i =>
        eventually_all.mpr fun j => hZ_ev i j δ hδ_pos
      exact eventually_all.mpr this
    have hge_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        ((1 / 6) / a) * (∑ i : Fin n, ∑ j : Fin n, (matPartialDeriv Z k x i j) ^ 2) - ε ≤
          ∑ i : Fin n, ∑ j : Fin n, ((R (x + t • stdBasis k) i j - R x i j) / t) ^ 2 := by
      filter_upwards [hall_ev, self_mem_nhdsWithin] with t ht htne
      have hsum : (∑ i : Fin n, ∑ j : Fin n, (matPartialDeriv Z k x i j) ^ 2) - (n : ℝ) * (n : ℝ) * δ ≤
          ∑ i : Fin n, ∑ j : Fin n, ((Z (x + t • stdBasis k) i j - Z x i j) / t) ^ 2 := by
        have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
          Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => ht i j
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum hcoeff_pos.le
      have hε_ge : ((1 / 6) / a) * ((n : ℝ) * (n : ℝ) * δ) ≤ ε := by
        dsimp only [δ]
        have hden_pos : 0 < ((1 / 6) / a) * ((n : ℝ) * (n : ℝ) + 1) := by positivity
        rw [← mul_assoc, mul_div_assoc', div_le_iff₀ hden_pos]
        nlinarith [hcoeff_pos, hε]
      linarith [hdiff_t t htne]
    have hlim := ge_of_tendsto hR_lim hge_ev
    linarith
  -- Integrate `hpt` over `stdGaussianMeasure n`
  unfold matGradL2Sq
  by_cases hiZ : Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv Z k x i j) ^ 2) (stdGaussianMeasure n)
  · have hiR : Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv R k x i j) ^ 2) (stdGaussianMeasure n) := by
      have hR_eq : R = fun x => symMatFun (J x) (hJ x) (fun y => ttRamp a (ttLog y)) :=
        funext fun x => tt_spectral_comp (J x) (hJ x) ttLog (ttRamp a)
      rw [hR_eq]
      exact symMatFun_grad_integrable hn hV hf hT (fun y => ttRamp a (ttLog y))
        ((tt_ramp_c1 a).comp_contDiffOn tt_log_c1)
    have hpt_all : ∀ x, ((1 / 6) / a) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv Z k x i j) ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv R k x i j) ^ 2 := fun x => by
      have hswap : ∀ A : Vec n → TTMat n,
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv A k x i j) ^ 2) =
            ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (matPartialDeriv A k x i j) ^ 2 := fun A => by
        calc ∑ i, ∑ j, ∑ k, (matPartialDeriv A k x i j) ^ 2
            = ∑ i, ∑ k, ∑ j, (matPartialDeriv A k x i j) ^ 2 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k, ∑ i, ∑ j, (matPartialDeriv A k x i j) ^ 2 := Finset.sum_comm
      rw [hswap Z, hswap R, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hpt x k
    have hm := integral_mono (hiZ.const_mul ((1 / 6) / a)) hiR hpt_all
    rw [integral_const_mul] at hm
    have h1 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 / (n : ℝ))
    linarith
  · change ((1 / 6) / a) * ((1 / (n : ℝ)) * ∫ x, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv Z k x i j) ^ 2 ∂stdGaussianMeasure n) ≤ _
    rw [integral_undef hiZ, mul_zero, mul_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ### Part 3: Gaussian Tail Integral Bound (`tt_gaussian_tail`) -/

private lemma tt_stdGaussian_aemeas (n : ℕ) :
    AEMeasurable (fun x : Vec n => ENNReal.ofReal (stdGaussianDensity n x)) volume := by
  have hc : Continuous (stdGaussianDensity n) := by
    unfold stdGaussianDensity
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_eucSqNorm.neg.div_const 2))
  exact (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable

private lemma tt_stdGaussian_fac (n : ℕ) (x : Vec n) :
    stdGaussianDensity n x = ∏ j : Fin n, stdGaussianDensity1D (x j) := by
  unfold stdGaussianDensity stdGaussianDensity1D eucSqNorm
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 : (2 * Real.pi) ^ (-(n : ℝ) / 2) = (1 / Real.sqrt (2 * Real.pi)) ^ n := by
    rw [div_pow, one_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpi.le,
      one_div, ← Real.rpow_neg hpi.le]
    congr 1; ring
  have h2 : -(∑ j : Fin n, x j ^ 2) / 2 = ∑ j : Fin n, -(x j ^ 2 / 2) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]

private lemma tt_gaussian_tail :
    ∃ L : ℝ, 0 < L ∧ ∀ (n : ℕ), 1 ≤ n →
      Integrable (fun x : Vec n => ∑ i : Fin n, ttTail ((x i) ^ 2 / 2)) (stdGaussianMeasure n) ∧
      (1 / (n : ℝ)) * (∫ x : Vec n, ∑ i : Fin n, ttTail ((x i) ^ 2 / 2) ∂(stdGaussianMeasure n)) ≤ L := by
  refine ⟨3, by norm_num, fun n hn => ?_⟩
  have h1D_int : Integrable stdGaussianDensity1D volume := by
    have hrew : stdGaussianDensity1D = fun t => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * t ^ 2) := by
      ext t; unfold stdGaussianDensity1D; congr 2; ring
    rw [hrew]; exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have h1D_mass : (∫ t : ℝ, stdGaussianDensity1D t) = 1 := by
    have hrew : stdGaussianDensity1D = fun t => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * t ^ 2) := by
      ext t; unfold stdGaussianDensity1D; congr 2; ring
    rw [hrew, integral_const_mul, integral_gaussian (1 / 2)]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, one_div, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  have h1D_tail : Integrable (fun t : ℝ => ttTail (t ^ 2 / 2) * stdGaussianDensity1D t) volume ∧
      (∫ t : ℝ, ttTail (t ^ 2 / 2) * stdGaussianDensity1D t) ≤ 3 := by
    have hrew : (fun t : ℝ => ttTail (t ^ 2 / 2) * stdGaussianDensity1D t) =
        fun t => stdGaussianDensity1D t + (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 4) * t ^ 2) := by
      ext t; unfold ttTail stdGaussianDensity1D
      rw [add_mul, one_mul, mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have he4 : Integrable (fun t : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 4) * t ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
    rw [hrew]
    refine ⟨h1D_int.add he4, ?_⟩
    rw [integral_add h1D_int he4, h1D_mass, integral_const_mul, integral_gaussian (1 / 4)]
    have hrt : (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.pi / (1 / 4)) = Real.sqrt 2 := by
      have hsq : Real.sqrt (Real.pi / (1 / 4)) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
        rw [show Real.pi / (1 / 4 : ℝ) = 2 * (2 * Real.pi) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hsq, one_div, mul_comm (Real.sqrt 2), ← mul_assoc,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne', one_mul]
    rw [hrt]
    have hrt2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hmeas_g := tt_stdGaussian_aemeas n
  have hfac := tt_stdGaussian_fac n
  have hcoord : ∀ i : Fin n, Integrable (fun x : Vec n => ttTail ((x i) ^ 2 / 2)) (stdGaussianMeasure n) ∧
      (∫ x : Vec n, ttTail ((x i) ^ 2 / 2) ∂(stdGaussianMeasure n)) ≤ 3 := fun i => by
    have hprod : (fun x : Vec n => (ENNReal.ofReal (stdGaussianDensity n x)).toReal • ttTail ((x i) ^ 2 / 2)) =
        fun x => ∏ j : Fin n, (if j = i then ttTail ((x j) ^ 2 / 2) * stdGaussianDensity1D (x j) else stdGaussianDensity1D (x j)) := by
      ext x
      have hnn : 0 ≤ stdGaussianDensity n x := by unfold stdGaussianDensity; positivity
      rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, hfac x, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have herase : ∏ j ∈ Finset.univ.erase i,
            (if j = i then ttTail ((x j) ^ 2 / 2) * stdGaussianDensity1D (x j) else stdGaussianDensity1D (x j)) =
          ∏ j ∈ Finset.univ.erase i, stdGaussianDensity1D (x j) :=
        Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.mem_erase.mp hj).1]
      rw [herase]; ring
    let F : Fin n → ℝ → ℝ := fun j t => if j = i then ttTail (t ^ 2 / 2) * stdGaussianDensity1D t else stdGaussianDensity1D t
    have hi : Integrable (fun x : Vec n => ttTail ((x i) ^ 2 / 2)) (stdGaussianMeasure n) := by
      rw [stdGaussianMeasure, lawOfDensity, integrable_withDensity_iff_integrable_smul₀' hmeas_g
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hprod]
      change Integrable (fun x : Fin n → ℝ => ∏ j : Fin n, F j (x j))
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      refine Integrable.fintype_prod (f := F) fun j => ?_
      dsimp only [F]; by_cases hji : j = i
      · subst hji; simpa using h1D_tail.1
      · simpa [hji] using h1D_int
    have hval : (∫ x : Vec n, ttTail ((x i) ^ 2 / 2) ∂(stdGaussianMeasure n)) ≤ 3 := by
      rw [stdGaussianMeasure, lawOfDensity, integral_withDensity_eq_integral_toReal_smul₀ hmeas_g
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hprod]
      change (∫ x : Fin n → ℝ, ∏ j : Fin n, F j (x j) ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) ≤ 3
      rw [integral_fintype_prod_eq_prod]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      dsimp only [F]; simp only [↓reduceIte]
      have herase : ∏ j ∈ Finset.univ.erase i,
            (∫ t : ℝ, if j = i then ttTail (t ^ 2 / 2) * stdGaussianDensity1D t else stdGaussianDensity1D t) = 1 :=
        Finset.prod_eq_one fun j hj => by simp [if_neg (Finset.mem_erase.mp hj).1, h1D_mass]
      rw [herase, mul_one]; exact h1D_tail.2
    exact ⟨hi, hval⟩
  refine ⟨integrable_finsetSum _ fun i _ => (hcoord i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (hcoord i).1]
  have hsum : ∑ i : Fin n, ∫ x : Vec n, ttTail ((x i) ^ 2 / 2) ∂(stdGaussianMeasure n) ≤ (n : ℝ) * 3 := by
    calc _ ≤ ∑ _i : Fin n, (3 : ℝ) := Finset.sum_le_sum fun i _ => (hcoord i).2
      _ = (n : ℝ) * 3 := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc (1 / (n : ℝ)) * _ ≤ (1 / (n : ℝ)) * ((n : ℝ) * 3) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 3 := by field_simp [hn_pos.ne']

/-! ### Part 4: Reference IBP Identity (`tt_reference_ibp`) -/

private lemma tt_stdGaussian_prob (n : ℕ) : IsProbabilityMeasure (stdGaussianMeasure n) := by
  have h1D_mass : (∫ t : ℝ, stdGaussianDensity1D t) = 1 := by
    have hrew : stdGaussianDensity1D = fun t => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * t ^ 2) := by
      ext t; unfold stdGaussianDensity1D; congr 2; ring
    rw [hrew, integral_const_mul, integral_gaussian (1 / 2)]
    rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, one_div, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  have h1D_int : Integrable stdGaussianDensity1D volume := by
    have hrew : stdGaussianDensity1D = fun t => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * t ^ 2) := by
      ext t; unfold stdGaussianDensity1D; congr 2; ring
    rw [hrew]; exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hfac := tt_stdGaussian_fac n
  have hint : Integrable (stdGaussianDensity n) volume := by
    rw [show stdGaussianDensity n = fun x => ∏ j : Fin n, stdGaussianDensity1D (x j) from funext hfac]
    exact Integrable.fintype_prod fun _ => h1D_int
  have hmass : (∫ x : Vec n, stdGaussianDensity n x) = 1 := by
    have h1 : (∫ x : Vec n, stdGaussianDensity n x) = ∫ x : Fin n → ℝ, ∏ j : Fin n, stdGaussianDensity1D (x j) :=
      integral_congr_ae (ae_of_all _ hfac)
    rw [h1, show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl,
      integral_fintype_prod_eq_prod]
    simp [h1D_mass]
  exact isProbabilityMeasure_lawOfDensity (fun x => by unfold stdGaussianDensity; positivity) hint hmass

private lemma tt_stdGaussian_pow_int (n : ℕ) (i : Fin n) (m : ℕ) :
    Integrable (fun x : Vec n => |x i| ^ m) (stdGaussianMeasure n) := by
  have h1D_int : Integrable stdGaussianDensity1D volume := by
    have hrew : stdGaussianDensity1D = fun t => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * t ^ 2) := by
      ext t; unfold stdGaussianDensity1D; congr 2; ring
    rw [hrew]; exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have h1D_pow : Integrable (fun t : ℝ => |t| ^ m * stdGaussianDensity1D t) volume := by
    have he4 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      ((4 ^ m * (Nat.factorial m : ℝ)) / Real.sqrt (2 * Real.pi))
    refine he4.mono' (((continuous_abs.pow m).mul (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    have hpos : 0 ≤ stdGaussianDensity1D t := by unfold stdGaussianDensity1D; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) m) hpos)]
    unfold stdGaussianDensity1D
    have hexp : Real.exp (-(t ^ 2 / 2)) = Real.exp (-(1 / 4) * t ^ 2) * Real.exp (-(1 / 4) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    -- `|t|^m ≤ (1 + t²)^m ≤ ...`: even simpler, `|t|^m ≤ 1 + |t|^{2m}` and `(t²/4)^m / m! ≤ exp(t²/4)`!
    have hterm : ((1 / 4 : ℝ) * t ^ 2) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp ((1 / 4) * t ^ 2) :=
      (Finset.single_le_sum (f := fun k => ((1 / 4 : ℝ) * t ^ 2) ^ k / (Nat.factorial k : ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
        (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) * t ^ 2) (m + 1))
    have h2m : (t ^ 2) ^ m * Real.exp (-(1 / 4) * t ^ 2) ≤ 4 ^ m * (Nat.factorial m : ℝ) := by
      rw [show -(1 / 4) * t ^ 2 = -((1 / 4) * t ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      rw [mul_pow, div_le_iff₀ hfac_pos] at hterm
      have h4m : (1 / 4 : ℝ) ^ m * (4 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hterm (by positivity : 0 ≤ (4 : ℝ) ^ m)
      have hL : (4 : ℝ) ^ m * ((1 / 4 : ℝ) ^ m * (t ^ 2) ^ m) = (t ^ 2) ^ m := by
        rw [← mul_assoc, mul_comm ((4 : ℝ) ^ m), h4m, one_mul]
      rw [hL] at hmul; linarith
    have h1_le : (1 : ℝ) * Real.exp (-(1 / 4) * t ^ 2) ≤ 4 ^ m * (Nat.factorial m : ℝ) := by
      have h1 : Real.exp (-(1 / 4) * t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have h2 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
      nlinarith
    have hbd : |t| ^ m * Real.exp (-(1 / 4) * t ^ 2) ≤ 4 ^ m * (Nat.factorial m : ℝ) := by
      by_cases ht : |t| ≤ 1
      · exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg t) ht) (Real.exp_pos _).le).trans h1_le
      · push Not at ht
        have hle : |t| ^ m ≤ (t ^ 2) ^ m := pow_le_pow_left₀ (abs_nonneg t) (by rw [← sq_abs t]; nlinarith) m
        exact (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans h2m
    rw [hexp]
    have h1 := mul_le_mul_of_nonneg_right hbd (Real.exp_pos (-(1 / 4) * t ^ 2)).le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / Real.sqrt (2 * Real.pi))
    calc |t| ^ m * (1 / Real.sqrt (2 * Real.pi) * (Real.exp (-(1 / 4) * t ^ 2) * Real.exp (-(1 / 4) * t ^ 2)))
        = 1 / Real.sqrt (2 * Real.pi) * (|t| ^ m * Real.exp (-(1 / 4) * t ^ 2) * Real.exp (-(1 / 4) * t ^ 2)) := by ring
      _ ≤ 1 / Real.sqrt (2 * Real.pi) * (4 ^ m * (Nat.factorial m : ℝ) * Real.exp (-(1 / 4) * t ^ 2)) := h2
      _ = 4 ^ m * (Nat.factorial m : ℝ) / Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 4) * t ^ 2) := by ring
  have hmeas_g := tt_stdGaussian_aemeas n
  have hfac := tt_stdGaussian_fac n
  rw [stdGaussianMeasure, lawOfDensity, integrable_withDensity_iff_integrable_smul₀' hmeas_g
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hprod : (fun x : Vec n => (ENNReal.ofReal (stdGaussianDensity n x)).toReal • |x i| ^ m) =
      fun x => ∏ j : Fin n, (if j = i then |x j| ^ m * stdGaussianDensity1D (x j) else stdGaussianDensity1D (x j)) := by
    ext x
    have hnn : 0 ≤ stdGaussianDensity n x := by unfold stdGaussianDensity; positivity
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, hfac x, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have herase : ∏ j ∈ Finset.univ.erase i,
          (if j = i then |x j| ^ m * stdGaussianDensity1D (x j) else stdGaussianDensity1D (x j)) =
        ∏ j ∈ Finset.univ.erase i, stdGaussianDensity1D (x j) :=
      Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.mem_erase.mp hj).1]
    rw [herase]; ring
  rw [hprod]
  let F : Fin n → ℝ → ℝ := fun j t => if j = i then |t| ^ m * stdGaussianDensity1D t else stdGaussianDensity1D t
  change Integrable (fun x : Fin n → ℝ => ∏ j : Fin n, F j (x j))
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
  refine Integrable.fintype_prod (f := F) fun j => ?_
  dsimp only [F]; by_cases hji : j = i
  · subst hji; simpa using h1D_pow
  · simpa [hji] using h1D_int

private lemma tt_hasDerivAt_sq_half (t : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2 / 2) t t := by
  have h := (hasDerivAt_pow 2 t).div_const 2
  simpa using h

private lemma tt_hasDerivAt_shift {f : ℝ → ℝ} {f' a : ℝ} (h : HasDerivAt f f' a) :
    HasDerivAt (fun t : ℝ => f (a + t)) f' 0 := by
  have h0 : HasDerivAt (fun t : ℝ => a + t) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add a
  have h1 : HasDerivAt f f' (a + 0) := by simpa using h
  simpa [Function.comp_def] using h1.comp (0 : ℝ) h0

private lemma tt_partialDeriv_hasDerivAt {n : ℕ} {f : Vec n → ℝ} (hf : ContDiff ℝ 1 f)
    (x : Vec n) (k : Fin n) :
    HasDerivAt (fun t : ℝ => f (x + t • stdBasis k)) (partialDeriv f k x) 0 := by
  have hx0 : x + (0 : ℝ) • stdBasis k = x := by simp
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • stdBasis k) := by
    rw [hx0]; exact (hf.differentiable (by simp) x).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x + t • stdBasis k) (stdBasis k) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (stdBasis k)).const_add x
  simpa [Function.comp_def, partialDeriv] using hfd.comp_hasDerivAt 0 hl

/-- **Calibration derivative identity (`eq:calibration`):**
`deriv (fun t => t * √(MFun (t²/2))) t = √(MFun (t²/2)) + (t²/2) M'(t²/2) / √(MFun (t²/2))`
satisfies `2 * (t * (t * √(MFun (t²/2))) - deriv (fun r => r * √(MFun (r²/2))) t) = deriv (ttBu (t²/2)) (t²/2) / deriv PFun (t²/2)`! -/
private lemma tt_calibration_deriv (t : ℝ) :
    HasDerivAt (fun r : ℝ => r * Real.sqrt (MFun (r ^ 2 / 2)))
      (t * (t * Real.sqrt (MFun (t ^ 2 / 2))) -
        (1 / 2) * (deriv (ttBu (t ^ 2 / 2)) (t ^ 2 / 2) / deriv PFun (t ^ 2 / 2))) t := by
  let u : ℝ := t ^ 2 / 2
  have hBu_d : deriv (ttBu u) u = 2 + (FFun u - MFun u) - 2 * kFun u * jFun u := by
    have hj : HasDerivAt jFun (-jFun u) u := by
      unfold jFun; simpa using ((hasDerivAt_id' u).neg.exp).const_mul c0Const
    have hd : HasDerivAt (fun r => 2 * r + FFun r + 2 * kFun u * jFun r)
        (2 * 1 + (FFun u - MFun u) + 2 * kFun u * (-jFun u)) u :=
      (((hasDerivAt_id' u).const_mul 2).add (tt_F_hasDeriv u)).add (hj.const_mul (2 * kFun u))
    change deriv (fun r => 2 * r + FFun r + 2 * kFun u * jFun r) u = _
    rw [hd.deriv]; ring
  have hBu_simp : deriv (ttBu u) u = -1 + FFun u - MFun u + 2 * u * tFun u ^ 2 := by
    rw [hBu_d]; linarith [tt_conservation u]
  have hPd : deriv PFun u = Real.sqrt (MFun u) := (tt_P_deriv u).deriv
  have hM_pos := tt_M_pos u
  have hrtM_ne : Real.sqrt (MFun u) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
  by_cases ht : t = 0
  · subst ht
    have hu0 : u = 0 := by dsimp only [u]; ring
    have hval : (0 : ℝ) * (0 * Real.sqrt (MFun (0 ^ 2 / 2))) -
        (1 / 2) * (deriv (ttBu (0 ^ 2 / 2)) (0 ^ 2 / 2) / deriv PFun (0 ^ 2 / 2)) = Real.sqrt (MFun 0) := by
      rw [zero_mul, zero_sub, show (0 : ℝ) ^ 2 / 2 = u by rfl, hBu_simp, hPd, hu0]
      have ht0 : tFun 0 = c0Const := by simp [tFun]
      have hj0 : jFun 0 = c0Const := by simp [jFun]
      have hcons0 := tt_conservation 0
      rw [hj0] at hcons0
      have hnum : -1 + FFun 0 - MFun 0 + 2 * 0 * tFun 0 ^ 2 = -2 * MFun 0 := by
        unfold FFun MFun; rw [ht0]; linarith
      rw [hnum]
      have hrt0 : Real.sqrt (MFun 0) ≠ 0 := (Real.sqrt_pos.mpr (tt_M_pos 0)).ne'
      rw [← mul_div_assoc, show -((1 / 2 : ℝ) * (-2 * MFun 0) / Real.sqrt (MFun 0)) = MFun 0 / Real.sqrt (MFun 0) by ring,
        div_eq_iff hrt0, Real.mul_self_sqrt (tt_M_pos 0).le]
    rw [hval, hasDerivAt_iff_tendsto_slope]
    have hcont : Continuous (fun r : ℝ => Real.sqrt (MFun (r ^ 2 / 2))) :=
      tt_M_continuous.comp ((continuous_pow 2).div_const 2) |>.sqrt
    have ht0 : Tendsto (fun r : ℝ => Real.sqrt (MFun (r ^ 2 / 2))) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt (MFun 0))) := by
      have h0 : Tendsto (fun r : ℝ => Real.sqrt (MFun (r ^ 2 / 2))) (𝓝[≠] (0 : ℝ))
          (𝓝 (Real.sqrt (MFun ((0 : ℝ) ^ 2 / 2)))) :=
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      rwa [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num] at h0
    exact ht0.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : r ≠ 0 := hr
      simp only [slope_def_field, sub_zero, zero_mul]
      rw [mul_div_cancel_left₀ _ hr0])
  · have hu_pos : 0 < u := by dsimp only [u]; positivity
    have ht_d := tt_t_hasDeriv_of_pos hu_pos
    have hk_d := tt_k_hasDeriv u
    have hM_d : HasDerivAt MFun
        ((2 * (kFun u - tFun u) * tFun u + 2 * kFun u * ((jFun u - tFun u) / (2 * u)) -
          2 * kFun u * (kFun u - tFun u)) / 3) u := by
      have h1 : HasDerivAt (fun s => (2 * kFun s * tFun s - kFun s ^ 2) / 3)
          (((2 * (kFun u - tFun u)) * tFun u + (2 * kFun u) * ((jFun u - tFun u) / (2 * u)) -
            (2 : ℕ) * kFun u ^ (2 - 1) * (kFun u - tFun u)) / 3) u :=
        (((hk_d.const_mul 2).mul ht_d).sub (hk_d.pow 2)).div_const 3
      have hEq : (((2 * (kFun u - tFun u)) * tFun u + (2 * kFun u) * ((jFun u - tFun u) / (2 * u)) -
            (2 : ℕ) * kFun u ^ (2 - 1) * (kFun u - tFun u)) / 3) =
          ((2 * (kFun u - tFun u) * tFun u + 2 * kFun u * ((jFun u - tFun u) / (2 * u)) -
            2 * kFun u * (kFun u - tFun u)) / 3) := by norm_num
      exact hEq ▸ h1
    have hsqM_d : HasDerivAt (fun r : ℝ => Real.sqrt (MFun (r ^ 2 / 2)))
        ((2 * (kFun u - tFun u) * tFun u + 2 * kFun u * ((jFun u - tFun u) / (2 * u)) -
          2 * kFun u * (kFun u - tFun u)) / 3 * t / (2 * Real.sqrt (MFun u))) t := by
      have h1 := (Real.hasDerivAt_sqrt hM_pos.ne').comp u hM_d
      have h2 := h1.comp t (tt_hasDerivAt_sq_half t)
      have h2' : HasDerivAt (fun r : ℝ => Real.sqrt (MFun (r ^ 2 / 2)))
          (1 / (2 * Real.sqrt (MFun u)) *
            ((2 * (kFun u - tFun u) * tFun u + 2 * kFun u * ((jFun u - tFun u) / (2 * u)) -
              2 * kFun u * (kFun u - tFun u)) / 3) * t) t := by
        simpa only [Function.comp_def] using h2
      have hEq : 1 / (2 * Real.sqrt (MFun u)) *
            ((2 * (kFun u - tFun u) * tFun u + 2 * kFun u * ((jFun u - tFun u) / (2 * u)) -
              2 * kFun u * (kFun u - tFun u)) / 3) * t =
          (2 * (kFun u - tFun u) * tFun u + 2 * kFun u * ((jFun u - tFun u) / (2 * u)) -
            2 * kFun u * (kFun u - tFun u)) / 3 * t / (2 * Real.sqrt (MFun u)) := by ring
      exact hEq ▸ h2'
    have hprod : HasDerivAt (fun r : ℝ => r * Real.sqrt (MFun (r ^ 2 / 2)))
        (1 * Real.sqrt (MFun u) + t * ((2 * (kFun u - tFun u) * tFun u + 2 * kFun u * ((jFun u - tFun u) / (2 * u)) -
          2 * kFun u * (kFun u - tFun u)) / 3 * t / (2 * Real.sqrt (MFun u)))) t :=
      (hasDerivAt_id' t).mul hsqM_d
    suffices hEq : 1 * Real.sqrt (MFun u) + t * ((2 * (kFun u - tFun u) * tFun u + 2 * kFun u * ((jFun u - tFun u) / (2 * u)) -
          2 * kFun u * (kFun u - tFun u)) / 3 * t / (2 * Real.sqrt (MFun u))) =
        t * (t * Real.sqrt (MFun u)) - (1 / 2) * (deriv (ttBu u) u / deriv PFun u) by
      exact hEq ▸ hprod
    symm
    rw [hBu_simp, hPd]
    have h2u : t * t = 2 * u := by dsimp only [u]; ring
    have hcons := tt_conservation u
    have hM_sq : Real.sqrt (MFun u) * Real.sqrt (MFun u) = MFun u := Real.mul_self_sqrt hM_pos.le
    have hnum_eq : 2 * u * MFun u - (1 / 2) * (-1 + FFun u - MFun u + 2 * u * tFun u ^ 2) =
        MFun u + (2 * u) * ((2 * (kFun u - tFun u) * tFun u + 2 * kFun u * ((jFun u - tFun u) / (2 * u)) -
          2 * kFun u * (kFun u - tFun u)) / 6) := by
      have hdiv : 2 * u * (2 * kFun u * ((jFun u - tFun u) / (2 * u))) = 2 * kFun u * (jFun u - tFun u) := by
        field_simp [hu_pos.ne']
      unfold FFun MFun
      have h3 : (2 * u) * ((2 * (kFun u - tFun u) * tFun u + 2 * kFun u * ((jFun u - tFun u) / (2 * u)) -
          2 * kFun u * (kFun u - tFun u)) / 6) =
          (2 * u * (2 * (kFun u - tFun u) * tFun u - 2 * kFun u * (kFun u - tFun u)) +
            2 * u * (2 * kFun u * ((jFun u - tFun u) / (2 * u)))) / 6 := by ring
      rw [h3, hdiv]; linarith
    have hdiv_lhs : t * (t * Real.sqrt (MFun u)) - (1 / 2) * ((-1 + FFun u - MFun u + 2 * u * tFun u ^ 2) / Real.sqrt (MFun u)) =
        (2 * u * MFun u - (1 / 2) * (-1 + FFun u - MFun u + 2 * u * tFun u ^ 2)) / Real.sqrt (MFun u) := by
      rw [← mul_assoc, h2u]; field_simp [hrtM_ne]; rw [Real.sq_sqrt hM_pos.le]
    have hdiv_rhs : 1 * Real.sqrt (MFun u) + t * ((2 * (kFun u - tFun u) * tFun u + 2 * kFun u * ((jFun u - tFun u) / (2 * u)) -
          2 * kFun u * (kFun u - tFun u)) / 3 * t / (2 * Real.sqrt (MFun u))) =
        (MFun u + (2 * u) * ((2 * (kFun u - tFun u) * tFun u + 2 * kFun u * ((jFun u - tFun u) / (2 * u)) -
          2 * kFun u * (kFun u - tFun u)) / 6)) / Real.sqrt (MFun u) := by
      field_simp [hrtM_ne]; rw [Real.sq_sqrt hM_pos.le]; linear_combination -h2u * (2 * (kFun u - tFun u) * tFun u +
        2 * kFun u * ((jFun u - tFun u) / (2 * u)) - 2 * kFun u * (kFun u - tFun u))
    rw [hdiv_lhs, hdiv_rhs, hnum_eq]

private lemma tt_ref_term1_F (hGauss : GaussianSobolevInputs) (n : ℕ) (i : Fin n) :
    Integrable (fun x : Vec n => FFun ((x i) ^ 2 / 2)) (stdGaussianMeasure n) ∧
    Integrable (fun x : Vec n => (x i * Real.sqrt (MFun ((x i) ^ 2 / 2))) ^ 2) (stdGaussianMeasure n) ∧
    (∫ x : Vec n, FFun ((x i) ^ 2 / 2) ∂(stdGaussianMeasure n)) =
      ∫ x : Vec n, (x i * Real.sqrt (MFun ((x i) ^ 2 / 2))) ^ 2 ∂(stdGaussianMeasure n) := by
  letI := tt_stdGaussian_prob n
  let μ := stdGaussianMeasure n
  have hF_bd : ∀ s : ℝ, 0 ≤ s → FFun s ≤ c0Const ^ 2 / 3 := fun s hs => by
    unfold FFun; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tt_k_nonneg s) (tt_k_upper hs) 2) (by norm_num)
  have hM_bd : ∀ s : ℝ, 0 ≤ s → MFun s ≤ MFun 0 := fun s hs => tt_M_antitone hs
  have hF_cont : Continuous (fun x : Vec n => FFun ((x i) ^ 2 / 2)) :=
    (continuous_iff_continuousAt.mpr fun s => (tt_F_hasDeriv s).continuousAt).comp
      (((continuous_apply i).pow 2).div_const 2)
  have hF_int : Integrable (fun x : Vec n => FFun ((x i) ^ 2 / 2)) μ :=
    (integrable_const (c0Const ^ 2 / 3)).mono' hF_cont.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (tt_F_nonneg _)]; exact hF_bd _ (by positivity))
  have hM_sq_int : Integrable (fun x : Vec n => (x i * Real.sqrt (MFun ((x i) ^ 2 / 2))) ^ 2) μ := by
    refine ((tt_stdGaussian_pow_int n i 2).const_mul (MFun 0)).mono'
      (((continuous_apply i).mul (tt_M_continuous.comp (((continuous_apply i).pow 2).div_const 2)).sqrt).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (tt_M_pos _).le, sq_abs]
    have := mul_le_mul_of_nonneg_left (hM_bd ((x i) ^ 2 / 2) (by positivity)) (sq_nonneg (x i))
    linarith
  -- Apply `hGauss.ibp` to `g(x) = x i * FFun ((x i)^2 / 2)`
  let g : Vec n → ℝ := fun x => x i * FFun ((x i) ^ 2 / 2)
  have hg1_d : ∀ t : ℝ, HasDerivAt (fun r => r * FFun (r ^ 2 / 2))
      (FFun (t ^ 2 / 2) + t ^ 2 * (FFun (t ^ 2 / 2) - MFun (t ^ 2 / 2))) t := fun t => by
    have h1 : HasDerivAt (fun r : ℝ => FFun (r ^ 2 / 2)) ((FFun (t ^ 2 / 2) - MFun (t ^ 2 / 2)) * t) t := by
      simpa only [Function.comp_def] using (tt_F_hasDeriv (t ^ 2 / 2)).comp t (tt_hasDerivAt_sq_half t)
    have h2 : HasDerivAt (fun r : ℝ => r * FFun (r ^ 2 / 2))
        (1 * FFun (t ^ 2 / 2) + t * ((FFun (t ^ 2 / 2) - MFun (t ^ 2 / 2)) * t)) t :=
      (hasDerivAt_id' t).mul h1
    convert h2 using 1; ring
  have hg_c1 : ContDiff ℝ 1 g := by
    have h1D : ContDiff ℝ 1 (fun r : ℝ => r * FFun (r ^ 2 / 2)) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (hg1_d t).differentiableAt, ?_⟩
      rw [show deriv (fun r => r * FFun (r ^ 2 / 2)) = fun t => FFun (t ^ 2 / 2) + t ^ 2 * (FFun (t ^ 2 / 2) - MFun (t ^ 2 / 2)) from
        funext fun t => (hg1_d t).deriv]
      have hFc : Continuous FFun := continuous_iff_continuousAt.mpr fun s => (tt_F_hasDeriv s).continuousAt
      exact (hFc.comp ((continuous_pow 2).div_const 2)).add
        ((continuous_pow 2).mul ((hFc.comp ((continuous_pow 2).div_const 2)).sub (tt_M_continuous.comp ((continuous_pow 2).div_const 2))))
    exact h1D.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
  have hg_pd : ∀ x k, partialDeriv g k x =
      if k = i then FFun ((x i) ^ 2 / 2) + (x i) ^ 2 * (FFun ((x i) ^ 2 / 2) - MFun ((x i) ^ 2 / 2)) else 0 := fun x k => by
    have h1 := tt_partialDeriv_hasDerivAt hg_c1 x k
    by_cases hki : k = i
    · subst hki
      have heq : (fun t : ℝ => g (x + t • stdBasis k)) = fun t => (x k + t) * FFun ((x k + t) ^ 2 / 2) := by
        ext t; simp [g, stdBasis, Pi.single_apply]
      have h2 := tt_hasDerivAt_shift (hg1_d (x k))
      rw [heq] at h1; simpa using h1.unique h2
    · have heq : (fun t : ℝ => g (x + t • stdBasis k)) = fun _ => g x := by
        ext t; simp [g, stdBasis, Pi.single_apply, Ne.symm hki]
      rw [heq] at h1; simpa [hki] using h1.unique (hasDerivAt_const 0 (g x))
  have hg_sq : Integrable (fun x => |g x| ^ 2) μ := by
    refine ((tt_stdGaussian_pow_int n i 2).const_mul ((c0Const ^ 2 / 3) ^ 2)).mono'
      (hg_c1.continuous.abs.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [g]
    rw [abs_mul, mul_pow, abs_of_nonneg (tt_F_nonneg _)]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tt_F_nonneg _) (hF_bd ((x i) ^ 2 / 2) (by positivity)) 2) (sq_nonneg |x i|)
    linarith
  have hg_grad : Integrable (fun x => eucSqNorm (gradVec g x)) μ := by
    have heq : (fun x => eucSqNorm (gradVec g x)) =
        fun x => (FFun ((x i) ^ 2 / 2) + (x i) ^ 2 * (FFun ((x i) ^ 2 / 2) - MFun ((x i) ^ 2 / 2))) ^ 2 := by
      ext x; unfold eucSqNorm gradVec; simp [hg_pd]
    rw [heq]
    let B : ℝ := c0Const ^ 2 / 3 + MFun 0
    have hB_nn : 0 ≤ B := by dsimp only [B]; have := tt_M_pos 0; positivity
    refine (((integrable_const (B ^ 2)).add ((tt_stdGaussian_pow_int n i 4).const_mul (B ^ 2))).const_mul 2).mono'
      (((hF_cont.add (((continuous_apply i).pow 2).mul (hF_cont.sub (tt_M_continuous.comp (((continuous_apply i).pow 2).div_const 2))))).pow 2).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
    have h1 : |FFun ((x i) ^ 2 / 2)| ≤ B := by
      rw [abs_of_nonneg (tt_F_nonneg _)]; dsimp only [B]; linarith [hF_bd ((x i) ^ 2 / 2) (by positivity), tt_M_pos 0]
    have h2 : |FFun ((x i) ^ 2 / 2) - MFun ((x i) ^ 2 / 2)| ≤ B := by
      rw [abs_le]; dsimp only [B]
      constructor <;> linarith [tt_F_nonneg ((x i) ^ 2 / 2), hF_bd ((x i) ^ 2 / 2) (by positivity),
        tt_M_pos ((x i) ^ 2 / 2), hM_bd ((x i) ^ 2 / 2) (by positivity)]
    have hsq1 : FFun ((x i) ^ 2 / 2) ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (FFun ((x i) ^ 2 / 2)), hB_nn]) h1
    have hsq2 : ((x i) ^ 2 * (FFun ((x i) ^ 2 / 2) - MFun ((x i) ^ 2 / 2))) ^ 2 ≤ B ^ 2 * |x i| ^ 4 := by
      rw [mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num]
      have hsq_d : (FFun ((x i) ^ 2 / 2) - MFun ((x i) ^ 2 / 2)) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (FFun ((x i) ^ 2 / 2) - MFun ((x i) ^ 2 / 2)), hB_nn]) h2
      have hx4 : (x i) ^ 4 = |x i| ^ 4 := by
        calc (x i) ^ 4 = ((x i) ^ 2) ^ 2 := by ring
          _ = (|x i| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |x i| ^ 4 := by ring
      rw [hx4]
      have := mul_le_mul_of_nonneg_left hsq_d (pow_nonneg (abs_nonneg (x i)) 4)
      linarith
    nlinarith [sq_nonneg (FFun ((x i) ^ 2 / 2) - (x i) ^ 2 * (FFun ((x i) ^ 2 / 2) - MFun ((x i) ^ 2 / 2)))]
  have hibp := hGauss.ibp g i hg_c1 hg_sq hg_grad
  have hx2F_int : Integrable (fun x : Vec n => (x i) ^ 2 * FFun ((x i) ^ 2 / 2)) μ := by
    refine ((tt_stdGaussian_pow_int n i 2).const_mul (c0Const ^ 2 / 3)).mono'
      ((((continuous_apply i).pow 2).mul hF_cont).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (tt_F_nonneg _)), sq_abs]
    have := mul_le_mul_of_nonneg_left (hF_bd ((x i) ^ 2 / 2) (by positivity)) (sq_nonneg (x i)); linarith
  have hLHS : (∫ x, x i * g x ∂μ) = ∫ x, (x i) ^ 2 * FFun ((x i) ^ 2 / 2) ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => by dsimp only [g]; ring)
  have hRHS : (∫ x, partialDeriv g i x ∂μ) =
      (∫ x, FFun ((x i) ^ 2 / 2) ∂μ) + (∫ x, (x i) ^ 2 * FFun ((x i) ^ 2 / 2) ∂μ) -
        (∫ x, (x i * Real.sqrt (MFun ((x i) ^ 2 / 2))) ^ 2 ∂μ) := by
    have hcongr : (fun x => partialDeriv g i x) =
        fun x => (FFun ((x i) ^ 2 / 2) + (x i) ^ 2 * FFun ((x i) ^ 2 / 2)) - (x i * Real.sqrt (MFun ((x i) ^ 2 / 2))) ^ 2 := by
      ext x; rw [hg_pd, if_pos rfl, mul_pow, Real.sq_sqrt (tt_M_pos _).le]; ring
    have h12 : Integrable (fun x => FFun ((x i) ^ 2 / 2) + (x i) ^ 2 * FFun ((x i) ^ 2 / 2)) μ := hF_int.add hx2F_int
    rw [hcongr, integral_sub h12 hM_sq_int, integral_add hF_int hx2F_int]
  rw [hLHS, hRHS] at hibp
  exact ⟨hF_int, hM_sq_int, by linarith⟩

private lemma tt_ref_term3_entropy
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max) :
    let J := jacobianMat T
    let hJ := fun x => (hT.jac_bounds x).1
    let S := SMat J hJ
    let d := (1 / 2) * Real.log 12 - diffEntropy (fun x => Real.exp (-V x)) / (n : ℝ)
    Integrable (fun x => (S x).trace - eucSqNorm x / 2) (stdGaussianMeasure n) ∧
    (1 / (n : ℝ)) * (∫ x, ((S x).trace - eucSqNorm x / 2) ∂(stdGaussianMeasure n)) = d := by
  letI := tt_stdGaussian_prob n
  let μ := stdGaussianMeasure n
  let J := jacobianMat T
  let hJ := fun x => (hT.jac_bounds x).1
  let S := SMat J hJ
  have hS_tr : ∀ x, (S x).trace = (n : ℝ) * Real.log c0Const - Real.log (J x).det := fun x => by
    have hdet : (J x).det = ∏ i : Fin n, (hJ x).eigenvalues i := by
      have h1 := tt_spectral_id (J x) (hJ x)
      conv_lhs => rw [← h1]; unfold symMatFun
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, ← Matrix.det_mul,
        (tt_orthogonal (hJ x)).2, Matrix.det_one, one_mul]
      rfl
    have htr : (S x).trace = ∑ i : Fin n, (Real.log c0Const - Real.log ((hJ x).eigenvalues i)) := by
      dsimp only [S, SMat]; unfold symMatFun
      rw [Matrix.trace_mul_cycle, (tt_orthogonal (hJ x)).1, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr, hdet, Real.log_prod fun i _ => (tt_eigenvalue_pos (hJ x) hT.c_min_pos (hT.jac_bounds x).2.1 i).ne',
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hma_log : ∀ x, (S x).trace - eucSqNorm x / 2 = (n : ℝ) / 2 * Real.log 12 - V (T x) := fun x => by
    have hma := hT.monge_ampere x
    have hdet_pos : 0 < (J x).det := by
      have h1 := tt_spectral_id (J x) (hJ x)
      conv_rhs => rw [← h1]; unfold symMatFun
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, ← Matrix.det_mul,
        (tt_orthogonal (hJ x)).2, Matrix.det_one, one_mul]
      exact Finset.prod_pos fun i _ => tt_eigenvalue_pos (hJ x) hT.c_min_pos (hT.jac_bounds x).2.1 i
    have hlog := congrArg Real.log hma
    rw [Real.log_mul (Real.exp_pos _).ne' hdet_pos.ne', Real.log_exp] at hlog
    have hgauss_log : Real.log (stdGaussianDensity n x) =
        -((n : ℝ) / 2) * Real.log (2 * Real.pi) - eucSqNorm x / 2 := by
      unfold stdGaussianDensity
      rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi) _).ne' (Real.exp_pos _).ne',
        Real.log_rpow (by positivity : 0 < 2 * Real.pi), Real.log_exp]
      ring
    rw [hgauss_log] at hlog
    have h12 : Real.log 12 = 2 * Real.log c0Const + Real.log (2 * Real.pi) := by
      have h1 : (12 : ℝ) = c0Const ^ 2 * (2 * Real.pi) := by rw [tt_c0_sq]; field_simp [Real.pi_pos.ne']; ring
      have hc0 := tt_c0_pos
      rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    rw [hS_tr x, h12]; linarith
  -- Integrability of `S.trace - eucSqNorm / 2` (bounded `S.trace` + integrable `eucSqNorm`)
  have hS_int : Integrable (fun x => (S x).trace) μ := by
    have hcd := (symMatFun_contDiff_one_and_deriv hT (fun y => Real.log c0Const - Real.log y) tt_log_c1).1
    have hcont : Continuous (fun x => (S x).trace) := continuous_finsetSum _ fun i _ => (hcd i i).continuous
    let M_s : ℝ := |Real.log c0Const| + max |Real.log c_min| |Real.log c_max|
    refine (integrable_const ((n : ℝ) * M_s)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    have htr : (S x).trace = ∑ i : Fin n, (Real.log c0Const - Real.log ((hJ x).eigenvalues i)) := by
      dsimp only [S, SMat]; unfold symMatFun
      rw [Matrix.trace_mul_cycle, (tt_orthogonal (hJ x)).1, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr]
    calc |∑ i, (Real.log c0Const - Real.log ((hJ x).eigenvalues i))|
        ≤ ∑ i, |Real.log c0Const - Real.log ((hJ x).eigenvalues i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, M_s := Finset.sum_le_sum fun i _ => by
          have hlo : c_min ≤ (hJ x).eigenvalues i := by
            have h1 := tt_eigenvalue_pos (hJ x) hT.c_min_pos (hT.jac_bounds x).2.1 i
            -- use `matLE` directly
            let U := (hJ x).eigenvectorUnitary.val
            have hu : Matrix.transpose U * U = 1 := (tt_orthogonal (hJ x)).1
            have hd : J x * U = U * Matrix.diagonal (hJ x).eigenvalues := by
              have h := tt_spectral_mul (J x) (hJ x) id; rwa [tt_spectral_id] at h
            have he (B : TTMat n) : (∑ a, ∑ b, U a i * B a b * U b i) = (Matrix.transpose U * (B * U)) i i := by
              rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
            have hl := (hT.jac_bounds x).2.1 (fun a => U a i)
            rw [he, he, hd, ← Matrix.mul_assoc (Matrix.transpose U) U, hu, Matrix.one_mul, Matrix.diagonal_apply_eq] at hl
            have hmU : (c_min • (1 : TTMat n)) * U = c_min • U := by rw [smul_mul_assoc, one_mul]
            rw [hmU, mul_smul_comm, hu] at hl; simpa using hl
          have hhi : (hJ x).eigenvalues i ≤ c_max := by
            let U := (hJ x).eigenvectorUnitary.val
            have hu : Matrix.transpose U * U = 1 := (tt_orthogonal (hJ x)).1
            have hd : J x * U = U * Matrix.diagonal (hJ x).eigenvalues := by
              have h := tt_spectral_mul (J x) (hJ x) id; rwa [tt_spectral_id] at h
            have he (B : TTMat n) : (∑ a, ∑ b, U a i * B a b * U b i) = (Matrix.transpose U * (B * U)) i i := by
              rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
            have hu' := (hT.jac_bounds x).2.2 (fun a => U a i)
            rw [he, he, hd, ← Matrix.mul_assoc (Matrix.transpose U) U, hu, Matrix.one_mul, Matrix.diagonal_apply_eq] at hu'
            have hmU : (c_max • (1 : TTMat n)) * U = c_max • U := by rw [smul_mul_assoc, one_mul]
            rw [hmU, mul_smul_comm, hu] at hu'; simpa using hu'
          have hlog_bd : |Real.log ((hJ x).eigenvalues i)| ≤ max |Real.log c_min| |Real.log c_max| := by
            rw [abs_le]; constructor
            · linarith [Real.log_le_log hT.c_min_pos hlo, neg_abs_le (Real.log c_min), le_max_left |Real.log c_min| |Real.log c_max|]
            · linarith [Real.log_le_log (hT.c_min_pos.trans_le hlo) hhi, le_abs_self (Real.log c_max), le_max_right |Real.log c_min| |Real.log c_max|]
          exact (abs_sub _ _).trans (by dsimp only [M_s]; linarith)
      _ = (n : ℝ) * M_s := by simp
  have hQ_int : Integrable (fun x : Vec n => eucSqNorm x / 2) μ :=
    (integrable_finsetSum _ fun i _ => by simpa [sq_abs] using tt_stdGaussian_pow_int n i 2).div_const 2
  have hdiff_int : Integrable (fun x => (S x).trace - eucSqNorm x / 2) μ := hS_int.sub hQ_int
  refine ⟨hdiff_int, ?_⟩
  have hV_int_push : Integrable (fun x => V (T x)) μ := by
    have hrew : (fun x => V (T x)) = fun x => (n : ℝ) / 2 * Real.log 12 - ((S x).trace - eucSqNorm x / 2) :=
      funext fun x => by linarith [hma_log x]
    rw [hrew]; exact (integrable_const _).sub hdiff_int
  have hV_push : (∫ x, V (T x) ∂μ) = diffEntropy (fun y => Real.exp (-V y)) := by
    have hmeas_f : AEMeasurable (fun y : Vec n => ENNReal.ofReal (Real.exp (-V y))) volume :=
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hV.smooth.continuous.neg).measurable).aemeasurable
    have hmap := integral_map hT.smooth.continuous.measurable.aemeasurable hV.smooth.continuous.aestronglyMeasurable (μ := μ)
    rw [hT.pushforward, lawOfDensity, integral_withDensity_eq_integral_toReal_smul₀ hmeas_f
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hmap
    rw [← hmap]; unfold diffEntropy
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, Real.log_exp]; ring
  rw [show (fun x => (S x).trace - eucSqNorm x / 2) = fun x => (n : ℝ) / 2 * Real.log 12 - V (T x) from funext hma_log]
  rw [integral_sub (integrable_const _) hV_int_push, integral_const, probReal_univ, one_smul, hV_push]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  field_simp [hn_pos.ne']

private lemma tt_u0_eq_mul_tFun (x : ℝ) : u0Map x = x * tFun (x ^ 2 / 2) := by
  unfold u0Map tFun
  have heq : (fun t : ℝ => Real.exp (-t ^ 2 / 2)) = fun t => Real.exp (-(t ^ 2 / 2)) :=
    funext fun t => by rw [neg_div]
  rw [heq, mul_left_comm x c0Const]
  congr 1
  by_cases hx : x = 0
  · subst hx; simp
  · have hrew : (fun v : ℝ => Real.exp (-(x ^ 2 / 2) * v ^ 2)) = fun v => Real.exp (-((x * v) ^ 2 / 2)) := by
      ext v; congr 2; ring
    rw [hrew]
    have hsubst := intervalIntegral.integral_comp_mul_left (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) (a := (0 : ℝ)) (b := 1) hx
    have h2 : x • (∫ v in (0 : ℝ)..1, Real.exp (-((x * v) ^ 2 / 2))) = ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2 / 2)) :=
      (eq_inv_smul_iff₀ hx).mp (by simpa [mul_zero, mul_one] using hsubst)
    simpa [smul_eq_mul] using h2.symm

private lemma tt_ref_term4_W_poincare (hGauss : GaussianSobolevInputs)
    {n : ℕ} (hn : 1 ≤ n) {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max) :
    let J := jacobianMat T
    Integrable (fun x => ∑ i : Fin n, (-2) * kFun ((x i) ^ 2 / 2) * (J x i i - J0Mat n x i i)) (stdGaussianMeasure n) ∧
    Integrable (fun x => ttSq (J x - J0Mat n x)) (stdGaussianMeasure n) ∧
    (1 / (n : ℝ)) * (∫ x, ∑ i : Fin n, (-2) * kFun ((x i) ^ 2 / 2) * (J x i i - J0Mat n x i i) ∂(stdGaussianMeasure n)) ≤
      matL2Sq (fun x => J x - J0Mat n x) := by
  letI := tt_stdGaussian_prob n
  let μ := stdGaussianMeasure n
  let J := jacobianMat T
  have hJ_cd : ∀ i j, ContDiff ℝ 1 (fun x => J x i j) := fun i j => by
    have h := (symMatFun_contDiff_one_and_deriv hT id contDiffOn_id).1 i j
    have heq : (fun x => symMatFun (J x) (hT.jac_bounds x).1 id i j) = fun x => J x i j :=
      funext fun x => congrFun (congrFun (tt_spectral_id (J x) (hT.jac_bounds x).1) i) j
    rwa [heq] at h
  have hJ_bd : ∀ x i j, |J x i j| ≤ Real.sqrt (n : ℝ) * c_max := fun x i j => by
    have h1 : (J x i j) ^ 2 ≤ ttSq (J x) :=
      (Finset.single_le_sum (f := fun b => (J x i b) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, (J x a b) ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have h2 : ttSq (J x) ≤ (n : ℝ) * c_max ^ 2 := by
      have hrot := tt_sq_mul (J x) (hT.jac_bounds x).1.eigenvectorUnitary.val (tt_orthogonal (hT.jac_bounds x).1).2
      rw [← hrot]
      have h3 := tt_spectral_mul (J x) (hT.jac_bounds x).1 id
      rw [tt_spectral_id] at h3; rw [h3, tt_sq_mul_left _ _ (tt_orthogonal (hT.jac_bounds x).1).1]
      unfold ttSq
      calc ∑ a, ∑ b, (Matrix.diagonal (hT.jac_bounds x).1.eigenvalues a b) ^ 2
          = ∑ a, ((hT.jac_bounds x).1.eigenvalues a) ^ 2 := Finset.sum_congr rfl fun a _ => by simp [Matrix.diagonal_apply]
        _ ≤ ∑ _a : Fin n, c_max ^ 2 := Finset.sum_le_sum fun a _ => by
            have hlo := tt_eigenvalue_pos (hT.jac_bounds x).1 hT.c_min_pos (hT.jac_bounds x).2.1 a
            have hhi : (hT.jac_bounds x).1.eigenvalues a ≤ c_max := by
              let U := (hT.jac_bounds x).1.eigenvectorUnitary.val
              have hu := (tt_orthogonal (hT.jac_bounds x).1).1
              have hd : J x * U = U * Matrix.diagonal (hT.jac_bounds x).1.eigenvalues := by
                have h := tt_spectral_mul (J x) (hT.jac_bounds x).1 id; rwa [tt_spectral_id] at h
              have he (B : TTMat n) : (∑ r, ∑ s, U r a * B r s * U s a) = (Matrix.transpose U * (B * U)) a a := by
                rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ => ?_
                rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
              have hu' := (hT.jac_bounds x).2.2 (fun r => U r a)
              rw [he, he, hd, ← Matrix.mul_assoc (Matrix.transpose U) U, hu, Matrix.one_mul, Matrix.diagonal_apply_eq] at hu'
              have hmU : (c_max • (1 : TTMat n)) * U = c_max • U := by rw [smul_mul_assoc, one_mul]
              rw [hmU, mul_smul_comm, hu] at hu'; simpa using hu'
            exact pow_le_pow_left₀ hlo.le hhi 2
        _ = (n : ℝ) * c_max ^ 2 := by simp
    have h12 : (J x i j) ^ 2 ≤ (n : ℝ) * c_max ^ 2 := h1.trans h2
    have hrt := Real.le_sqrt_of_sq_le (by rwa [sq_abs] : |J x i j| ^ 2 ≤ (n : ℝ) * c_max ^ 2)
    rwa [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (hT.c_min_pos.trans_le hT.c_min_le_max).le] at hrt
  have hJ0_bd : ∀ x i j, |J0Mat n x i j| ≤ c0Const := fun x i j => by
    by_cases hij : i = j
    · subst hij; simp only [J0Mat, Matrix.diagonal_apply_eq, jFun, abs_mul, abs_of_pos tt_c0_pos, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right tt_c0_pos.le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x i)]))
    · simp [J0Mat, Matrix.diagonal_apply, hij, tt_c0_pos.le]
  have hJ0_cont : ∀ i j, Continuous (fun x : Vec n => J0Mat n x i j) := fun i j => by
    by_cases hij : i = j
    · subst hij; simp only [J0Mat, Matrix.diagonal_apply_eq, jFun]; fun_prop
    · simp only [J0Mat, Matrix.diagonal_apply, hij, ↓reduceIte]; exact continuous_const
  have hK_int : Integrable (fun x => ttSq (J x - J0Mat n x)) μ := by
    unfold ttSq
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    refine (integrable_const ((Real.sqrt (n : ℝ) * c_max + c0Const) ^ 2)).mono'
      (((hJ_cd i j).continuous.sub (hJ0_cont i j)).pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [Matrix.sub_apply]; rw [← sq_abs]
    have h1 : |J x i j - J0Mat n x i j| ≤ Real.sqrt (n : ℝ) * c_max + c0Const :=
      (abs_sub _ _).trans (add_le_add (hJ_bd x i j) (hJ0_bd x i j))
    exact sq_le_sq' (by linarith [abs_nonneg (J x i j - J0Mat n x i j), tt_c0_pos, hT.c_min_pos.trans_le hT.c_min_le_max]) h1
  have hterm_i : ∀ i : Fin n,
      Integrable (fun x => (-2) * kFun ((x i) ^ 2 / 2) * (J x i i - J0Mat n x i i)) μ ∧
      (∫ x, (-2) * kFun ((x i) ^ 2 / 2) * (J x i i - J0Mat n x i i) ∂μ) ≤
        ∫ x, ∑ j : Fin n, (J x i j - J0Mat n x i j) ^ 2 ∂μ := fun i => by
    have hk_cont : Continuous (fun x : Vec n => kFun ((x i) ^ 2 / 2)) :=
      (continuous_iff_continuousAt.mpr fun s => (tt_k_hasDeriv s).continuousAt).comp (((continuous_apply i).pow 2).div_const 2)
    have hint_i : Integrable (fun x => (-2) * kFun ((x i) ^ 2 / 2) * (J x i i - J0Mat n x i i)) μ := by
      refine (integrable_const (2 * c0Const * (Real.sqrt (n : ℝ) * c_max + c0Const))).mono'
        (((continuous_const.mul hk_cont).mul ((hJ_cd i i).continuous.sub (hJ0_cont i i))).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (tt_k_nonneg _)]
      have hc0 := tt_c0_pos
      exact mul_le_mul (mul_le_mul_of_nonneg_left (tt_k_upper (by positivity)) (by norm_num))
        ((abs_sub _ _).trans (add_le_add (hJ_bd x i i) (hJ0_bd x i i))) (abs_nonneg _) (by positivity)
    -- Apply `hGauss.ibp` to `g(x) = kFun ((x i)^2 / 2) * (T x i - u0Map (x i))`
    let W_i : Vec n → ℝ := fun x => T x i - u0Map (x i)
    have hu0_d : ∀ t : ℝ, HasDerivAt u0Map (jFun (t ^ 2 / 2)) t := fun t => by
      have hc : Continuous (fun r : ℝ => Real.exp (-r ^ 2 / 2)) := by fun_prop
      have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 t)
        ⟨Set.univ, Filter.univ_mem, hc.aestronglyMeasurable⟩ hc.continuousAt).const_mul c0Const
      change HasDerivAt (fun y => c0Const * ∫ s in (0 : ℝ)..y, Real.exp (-s ^ 2 / 2)) (c0Const * Real.exp (-(t ^ 2 / 2))) t
      simpa only [neg_div] using h
    have hu0_c1 : ContDiff ℝ 1 u0Map := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (hu0_d t).differentiableAt, ?_⟩
      rw [show deriv u0Map = fun t => jFun (t ^ 2 / 2) from funext fun t => (hu0_d t).deriv]
      unfold jFun; fun_prop
    have hT_c1 : ContDiff ℝ 1 (fun y : Vec n => T y i) :=
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp (hT.smooth.of_le (by simp))
    have hWi_c1 : ContDiff ℝ 1 W_i :=
      hT_c1.sub (hu0_c1.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i))
    have hWi_pd : ∀ x j, partialDeriv W_i j x = J x i j - J0Mat n x i j := fun x j => by
      have h1 := tt_partialDeriv_hasDerivAt hWi_c1 x j
      have hT1 := tt_partialDeriv_hasDerivAt hT_c1 x j
      have hu1 : HasDerivAt (fun t : ℝ => u0Map ((x + t • stdBasis j) i)) (J0Mat n x i j) 0 := by
        by_cases hji : j = i
        · subst hji
          have heq : (fun t : ℝ => u0Map ((x + t • stdBasis j) j)) = fun t => u0Map (x j + t) := by
            ext t; simp [stdBasis]
          rw [heq]
          have hcomp := tt_hasDerivAt_shift (hu0_d (x j))
          simpa [J0Mat, Matrix.diagonal_apply_eq] using hcomp
        · have heq : (fun t : ℝ => u0Map ((x + t • stdBasis j) i)) = fun _ => u0Map (x i) := by
            ext t; simp [stdBasis, Ne.symm hji]
          rw [heq]; simpa [J0Mat, Matrix.diagonal_apply, Ne.symm hji] using hasDerivAt_const (0 : ℝ) (u0Map (x i))
      have hdiff := hT1.sub hu1
      simpa [W_i, J, jacobianMat] using h1.unique hdiff
    -- Integrability of `(T x i)^2`, `(u0Map (x i))^2`, and moments `E[(T x i)^2] = 1 = E[(u0Map (x i))^2]`
    have hf_sq : Integrable (fun y : Vec n => (y i) ^ 2 * Real.exp (-V y)) volume := by
      by_contra h
      have h1 := hf.cov_eq_id i i; simp only [↓reduceIte, ← sq] at h1
      rw [integral_undef h] at h1; norm_num at h1
    have hTi_sq_int : Integrable (fun x : Vec n => (T x i) ^ 2) μ ∧ (∫ x, (T x i) ^ 2 ∂μ) = 1 := by
      have hmeas_f : AEMeasurable (fun y : Vec n => ENNReal.ofReal (Real.exp (-V y))) volume :=
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hV.smooth.continuous.neg).measurable).aemeasurable
      have hlaw : Integrable (fun y : Vec n => (y i) ^ 2) (lawOfDensity (fun y => Real.exp (-V y))) := by
        rw [lawOfDensity, integrable_withDensity_iff_integrable_smul₀' hmeas_f (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        exact hf_sq.congr (ae_of_all _ fun y => by dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]; ring)
      have hc2 : Continuous (fun y : Vec n => (y i) ^ 2) := (continuous_apply i).pow 2
      have hi_pull : Integrable (fun x : Vec n => (T x i) ^ 2) μ :=
        (integrable_map_measure hc2.aestronglyMeasurable
          hT.smooth.continuous.measurable.aemeasurable).mp (by rw [hT.pushforward]; exact hlaw)
      have hval : (∫ x, (T x i) ^ 2 ∂μ) = 1 := by
        have hmap := integral_map hT.smooth.continuous.measurable.aemeasurable
          hc2.aestronglyMeasurable (μ := μ)
        rw [hT.pushforward, lawOfDensity, integral_withDensity_eq_integral_toReal_smul₀ hmeas_f
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hmap
        rw [← hmap]
        have hc : (∫ y, (ENNReal.ofReal (Real.exp (-V y))).toReal • (y i) ^ 2) = ∫ y, y i * y i * Real.exp (-V y) :=
          integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]; ring)
        rw [hc]; simpa using hf.cov_eq_id i i
      exact ⟨hi_pull, hval⟩
    have hgauss_half : (∫ s in Ioi (0 : ℝ), Real.exp (-(s ^ 2 / 2))) = Real.sqrt (Real.pi / 2) := by
      have hint_all : Integrable (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) volume := by
        rw [show (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) = fun s => Real.exp (-(1 / 2) * s ^ 2) by ext s; congr 1; ring]
        exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      have htot : (∫ s : ℝ, Real.exp (-(s ^ 2 / 2))) = Real.sqrt (2 * Real.pi) := by
        rw [show (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) = fun s => Real.exp (-(1 / 2) * s ^ 2) by ext s; congr 1; ring,
          integral_gaussian (1 / 2), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
      have hsp := integral_add_compl (s := Iic (0 : ℝ)) (f := fun s : ℝ => Real.exp (-(s ^ 2 / 2))) measurableSet_Iic hint_all
      rw [compl_Iic, integral_Iic_eq_integral_Iio] at hsp
      have hneg : (∫ s in Iio (0 : ℝ), Real.exp (-(s ^ 2 / 2))) = ∫ s in Ioi (0 : ℝ), Real.exp (-(s ^ 2 / 2)) := by
        have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) (Iio 0)
        have hpre : (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext y; simp
        rw [hpre] at h; rw [← h]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => by simp
      have h2 : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
        calc Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (2 * Real.pi) / Real.sqrt ((2 : ℝ) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt (2 * Real.pi / (2 : ℝ) ^ 2) := (Real.sqrt_div (by positivity) _).symm
          _ = Real.sqrt (Real.pi / 2) := by congr 1; ring
      linarith
    have hu0_eq : ∀ r : ℝ, u0Map r = c0Const * ∫ s in (0 : ℝ)..r, Real.exp (-(s ^ 2 / 2)) := fun r => by
      unfold u0Map; congr 1; exact intervalIntegral.integral_congr fun s _ => by rw [neg_div]
    have hu0_odd : ∀ t : ℝ, u0Map (-t) = -u0Map t := fun t => by
      rw [hu0_eq (-t), hu0_eq t]
      have h := intervalIntegral.integral_comp_neg (f := fun s : ℝ => Real.exp (-(s ^ 2 / 2))) (a := (0 : ℝ)) (b := t)
      simp only [neg_zero, neg_sq] at h
      rw [intervalIntegral.integral_symm, ← h]; ring
    have hu0_bd : ∀ t : ℝ, |u0Map t| ≤ Real.sqrt 3 := fun t => by
      have h1 : ∀ r : ℝ, 0 ≤ r → u0Map r ≤ Real.sqrt 3 := fun r hr => by
        have h1D : (∫ s in (0 : ℝ)..r, Real.exp (-(s ^ 2 / 2))) ≤ Real.sqrt (Real.pi / 2) := by
          rw [intervalIntegral.integral_of_le hr]
          have hpos : IntegrableOn (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) (Ioi 0) volume := by
            have hrew : (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) = fun s => Real.exp (-(1 / 2) * s ^ 2) := by ext s; congr 1; ring
            rw [hrew]; exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
          have hsub : Ioc 0 r ⊆ Ioi 0 := fun s hs => hs.1
          have hm := setIntegral_mono_set hpos (ae_of_all _ fun s => (Real.exp_pos _).le) (Eventually.of_forall fun _ h => hsub h)
          linarith [hgauss_half]
        rw [hu0_eq r]
        calc c0Const * ∫ s in (0 : ℝ)..r, Real.exp (-(s ^ 2 / 2))
            ≤ c0Const * Real.sqrt (Real.pi / 2) := mul_le_mul_of_nonneg_left h1D tt_c0_pos.le
          _ = Real.sqrt 3 := by
              unfold c0Const; rw [← Real.sqrt_mul (by positivity : 0 ≤ 6 / Real.pi)]
              congr 1; field_simp [Real.pi_pos.ne']; ring
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg (by rw [hu0_eq t]; exact mul_nonneg tt_c0_pos.le (intervalIntegral.integral_nonneg ht fun _ _ => (Real.exp_pos _).le))]
        exact h1 t ht
      · rw [← abs_neg, ← hu0_odd t, abs_of_nonneg (by rw [hu0_eq (-t)]; exact mul_nonneg tt_c0_pos.le (intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le))]
        exact h1 (-t) (by linarith)
    have hu0_sq_val : (∫ x : Vec n, (u0Map (x i)) ^ 2 ∂μ) = 1 := by
      have h1D_val : (∫ t : ℝ, (u0Map t) ^ 2 * stdGaussianDensity1D t) = 1 := by
        have hrel : ∀ t : ℝ, (u0Map t) ^ 2 * stdGaussianDensity1D t = (1 / (2 * Real.sqrt 3)) * ((u0Map t) ^ 2 * jFun (t ^ 2 / 2)) := fun t => by
          unfold stdGaussianDensity1D jFun c0Const
          have hrt : Real.sqrt (6 / Real.pi) = 2 * Real.sqrt 3 / Real.sqrt (2 * Real.pi) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 2),
              ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 2 * 3)]
            congr 1; field_simp [Real.pi_pos.ne']; ring
          rw [hrt]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
        have h1D_int : Integrable (fun t : ℝ => (u0Map t) ^ 2 * stdGaussianDensity1D t) volume := by
          have h1 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (3 / Real.sqrt (2 * Real.pi))
          refine h1.mono' (((hu0_c1.continuous.pow 2).mul (continuous_const.mul (Real.continuous_exp.comp
            ((continuous_pow 2).div_const 2).neg))).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
          have hpos : 0 ≤ stdGaussianDensity1D t := by unfold stdGaussianDensity1D; positivity
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hpos)]
          have hu2 : (u0Map t) ^ 2 ≤ 3 := by
            rw [← sq_abs (u0Map t)]
            have := pow_le_pow_left₀ (abs_nonneg (u0Map t)) (hu0_bd t) 2
            rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at this
          unfold stdGaussianDensity1D
          have heq : -(t ^ 2 / 2) = -(1 / 2) * t ^ 2 := by ring
          rw [heq]
          calc u0Map t ^ 2 * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2) * t ^ 2))
              ≤ 3 * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2) * t ^ 2)) :=
                mul_le_mul_of_nonneg_right hu2 (by positivity)
            _ = 3 / Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2) * t ^ 2) := by ring
        have htend := intervalIntegral_tendsto_integral h1D_int tendsto_neg_atTop_atBot tendsto_id
        have heval_R : ∀ R : ℝ, (∫ t in (-R)..R, (u0Map t) ^ 2 * stdGaussianDensity1D t) =
            (u0Map R) ^ 3 / (3 * Real.sqrt 3) := fun R => by
          have hd : ∀ t ∈ uIcc (-R) R, HasDerivAt (fun r => (u0Map r) ^ 3 / (6 * Real.sqrt 3))
              ((u0Map t) ^ 2 * stdGaussianDensity1D t) t := fun t _ => by
            rw [hrel t]
            convert ((hu0_d t).pow 3).div_const (6 * Real.sqrt 3) using 1; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (((hu0_c1.continuous.pow 2).mul (continuous_const.mul (Real.continuous_exp.comp
              ((continuous_pow 2).div_const 2).neg))).intervalIntegrable (μ := volume) (-R) R), hu0_odd R]
          ring
        have hu0_top : Tendsto u0Map atTop (𝓝 (Real.sqrt 3)) := by
          have h1 : Tendsto (fun R : ℝ => ∫ s in (0 : ℝ)..R, Real.exp (-(s ^ 2 / 2))) atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
            have hint_pos : IntegrableOn (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) (Ioi 0) volume := by
              rw [show (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) = fun s => Real.exp (-(1 / 2) * s ^ 2) by ext s; congr 1; ring]
              exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
            rw [← hgauss_half]
            exact intervalIntegral_tendsto_integral_Ioi 0 hint_pos tendsto_id
          have h2 := h1.const_mul c0Const
          have h3 : c0Const * Real.sqrt (Real.pi / 2) = Real.sqrt 3 := by
            unfold c0Const; rw [← Real.sqrt_mul (by positivity : 0 ≤ 6 / Real.pi)]
            congr 1; field_simp [Real.pi_pos.ne']; ring
          rw [h3] at h2
          exact h2.congr fun r => (hu0_eq r).symm
        have htend2 : Tendsto (fun R : ℝ => (u0Map R) ^ 3 / (3 * Real.sqrt 3)) atTop (𝓝 1) := by
          have h1 := (hu0_top.pow 3).div_const (3 * Real.sqrt 3)
          have h2 : Real.sqrt 3 ^ 3 / (3 * Real.sqrt 3) = 1 := by
            rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_comm 3, div_self (by positivity)]
          rwa [h2] at h1
        exact tendsto_nhds_unique (htend.congr heval_R) htend2
      -- Lift 1D integral to `stdGaussianMeasure n`
      have hmeas_g := tt_stdGaussian_aemeas n
      have hfac := tt_stdGaussian_fac n
      have h1D_mass : (∫ t : ℝ, stdGaussianDensity1D t) = 1 := by
        have hrew : stdGaussianDensity1D = fun t => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * t ^ 2) := by
          ext t; unfold stdGaussianDensity1D; congr 2; ring
        rw [hrew, integral_const_mul, integral_gaussian (1 / 2)]
        rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, one_div, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
      rw [show μ = stdGaussianMeasure n from rfl, stdGaussianMeasure, lawOfDensity,
        integral_withDensity_eq_integral_toReal_smul₀ hmeas_g (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hprod : (fun x : Vec n => (ENNReal.ofReal (stdGaussianDensity n x)).toReal • (u0Map (x i)) ^ 2) =
          fun x => ∏ j : Fin n, (if j = i then (u0Map (x j)) ^ 2 * stdGaussianDensity1D (x j) else stdGaussianDensity1D (x j)) := by
        ext x
        have hnn : 0 ≤ stdGaussianDensity n x := by unfold stdGaussianDensity; positivity
        rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, hfac x, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have herase : ∏ j ∈ Finset.univ.erase i,
              (if j = i then (u0Map (x j)) ^ 2 * stdGaussianDensity1D (x j) else stdGaussianDensity1D (x j)) =
            ∏ j ∈ Finset.univ.erase i, stdGaussianDensity1D (x j) :=
          Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.mem_erase.mp hj).1]
        rw [herase]; ring
      let F : Fin n → ℝ → ℝ := fun j t => if j = i then (u0Map t) ^ 2 * stdGaussianDensity1D t else stdGaussianDensity1D t
      rw [hprod]
      change (∫ x : Fin n → ℝ, ∏ j : Fin n, F j (x j) ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) = 1
      rw [integral_fintype_prod_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      dsimp only [F]; simp only [↓reduceIte]
      have herase : ∏ j ∈ Finset.univ.erase i,
            (∫ t : ℝ, if j = i then (u0Map t) ^ 2 * stdGaussianDensity1D t else stdGaussianDensity1D t) = 1 :=
        Finset.prod_eq_one fun j hj => by simp [if_neg (Finset.mem_erase.mp hj).1, h1D_mass]
      rw [herase, mul_one, h1D_val]
    have hu0_sq_int : Integrable (fun x : Vec n => (u0Map (x i)) ^ 2) μ :=
      (integrable_const (3 : ℝ)).mono' ((hu0_c1.continuous.comp (continuous_apply i)).pow 2).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (u0Map (x i))]
          have := pow_le_pow_left₀ (abs_nonneg (u0Map (x i))) (hu0_bd (x i)) 2
          rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at this)
    have hWi_sq_int : Integrable (fun x : Vec n => (W_i x) ^ 2) μ := by
      refine ((hTi_sq_int.1.add hu0_sq_int).const_mul 2).mono' (hWi_c1.continuous.pow 2).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply, W_i]
      nlinarith [sq_nonneg (T x i + u0Map (x i))]
    have hWi_grad_int : Integrable (fun x : Vec n => eucSqNorm (gradVec W_i x)) μ := by
      have heq : (fun x => eucSqNorm (gradVec W_i x)) = fun x => ∑ j : Fin n, (J x i j - J0Mat n x i j) ^ 2 := by
        ext x; unfold eucSqNorm gradVec; exact Finset.sum_congr rfl fun j _ => by rw [hWi_pd x j]
      rw [heq]
      refine integrable_finsetSum _ fun j _ => ?_
      refine (integrable_const ((Real.sqrt (n : ℝ) * c_max + c0Const) ^ 2)).mono'
        (((hJ_cd i j).continuous.sub (hJ0_cont i j)).pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have h1 : |J x i j - J0Mat n x i j| ≤ Real.sqrt (n : ℝ) * c_max + c0Const :=
        (abs_sub _ _).trans (add_le_add (hJ_bd x i j) (hJ0_bd x i j))
      exact sq_le_sq' (by linarith [abs_nonneg (J x i j - J0Mat n x i j), tt_c0_pos, hT.c_min_pos.trans_le hT.c_min_le_max]) h1
    -- Apply `hGauss.ibp` to `g(x) = kFun ((x i)^2 / 2) * W_i x`
    let g : Vec n → ℝ := fun x => kFun ((x i) ^ 2 / 2) * W_i x
    have hk_c1_1D : ContDiff ℝ 1 (fun r : ℝ => kFun (r ^ 2 / 2)) := by
      rw [contDiff_one_iff_deriv]
      have hd : ∀ r, HasDerivAt (fun s => kFun (s ^ 2 / 2)) (r * (kFun (r ^ 2 / 2) - tFun (r ^ 2 / 2))) r := fun r => by
        have h : HasDerivAt (fun s : ℝ => kFun (s ^ 2 / 2)) ((kFun (r ^ 2 / 2) - tFun (r ^ 2 / 2)) * r) r := by
          simpa only [Function.comp_def] using (tt_k_hasDeriv (r ^ 2 / 2)).comp r (tt_hasDerivAt_sq_half r)
        convert h using 1; ring
      refine ⟨fun r => (hd r).differentiableAt, ?_⟩
      rw [show deriv (fun s => kFun (s ^ 2 / 2)) = fun r => r * (kFun (r ^ 2 / 2) - tFun (r ^ 2 / 2)) from funext fun r => (hd r).deriv]
      have hkc : Continuous kFun := continuous_iff_continuousAt.mpr fun s => (tt_k_hasDeriv s).continuousAt
      exact continuous_id.mul ((hkc.comp ((continuous_pow 2).div_const 2)).sub (tt_t_continuous.comp ((continuous_pow 2).div_const 2)))
    have hg_c1 : ContDiff ℝ 1 g := (hk_c1_1D.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)).mul hWi_c1
    have hg_pd : ∀ x j, partialDeriv g j x =
        (if j = i then x i * (kFun ((x i) ^ 2 / 2) - tFun ((x i) ^ 2 / 2)) * W_i x else 0) +
        kFun ((x i) ^ 2 / 2) * (J x i j - J0Mat n x i j) := fun x j => by
      have h1 := tt_partialDeriv_hasDerivAt hg_c1 x j
      have hW_d : HasDerivAt (fun t : ℝ => W_i (x + t • stdBasis j)) (J x i j - J0Mat n x i j) 0 := by
        rw [← hWi_pd x j]; exact tt_partialDeriv_hasDerivAt hWi_c1 x j
      have hk_d : HasDerivAt (fun t : ℝ => kFun (((x + t • stdBasis j) i) ^ 2 / 2))
          (if j = i then x i * (kFun ((x i) ^ 2 / 2) - tFun ((x i) ^ 2 / 2)) else 0) 0 := by
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl]
          have heq : (fun t : ℝ => kFun (((x + t • stdBasis j) j) ^ 2 / 2)) = fun t => kFun ((x j + t) ^ 2 / 2) := by
            ext t; simp [stdBasis]
          rw [heq]
          have hd1 : HasDerivAt (fun s : ℝ => kFun (s ^ 2 / 2)) ((kFun ((x j) ^ 2 / 2) - tFun ((x j) ^ 2 / 2)) * x j) (x j) := by
            simpa only [Function.comp_def] using (tt_k_hasDeriv ((x j) ^ 2 / 2)).comp (x j) (tt_hasDerivAt_sq_half (x j))
          have hd2 := tt_hasDerivAt_shift hd1
          convert hd2 using 1; ring
        · rw [if_neg hji]
          have heq : (fun t : ℝ => kFun (((x + t • stdBasis j) i) ^ 2 / 2)) = fun _ => kFun ((x i) ^ 2 / 2) := by
            ext t; simp [stdBasis, Ne.symm hji]
          rw [heq]; exact hasDerivAt_const (0 : ℝ) _
      have hprod := hk_d.mul hW_d
      have hu := h1.unique hprod
      simp only [zero_smul, add_zero] at hu
      rw [hu]; split_ifs <;> ring
    have hg_sq : Integrable (fun x => |g x| ^ 2) μ := by
      refine (hWi_sq_int.const_mul (c0Const ^ 2)).mono' (hg_c1.continuous.abs.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [g]
      rw [abs_mul, mul_pow, abs_of_nonneg (tt_k_nonneg _), sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tt_k_nonneg _) (tt_k_upper (by positivity)) 2) (sq_nonneg _)
    have hg_grad : Integrable (fun x => eucSqNorm (gradVec g x)) μ := by
      unfold eucSqNorm gradVec
      refine integrable_finsetSum _ fun j _ => ?_
      have hcont_j : Continuous (fun x => (partialDeriv g j x) ^ 2) :=
        (((hg_c1.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
      -- Notice `|x i * (k - t)| ≤ |u0Map (x i)| ≤ √3` (since `0 ≤ t - k ≤ t` and `|x| t(x²/2) = |u0Map x| ≤ √3`!)
      have hterm1_bd : ∀ x : Vec n, |x i * (kFun ((x i) ^ 2 / 2) - tFun ((x i) ^ 2 / 2))| ≤ Real.sqrt 3 := fun x => by
        rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (tt_k_le_t _))]
        have hle : tFun ((x i) ^ 2 / 2) - kFun ((x i) ^ 2 / 2) ≤ tFun ((x i) ^ 2 / 2) := by linarith [tt_k_nonneg ((x i) ^ 2 / 2)]
        have h1 := mul_le_mul_of_nonneg_left hle (abs_nonneg (x i))
        have h2 : |x i| * tFun ((x i) ^ 2 / 2) = |u0Map (x i)| := by
          rw [tt_u0_eq_mul_tFun, abs_mul, abs_of_nonneg (le_trans (tt_k_nonneg _) (tt_k_le_t _))]
        linarith [hu0_bd (x i)]
      let B2 : ℝ := c0Const * (Real.sqrt (n : ℝ) * c_max + c0Const)
      have hB2_nn : 0 ≤ B2 := by
        dsimp only [B2]; have hc0 := tt_c0_pos; have hcm := hT.c_min_pos.trans_le hT.c_min_le_max; positivity
      refine (((hWi_sq_int.const_mul 3).add (integrable_const (B2 ^ 2))).const_mul 2).mono' hcont_j.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hg_pd x j]; dsimp only [Pi.add_apply]
      have ha_sq : (if j = i then x i * (kFun ((x i) ^ 2 / 2) - tFun ((x i) ^ 2 / 2)) * W_i x else 0) ^ 2 ≤ 3 * (W_i x) ^ 2 := by
        split_ifs
        · rw [mul_pow, ← sq_abs (x i * _)]
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hterm1_bd x) 2
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        · rw [zero_pow two_ne_zero]; positivity
      have hb_sq : (kFun ((x i) ^ 2 / 2) * (J x i j - J0Mat n x i j)) ^ 2 ≤ B2 ^ 2 := by
        rw [← sq_abs]
        have h1 : |kFun ((x i) ^ 2 / 2) * (J x i j - J0Mat n x i j)| ≤ B2 := by
          rw [abs_mul, abs_of_nonneg (tt_k_nonneg _)]
          have hc0 := tt_c0_pos
          exact mul_le_mul (tt_k_upper (by positivity)) ((abs_sub _ _).trans (add_le_add (hJ_bd x i j) (hJ0_bd x i j)))
            (abs_nonneg _) (by positivity)
        exact sq_le_sq' (by linarith [abs_nonneg (kFun ((x i) ^ 2 / 2) * (J x i j - J0Mat n x i j)), hB2_nn]) h1
      nlinarith [sq_nonneg ((if j = i then x i * (kFun ((x i) ^ 2 / 2) - tFun ((x i) ^ 2 / 2)) * W_i x else 0) -
        kFun ((x i) ^ 2 / 2) * (J x i j - J0Mat n x i j))]
    have hibp := hGauss.ibp g i hg_c1 hg_sq hg_grad
    -- Simplify `hibp`: `E[u0Map(x i) * W_i x] = E[kFun((x i)^2/2) * (J x i i - J0Mat n x i i)]`!
    have hu0W_int : Integrable (fun x => u0Map (x i) * W_i x) μ := by
      refine (((hu0_sq_int.add hWi_sq_int).const_mul (1 / 2))).mono'
        ((hu0_c1.continuous.comp (continuous_apply i)).mul hWi_c1.continuous).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u0Map (x i) - W_i x), sq_nonneg (u0Map (x i) + W_i x)]
    have hk_pd_int : Integrable (fun x => kFun ((x i) ^ 2 / 2) * (J x i i - J0Mat n x i i)) μ := by
      simpa [mul_assoc] using hint_i.const_mul (-(1 / 2))
    have hdiff_ibp : (∫ x, u0Map (x i) * W_i x ∂μ) = ∫ x, kFun ((x i) ^ 2 / 2) * (J x i i - J0Mat n x i i) ∂μ := by
      have hrew : (fun x => x i * g x - partialDeriv g i x) =
          fun x => u0Map (x i) * W_i x - kFun ((x i) ^ 2 / 2) * (J x i i - J0Mat n x i i) := by
        ext x; rw [hg_pd x i, if_pos rfl, tt_u0_eq_mul_tFun (x i)]; dsimp only [g]; ring
      have hpd_i_int : Integrable (fun x => partialDeriv g i x) μ := by
        refine ((integrable_const (1 : ℝ)).add hg_grad).mono'
          (((hg_c1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
        have hle : (partialDeriv g i x) ^ 2 ≤ eucSqNorm (gradVec g x) :=
          Finset.single_le_sum (f := fun j => (partialDeriv g j x) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (partialDeriv g i x - 1), sq_nonneg (partialDeriv g i x + 1)]
      have h1 : Integrable (fun x => x i * g x) μ := by
        have hrew2 : (fun x => x i * g x) = fun x => u0Map (x i) * W_i x + (partialDeriv g i x - kFun ((x i) ^ 2 / 2) * (J x i i - J0Mat n x i i)) := by
          ext x; have := congrFun hrew x; linarith
        rw [hrew2]; exact hu0W_int.add (hpd_i_int.sub hk_pd_int)
      have hsub0 : (∫ x, (x i * g x - partialDeriv g i x) ∂μ) = 0 := by
        rw [integral_sub h1 hpd_i_int, hibp, sub_self]
      rw [hrew, integral_sub hu0W_int hk_pd_int] at hsub0
      linarith
    -- `-2 E[u0Map(x i) * W_i x] = E[(W_i x)^2]` since `E[(T x i)^2] = E[(u0Map(x i))^2] = 1`!
    have hW_eq : (∫ x, (-2) * kFun ((x i) ^ 2 / 2) * (J x i i - J0Mat n x i i) ∂μ) = ∫ x, (W_i x) ^ 2 ∂μ := by
      have h1 : (∫ x, (-2) * kFun ((x i) ^ 2 / 2) * (J x i i - J0Mat n x i i) ∂μ) =
          (-2) * ∫ x, kFun ((x i) ^ 2 / 2) * (J x i i - J0Mat n x i i) ∂μ := by
        simp_rw [mul_assoc]; exact integral_const_mul (-2) _
      rw [h1, ← hdiff_ibp]
      have halg : (fun x => (W_i x) ^ 2) = fun x => ((T x i) ^ 2 - (u0Map (x i)) ^ 2) + (-2) * (u0Map (x i) * W_i x) := by
        ext x; dsimp only [W_i]; ring
      have hsub_int : Integrable (fun x => (T x i) ^ 2 - (u0Map (x i)) ^ 2) μ := hTi_sq_int.1.sub hu0_sq_int
      have hmul_int : Integrable (fun x => (-2) * (u0Map (x i) * W_i x)) μ := hu0W_int.const_mul (-2)
      rw [halg, integral_add hsub_int hmul_int,
        integral_sub hTi_sq_int.1 hu0_sq_int, integral_const_mul, hTi_sq_int.2, hu0_sq_val, sub_self, zero_add]
    -- `W_i` is odd so `E[W_i] = 0`; apply `hGauss.poincare`!
    have hWi_mean0 : (∫ x, W_i x ∂μ) = 0 := by
      have hodd : ∀ x, W_i (-x) = -W_i x := fun x => by
        dsimp only [W_i]
        rw [hT.odd x, Pi.neg_apply, Pi.neg_apply, hu0_odd (x i)]; ring
      have hneg_inv : μ.map Neg.neg = μ := by
        change (stdGaussianMeasure n).map Neg.neg = stdGaussianMeasure n
        ext s hs
        rw [Measure.map_apply measurable_neg hs, stdGaussianMeasure, lawOfDensity, withDensity_apply _ hs,
          withDensity_apply _ (measurable_neg hs)]
        have hmp := Measure.measurePreserving_neg (volume : Measure (Vec n))
        rw [← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg (Vec n)).measurableEmbedding _ s]
        refine setLIntegral_congr_fun (measurable_neg hs) fun x _ => ?_
        simp [stdGaussianDensity, eucSqNorm_neg]
      have hmap := integral_map measurable_neg.aemeasurable hWi_c1.continuous.aestronglyMeasurable (μ := μ)
      rw [hneg_inv] at hmap
      have h2 : (∫ x, W_i (-x) ∂μ) = -(∫ x, W_i x ∂μ) := by simp_rw [hodd]; exact integral_neg _
      linarith
    have hpoinc := hGauss.poincare W_i hWi_c1 hWi_sq_int hWi_grad_int
    rw [hWi_mean0] at hpoinc; simp only [sub_zero] at hpoinc
    have hgrad_eq : (∫ x, eucSqNorm (gradVec W_i x) ∂μ) = ∫ x, ∑ j : Fin n, (J x i j - J0Mat n x i j) ^ 2 ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => by unfold eucSqNorm gradVec; exact Finset.sum_congr rfl fun j _ => by rw [hWi_pd x j])
    rw [hgrad_eq] at hpoinc
    exact ⟨hint_i, hW_eq.le.trans hpoinc⟩
  refine ⟨integrable_finsetSum _ fun i _ => (hterm_i i).1, hK_int, ?_⟩
  rw [integral_finsetSum _ fun i _ => (hterm_i i).1]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hterm_i i).2
  have hK_eq : (∑ i : Fin n, ∫ x, ∑ j : Fin n, (J x i j - J0Mat n x i j) ^ 2 ∂μ) =
      ∫ x, ttSq (J x - J0Mat n x) ∂μ := by
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_]
    · rfl
    · refine (integrable_const ((Real.sqrt (n : ℝ) * c_max + c0Const) ^ 2)).mono'
        (((hJ_cd i j).continuous.sub (hJ0_cont i j)).pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have h1 : |J x i j - J0Mat n x i j| ≤ Real.sqrt (n : ℝ) * c_max + c0Const :=
        (abs_sub _ _).trans (add_le_add (hJ_bd x i j) (hJ0_bd x i j))
      exact sq_le_sq' (by linarith [abs_nonneg (J x i j - J0Mat n x i j), tt_c0_pos, hT.c_min_pos.trans_le hT.c_min_le_max]) h1
  rw [hK_eq] at hsum
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

set_option maxHeartbeats 800000 in
private lemma tt_reference_ibp (hGauss : GaussianSobolevInputs)
    {n : ℕ} (hn : 1 ≤ n)
    {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max) :
    let J := jacobianMat T
    let hJ := fun x => (hT.jac_bounds x).1
    let S := SMat J hJ
    let hS := SMat_isHermitian J hJ
    let D := ttDField S hS
    let d := (1 / 2) * Real.log 12 - diffEntropy (fun x => Real.exp (-V x)) / (n : ℝ)
    let κ := matL2Sq (fun x => J x - J0Mat n x)
    Integrable (fun x => ttMix (S x) (hS x) x ttRef) (stdGaussianMeasure n) ∧
    Integrable (fun x => ttSq (D x)) (stdGaussianMeasure n) ∧
    Integrable (fun x => ttSq (J x - J0Mat n x)) (stdGaussianMeasure n) ∧
    (1 / (n : ℝ)) * (∫ x, ttMix (S x) (hS x) x ttRef ∂(stdGaussianMeasure n)) ≤
      matGradL2Sq (ttPField S hS) - matGradL2Sq D - 2 * d + κ := by
  letI := tt_stdGaussian_prob n
  let μ := stdGaussianMeasure n
  let J := jacobianMat T
  let hJ := fun x => (hT.jac_bounds x).1
  let S := SMat J hJ
  let hS := SMat_isHermitian J hJ
  let P_S := ttPField S hS
  let P_Q : Vec n → TTMat n := fun x => Matrix.diagonal (fun i => PFun ((x i) ^ 2 / 2))
  let D := ttDField S hS
  -- Obtain Terms 1, 3, 4
  have hT1 := tt_ref_term1_F hGauss n
  obtain ⟨hT3_int, hT3_val⟩ := tt_ref_term3_entropy hn hV hf hT
  obtain ⟨hT4_int, hK_int, hT4_le⟩ := tt_ref_term4_W_poincare hGauss hn hV hf hT
  -- Regularity & integrability of `P_S`, `P_Q`, `D`, `∇P_S`, `∇P_Q`, `∇D`
  have hPS_eq : ∀ x, P_S x = symMatFun (J x) (hJ x) (fun y => PFun (ttLog y)) := fun x =>
    tt_spectral_comp (J x) (hJ x) ttLog PFun
  have hPS_cd : ∀ i j, ContDiff ℝ 1 (fun x => P_S x i j) := by
    have hc := (symMatFun_contDiff_one_and_deriv hT (fun y => PFun (ttLog y)) (tt_P_c1.comp_contDiffOn tt_log_c1)).1
    intro i j
    have heq : (fun x => P_S x i j) = fun x => symMatFun (J x) (hJ x) (fun y => PFun (ttLog y)) i j :=
      funext fun x => congrFun (congrFun (hPS_eq x) i) j
    rw [heq]; exact hc i j
  have hPS_bd : ∃ M_P : ℝ, 0 ≤ M_P ∧ ∀ x i j, |P_S x i j| ≤ M_P := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := c_min) (b := c_max)).exists_bound_of_continuousOn
      ((tt_P_c1.comp_contDiffOn tt_log_c1).continuousOn.mono fun y hy => hT.c_min_pos.trans_le hy.1)
    refine ⟨Real.sqrt (n : ℝ) * max M₀ 0, by positivity, fun x i j => ?_⟩
    have h1 : (P_S x i j) ^ 2 ≤ ttSq (P_S x) :=
      (Finset.single_le_sum (f := fun b => (P_S x i b) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, (P_S x a b) ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have h2 : ttSq (P_S x) ≤ (n : ℝ) * (max M₀ 0) ^ 2 := by
      rw [hPS_eq x, ← tt_sq_mul _ _ (tt_orthogonal (hJ x)).2, tt_spectral_mul,
        tt_sq_mul_left _ _ (tt_orthogonal (hJ x)).1]
      unfold ttSq
      calc ∑ a, ∑ b, (Matrix.diagonal (fun r => PFun (ttLog ((hJ x).eigenvalues r))) a b) ^ 2
          = ∑ a, (PFun (ttLog ((hJ x).eigenvalues a))) ^ 2 := Finset.sum_congr rfl fun a _ => by simp [Matrix.diagonal_apply]
        _ ≤ ∑ _a : Fin n, (max M₀ 0) ^ 2 := Finset.sum_le_sum fun a _ => by
            have hlo : c_min ≤ (hJ x).eigenvalues a := by
              let U := (hJ x).eigenvectorUnitary.val
              have hu := (tt_orthogonal (hJ x)).1
              have hd : J x * U = U * Matrix.diagonal (hJ x).eigenvalues := by
                have h := tt_spectral_mul (J x) (hJ x) id; rwa [tt_spectral_id] at h
              have he (B : TTMat n) : (∑ r, ∑ s, U r a * B r s * U s a) = (Matrix.transpose U * (B * U)) a a := by
                rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ => ?_
                rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
              have hl := (hT.jac_bounds x).2.1 (fun r => U r a)
              rw [he, he, hd, ← Matrix.mul_assoc (Matrix.transpose U) U, hu, Matrix.one_mul, Matrix.diagonal_apply_eq] at hl
              have hmU : (c_min • (1 : TTMat n)) * U = c_min • U := by rw [smul_mul_assoc, one_mul]
              rw [hmU, mul_smul_comm, hu] at hl; simpa using hl
            have hhi : (hJ x).eigenvalues a ≤ c_max := by
              let U := (hJ x).eigenvectorUnitary.val
              have hu := (tt_orthogonal (hJ x)).1
              have hd : J x * U = U * Matrix.diagonal (hJ x).eigenvalues := by
                have h := tt_spectral_mul (J x) (hJ x) id; rwa [tt_spectral_id] at h
              have he (B : TTMat n) : (∑ r, ∑ s, U r a * B r s * U s a) = (Matrix.transpose U * (B * U)) a a := by
                rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ => ?_
                rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
              have hu' := (hT.jac_bounds x).2.2 (fun r => U r a)
              rw [he, he, hd, ← Matrix.mul_assoc (Matrix.transpose U) U, hu, Matrix.one_mul, Matrix.diagonal_apply_eq] at hu'
              have hmU : (c_max • (1 : TTMat n)) * U = c_max • U := by rw [smul_mul_assoc, one_mul]
              rw [hmU, mul_smul_comm, hu] at hu'; simpa using hu'
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (PFun (ttLog ((hJ x).eigenvalues a))), le_max_right M₀ 0])
              ((hM₀ _ ⟨hlo, hhi⟩).trans (le_max_left _ _))
        _ = (n : ℝ) * (max M₀ 0) ^ 2 := by simp
    have h12 : (P_S x i j) ^ 2 ≤ (n : ℝ) * (max M₀ 0) ^ 2 := h1.trans h2
    have hrt := Real.le_sqrt_of_sq_le (by rwa [sq_abs] : |P_S x i j| ^ 2 ≤ (n : ℝ) * (max M₀ 0) ^ 2)
    rwa [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (le_max_right M₀ 0)] at hrt
  rcases hPS_bd with ⟨M_P, hMP_nn, hMP⟩
  -- Integrability of `P_Q`, `D`, and `∇P_S` (via `divided_difference_energy_bound` or `kSpectral_derivative`? Even simpler: `tt_P_c1` gives `PFun (t²/2)² ≤ C (1 + t²/2 + c₀²)`!)
  have hPQ_sq_int : ∀ i : Fin n, Integrable (fun x : Vec n => (PFun ((x i) ^ 2 / 2)) ^ 2) μ := fun i => by
    obtain ⟨C_s, hCs_pos, hscal, _⟩ := section_9_scalar_identities
    have hcont : Continuous (fun x : Vec n => (PFun ((x i) ^ 2 / 2)) ^ 2) :=
      (tt_P_c1.continuous.comp (((continuous_apply i).pow 2).div_const 2)).pow 2
    refine (((integrable_const (1 + c0Const ^ 2)).add ((tt_stdGaussian_pow_int n i 2).div_const 2)).const_mul C_s).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
    have h1 := (hscal ((x i) ^ 2 / 2)).2.2.2.2.2.2
    rw [max_eq_left (by positivity : (0 : ℝ) ≤ (x i) ^ 2 / 2)] at h1
    have hj_le : jFun ((x i) ^ 2 / 2) ^ 2 ≤ c0Const ^ 2 := by
      unfold jFun; rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x i)])))
    have hsq : |x i| ^ 2 = (x i) ^ 2 := sq_abs _
    rw [hsq]; nlinarith [hCs_pos]
  have hD_int : Integrable (fun x => ttSq (D x)) μ := by
    unfold ttSq D ttDField
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have hrew : (fun x => (ttPField S hS x - Matrix.diagonal (fun i => PFun ((x i) ^ 2 / 2))) i i ^ 2) =
          fun x => (P_S x i i - PFun ((x i) ^ 2 / 2)) ^ 2 := funext fun x => by simp [P_S]
      rw [hrew]
      refine (((integrable_const (M_P ^ 2)).add (hPQ_sq_int i)).const_mul 2).mono'
        (((hPS_cd i i).continuous.sub (tt_P_c1.continuous.comp (((continuous_apply i).pow 2).div_const 2))).pow 2).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
      have h1 : (P_S x i i) ^ 2 ≤ M_P ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (P_S x i i), hMP_nn]) (hMP x i i)
      nlinarith [sq_nonneg (P_S x i i + PFun ((x i) ^ 2 / 2))]
    · have hrew : (fun x => (ttPField S hS x - Matrix.diagonal (fun i => PFun ((x i) ^ 2 / 2))) i j ^ 2) =
          fun x => (P_S x i j) ^ 2 := funext fun x => by simp [P_S, Matrix.diagonal_apply_ne _ hij]
      rw [hrew]
      refine (integrable_const (M_P ^ 2)).mono' ((hPS_cd i j).continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (P_S x i j), hMP_nn]) (hMP x i j)
  have hPS_grad_int : Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv P_S k x i j) ^ 2) μ := by
    have hE_J := nablaJ_integrable hn hV hf hT
    obtain ⟨_, hderiv⟩ := symMatFun_contDiff_one_and_deriv hT (fun y => PFun (ttLog y)) (tt_P_c1.comp_contDiffOn tt_log_c1)
    have hdp_cont : ContinuousOn (deriv (fun y => PFun (ttLog y))) (Icc c_min c_max) := by
      have heq : ∀ y ∈ Icc c_min c_max, deriv (fun z => PFun (ttLog z)) y = Real.sqrt (MFun (ttLog y)) * (-y⁻¹) := fun y hy =>
        ((tt_P_deriv (ttLog y)).comp y (tt_log_deriv (hT.c_min_pos.trans_le hy.1))).deriv
      refine ContinuousOn.congr ?_ heq
      have h1 : ContinuousOn (fun y : ℝ => Real.sqrt (MFun (ttLog y))) (Icc c_min c_max) :=
        (tt_M_continuous.comp_continuousOn (tt_log_c1.continuousOn.mono fun (y : ℝ) (hy : y ∈ Icc c_min c_max) =>
          hT.c_min_pos.trans_le hy.1)).sqrt
      have h2 : ContinuousOn (fun y : ℝ => -(y⁻¹)) (Icc c_min c_max) :=
        (continuousOn_inv₀.mono fun (y : ℝ) (hy : y ∈ Icc c_min c_max) =>
          (hT.c_min_pos.trans_le hy.1).ne').neg
      exact h1.mul h2
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := c_min) (b := c_max)).exists_bound_of_continuousOn hdp_cont
    have hcont_g : Continuous (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv P_S k x i j) ^ 2) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        (((hPS_cd i j).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
    refine (hE_J.const_mul ((max M₁ 0) ^ 2)).mono' hcont_g.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hswap : ∀ A : Vec n → TTMat n, (∑ i, ∑ j, ∑ k, (matPartialDeriv A k x i j) ^ 2) =
        ∑ k, ttSq (matPartialDeriv A k x) := fun A => by
      unfold ttSq
      calc ∑ i, ∑ j, ∑ k, (matPartialDeriv A k x i j) ^ 2
          = ∑ i, ∑ k, ∑ j, (matPartialDeriv A k x i j) ^ 2 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, (matPartialDeriv A k x i j) ^ 2 := Finset.sum_comm
    rw [hswap P_S]
    have hE_eq : ∑ i, ∑ j, ∑ k, (matPartialDeriv J k x i j) ^ 2 = ∑ k, ttSq (matPartialDeriv J k x) := hswap J
    change (∑ k, ttSq (matPartialDeriv P_S k x)) ≤ (max M₁ 0) ^ 2 * ∑ i, ∑ j, ∑ k, (matPartialDeriv J k x i j) ^ 2
    rw [hE_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    let U := (hJ x).eigenvectorUnitary.val
    have hL_rot : ttSq (matPartialDeriv P_S k x) = ttSq (Matrix.transpose U * matPartialDeriv P_S k x * U) := by
      rw [← tt_sq_mul (matPartialDeriv P_S k x) U (tt_orthogonal (hJ x)).2,
        ← tt_sq_mul_left (Matrix.transpose U) (matPartialDeriv P_S k x * U) (by rw [Matrix.transpose_transpose]; exact (tt_orthogonal (hJ x)).2),
        Matrix.mul_assoc]
    have hR_rot : ttSq (matPartialDeriv J k x) = ttSq (Matrix.transpose U * matPartialDeriv J k x * U) := by
      rw [← tt_sq_mul (matPartialDeriv J k x) U (tt_orthogonal (hJ x)).2,
        ← tt_sq_mul_left (Matrix.transpose U) (matPartialDeriv J k x * U) (by rw [Matrix.transpose_transpose]; exact (tt_orthogonal (hJ x)).2),
        Matrix.mul_assoc]
    rw [hL_rot, hR_rot]
    unfold ttSq; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hP_eq_k : matPartialDeriv P_S k x = matPartialDeriv (fun y => symMatFun (J y) (hJ y) (fun z => PFun (ttLog z))) k x := by
      congr 1; funext y; exact hPS_eq y
    rw [hP_eq_k, hderiv x k a b, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    -- Bound `|divDiff (PFun ∘ ttLog) (λ a) (λ b)| ≤ max M₁ 0` by FTC
    have hbd_dd : ∀ u ∈ Icc c_min c_max, ∀ v ∈ Icc c_min c_max,
        |(if u = v then deriv (fun z => PFun (ttLog z)) u else (PFun (ttLog v) - PFun (ttLog u)) / (v - u))| ≤ max M₁ 0 := by
      intro u hu v hv
      by_cases huv : u = v
      · subst huv; rw [if_pos rfl]; exact (hM₁ u hu).trans (le_max_left _ _)
      · wlog hlt : u < v generalizing u v
        · rw [if_neg huv, show (PFun (ttLog v) - PFun (ttLog u)) / (v - u) = (PFun (ttLog u) - PFun (ttLog v)) / (u - v) by
              field_simp [sub_ne_zero.mpr (Ne.symm huv), sub_ne_zero.mpr huv]; ring]
          have := this v hv u hu (Ne.symm huv) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm huv))
          rwa [if_neg (Ne.symm huv)] at this
        rw [if_neg huv]
        have hsub : Icc u v ⊆ Icc c_min c_max := fun t ht => ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
        have hd : ∀ t ∈ uIcc u v, HasDerivAt (fun z => PFun (ttLog z)) (deriv (fun z => PFun (ttLog z)) t) t := fun t ht => by
          rw [uIcc_of_le hlt.le] at ht
          have h1 := (tt_P_deriv (ttLog t)).comp t (tt_log_deriv (hT.c_min_pos.trans_le (hsub ht).1))
          exact h1.deriv ▸ h1
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((hdp_cont.mono (by rwa [uIcc_of_le hlt.le] : uIcc u v ⊆ Icc c_min c_max)).intervalIntegrable (μ := volume)),
          abs_div, abs_of_pos (sub_pos.mpr hlt)]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := max M₁ 0)
          (f := deriv (fun z => PFun (ttLog z))) fun t ht => by
            rw [uIoc_of_le hlt.le] at ht; exact (hM₁ t (hsub ⟨ht.1.le, ht.2⟩)).trans (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)] at hnorm
        exact (div_le_iff₀ (sub_pos.mpr hlt)).mpr hnorm
    have hlam_bd : ∀ r, (hJ x).eigenvalues r ∈ Icc c_min c_max := fun r => by
      let U' := (hJ x).eigenvectorUnitary.val
      have hu := (tt_orthogonal (hJ x)).1
      have hd : J x * U' = U' * Matrix.diagonal (hJ x).eigenvalues := by
        have h := tt_spectral_mul (J x) (hJ x) id; rwa [tt_spectral_id] at h
      have he (B : TTMat n) : (∑ p, ∑ q, U' p r * B p q * U' q r) = (Matrix.transpose U' * (B * U')) r r := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
      have hl := (hT.jac_bounds x).2.1 (fun p => U' p r)
      have hu' := (hT.jac_bounds x).2.2 (fun p => U' p r)
      rw [he, he, hd, ← Matrix.mul_assoc (Matrix.transpose U') U', hu, Matrix.one_mul, Matrix.diagonal_apply_eq] at hl hu'
      have hm1 : (c_min • (1 : TTMat n)) * U' = c_min • U' := by rw [smul_mul_assoc, one_mul]
      have hm2 : (c_max • (1 : TTMat n)) * U' = c_max • U' := by rw [smul_mul_assoc, one_mul]
      rw [hm1, mul_smul_comm, hu] at hl; rw [hm2, mul_smul_comm, hu] at hu'
      exact ⟨by simpa using hl, by simpa using hu'⟩
    rw [← sq_abs]
    have hbd := hbd_dd _ (hlam_bd a) _ (hlam_bd b)
    unfold kDD
    exact sq_le_sq' (by linarith [abs_nonneg (if (hJ x).eigenvalues a = (hJ x).eigenvalues b then deriv (fun z => PFun (ttLog z)) ((hJ x).eigenvalues a) else (PFun (ttLog ((hJ x).eigenvalues b)) - PFun (ttLog ((hJ x).eigenvalues a))) / ((hJ x).eigenvalues b - (hJ x).eigenvalues a)), le_max_right M₁ 0]) hbd
  have hPQ_c1_1D : ContDiff ℝ 1 (fun r : ℝ => PFun (r ^ 2 / 2)) := by
    rw [contDiff_one_iff_deriv]
    have hd : ∀ r, HasDerivAt (fun s => PFun (s ^ 2 / 2)) (r * Real.sqrt (MFun (r ^ 2 / 2))) r := fun r => by
      have h : HasDerivAt (fun s : ℝ => PFun (s ^ 2 / 2)) (Real.sqrt (MFun (r ^ 2 / 2)) * r) r := by
        simpa only [Function.comp_def] using (tt_P_deriv (r ^ 2 / 2)).comp r (tt_hasDerivAt_sq_half r)
      convert h using 1; ring
    refine ⟨fun r => (hd r).differentiableAt, ?_⟩
    rw [show deriv (fun s => PFun (s ^ 2 / 2)) = fun r => r * Real.sqrt (MFun (r ^ 2 / 2)) from funext fun r => (hd r).deriv]
    exact continuous_id.mul (tt_M_continuous.comp ((continuous_pow 2).div_const 2)).sqrt
  have hPQ_pd : ∀ x i j k, matPartialDeriv P_Q k x i j =
      if i = j ∧ k = i then x i * Real.sqrt (MFun ((x i) ^ 2 / 2)) else 0 := fun x i j k => by
    by_cases hij : i = j
    · subst hij
      have hc : ContDiff ℝ 1 (fun y : Vec n => P_Q y i i) := by
        have hcomp : ContDiff ℝ 1 (fun y : Vec n => PFun ((y i) ^ 2 / 2)) :=
          hPQ_c1_1D.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
        have heq : (fun y : Vec n => P_Q y i i) = fun y => PFun ((y i) ^ 2 / 2) := funext fun y => by simp [P_Q]
        rwa [heq]
      have h1 := tt_partialDeriv_hasDerivAt hc x k
      by_cases hki : k = i
      · subst hki
        have heq : (fun t : ℝ => P_Q (x + t • stdBasis k) k k) = fun t => PFun ((x k + t) ^ 2 / 2) := by
          ext t; simp [P_Q, stdBasis]
        have hd1 : HasDerivAt (fun s : ℝ => PFun (s ^ 2 / 2)) (Real.sqrt (MFun ((x k) ^ 2 / 2)) * x k) (x k) := by
          simpa only [Function.comp_def] using (tt_P_deriv ((x k) ^ 2 / 2)).comp (x k) (tt_hasDerivAt_sq_half (x k))
        have h2 : HasDerivAt (fun t : ℝ => PFun ((x k + t) ^ 2 / 2)) (x k * Real.sqrt (MFun ((x k) ^ 2 / 2))) 0 := by
          have hd2 := tt_hasDerivAt_shift hd1
          convert hd2 using 1; ring
        rw [heq] at h1
        simpa [matPartialDeriv] using h1.unique h2
      · have heq : (fun t : ℝ => P_Q (x + t • stdBasis k) i i) = fun _ => PFun ((x i) ^ 2 / 2) := by
          ext t; simp [P_Q, stdBasis, Ne.symm hki]
        rw [heq] at h1
        simpa [matPartialDeriv, hki] using h1.unique (hasDerivAt_const (0 : ℝ) _)
    · have hzero : (fun y : Vec n => P_Q y i j) = fun _ => 0 := by ext y; simp [P_Q, Matrix.diagonal_apply_ne _ hij]
      simp [matPartialDeriv, partialDeriv, hzero, hij]
  have hT2_i : ∀ i : Fin n,
      Integrable (fun x => (deriv (ttBu ((x i) ^ 2 / 2)) ((x i) ^ 2 / 2) / deriv PFun ((x i) ^ 2 / 2)) * (P_S x i i - PFun ((x i) ^ 2 / 2))) μ ∧
      (∫ x, (deriv (ttBu ((x i) ^ 2 / 2)) ((x i) ^ 2 / 2) / deriv PFun ((x i) ^ 2 / 2)) * (P_S x i i - PFun ((x i) ^ 2 / 2)) ∂μ) =
        2 * ∫ x, matPartialDeriv D i x i i * (x i * Real.sqrt (MFun ((x i) ^ 2 / 2))) ∂μ := by
    intro i
    let φ : ℝ → ℝ := fun t => t * Real.sqrt (MFun (t ^ 2 / 2))
    let q : ℝ → ℝ := fun t => deriv (ttBu (t ^ 2 / 2)) (t ^ 2 / 2) / deriv PFun (t ^ 2 / 2)
    have hq_eq : ∀ t : ℝ, q t = (-1 + FFun (t ^ 2 / 2) - MFun (t ^ 2 / 2) + t ^ 2 * tFun (t ^ 2 / 2) ^ 2) / Real.sqrt (MFun (t ^ 2 / 2)) := fun t => by
      dsimp only [q]
      have hj : HasDerivAt jFun (-jFun (t ^ 2 / 2)) (t ^ 2 / 2) := by
        unfold jFun; simpa using ((hasDerivAt_id' (t ^ 2 / 2)).neg.exp).const_mul c0Const
      have hd : HasDerivAt (fun r => 2 * r + FFun r + 2 * kFun (t ^ 2 / 2) * jFun r)
          (2 * 1 + (FFun (t ^ 2 / 2) - MFun (t ^ 2 / 2)) + 2 * kFun (t ^ 2 / 2) * (-jFun (t ^ 2 / 2))) (t ^ 2 / 2) :=
        (((hasDerivAt_id' _).const_mul 2).add (tt_F_hasDeriv _)).add (hj.const_mul (2 * kFun _))
      have hd_eq : deriv (ttBu (t ^ 2 / 2)) (t ^ 2 / 2) =
          2 * 1 + (FFun (t ^ 2 / 2) - MFun (t ^ 2 / 2)) + 2 * kFun (t ^ 2 / 2) * (-jFun (t ^ 2 / 2)) := hd.deriv
      rw [hd_eq, (tt_P_deriv _).deriv]
      congr 1; linarith [tt_conservation (t ^ 2 / 2)]
    have hq_cont : Continuous q := by
      rw [show q = fun t => (-1 + FFun (t ^ 2 / 2) - MFun (t ^ 2 / 2) + t ^ 2 * tFun (t ^ 2 / 2) ^ 2) / Real.sqrt (MFun (t ^ 2 / 2)) from funext hq_eq]
      have hFc : Continuous FFun := continuous_iff_continuousAt.mpr fun s => (tt_F_hasDeriv s).continuousAt
      exact (((continuous_const.add (hFc.comp ((continuous_pow 2).div_const 2))).sub
        (tt_M_continuous.comp ((continuous_pow 2).div_const 2))).add
        ((continuous_pow 2).mul ((tt_t_continuous.comp ((continuous_pow 2).div_const 2)).pow 2))).div
        (tt_M_continuous.comp ((continuous_pow 2).div_const 2)).sqrt fun t => (Real.sqrt_pos.mpr (tt_M_pos _)).ne'
    have hφ_c1 : ContDiff ℝ 1 φ := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (tt_calibration_deriv t).differentiableAt, ?_⟩
      rw [show deriv φ = fun t => t * φ t - (1 / 2) * q t from funext fun t => (tt_calibration_deriv t).deriv]
      exact (continuous_id.mul (continuous_id.mul (tt_M_continuous.comp ((continuous_pow 2).div_const 2)).sqrt)).sub
        (continuous_const.mul hq_cont)
    -- Growth bound on `q t` and `φ t`: `|φ t| ≤ √(MFun 0) * |t|`, `|q t| ≤ C_q * (1 + |t|³)`!
    have hq_bd : ∃ C_q : ℝ, 0 < C_q ∧ ∀ t : ℝ, |q t| ≤ C_q * (1 + |t| ^ 3) := by
      let U0 : ℝ := max (6 * c0Const ^ 2) 1
      have hU0_pos : 0 < U0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hM_lo : ∀ t : ℝ, 1 / Real.sqrt (MFun (t ^ 2 / 2)) ≤ (1 / Real.sqrt (MFun U0) + Real.sqrt 2) * (1 + |t|) := fun t => by
        by_cases h : t ^ 2 / 2 ≤ U0
        · have hm : MFun U0 ≤ MFun (t ^ 2 / 2) := tt_M_antitone h
          have h1 : 1 / Real.sqrt (MFun (t ^ 2 / 2)) ≤ 1 / Real.sqrt (MFun U0) :=
            div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (tt_M_pos U0)) (Real.sqrt_le_sqrt hm)
          have hpos0 : 0 ≤ 1 / Real.sqrt (MFun U0) := by have := tt_M_pos U0; positivity
          nlinarith [abs_nonneg t, Real.sqrt_nonneg 2]
        · push Not at h
          have ht_pos : 0 < t ^ 2 / 2 := hU0_pos.trans h
          have hm : 1 / (3 * (t ^ 2 / 2)) ≤ MFun (t ^ 2 / 2) :=
            tt_M_lower ht_pos ((le_max_left _ _).trans h.le)
          have h1 : 1 / Real.sqrt (MFun (t ^ 2 / 2)) ≤ Real.sqrt (3 * (t ^ 2 / 2)) := by
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (tt_M_pos _)), ← Real.sqrt_mul (by positivity)]
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by
              have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3 * (t ^ 2 / 2))
              rwa [mul_one_div_cancel (by positivity)] at this)
          have h2 : Real.sqrt (3 * (t ^ 2 / 2)) ≤ Real.sqrt 2 * |t| := by
            rw [show 3 * (t ^ 2 / 2) = (3 / 2) * t ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
            exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) (abs_nonneg t)
          nlinarith [h1, h2, abs_nonneg t, show (0 : ℝ) ≤ 1 / Real.sqrt (MFun U0) by positivity, Real.sqrt_nonneg 2]
      let C1 : ℝ := 1 / Real.sqrt (MFun U0) + Real.sqrt 2
      let C2 : ℝ := 1 + c0Const ^ 2 / 3 + MFun 0 + c0Const ^ 2
      have hC1_pos : 0 < C1 := by dsimp only [C1]; have := tt_M_pos U0; positivity
      have hC2_pos : 0 < C2 := by dsimp only [C2]; have := tt_M_pos 0; positivity
      refine ⟨2 * C1 * C2, by positivity, fun t => ?_⟩
      rw [hq_eq t, abs_div, abs_of_pos (Real.sqrt_pos.mpr (tt_M_pos _)), div_eq_mul_inv, ← one_div]
      have ht_le : tFun (t ^ 2 / 2) ^ 2 ≤ c0Const ^ 2 := by
        have h1 : tFun (t ^ 2 / 2) ≤ c0Const := by
          unfold tFun
          calc c0Const * ∫ v in (0 : ℝ)..1, Real.exp (-(t ^ 2 / 2) * v ^ 2)
              ≤ c0Const * ∫ _v in (0 : ℝ)..1, (1 : ℝ) := mul_le_mul_of_nonneg_left
                (intervalIntegral.integral_mono_on (by norm_num) ((tt_exp_cont _).intervalIntegrable _ _)
                  intervalIntegrable_const fun v _ => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t, sq_nonneg v])) tt_c0_pos.le
            _ = c0Const := by simp
        exact pow_le_pow_left₀ (le_trans (tt_k_nonneg _) (tt_k_le_t _)) h1 2
      have hnum : |-1 + FFun (t ^ 2 / 2) - MFun (t ^ 2 / 2) + t ^ 2 * tFun (t ^ 2 / 2) ^ 2| ≤ C2 * (1 + t ^ 2) := by
        rw [abs_le]
        have hF_le : FFun (t ^ 2 / 2) ≤ c0Const ^ 2 / 3 := by
          unfold FFun; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tt_k_nonneg _) (tt_k_upper (by positivity)) 2) (by norm_num)
        have hM_le : MFun (t ^ 2 / 2) ≤ MFun 0 := tt_M_antitone (by positivity)
        have ht2_prod : t ^ 2 * tFun (t ^ 2 / 2) ^ 2 ≤ c0Const ^ 2 * t ^ 2 := by
          have := mul_le_mul_of_nonneg_left ht_le (sq_nonneg t); linarith
        dsimp only [C2]
        constructor <;> nlinarith [tt_F_nonneg (t ^ 2 / 2), tt_M_pos (t ^ 2 / 2), tt_M_pos 0, sq_nonneg t,
          mul_nonneg (sq_nonneg t) (sq_nonneg (tFun (t ^ 2 / 2)))]
      have hprod_le : (1 + t ^ 2) * (1 + |t|) ≤ 2 * (1 + |t| ^ 3) := by
        have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        rw [hsq]
        have h3 := mul_nonneg (sq_nonneg (|t| - 1)) (by linarith [abs_nonneg t] : 0 ≤ 1 + |t|)
        linarith
      calc _ ≤ (C2 * (1 + t ^ 2)) * (C1 * (1 + |t|)) := mul_le_mul hnum (hM_lo t) (by positivity) (by positivity)
        _ = C1 * C2 * ((1 + t ^ 2) * (1 + |t|)) := by ring
        _ ≤ C1 * C2 * (2 * (1 + |t| ^ 3)) := mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = 2 * C1 * C2 * (1 + |t| ^ 3) := by ring
    rcases hq_bd with ⟨C_q, hCq_pos, hCq⟩
    have hDii_c1 : ContDiff ℝ 1 (fun x : Vec n => D x i i) := by
      have hPQ_c1 : ContDiff ℝ 1 (fun x : Vec n => PFun ((x i) ^ 2 / 2)) :=
        hPQ_c1_1D.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
      have heq : (fun x : Vec n => D x i i) = fun x => P_S x i i - PFun ((x i) ^ 2 / 2) := by
        ext x; simp [D, ttDField, P_S]
      rw [heq]; exact (hPS_cd i i).sub hPQ_c1
    -- Integrability of `q (x i) * D x i i` (via `|q (x i)| ≤ C_q (1 + |x i|³)` and `|D x i i| ≤ M_P + C (1 + |x i|)`!)
    have hDii_bd : ∃ C_d : ℝ, 0 < C_d ∧ ∀ x : Vec n, |D x i i| ≤ C_d * (1 + |x i|) := by
      obtain ⟨C_s, hCs_pos, hscal, _⟩ := section_9_scalar_identities
      refine ⟨M_P + Real.sqrt (C_s * (1 + c0Const ^ 2)) + 1, by positivity, fun x => ?_⟩
      have h1 : (PFun ((x i) ^ 2 / 2)) ^ 2 ≤ C_s * (1 + c0Const ^ 2) * (1 + |x i|) ^ 2 := by
        have hs := (hscal ((x i) ^ 2 / 2)).2.2.2.2.2.2
        rw [max_eq_left (by positivity : (0 : ℝ) ≤ (x i) ^ 2 / 2)] at hs
        have hj_le : jFun ((x i) ^ 2 / 2) ^ 2 ≤ c0Const ^ 2 := by
          unfold jFun; rw [mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x i)])))
        have h2 : 1 + (x i) ^ 2 / 2 + jFun ((x i) ^ 2 / 2) ^ 2 ≤ (1 + c0Const ^ 2) * (1 + |x i|) ^ 2 := by
          have hsq : (x i) ^ 2 = |x i| ^ 2 := (sq_abs _).symm
          nlinarith [hj_le, hsq, abs_nonneg (x i), sq_nonneg c0Const]
        nlinarith [hCs_pos]
      have hP_abs : |PFun ((x i) ^ 2 / 2)| ≤ Real.sqrt (C_s * (1 + c0Const ^ 2)) * (1 + |x i|) := by
        have h1' : |PFun ((x i) ^ 2 / 2)| ^ 2 ≤ C_s * (1 + c0Const ^ 2) * (1 + |x i|) ^ 2 := by rwa [sq_abs]
        have hrt := Real.le_sqrt_of_sq_le h1'
        have hnn : 0 ≤ C_s * (1 + c0Const ^ 2) := by positivity
        rwa [Real.sqrt_mul hnn, Real.sqrt_sq (by positivity : 0 ≤ 1 + |x i|)] at hrt
      have hD_eq : D x i i = P_S x i i - PFun ((x i) ^ 2 / 2) := by simp [D, ttDField, P_S]
      rw [hD_eq]
      calc |P_S x i i - PFun ((x i) ^ 2 / 2)| ≤ |P_S x i i| + |PFun ((x i) ^ 2 / 2)| := abs_sub _ _
        _ ≤ M_P + Real.sqrt (C_s * (1 + c0Const ^ 2)) * (1 + |x i|) := add_le_add (hMP x i i) hP_abs
        _ ≤ _ := by nlinarith [abs_nonneg (x i), hMP_nn]
    rcases hDii_bd with ⟨C_d, hCd_pos, hCd⟩
    have hqD_int : Integrable (fun x : Vec n => q (x i) * D x i i) μ := by
      refine (((integrable_const (1 : ℝ)).add (tt_stdGaussian_pow_int n i 4)).const_mul (4 * C_q * C_d)).mono'
        ((hq_cont.comp (continuous_apply i)).mul hDii_c1.continuous).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
      have hprod : (1 + |x i| ^ 3) * (1 + |x i|) ≤ 4 * (1 + |x i| ^ 4) := by
        have h1 : |x i| ≤ 1 + |x i| ^ 4 := by nlinarith [sq_nonneg (|x i| - 1), sq_nonneg (|x i| ^ 2 - 1), abs_nonneg (x i)]
        have h3 : |x i| ^ 3 ≤ 1 + |x i| ^ 4 := by nlinarith [sq_nonneg (|x i| - 1), sq_nonneg (|x i| ^ 2 - 1), abs_nonneg (x i)]
        nlinarith [abs_nonneg (x i)]
      calc |q (x i)| * |D x i i| ≤ (C_q * (1 + |x i| ^ 3)) * (C_d * (1 + |x i|)) :=
            mul_le_mul (hCq (x i)) (hCd x) (abs_nonneg _) (by positivity)
        _ = C_q * C_d * ((1 + |x i| ^ 3) * (1 + |x i|)) := by ring
        _ ≤ C_q * C_d * (4 * (1 + |x i| ^ 4)) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 4 * C_q * C_d * (1 + |x i| ^ 4) := by ring
    -- Apply `hGauss.ibp` to `g(x) = D x i i * φ (x i)`!
    let g : Vec n → ℝ := fun x => D x i i * φ (x i)
    have hg_c1 : ContDiff ℝ 1 g := hDii_c1.mul (hφ_c1.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i))
    have hφ_bd : ∀ t : ℝ, |φ t| ≤ Real.sqrt (MFun 0) * |t| := fun t => by
      dsimp only [φ]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (tt_M_antitone (by positivity))) (abs_nonneg t)
    have hg_sq : Integrable (fun x => |g x| ^ 2) μ := by
      refine (((integrable_const (1 : ℝ)).add (tt_stdGaussian_pow_int n i 4)).const_mul (4 * C_d ^ 2 * MFun 0)).mono'
        (hg_c1.continuous.abs.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [g, Pi.add_apply]
      rw [abs_mul, mul_pow]
      have h1 : |D x i i| ^ 2 ≤ C_d ^ 2 * (1 + |x i|) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hCd x) 2; rwa [mul_pow] at this
      have h2 : |φ (x i)| ^ 2 ≤ MFun 0 * |x i| ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hφ_bd (x i)) 2
        rwa [mul_pow, Real.sq_sqrt (tt_M_pos 0).le] at this
      have h3 : (1 + |x i|) ^ 2 * |x i| ^ 2 ≤ 4 * (1 + |x i| ^ 4) := by
        have : |x i| ^ 2 ≤ 1 + |x i| ^ 4 := by nlinarith [sq_nonneg (|x i| ^ 2 - 1)]
        have : |x i| ^ 3 ≤ 1 + |x i| ^ 4 := by nlinarith [sq_nonneg (|x i| - 1), sq_nonneg (|x i| ^ 2 - 1), abs_nonneg (x i)]
        nlinarith [abs_nonneg (x i)]
      have hM0_pos := tt_M_pos 0
      calc |D x i i| ^ 2 * |φ (x i)| ^ 2 ≤ (C_d ^ 2 * (1 + |x i|) ^ 2) * (MFun 0 * |x i| ^ 2) :=
            mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        _ = C_d ^ 2 * MFun 0 * ((1 + |x i|) ^ 2 * |x i| ^ 2) := by ring
        _ ≤ C_d ^ 2 * MFun 0 * (4 * (1 + |x i| ^ 4)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 4 * C_d ^ 2 * MFun 0 * (1 + |x i| ^ 4) := by ring
    have hg_pd : ∀ x k, partialDeriv g k x =
        matPartialDeriv D k x i i * φ (x i) +
        (if k = i then D x i i * (x i * φ (x i) - (1 / 2) * q (x i)) else 0) := fun x k => by
      have h1 := tt_partialDeriv_hasDerivAt hg_c1 x k
      have hD_d : HasDerivAt (fun t : ℝ => D (x + t • stdBasis k) i i) (matPartialDeriv D k x i i) 0 :=
        tt_partialDeriv_hasDerivAt hDii_c1 x k
      have hφ_d : HasDerivAt (fun t : ℝ => φ ((x + t • stdBasis k) i))
          (if k = i then x i * φ (x i) - (1 / 2) * q (x i) else 0) 0 := by
        by_cases hki : k = i
        · subst hki; rw [if_pos rfl]
          have heq : (fun t : ℝ => φ ((x + t • stdBasis k) k)) = fun t => φ (x k + t) := by ext t; simp [stdBasis]
          rw [heq]
          have hcomp := tt_hasDerivAt_shift (tt_calibration_deriv (x k))
          simpa [φ, q] using hcomp
        · rw [if_neg hki]
          have heq : (fun t : ℝ => φ ((x + t • stdBasis k) i)) = fun _ => φ (x i) := by ext t; simp [stdBasis, Ne.symm hki]
          rw [heq]; exact hasDerivAt_const (0 : ℝ) _
      have hu := h1.unique (hD_d.mul hφ_d)
      simp only [zero_smul, add_zero] at hu
      rw [hu]; split_ifs <;> ring
    have hD_pd_eq : ∀ x k, matPartialDeriv D k x i i =
        matPartialDeriv P_S k x i i - (if k = i then φ (x i) else 0) := fun x k => by
      have h1 := tt_partialDeriv_hasDerivAt hDii_c1 x k
      have hPS1 := tt_partialDeriv_hasDerivAt (hPS_cd i i) x k
      have hPQ1 : HasDerivAt (fun t : ℝ => P_Q (x + t • stdBasis k) i i) (if k = i then φ (x i) else 0) 0 := by
        by_cases hki : k = i
        · subst hki; rw [if_pos rfl]
          have heq : (fun t : ℝ => P_Q (x + t • stdBasis k) k k) = fun t => PFun ((x k + t) ^ 2 / 2) := by
            ext t; simp [P_Q, stdBasis]
          rw [heq]
          have hd1 : HasDerivAt (fun s : ℝ => PFun (s ^ 2 / 2)) (Real.sqrt (MFun ((x k) ^ 2 / 2)) * x k) (x k) := by
            simpa only [Function.comp_def] using (tt_P_deriv ((x k) ^ 2 / 2)).comp (x k) (tt_hasDerivAt_sq_half (x k))
          have hd2 := tt_hasDerivAt_shift hd1
          convert hd2 using 1; dsimp only [φ]; ring
        · rw [if_neg hki]
          have heq : (fun t : ℝ => P_Q (x + t • stdBasis k) i i) = fun _ => PFun ((x i) ^ 2 / 2) := by
            ext t; simp [P_Q, stdBasis, Ne.symm hki]
          rw [heq]; exact hasDerivAt_const (0 : ℝ) _
      have heq : (fun t : ℝ => D (x + t • stdBasis k) i i) = fun t => P_S (x + t • stdBasis k) i i - P_Q (x + t • stdBasis k) i i := by
        ext t; simp [D, ttDField, P_S, P_Q]
      rw [heq] at h1
      simpa [matPartialDeriv] using h1.unique (hPS1.sub hPQ1)
    -- Use `t² * M(t²/2) ≤ 1` directly!
    have hφ_sq_le1 : ∀ t : ℝ, (φ t) ^ 2 ≤ 1 := fun t => by
      dsimp only [φ]; rw [mul_pow, Real.sq_sqrt (tt_M_pos _).le]
      by_cases ht : t = 0
      · subst ht; norm_num
      · have hm := tt_M_upper (s := t ^ 2 / 2) (by positivity)
        have h1 := mul_le_mul_of_nonneg_left hm (sq_nonneg t)
        have h2 : t ^ 2 * (1 / (2 * (t ^ 2 / 2))) = 1 := by field_simp [pow_ne_zero 2 ht]
        linarith
    have hg_grad : Integrable (fun x => eucSqNorm (gradVec g x)) μ := by
      unfold eucSqNorm gradVec
      refine integrable_finsetSum _ fun k _ => ?_
      have hcont_k : Continuous (fun x => (partialDeriv g k x) ^ 2) :=
        (((hg_c1.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
      -- Bound `(matPartialDeriv D k x i i * φ (x i))^2 ≤ 2 * (matPartialDeriv P_S k x i i)^2 + 2` (since `(φ (x i))² ≤ 1`!)
      -- And `(D x i i * (x i * φ (x i) - (1/2) q (x i)))^2 ≤ C' * (1 + |x i|^8)`!
      let C_tail : ℝ := 4 * C_d ^ 2 * (1 + C_q ^ 2)
      refine (((hPS_grad_int.const_mul 2).add ((integrable_const (2 + 4 * C_tail)).add ((tt_stdGaussian_pow_int n i 8).const_mul (4 * C_tail)))).const_mul 2).mono'
        hcont_k.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hg_pd x k]; dsimp only [Pi.add_apply]
      have h1 : (matPartialDeriv D k x i i * φ (x i)) ^ 2 ≤ 2 * (∑ a, ∑ b, ∑ c, (matPartialDeriv P_S c x a b) ^ 2) + 2 := by
        rw [mul_pow]
        have hDsq : (matPartialDeriv D k x i i) ^ 2 ≤ 2 * (matPartialDeriv P_S k x i i) ^ 2 + 2 := by
          rw [hD_pd_eq x k]
          have hφ1 : (if k = i then φ (x i) else 0) ^ 2 ≤ 1 := by split_ifs; exact hφ_sq_le1 _; norm_num
          nlinarith [sq_nonneg (matPartialDeriv P_S k x i i + if k = i then φ (x i) else 0)]
        have hle_sum : (matPartialDeriv P_S k x i i) ^ 2 ≤ ∑ a, ∑ b, ∑ c, (matPartialDeriv P_S c x a b) ^ 2 :=
          (Finset.single_le_sum (f := fun c => (matPartialDeriv P_S c x i i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
            ((Finset.single_le_sum (f := fun b => ∑ c, (matPartialDeriv P_S c x i b) ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
              (Finset.single_le_sum (f := fun a => ∑ b, ∑ c, (matPartialDeriv P_S c x a b) ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
        calc (matPartialDeriv D k x i i) ^ 2 * φ (x i) ^ 2 ≤ (matPartialDeriv D k x i i) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (hφ_sq_le1 _) (sq_nonneg _)
          _ ≤ 2 * (∑ a, ∑ b, ∑ c, (matPartialDeriv P_S c x a b) ^ 2) + 2 := by linarith
      have h2 : (if k = i then D x i i * (x i * φ (x i) - (1 / 2) * q (x i)) else 0) ^ 2 ≤ 4 * C_tail * (1 + |x i| ^ 8) := by
        split_ifs
        · rw [mul_pow]
          have hDa : (D x i i) ^ 2 ≤ 2 * C_d ^ 2 * (1 + |x i| ^ 2) := by
            rw [← sq_abs (D x i i)]
            have := pow_le_pow_left₀ (abs_nonneg _) (hCd x) 2
            rw [mul_pow] at this; nlinarith [sq_nonneg (1 - |x i|)]
          have hqb : (x i * φ (x i) - (1 / 2) * q (x i)) ^ 2 ≤ 2 * (1 + C_q ^ 2) * (1 + |x i| ^ 6) := by
            have hxf : (x i * φ (x i)) ^ 2 ≤ |x i| ^ 2 := by
              rw [mul_pow, ← sq_abs (x i)]
              exact mul_le_of_le_one_right (sq_nonneg _) (hφ_sq_le1 _)
            have hq2 : ((1 / 2) * q (x i)) ^ 2 ≤ C_q ^ 2 * (1 + |x i| ^ 6) := by
              rw [mul_pow, ← sq_abs (q (x i))]
              have := pow_le_pow_left₀ (abs_nonneg _) (hCq (x i)) 2
              rw [mul_pow] at this
              have hsq3 : (|x i| ^ 3) ^ 2 = |x i| ^ 6 := by rw [← pow_mul]
              nlinarith [sq_nonneg (1 - |x i| ^ 3), hsq3]
            have hx26 : |x i| ^ 2 ≤ 1 + |x i| ^ 6 := by nlinarith [sq_nonneg (|x i| ^ 2 - 1), sq_nonneg (|x i| ^ 2), pow_nonneg (abs_nonneg (x i)) 2]
            nlinarith [sq_nonneg (x i * φ (x i) + (1 / 2) * q (x i)), sq_nonneg C_q]
          have hprod : (1 + |x i| ^ 2) * (1 + |x i| ^ 6) ≤ 4 * (1 + |x i| ^ 8) := by
            have h28 : |x i| ^ 2 ≤ 1 + |x i| ^ 8 := by
              by_cases hx1 : |x i| ≤ 1
              · linarith [pow_le_one₀ (abs_nonneg (x i)) hx1 (n := 2), pow_nonneg (abs_nonneg (x i)) 8]
              · push Not at hx1
                have : |x i| ^ 2 ≤ |x i| ^ 8 := pow_le_pow_right₀ hx1.le (by norm_num)
                linarith
            have h68 : |x i| ^ 6 ≤ 1 + |x i| ^ 8 := by
              by_cases hx1 : |x i| ≤ 1
              · linarith [pow_le_one₀ (abs_nonneg (x i)) hx1 (n := 6), pow_nonneg (abs_nonneg (x i)) 8]
              · push Not at hx1
                have : |x i| ^ 6 ≤ |x i| ^ 8 := pow_le_pow_right₀ hx1.le (by norm_num)
                linarith
            have hpow8 : |x i| ^ 2 * |x i| ^ 6 = |x i| ^ 8 := by rw [← pow_add]
            calc (1 + |x i| ^ 2) * (1 + |x i| ^ 6) = 1 + |x i| ^ 2 + |x i| ^ 6 + |x i| ^ 2 * |x i| ^ 6 := by ring
              _ = 1 + |x i| ^ 2 + |x i| ^ 6 + |x i| ^ 8 := by rw [hpow8]
              _ ≤ 1 + (1 + |x i| ^ 8) + (1 + |x i| ^ 8) + |x i| ^ 8 := by linarith [h28, h68]
              _ ≤ 4 * (1 + |x i| ^ 8) := by linarith [pow_nonneg (abs_nonneg (x i)) 8]
          calc (D x i i) ^ 2 * (x i * φ (x i) - (1 / 2) * q (x i)) ^ 2
              ≤ (2 * C_d ^ 2 * (1 + |x i| ^ 2)) * (2 * (1 + C_q ^ 2) * (1 + |x i| ^ 6)) :=
                mul_le_mul hDa hqb (sq_nonneg _) (by positivity)
            _ = C_tail * ((1 + |x i| ^ 2) * (1 + |x i| ^ 6)) := by dsimp only [C_tail]; ring
            _ ≤ C_tail * (4 * (1 + |x i| ^ 8)) := mul_le_mul_of_nonneg_left hprod (by positivity)
            _ = 4 * C_tail * (1 + |x i| ^ 8) := by ring
        · rw [zero_pow two_ne_zero]; positivity
      nlinarith [sq_nonneg (matPartialDeriv D k x i i * φ (x i) -
        if k = i then D x i i * (x i * φ (x i) - (1 / 2) * q (x i)) else 0)]
    have hibp := hGauss.ibp g i hg_c1 hg_sq hg_grad
    -- Note `x i * g x - partialDeriv g i x = (1/2) * q (x i) * D x i i - matPartialDeriv D i x i i * φ (x i)`!
    have hDφ_int : Integrable (fun x => matPartialDeriv D i x i i * φ (x i)) μ := by
      refine ((integrable_const (1 : ℝ)).add (hPS_grad_int.add (integrable_const (1 : ℝ)))).mono'
        ((((hDii_c1.continuous_fderiv (by simp)).clm_apply continuous_const).mul (hφ_c1.continuous.comp (continuous_apply i))).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      have h1 : (matPartialDeriv D i x i i * φ (x i)) ^ 2 ≤ 2 * (∑ a, ∑ b, ∑ c, (matPartialDeriv P_S c x a b) ^ 2) + 2 := by
        rw [mul_pow, hD_pd_eq x i, if_pos rfl]
        have hle_sum : (matPartialDeriv P_S i x i i) ^ 2 ≤ ∑ a, ∑ b, ∑ c, (matPartialDeriv P_S c x a b) ^ 2 :=
          (Finset.single_le_sum (f := fun c => (matPartialDeriv P_S c x i i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
            ((Finset.single_le_sum (f := fun b => ∑ c, (matPartialDeriv P_S c x i b) ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
              (Finset.single_le_sum (f := fun a => ∑ b, ∑ c, (matPartialDeriv P_S c x a b) ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
        have hDsq : (matPartialDeriv P_S i x i i - φ (x i)) ^ 2 ≤ 2 * (matPartialDeriv P_S i x i i) ^ 2 + 2 := by
          nlinarith [sq_nonneg (matPartialDeriv P_S i x i i + φ (x i)), hφ_sq_le1 (x i)]
        calc _ ≤ (matPartialDeriv P_S i x i i - φ (x i)) ^ 2 * 1 := mul_le_mul_of_nonneg_left (hφ_sq_le1 _) (sq_nonneg _)
          _ ≤ _ := by linarith
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (matPartialDeriv D i x i i * φ (x i) - 1),
        sq_nonneg (matPartialDeriv D i x i i * φ (x i) + 1)]
    have hpd_i_int : Integrable (fun x => partialDeriv g i x) μ := by
      refine ((integrable_const (1 : ℝ)).add hg_grad).mono'
        (((hg_c1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      have hle : (partialDeriv g i x) ^ 2 ≤ eucSqNorm (gradVec g x) :=
        Finset.single_le_sum (f := fun k => (partialDeriv g k x) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (partialDeriv g i x - 1), sq_nonneg (partialDeriv g i x + 1)]
    have hrew : (fun x => x i * g x - partialDeriv g i x) =
        fun x => (1 / 2) * (q (x i) * D x i i) - matPartialDeriv D i x i i * φ (x i) := by
      ext x; rw [hg_pd x i, if_pos rfl]; dsimp only [g]; ring
    have hxg_int : Integrable (fun x => x i * g x) μ := by
      have hrew2 : (fun x => x i * g x) = fun x => partialDeriv g i x + ((1 / 2) * (q (x i) * D x i i) - matPartialDeriv D i x i i * φ (x i)) := by
        ext x; have := congrFun hrew x; linarith
      rw [hrew2]; exact hpd_i_int.add ((hqD_int.const_mul (1 / 2)).sub hDφ_int)
    have hsub0 : (∫ x, (x i * g x - partialDeriv g i x) ∂μ) = 0 := by
      rw [integral_sub hxg_int hpd_i_int, hibp, sub_self]
    rw [hrew, integral_sub (hqD_int.const_mul (1 / 2)) hDφ_int, integral_const_mul] at hsub0
    have hDii_eq : ∀ x, D x i i = P_S x i i - PFun ((x i) ^ 2 / 2) := fun x => by simp [D, ttDField, P_S]
    refine ⟨hqD_int.congr (ae_of_all _ fun x => by dsimp only [q]; rw [hDii_eq x]), ?_⟩
    have hcongr : (∫ x, q (x i) * (P_S x i i - PFun ((x i) ^ 2 / 2)) ∂μ) = ∫ x, q (x i) * D x i i ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hDii_eq x])
    rw [hcongr]; linarith
  -- Expand `ttMix (S x) (hS x) x ttRef` into the 4 terms!
  have hmix_eq : ∀ x, ttMix (S x) (hS x) x ttRef =
      (∑ i : Fin n, FFun ((x i) ^ 2 / 2)) +
      (∑ i : Fin n, (deriv (ttBu ((x i) ^ 2 / 2)) ((x i) ^ 2 / 2) / deriv PFun ((x i) ^ 2 / 2)) * (P_S x i i - PFun ((x i) ^ 2 / 2))) +
      ((-2) * ((S x).trace - eucSqNorm x / 2)) +
      (∑ i : Fin n, (-2) * kFun ((x i) ^ 2 / 2) * (J x i i - J0Mat n x i i)) := by
    intro x
    have hdiag_S : ∀ (f : ℝ → ℝ) (i : Fin n),
        ∑ r : Fin n, ((hS x).eigenvectorUnitary.val i r) ^ 2 * f ((hS x).eigenvalues r) = symMatFun (S x) (hS x) f i i := fun f i => by
      unfold symMatFun; rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
    have hrow1 : ∀ i : Fin n, ∑ r : Fin n, ((hS x).eigenvectorUnitary.val i r) ^ 2 = 1 := fun i => by
      simpa [Matrix.mul_apply, pow_two] using congrArg (fun M : TTMat n => M i i) (tt_orthogonal (hS x)).2
    have hj_S : symMatFun (S x) (hS x) jFun = J x := tt_j_spectral (hJ x) hT.c_min_pos (hT.jac_bounds x).2.1
    have hS_id : symMatFun (S x) (hS x) id = S x := tt_spectral_id (S x) (hS x)
    unfold ttMix ttRef
    have hterm : ∀ i : Fin n,
        ∑ r : Fin n, ((hS x).eigenvectorUnitary.val i r) ^ 2 *
          (FFun ((x i) ^ 2 / 2) + (deriv (ttBu ((x i) ^ 2 / 2)) ((x i) ^ 2 / 2) / deriv PFun ((x i) ^ 2 / 2)) *
            (PFun ((hS x).eigenvalues r) - PFun ((x i) ^ 2 / 2)) -
            2 * ((hS x).eigenvalues r - (x i) ^ 2 / 2) -
            2 * kFun ((x i) ^ 2 / 2) * (jFun ((hS x).eigenvalues r) - jFun ((x i) ^ 2 / 2))) =
        FFun ((x i) ^ 2 / 2) +
        (deriv (ttBu ((x i) ^ 2 / 2)) ((x i) ^ 2 / 2) / deriv PFun ((x i) ^ 2 / 2)) * (P_S x i i - PFun ((x i) ^ 2 / 2)) +
        (-2) * (S x i i - (x i) ^ 2 / 2) +
        (-2) * kFun ((x i) ^ 2 / 2) * (J x i i - J0Mat n x i i) := fun i => by
      have h1 : (∑ r, ((hS x).eigenvectorUnitary.val i r) ^ 2 * FFun ((x i) ^ 2 / 2)) = FFun ((x i) ^ 2 / 2) := by
        rw [← Finset.sum_mul, hrow1 i, one_mul]
      have h2 : (∑ r, ((hS x).eigenvectorUnitary.val i r) ^ 2 * (PFun ((hS x).eigenvalues r) - PFun ((x i) ^ 2 / 2))) =
          P_S x i i - PFun ((x i) ^ 2 / 2) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hdiag_S PFun i, ← Finset.sum_mul, hrow1 i, one_mul]; rfl
      have h3 : (∑ r, ((hS x).eigenvectorUnitary.val i r) ^ 2 * ((hS x).eigenvalues r - (x i) ^ 2 / 2)) =
          S x i i - (x i) ^ 2 / 2 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow1 i, one_mul]
        have := hdiag_S id i; rw [hS_id] at this; exact congrArg (· - (x i) ^ 2 / 2) this
      have h4 : (∑ r, ((hS x).eigenvectorUnitary.val i r) ^ 2 * (jFun ((hS x).eigenvalues r) - jFun ((x i) ^ 2 / 2))) =
          J x i i - J0Mat n x i i := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hdiag_S jFun i, hj_S, ← Finset.sum_mul, hrow1 i, one_mul]
        simp [J0Mat, Matrix.diagonal_apply_eq]
      have hexp : ∑ r, ((hS x).eigenvectorUnitary.val i r) ^ 2 *
            (FFun ((x i) ^ 2 / 2) + (deriv (ttBu ((x i) ^ 2 / 2)) ((x i) ^ 2 / 2) / deriv PFun ((x i) ^ 2 / 2)) *
              (PFun ((hS x).eigenvalues r) - PFun ((x i) ^ 2 / 2)) -
              2 * ((hS x).eigenvalues r - (x i) ^ 2 / 2) -
              2 * kFun ((x i) ^ 2 / 2) * (jFun ((hS x).eigenvalues r) - jFun ((x i) ^ 2 / 2))) =
          (∑ r, ((hS x).eigenvectorUnitary.val i r) ^ 2 * FFun ((x i) ^ 2 / 2)) +
          (deriv (ttBu ((x i) ^ 2 / 2)) ((x i) ^ 2 / 2) / deriv PFun ((x i) ^ 2 / 2)) *
            (∑ r, ((hS x).eigenvectorUnitary.val i r) ^ 2 * (PFun ((hS x).eigenvalues r) - PFun ((x i) ^ 2 / 2))) -
          2 * (∑ r, ((hS x).eigenvectorUnitary.val i r) ^ 2 * ((hS x).eigenvalues r - (x i) ^ 2 / 2)) -
          2 * kFun ((x i) ^ 2 / 2) * (∑ r, ((hS x).eigenvectorUnitary.val i r) ^ 2 * (jFun ((hS x).eigenvalues r) - jFun ((x i) ^ 2 / 2))) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hexp, h1, h2, h3, h4]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1; congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]; rfl
  have hmix_int : Integrable (fun x => ttMix (S x) (hS x) x ttRef) μ := by
    rw [show (fun x => ttMix (S x) (hS x) x ttRef) = _ from funext hmix_eq]
    exact (((integrable_finsetSum _ fun i _ => (hT1 i).1).add
      (integrable_finsetSum _ fun i _ => (hT2_i i).1)).add (hT3_int.const_mul (-2))).add hT4_int
  refine ⟨hmix_int, hD_int, hK_int, ?_⟩
  -- Assemble the 4 integrated terms!
  have h12_eq : (1 / (n : ℝ)) * ((∫ x, ∑ i : Fin n, FFun ((x i) ^ 2 / 2) ∂μ) +
      (∫ x, ∑ i : Fin n, (deriv (ttBu ((x i) ^ 2 / 2)) ((x i) ^ 2 / 2) / deriv PFun ((x i) ^ 2 / 2)) * (P_S x i i - PFun ((x i) ^ 2 / 2)) ∂μ)) =
      matGradL2Sq P_S - matGradL2Sq D := by
    rw [integral_finsetSum _ fun i _ => (hT1 i).1, integral_finsetSum _ fun i _ => (hT2_i i).1]
    simp_rw [(hT1 _).2.2, (hT2_i _).2]
    have hD_grad_int : Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv D k x i j) ^ 2) μ := by
      have hPQ_grad_int : Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv P_Q k x i j) ^ 2) μ := by
        have heq : (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv P_Q k x i j) ^ 2) =
            fun x => ∑ i : Fin n, (x i * Real.sqrt (MFun ((x i) ^ 2 / 2))) ^ 2 := by
          ext x
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [hPQ_pd, ite_pow, zero_pow (by norm_num : 2 ≠ 0)]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [heq]; exact integrable_finsetSum _ fun i _ => (hT1 i).2.1
      have hpt_D : ∀ x i j k, matPartialDeriv D k x i j = matPartialDeriv P_S k x i j - matPartialDeriv P_Q k x i j := by
        intro x i j k
        have hPQ_c1_ij : ContDiff ℝ 1 (fun y => P_Q y i j) := by
          by_cases hij : i = j
          · subst hij
            have hcomp : ContDiff ℝ 1 (fun y : Vec n => PFun ((y i) ^ 2 / 2)) :=
              hPQ_c1_1D.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
            have heq : (fun y : Vec n => P_Q y i i) = fun y => PFun ((y i) ^ 2 / 2) := funext fun y => by simp [P_Q]
            rwa [heq]
          · simpa [P_Q, Matrix.diagonal_apply_ne _ hij] using contDiff_const
        have h1 := tt_partialDeriv_hasDerivAt ((hPS_cd i j).sub hPQ_c1_ij) x k
        have h2 := tt_partialDeriv_hasDerivAt (hPS_cd i j) x k
        have h3 := tt_partialDeriv_hasDerivAt hPQ_c1_ij x k
        simpa [D, ttDField, P_S, P_Q, matPartialDeriv] using h1.unique (h2.sub h3)
      have hcont_D : Continuous (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv D k x i j) ^ 2) :=
        continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => by
          simp_rw [hpt_D _ i j k, hPQ_pd]
          refine (((((hPS_cd i j).continuous_fderiv (by simp)).clm_apply continuous_const).sub ?_).pow 2)
          by_cases h : i = j ∧ k = i
          · simp only [if_pos h]
            exact (continuous_apply i : Continuous (fun x : Vec n => x i)).mul
              (tt_M_continuous.comp (((continuous_apply i : Continuous (fun x : Vec n => x i)).pow 2).div_const 2)).sqrt
          · simp only [if_neg h]; exact continuous_const
      refine ((hPS_grad_int.add hPQ_grad_int).const_mul 2).mono' hcont_D.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      dsimp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hpt_D x i j k]; nlinarith [sq_nonneg (matPartialDeriv P_S k x i j + matPartialDeriv P_Q k x i j)]
    -- Algebraic identity pointwise: `(∂P_S)² - (∂D)² = (∂P_Q)² + 2 (∂D) (∂P_Q)`!
    have hpt_alg : ∀ x,
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv P_S k x i j) ^ 2) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (matPartialDeriv D k x i j) ^ 2) =
        (∑ i : Fin n, (x i * Real.sqrt (MFun ((x i) ^ 2 / 2))) ^ 2) +
        (∑ i : Fin n, 2 * (matPartialDeriv D i x i i * (x i * Real.sqrt (MFun ((x i) ^ 2 / 2))))) := by
      intro x
      have hD_add : ∀ i j k, matPartialDeriv P_S k x i j = matPartialDeriv D k x i j + matPartialDeriv P_Q k x i j := by
        intro i j k
        have hPQ_c1_ij : ContDiff ℝ 1 (fun y => P_Q y i j) := by
          by_cases hij : i = j
          · subst hij
            have hcomp : ContDiff ℝ 1 (fun y : Vec n => PFun ((y i) ^ 2 / 2)) :=
              hPQ_c1_1D.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
            have heq : (fun y : Vec n => P_Q y i i) = fun y => PFun ((y i) ^ 2 / 2) := funext fun y => by simp [P_Q]
            rwa [heq]
          · simpa [P_Q, Matrix.diagonal_apply_ne _ hij] using contDiff_const
        have h1 := tt_partialDeriv_hasDerivAt ((hPS_cd i j).sub hPQ_c1_ij) x k
        have h2 := tt_partialDeriv_hasDerivAt (hPS_cd i j) x k
        have h3 := tt_partialDeriv_hasDerivAt hPQ_c1_ij x k
        have hsub : matPartialDeriv D k x i j = matPartialDeriv P_S k x i j - matPartialDeriv P_Q k x i j := by
          simpa [D, ttDField, P_S, P_Q, matPartialDeriv] using h1.unique (h2.sub h3)
        linarith
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      have hinner : ∀ j : Fin n,
          (∑ k : Fin n, (matPartialDeriv P_S k x i j) ^ 2) - (∑ k : Fin n, (matPartialDeriv D k x i j) ^ 2) =
          if j = i then (x i * Real.sqrt (MFun ((x i) ^ 2 / 2))) ^ 2 + 2 * (matPartialDeriv D i x i i * (x i * Real.sqrt (MFun ((x i) ^ 2 / 2)))) else 0 := fun j => by
        rw [← Finset.sum_sub_distrib]
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl]
          rw [Finset.sum_eq_single j]
          · rw [hD_add j j j, hPQ_pd x j j j, if_pos ⟨rfl, rfl⟩]; ring
          · intro k _ hkj; rw [hD_add j j k, hPQ_pd x j j k, if_neg (by simp [hkj])]; ring
          · intro h; exact absurd (Finset.mem_univ j) h
        · rw [if_neg hji]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [hD_add i j k, hPQ_pd x i j k, if_neg (by intro h; exact hji h.1.symm)]; ring
      simp [hinner]
    -- Integrate `hpt_alg`
    have hDφ_all : ∀ i : Fin n, Integrable (fun x => matPartialDeriv D i x i i * (x i * Real.sqrt (MFun ((x i) ^ 2 / 2)))) μ := fun i => by
      refine ((hD_grad_int.add (hT1 i).2.1).const_mul (1 / 2)).mono' ?_ (ae_of_all _ fun x => ?_)
      · have hDii_c : Continuous (fun x => matPartialDeriv D i x i i) := by
          have hPQ_c1 : ContDiff ℝ 1 (fun y : Vec n => PFun ((y i) ^ 2 / 2)) :=
            hPQ_c1_1D.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
          have heq : (fun y : Vec n => D y i i) = fun y => P_S y i i - PFun ((y i) ^ 2 / 2) := by ext y; simp [D, ttDField, P_S]
          have hc : ContDiff ℝ 1 (fun y : Vec n => D y i i) := by rw [heq]; exact (hPS_cd i i).sub hPQ_c1
          exact (hc.continuous_fderiv (by simp)).clm_apply continuous_const
        exact (hDii_c.mul ((continuous_apply i).mul (tt_M_continuous.comp (((continuous_apply i).pow 2).div_const 2)).sqrt)).aestronglyMeasurable
      · rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
        have hle : (matPartialDeriv D i x i i) ^ 2 ≤ ∑ a, ∑ b, ∑ c, (matPartialDeriv D c x a b) ^ 2 :=
          (Finset.single_le_sum (f := fun c => (matPartialDeriv D c x i i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
            ((Finset.single_le_sum (f := fun b => ∑ c, (matPartialDeriv D c x i b) ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
              (Finset.single_le_sum (f := fun a => ∑ b, ∑ c, (matPartialDeriv D c x a b) ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (matPartialDeriv D i x i i - x i * Real.sqrt (MFun ((x i) ^ 2 / 2))),
          sq_nonneg (matPartialDeriv D i x i i + x i * Real.sqrt (MFun ((x i) ^ 2 / 2)))]
    have hint_alg := integral_congr_ae (μ := μ) (ae_of_all _ hpt_alg)
    rw [integral_sub hPS_grad_int hD_grad_int,
      integral_add (integrable_finsetSum _ fun i _ => (hT1 i).2.1) (integrable_finsetSum _ fun i _ => (hDφ_all i).const_mul 2),
      integral_finsetSum _ fun i _ => (hT1 i).2.1,
      integral_finsetSum _ fun i _ => (hDφ_all i).const_mul 2] at hint_alg
    simp_rw [integral_const_mul] at hint_alg
    unfold matGradL2Sq
    rw [← mul_sub, hint_alg]
  rw [show (fun x => ttMix (S x) (hS x) x ttRef) = _ from funext hmix_eq]
  have hI1 : Integrable (fun x => ∑ i : Fin n, FFun ((x i) ^ 2 / 2)) μ := integrable_finsetSum _ fun i _ => (hT1 i).1
  have hI2 : Integrable (fun x => ∑ i : Fin n, (deriv (ttBu ((x i) ^ 2 / 2)) ((x i) ^ 2 / 2) / deriv PFun ((x i) ^ 2 / 2)) * (P_S x i i - PFun ((x i) ^ 2 / 2))) μ :=
    integrable_finsetSum _ fun i _ => (hT2_i i).1
  have hI3 : Integrable (fun x => (-2) * ((S x).trace - eucSqNorm x / 2)) μ := hT3_int.const_mul (-2)
  have hI12 : Integrable (fun x => (∑ i : Fin n, FFun ((x i) ^ 2 / 2)) +
      (∑ i : Fin n, (deriv (ttBu ((x i) ^ 2 / 2)) ((x i) ^ 2 / 2) / deriv PFun ((x i) ^ 2 / 2)) * (P_S x i i - PFun ((x i) ^ 2 / 2)))) μ := hI1.add hI2
  have hI123 : Integrable (fun x => ((∑ i : Fin n, FFun ((x i) ^ 2 / 2)) +
      (∑ i : Fin n, (deriv (ttBu ((x i) ^ 2 / 2)) ((x i) ^ 2 / 2) / deriv PFun ((x i) ^ 2 / 2)) * (P_S x i i - PFun ((x i) ^ 2 / 2)))) +
      ((-2) * ((S x).trace - eucSqNorm x / 2))) μ := hI12.add hI3
  rw [integral_add hI123 hT4_int, integral_add hI12 hI3, integral_add hI1 hI2,
      integral_const_mul, mul_add, mul_add]
  have h3_rew : (1 / (n : ℝ)) * ((-2) * ∫ x, ((S x).trace - eucSqNorm x / 2) ∂μ) =
      -2 * ((1 / 2) * Real.log 12 - diffEntropy (fun x => Real.exp (-V x)) / (n : ℝ)) := by
    rw [← hT3_val]; ring
  rw [h12_eq, h3_rew]
  linarith [hT4_le]

/-! ### Part 5: Assembly of `lemma_9_1` -/

private lemma tt_kinetic {n : ℕ} (hn : 1 ≤ n)
    {V : Vec n → ℝ} {α α' : ℝ}
    (hV : SmoothStrongPotential V α α')
    (hf : EvenIsotropicLogConcave (fun x => Real.exp (-V x)))
    {T : Vec n → Vec n} {c_min c_max : ℝ}
    (hT : KippMilmanTransport V T c_min c_max)
    {a : ℝ} (ha : ttThreshold ≤ a) :
    let J := jacobianMat T
    let hJ := fun x => (hT.jac_bounds x).1
    let S := SMat J hJ
    let hS := SMat_isHermitian J hJ
    matGradL2Sq (ttPField S hS) + ((1 / 6) / a) * matGradL2Sq (ttZField S hS a) ≤
      (1 / (n : ℝ)) * ∫ x, ttCapTrace S hS a x ∂(stdGaussianMeasure n) := by
  let J := jacobianMat T
  let hJ := fun x => (hT.jac_bounds x).1
  let S := SMat J hJ
  let hS := SMat_isHermitian J hJ
  obtain ⟨_, hfc, hconv, _⟩ := tt_cap_calculus (a / 2)
  have hp : ContDiffOn ℝ 1 (fun y => PFun (ttLog y)) (Ioi 0) := tt_P_c1.comp_contDiffOn tt_log_c1
  have hr : ContDiffOn ℝ 1 (fun y => ttRamp a (ttLog y)) (Ioi 0) := (tt_ramp_c1 a).comp_contDiffOn tt_log_c1
  have hk := divided_difference_energy_bound hn hV hf hT
    (fun y => ttCap (a / 2) (ttLog y))
    (fun y => PFun (ttLog y))
    (fun y => ttRamp a (ttLog y))
    hfc (fun y _ => tt_cap_nonneg _ _) hconv hp hr (tt_deriv_budget ha)
  have hcomp (f : ℝ → ℝ) (x : Vec n) :
      symMatFun (J x) (hJ x) (fun y => f (ttLog y)) = symMatFun (S x) (hS x) f :=
    (tt_spectral_comp (J x) (hJ x) ttLog f).symm
  have hp' : (fun x => symMatFun (J x) (hJ x) (fun y => PFun (ttLog y))) = ttPField S hS := funext (hcomp PFun)
  have hr' : (fun x => symMatFun (J x) (hJ x) (fun y => ttRamp a (ttLog y))) =
      (fun x => symMatFun (S x) (hS x) (ttRamp a)) := funext (hcomp (ttRamp a))
  have hf' : (fun x => (symMatFun (J x) (hJ x) (fun y => ttCap (a / 2) (ttLog y))).trace) =
      ttCapTrace S hS a := funext fun x => congrArg Matrix.trace (hcomp (ttCap (a / 2)) x)
  change matGradL2Sq (fun x => symMatFun (J x) (hJ x) (fun y => PFun (ttLog y))) +
    matGradL2Sq (fun x => symMatFun (J x) (hJ x) (fun y => ttRamp a (ttLog y))) ≤
    (1 / (n : ℝ)) * ∫ x, (symMatFun (J x) (hJ x) (fun y => ttCap (a / 2) (ttLog y))).trace
      ∂(stdGaussianMeasure n) at hk
  rw [hp', hr', hf'] at hk
  exact le_trans (add_le_add (le_refl _) (tt_ramp_energy hn hV hf hT ha)) hk

private lemma tt_integral_estimate {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w p q r t : X → ℝ) (b C E : ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hr : Integrable r μ) (ht : Integrable t μ)
    (h : ∀ x, w x ≤ p x + b * q x + C * r x + E * t x) :
    (∫ x, w x ∂μ) ≤ (∫ x, p x ∂μ) + b * (∫ x, q x ∂μ) + C * (∫ x, r x ∂μ) + E * (∫ x, t x ∂μ) := by
  have hq' : Integrable (fun x => b * q x) μ := hq.const_mul b
  have hr' : Integrable (fun x => C * r x) μ := hr.const_mul C
  have ht' : Integrable (fun x => E * t x) μ := ht.const_mul E
  have h1 : Integrable (fun x => p x + b * q x) μ := hp.add hq'
  have h2 : Integrable (fun x => p x + b * q x + C * r x) μ := h1.add hr'
  calc _ ≤ ∫ x, p x + b * q x + C * r x + E * t x ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ hw) (h2.add ht') (ae_of_all _ h)
    _ = _ := by
        rw [integral_add h2 ht', integral_add h1 hr',
          integral_add hp hq', integral_const_mul, integral_const_mul, integral_const_mul]

private lemma tt_mat_nonneg {n : ℕ} (A : Vec n → TTMat n) : 0 ≤ matL2Sq A := by
  unfold matL2Sq
  exact mul_nonneg (by positivity) (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma tt_assemble {d g p z D K R T W C L E : ℝ}
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hC : 0 < C) (hL : 0 < L)
    (hkin : p + z ≤ W) (hint : W ≤ R + (4 / 3) * D + C * K + E * T)
    (href : R ≤ p - g - 2 * d + K) (htail : T ≤ L) :
    2 * d + g + z ≤ (4 / 3) * D + (C + L + 1) * K + (C + L + 1) * E := by
  have he := mul_le_mul_of_nonneg_left htail hE
  have hlk := mul_nonneg hL.le hK
  have hce := mul_nonneg hC.le hE
  linarith only [hkin, hint, href, he, hlk, hce, hE]

/-- **Lemma 9.1 (`lem:two`, Section 9):**
Two simultaneous tests of the Kipp–Milman transport equation:
there are absolute constants `a₀, c, c₁, C > 0` such that for all `a ≥ a₀`,
with `D = P(S) - P(Q)` and `Z = (S - 2 a I)_+`,
`2 d + ‖∇D‖₂² + (c/a) ‖∇Z‖₂² ≤ (4/3) ‖D‖₂² + C κ + C exp(-c₁ a)`. -/
theorem lemma_9_1
    (hGauss : GaussianSobolevInputs) :
    ∃ (a₀ c c₁ C : ℝ), 0 < a₀ ∧ 0 < c ∧ 0 < c₁ ∧ 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (V : Vec n → ℝ) (α α' : ℝ),
        SmoothStrongPotential V α α' →
        EvenIsotropicLogConcave (fun x => Real.exp (-V x)) →
        ∀ (T : Vec n → Vec n) (c_min c_max : ℝ) (hT : KippMilmanTransport V T c_min c_max),
          ∀ a : ℝ, a₀ ≤ a →
            let J := jacobianMat T
            let hJ := fun x => (hT.jac_bounds x).1
            let S := SMat J hJ
            let hS := SMat_isHermitian J hJ
            let D := fun x => symMatFun (S x) (hS x) PFun -
              Matrix.diagonal (fun i => PFun ((x i) ^ 2 / 2))
            let Z := fun x => symMatFun (S x) (hS x) (fun s => max (s - 2 * a) 0)
            let d := (1 / 2) * Real.log 12 - diffEntropy (fun x => Real.exp (-V x)) / (n : ℝ)
            let κ := matL2Sq (fun x => J x - J0Mat n x)
            2 * d + matGradL2Sq D + (c / a) * matGradL2Sq Z ≤
              (4 / 3) * matL2Sq D + C * κ + C * Real.exp (-c₁ * a) := by
  obtain ⟨C, hC, hcost⟩ := tt_scalar_bound
  obtain ⟨L, hL, htail⟩ := tt_gaussian_tail
  refine ⟨ttThreshold, 1 / 6, 1 / 16, C + L + 1, tt_threshold_pos,
    by norm_num, by norm_num, by positivity, ?_⟩
  intro n hn V α α' hV hf T c_min c_max hT a ha
  let J := jacobianMat T
  let hJ := fun x => (hT.jac_bounds x).1
  let S := SMat J hJ
  let hS := SMat_isHermitian J hJ
  let D := ttDField S hS
  let Z := ttZField S hS a
  let K := fun x => J x - J0Mat n x
  let R := fun x => ttMix (S x) (hS x) x ttRef
  let H := fun x : Vec n => ∑ i : Fin n, ttTail ((x i) ^ 2 / 2)
  let E := Real.exp (-(1 / 16) * a)
  let d := (1 / 2) * Real.log 12 - diffEntropy (fun x => Real.exp (-V x)) / (n : ℝ)
  let μ := stdGaussianMeasure n
  have hk : matGradL2Sq (ttPField S hS) + ((1 / 6) / a) * matGradL2Sq Z ≤
      (1 / (n : ℝ)) * ∫ x, ttCapTrace S hS a x ∂μ := tt_kinetic hn hV hf hT ha
  obtain ⟨hR, hD, hK, hRef⟩ := tt_reference_ibp hGauss hn hV hf hT
  obtain ⟨hH, hH'⟩ := htail n hn
  have hj (x : Vec n) : symMatFun (S x) (hS x) jFun = J x :=
    tt_j_spectral (hJ x) hT.c_min_pos (hT.jac_bounds x).2.1
  have hpoint (x : Vec n) : ttCapTrace S hS a x ≤ R x + (4 / 3) * ttSq (D x) + C * ttSq (K x) + E * H x := by
    have h := tt_mix_bound (S x) (hS x) x a C (hcost a ha)
    rwa [hj x] at h
  have hnn (x : Vec n) : 0 ≤ ttCapTrace S hS a x := tt_trace_nonneg (S x) (hS x) x _
  have hi := tt_integral_estimate μ (ttCapTrace S hS a) R
    (fun x => ttSq (D x)) (fun x => ttSq (K x)) H (4 / 3) C E hnn hR hD hK hH hpoint
  have hi' : (1 / (n : ℝ)) * (∫ x, ttCapTrace S hS a x ∂μ) ≤
      (1 / (n : ℝ)) * (∫ x, R x ∂μ) + (4 / 3) * matL2Sq D + C * matL2Sq K + E * ((1 / (n : ℝ)) * ∫ x, H x ∂μ) := by
    have h := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1 / (n : ℝ))
    calc _ ≤ (1 / (n : ℝ)) * ((∫ x, R x ∂μ) + (4 / 3) * (∫ x, ttSq (D x) ∂μ) +
          C * (∫ x, ttSq (K x) ∂μ) + E * (∫ x, H x ∂μ)) := h
      _ = _ := by unfold matL2Sq ttSq μ; ring
  exact tt_assemble (tt_mat_nonneg K) (Real.exp_pos _).le hC hL hk hi' hRef hH'

end EntropyNearCube.Proofs
