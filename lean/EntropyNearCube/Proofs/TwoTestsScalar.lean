-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Defs
public import EntropyNearCube.Proofs.Common
public import EntropyNearCube.Proofs.Kinetic

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff BigOperators

namespace EntropyNearCube.Proofs

/-- Section 9 auxiliary scalar function `t(s) = c₀ ∫_0^1 exp(-s v²) dv`. -/
def tFun (s : ℝ) : ℝ := c0Const * ∫ v in (0 : ℝ)..1, Real.exp (-s * v ^ 2)

/-- Section 9 auxiliary scalar function `k(s) = c₀ ∫_0^1 exp(-s v²) / (1 + v²) dv`. -/
def kFun (s : ℝ) : ℝ := c0Const * ∫ v in (0 : ℝ)..1, Real.exp (-s * v ^ 2) / (1 + v ^ 2)

/-- Section 9 test potential `F(s) = k(s)² / 3`. -/
def FFun (s : ℝ) : ℝ := (kFun s) ^ 2 / 3

/-- Section 9 density weight `M(s) = F(s) - F'(s) = (2 k(s) t(s) - k(s)²) / 3`. -/
def MFun (s : ℝ) : ℝ := (2 * kFun s * tFun s - (kFun s) ^ 2) / 3

/-- Section 9 monotone reparametrization `P(s) = ∫_0^s √(M(v)) dv`. -/
def PFun (s : ℝ) : ℝ := ∫ v in (0 : ℝ)..s, Real.sqrt (MFun v)

/-! ### Elementary algebra (scalar inequalities) -/

private theorem alg_large (s j k t τ q : ℝ) (hs : 1000 ≤ s) (hj0 : 0 < j)
    (hj : j * s ^ 2 ≤ 3) (hk : 0 < k) (hkt : k ≤ t) (hdt : t - k ≤ τ)
    (h2 : 2 * s * τ = t - j) (hc : 2 * j * k + 2 * s * t ^ 2 = 3)
    (hq0 : 0 ≤ q) (hq : q ≤ 3 / 2) :
    (2 * ((k - t) ^ 2 + k * (k - t + τ)) / 3 + 2 * q * j) * ((2 * k * t - k ^ 2) / 3)
      - (2 + 2 * k * (k - t) / 3 - 2 * q * j) * (-(2 / 3) * ((k - t) ^ 2 + k * τ)) / 2
      ≤ 9 / 4 * ((2 * k * t - k ^ 2) / 3) ^ 2 := by
  have hs0 : 0 < s := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = s⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hsx : s * x = 1 := by rw [hx]; exact mul_inv_cancel₀ hs0.ne'
  have hx1 : x ≤ 1 / 1000 := by nlinarith
  have ht : 0 < t := lt_of_lt_of_le hk hkt
  have hd : 0 ≤ t - k := by linarith
  have hτ0 : 0 ≤ τ := le_trans hd hdt
  have hjx : j ≤ 3 * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hj (sq_nonneg x)
    have e : j * s ^ 2 * x ^ 2 = j := by
      calc j * s ^ 2 * x ^ 2 = j * (s * x) ^ 2 := by ring
        _ = j := by rw [hsx]; ring
    linarith
  have hτ : τ ≤ t * x / 2 := by
    have e : τ = (t - j) * x / 2 := by
      calc τ = (2 * s * τ) * x / 2 - τ * (s * x - 1) := by ring
        _ = (t - j) * x / 2 := by rw [h2, hsx]; ring
    have := mul_pos hj0 hx0
    rw [e]; linarith
  have hT : t ^ 2 = 3 * x / 2 - j * k * x := by
    calc t ^ 2 = (2 * j * k + 2 * s * t ^ 2) * x / 2 - j * k * x - t ^ 2 * (s * x - 1) := by ring
      _ = 3 * x / 2 - j * k * x := by rw [hc, hsx]; ring
  have hT1 : t ^ 2 ≤ 3 * x / 2 := by
    have := mul_pos (mul_pos hj0 hk) hx0
    linarith
  have ht1 : t ≤ 1 := by nlinarith
  have hjk : j * k ≤ 3 * x ^ 2 := by nlinarith
  have hT0 : 3 * x / 2 - 3 * x ^ 3 ≤ t ^ 2 := by
    have := mul_le_mul_of_nonneg_right hjk hx0.le
    rw [hT]; linarith
  have hD : (k - t) ^ 2 ≤ x ^ 3 := by
    have h1 : t - k ≤ t * x / 2 := le_trans hdt hτ
    have h3 : (t - k) ^ 2 ≤ (t * x / 2) ^ 2 := pow_le_pow_left₀ hd h1 2
    have h4 := mul_le_mul_of_nonneg_right hT1 (sq_nonneg x)
    have h5 : 0 < x ^ 3 := by positivity
    linarith
  have hkτ : k * τ ≤ 3 * x ^ 2 / 4 := by
    have h1 : k * τ ≤ t * (t * x / 2) := mul_le_mul hkt hτ hτ0 ht.le
    have h3 := mul_le_mul_of_nonneg_right hT1 hx0.le
    linarith
  have hx3 : x ^ 3 ≤ x ^ 2 / 1000 := by
    have := mul_le_mul_of_nonneg_left hx1 (sq_nonneg x)
    linarith
  have hx2 : x ^ 2 ≤ x / 1000 := by
    have := mul_le_mul_of_nonneg_left hx1 hx0.le
    linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (k - t) ^ 2 + k * τ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 * k * t - k ^ 2) / 3 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hS1 : S ≤ 76 / 100 * x ^ 2 := by rw [hS]; linarith [sq_nonneg x]
  have hMe : M = (t ^ 2 - (k - t) ^ 2) / 3 := by rw [hM]; ring
  have hM0 : 49 / 100 * x ≤ M := by rw [hMe]; linarith
  have hM1 : M ≤ x / 2 := by rw [hMe]; linarith [sq_nonneg (k - t)]
  have hMp : 0 ≤ M := by linarith
  have hkd : 0 ≤ k * (t - k) := mul_nonneg hk.le hd
  have hqj : 0 ≤ q * j := mul_nonneg hq0 hj0.le
  have hqj1 : q * j ≤ 9 / 2 * x ^ 2 := by
    have : q * j ≤ 3 / 2 * (3 * x ^ 2) := mul_le_mul hq hjx hj0.le (by norm_num)
    linarith
  have hB2 : 2 * ((k - t) ^ 2 + k * (k - t + τ)) / 3 + 2 * q * j ≤ 10 * x ^ 2 := by
    have e : (k - t) ^ 2 + k * (k - t + τ) = S - k * (t - k) := by rw [hS]; ring
    rw [e]; linarith [sq_nonneg x]
  have hA : (2 * ((k - t) ^ 2 + k * (k - t + τ)) / 3 + 2 * q * j) * M ≤ x ^ 2 / 200 := by
    have h1 := mul_le_mul_of_nonneg_right hB2 hMp
    have h3 := mul_le_mul_of_nonneg_left hM1 (by positivity : 0 ≤ 10 * x ^ 2)
    linarith
  have hB : (2 + 2 * k * (k - t) / 3 - 2 * q * j) * S ≤ 2 * S :=
    mul_le_mul_of_nonneg_right (by linarith) hS0
  have hMM : (49 / 100 * x) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hM0 2
  rw [← hM, ← hS]
  linarith [sq_nonneg x]

private theorem alg_small (j k t τ q r k0 j0 E : ℝ) (hk0 : 0 < k0) (hj0 : 0 < j0)
    (hkk : k0 ≤ k) (hjj : j0 ≤ j) (hE : k ≤ E * j)
    (hkt : k ≤ t) (ht2 : t ≤ 2 * k) (hdt : t - k ≤ τ) (hτt : τ ≤ t)
    (hq0 : 0 ≤ q) (hq : q ≤ 3 / 2) (hr : 0 < r) (hrM : r ^ 2 = (2 * k * t - k ^ 2) / 3) :
    (2 * ((k - t) ^ 2 + k * (k - t + τ)) / 3 + 2 * q * j) * ((2 * k * t - k ^ 2) / 3)
      - (2 + 2 * k * (k - t) / 3 - 2 * q * j) * (-(2 / 3) * ((k - t) ^ 2 + k * τ)) / 2
      ≤ (4 * E + 6 / k0 + 12 / (k0 * j0)) * j * r ^ 3 := by
  have hk : 0 < k := lt_of_lt_of_le hk0 hkk
  have hj : 0 < j := lt_of_lt_of_le hj0 hjj
  have hd : 0 ≤ t - k := by linarith
  have hτ0 : 0 ≤ τ := le_trans hd hdt
  have hkt' := mul_le_mul_of_nonneg_left hkt hk.le
  have hkt2 := mul_le_mul_of_nonneg_left ht2 hk.le
  have hkτ := mul_le_mul_of_nonneg_left (hτt.trans ht2) hk.le
  have hd2 : (k - t) ^ 2 ≤ k * (t - k) := by
    have := mul_le_mul_of_nonneg_right (by linarith : t - k ≤ k) hd
    linarith
  have hr3 : 0 < r ^ 3 := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  have hk2 : k ^ 2 ≤ 3 * r ^ 2 := by rw [hrM]; linarith
  have hrk : r ≤ k := by
    apply le_of_sq_le_sq _ hk.le
    rw [hrM]; linarith
  have hkr : k0 ≤ 2 * r := by
    apply le_trans hkk
    apply le_of_sq_le_sq _ (by positivity)
    linarith
  have hS0 : 0 ≤ (k - t) ^ 2 + k * τ := by positivity
  have hS1 : (k - t) ^ 2 + k * τ ≤ 9 * r ^ 2 := by linarith
  have hF : 2 * ((k - t) ^ 2 + k * (k - t + τ)) / 3 ≤ 4 * r ^ 2 := by linarith
  have hqj : 0 ≤ q * j := mul_nonneg hq0 hj.le
  have hqj1 : q * j ≤ 3 / 2 * j := mul_le_mul_of_nonneg_right hq hj.le
  have hkd : 0 ≤ k * (t - k) := mul_nonneg hk.le hd
  have hA : (2 * ((k - t) ^ 2 + k * (k - t + τ)) / 3 + 2 * q * j) * r ^ 2 ≤
      (4 * r ^ 2 + 3 * j) * r ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hr2.le
  have hB : (2 + 2 * k * (k - t) / 3 - 2 * q * j) * ((k - t) ^ 2 + k * τ) ≤
      2 * ((k - t) ^ 2 + k * τ) := mul_le_mul_of_nonneg_right (by linarith) hS0
  have h1 : r * r ^ 3 ≤ (E * j) * r ^ 3 :=
    mul_le_mul_of_nonneg_right (hrk.trans hE) hr3.le
  have h2 : 3 * j * r ^ 2 ≤ 6 / k0 * j * r ^ 3 := by
    have e : 6 / k0 * j * r ^ 3 - 3 * j * r ^ 2 = 3 * j * r ^ 2 * (2 * r - k0) / k0 := by
      field_simp
      ring
    have : 0 ≤ 3 * j * r ^ 2 * (2 * r - k0) / k0 :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) hk0.le
    linarith
  have h3 : 6 * r ^ 2 ≤ 12 / (k0 * j0) * j * r ^ 3 := by
    have e : 12 / (k0 * j0) * j * r ^ 3 - 6 * r ^ 2 =
        6 * r ^ 2 * (2 * r * j - k0 * j0) / (k0 * j0) := by
      field_simp
      ring
    have h4 : k0 * j0 ≤ 2 * r * j := mul_le_mul hkr hjj hj0.le (by positivity)
    have : 0 ≤ 6 * r ^ 2 * (2 * r * j - k0 * j0) / (k0 * j0) :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    linarith
  rw [← hrM]
  linarith

private theorem alg_quot (B1 B2 Mp r K j M : ℝ) (hr : 0 < r) (hM : r ^ 2 = M)
    (h : B2 * M - B1 * Mp / 2 ≤ 9 / 4 * M ^ 2 + K * j * r ^ 3) :
    (B2 * r - B1 * (Mp / (2 * r))) / r ^ 2 ≤ 9 / 4 * r + K * j := by
  subst hM
  have e : (B2 * r - B1 * (Mp / (2 * r))) / r ^ 2 = (B2 * r ^ 2 - B1 * Mp / 2) / r ^ 3 := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  linarith

private theorem four_half (q : ℝ) (hq : 0 < q) : 4 * (1 / (2 * q)) = 2 / q := by
  field_simp
  norm_num

private theorem young (B a d K : ℝ) (h : B ≤ 9 / 8 * a ^ 2 + K * (-d) * a) :
    B ≤ 5 / 4 * a ^ 2 + 2 * K ^ 2 * d ^ 2 := by
  linarith [sq_nonneg (a + 4 * K * d)]

/-! ### Calculus of `t` and `k` -/

private theorem hasDerivAt_lap (g : ℝ → ℝ) (hg : Continuous g) (s : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ v in (0 : ℝ)..1, g v * Real.exp (-x * v ^ 2))
      (∫ v in (0 : ℝ)..1, g v * (Real.exp (-s * v ^ 2) * (-(v ^ 2)))) s := by
  have hbd : ∀ v : ℝ, v ∈ Set.uIoc (0 : ℝ) 1 → ∀ x ∈ Metric.ball s 1,
      ‖g v * (Real.exp (-x * v ^ 2) * (-(v ^ 2)))‖ ≤ |g v| * Real.exp (|s| + 1) := by
    intro v hv x hx
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hv
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hv0 : 0 < v := hv.1
    have hv1 : v ≤ 1 := hv.2
    have hv2 : v ^ 2 ≤ 1 := by nlinarith
    have hxm : -x ≤ |s| + 1 := by
      have h1 := (abs_lt.mp hx).1
      have h2 := neg_abs_le s
      linarith
    have hm : 0 ≤ |s| + 1 := by
      have := abs_nonneg s
      linarith
    have hle : -x * v ^ 2 ≤ |s| + 1 := by
      have h1 := mul_le_mul_of_nonneg_right hxm (sq_nonneg v)
      have h2 := mul_le_mul_of_nonneg_left hv2 hm
      linarith
    have he : Real.exp (-x * v ^ 2) * v ^ 2 ≤ Real.exp (|s| + 1) := by
      have h1 : Real.exp (-x * v ^ 2) ≤ Real.exp (|s| + 1) := Real.exp_le_exp.mpr hle
      have h2 := mul_le_mul_of_nonneg_left hv2 (Real.exp_pos (-x * v ^ 2)).le
      linarith
    have e : ‖g v * (Real.exp (-x * v ^ 2) * (-(v ^ 2)))‖ =
        |g v| * (Real.exp (-x * v ^ 2) * v ^ 2) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos (-x * v ^ 2)),
        abs_of_nonneg (sq_nonneg v)]
    rw [e]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have hdf : ∀ v : ℝ, v ∈ Set.uIoc (0 : ℝ) 1 → ∀ x ∈ Metric.ball s 1,
      HasDerivAt (fun y : ℝ => g v * Real.exp (-y * v ^ 2))
        (g v * (Real.exp (-x * v ^ 2) * (-(v ^ 2)))) x := by
    intro v _ x _
    have h0 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id' x).neg
    have h1 : HasDerivAt (fun y : ℝ => -y * v ^ 2) (-1 * v ^ 2) x := h0.mul_const (v ^ 2)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y * v ^ 2))
        (Real.exp (-x * v ^ 2) * (-1 * v ^ 2)) x := h1.exp
    have h3 : HasDerivAt (fun y : ℝ => g v * Real.exp (-y * v ^ 2))
        (g v * (Real.exp (-x * v ^ 2) * (-1 * v ^ 2))) x := h2.const_mul (g v)
    exact h3.congr_deriv (by ring)
  have hc1 : ∀ x : ℝ, Continuous fun v : ℝ => g v * Real.exp (-x * v ^ 2) := by
    intro x
    fun_prop
  have hc2 : Continuous fun v : ℝ => g v * (Real.exp (-s * v ^ 2) * (-(v ^ 2))) := by
    fun_prop
  have hc3 : Continuous fun v : ℝ => |g v| * Real.exp (|s| + 1) :=
    hg.abs.mul continuous_const
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (x₀ := s) (s := Metric.ball s 1)
    (F := fun (x v : ℝ) => g v * Real.exp (-x * v ^ 2))
    (F' := fun (x v : ℝ) => g v * (Real.exp (-x * v ^ 2) * (-(v ^ 2))))
    (bound := fun v : ℝ => |g v| * Real.exp (|s| + 1))
    (Metric.ball_mem_nhds s one_pos)
    (Filter.Eventually.of_forall fun x => (hc1 x).aestronglyMeasurable)
    ((hc1 s).intervalIntegrable 0 1)
    hc2.aestronglyMeasurable
    (Filter.Eventually.of_forall hbd)
    (hc3.intervalIntegrable 0 1)
    (Filter.Eventually.of_forall hdf)).2

private theorem int_mono (g h : ℝ → ℝ) (hg : Continuous g) (hh : Continuous h)
    (hle : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → g v ≤ h v) :
    (∫ v in (0 : ℝ)..1, g v) ≤ ∫ v in (0 : ℝ)..1, h v :=
  intervalIntegral.integral_mono_on zero_le_one (hg.intervalIntegrable 0 1)
    (hh.intervalIntegrable 0 1) (fun v hv => hle v hv.1 hv.2)

private theorem int_one (c : ℝ) : (∫ _v in (0 : ℝ)..1, c) = c := by
  rw [intervalIntegral.integral_const]
  simp

private theorem int_congr (g h : ℝ → ℝ) (hgh : ∀ v, g v = h v) :
    (∫ v in (0 : ℝ)..1, g v) = ∫ v in (0 : ℝ)..1, h v := by
  have e : g = h := funext hgh
  rw [e]

private theorem c0_pos : 0 < c0Const := by
  unfold c0Const
  exact Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)

private theorem c0_sq : c0Const ^ 2 = 6 / Real.pi := by
  unfold c0Const
  exact Real.sq_sqrt (div_pos (by norm_num) Real.pi_pos).le

private theorem c0_le : c0Const ≤ 3 / 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [c0_sq, div_le_iff₀ Real.pi_pos]
  linarith [Real.pi_gt_three]

private theorem cont_e (s : ℝ) : Continuous fun v : ℝ => Real.exp (-s * v ^ 2) := by
  fun_prop

private theorem cont_w : Continuous fun v : ℝ => (1 + v ^ 2)⁻¹ := by
  have h : Continuous fun v : ℝ => 1 + v ^ 2 := by fun_prop
  exact h.inv₀ (fun v => ne_of_gt (by positivity))

private theorem cont_we (s : ℝ) :
    Continuous fun v : ℝ => (1 + v ^ 2)⁻¹ * Real.exp (-s * v ^ 2) :=
  cont_w.mul (cont_e s)

private theorem cont_ve (s : ℝ) : Continuous fun v : ℝ => v ^ 2 * Real.exp (-s * v ^ 2) := by
  fun_prop

private theorem kFun_eq (s : ℝ) :
    kFun s = c0Const * ∫ v in (0 : ℝ)..1, (1 + v ^ 2)⁻¹ * Real.exp (-s * v ^ 2) := by
  unfold kFun
  rw [int_congr (fun v => Real.exp (-s * v ^ 2) / (1 + v ^ 2))
    (fun v => (1 + v ^ 2)⁻¹ * Real.exp (-s * v ^ 2)) (fun v => div_eq_inv_mul _ _)]

private theorem w_pos (v : ℝ) : 0 < (1 + v ^ 2)⁻¹ := inv_pos.mpr (by positivity)

private theorem w_le (v : ℝ) : (1 + v ^ 2)⁻¹ ≤ 1 := by
  have h : 0 < 1 + v ^ 2 := by positivity
  rw [inv_le_one₀ h]
  linarith [sq_nonneg v]

private theorem w_mul (v : ℝ) : (1 + v ^ 2)⁻¹ * (1 + v ^ 2) = 1 :=
  inv_mul_cancel₀ (ne_of_gt (by positivity))

private theorem kFun_pos (s : ℝ) : 0 < kFun s := by
  rw [kFun_eq]
  refine mul_pos c0_pos ?_
  exact intervalIntegral.intervalIntegral_pos_of_pos ((cont_we s).intervalIntegrable 0 1)
    (fun v => mul_pos (w_pos v) (Real.exp_pos _)) zero_lt_one

private theorem kFun_le_tFun (s : ℝ) : kFun s ≤ tFun s := by
  rw [kFun_eq]
  unfold tFun
  refine mul_le_mul_of_nonneg_left ?_ c0_pos.le
  refine int_mono _ _ (cont_we s) (cont_e s) (fun v _ _ => ?_)
  have h := mul_le_mul_of_nonneg_right (w_le v) (Real.exp_pos (-s * v ^ 2)).le
  linarith

private theorem tFun_le_two_kFun (s : ℝ) : tFun s ≤ 2 * kFun s := by
  have h1 : (∫ v in (0 : ℝ)..1, Real.exp (-s * v ^ 2)) ≤
      ∫ v in (0 : ℝ)..1, 2 * ((1 + v ^ 2)⁻¹ * Real.exp (-s * v ^ 2)) := by
    refine int_mono _ _ (cont_e s) (continuous_const.mul (cont_we s)) (fun v hv0 hv1 => ?_)
    have hv2 : v ^ 2 ≤ 1 := by nlinarith
    have h2 : 1 ≤ 2 * (1 + v ^ 2)⁻¹ := by
      have h3 := mul_le_mul_of_nonneg_left hv2 (w_pos v).le
      have h4 := w_mul v
      linarith
    have h5 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-s * v ^ 2)).le
    linarith
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 c0_pos.le
  rw [kFun_eq]
  unfold tFun
  linarith

private theorem hasDerivAt_kFun (s : ℝ) : HasDerivAt kFun (kFun s - tFun s) s := by
  have h0 : HasDerivAt
      (fun x : ℝ => c0Const * ∫ v in (0 : ℝ)..1, (1 + v ^ 2)⁻¹ * Real.exp (-x * v ^ 2))
      (c0Const * ∫ v in (0 : ℝ)..1, (1 + v ^ 2)⁻¹ * (Real.exp (-s * v ^ 2) * (-(v ^ 2)))) s :=
    (hasDerivAt_lap (fun v : ℝ => (1 + v ^ 2)⁻¹) cont_w s).const_mul c0Const
  have e : kFun =
      fun x : ℝ => c0Const * ∫ v in (0 : ℝ)..1, (1 + v ^ 2)⁻¹ * Real.exp (-x * v ^ 2) :=
    funext kFun_eq
  have e2 : (∫ v in (0 : ℝ)..1, (1 + v ^ 2)⁻¹ * (Real.exp (-s * v ^ 2) * (-(v ^ 2)))) =
      (∫ v in (0 : ℝ)..1, (1 + v ^ 2)⁻¹ * Real.exp (-s * v ^ 2)) -
        ∫ v in (0 : ℝ)..1, Real.exp (-s * v ^ 2) := by
    rw [← intervalIntegral.integral_sub ((cont_we s).intervalIntegrable 0 1)
      ((cont_e s).intervalIntegrable 0 1)]
    refine int_congr _ _ (fun v => ?_)
    calc (1 + v ^ 2)⁻¹ * (Real.exp (-s * v ^ 2) * (-(v ^ 2)))
        = (1 + v ^ 2)⁻¹ * Real.exp (-s * v ^ 2) -
          ((1 + v ^ 2)⁻¹ * (1 + v ^ 2)) * Real.exp (-s * v ^ 2) := by ring
      _ = (1 + v ^ 2)⁻¹ * Real.exp (-s * v ^ 2) - Real.exp (-s * v ^ 2) := by
          rw [w_mul, one_mul]
  have e3 : c0Const * (∫ v in (0 : ℝ)..1,
      (1 + v ^ 2)⁻¹ * (Real.exp (-s * v ^ 2) * (-(v ^ 2)))) = kFun s - tFun s := by
    rw [e2, mul_sub, ← kFun_eq]
    rfl
  rw [e3, ← e] at h0
  exact h0

/-- Integration by parts for `t'`. -/
private theorem ibp_t (s : ℝ) :
    (∫ v in (0 : ℝ)..1, Real.exp (-s * v ^ 2)) -
      2 * s * (∫ v in (0 : ℝ)..1, v ^ 2 * Real.exp (-s * v ^ 2)) = Real.exp (-s) := by
  have hd : ∀ v : ℝ, HasDerivAt (fun y : ℝ => y * Real.exp (-s * y ^ 2))
      (Real.exp (-s * v ^ 2) - 2 * s * (v ^ 2 * Real.exp (-s * v ^ 2))) v := by
    intro v
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * v) v := by
      simpa using hasDerivAt_pow 2 v
    have h2 : HasDerivAt (fun y : ℝ => -s * y ^ 2) (-s * (2 * v)) v := h1.const_mul (-s)
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (-s * y ^ 2))
        (Real.exp (-s * v ^ 2) * (-s * (2 * v))) v := h2.exp
    have h4 : HasDerivAt (fun y : ℝ => y * Real.exp (-s * y ^ 2))
        (1 * Real.exp (-s * v ^ 2) + v * (Real.exp (-s * v ^ 2) * (-s * (2 * v)))) v :=
      (hasDerivAt_id' v).mul h3
    exact h4.congr_deriv (by ring)
  have hc : Continuous fun v : ℝ => 2 * s * (v ^ 2 * Real.exp (-s * v ^ 2)) :=
    continuous_const.mul (cont_ve s)
  have hc' : Continuous fun v : ℝ =>
      Real.exp (-s * v ^ 2) - 2 * s * (v ^ 2 * Real.exp (-s * v ^ 2)) := (cont_e s).sub hc
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun v _ => hd v) (hc'.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub ((cont_e s).intervalIntegrable 0 1)
    (hc.intervalIntegrable 0 1), intervalIntegral.integral_const_mul] at h
  rw [h]
  simp

private theorem tFun_facts (s : ℝ) : ∃ τ : ℝ, HasDerivAt tFun (-τ) s ∧
    2 * s * τ = tFun s - jFun s ∧ tFun s - kFun s ≤ τ ∧ τ ≤ tFun s := by
  refine ⟨c0Const * ∫ v in (0 : ℝ)..1, v ^ 2 * Real.exp (-s * v ^ 2), ?_, ?_, ?_, ?_⟩
  · have h0 : HasDerivAt
        (fun x : ℝ => c0Const * ∫ v in (0 : ℝ)..1, (1 : ℝ) * Real.exp (-x * v ^ 2))
        (c0Const * ∫ v in (0 : ℝ)..1, (1 : ℝ) * (Real.exp (-s * v ^ 2) * (-(v ^ 2)))) s :=
      (hasDerivAt_lap (fun _ : ℝ => (1 : ℝ)) continuous_const s).const_mul c0Const
    have e : tFun =
        fun x : ℝ => c0Const * ∫ v in (0 : ℝ)..1, (1 : ℝ) * Real.exp (-x * v ^ 2) := by
      funext x
      unfold tFun
      rw [int_congr (fun v => Real.exp (-x * v ^ 2))
        (fun v => (1 : ℝ) * Real.exp (-x * v ^ 2)) (fun v => (one_mul _).symm)]
    have e2 : (∫ v in (0 : ℝ)..1, (1 : ℝ) * (Real.exp (-s * v ^ 2) * (-(v ^ 2)))) =
        -∫ v in (0 : ℝ)..1, v ^ 2 * Real.exp (-s * v ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      refine int_congr _ _ (fun v => ?_)
      ring
    rw [e2, mul_neg, ← e] at h0
    exact h0
  · have h := ibp_t s
    unfold tFun jFun
    rw [← h]
    ring
  · have h1 : (∫ v in (0 : ℝ)..1, Real.exp (-s * v ^ 2)) ≤
        ∫ v in (0 : ℝ)..1, ((1 + v ^ 2)⁻¹ * Real.exp (-s * v ^ 2) +
          v ^ 2 * Real.exp (-s * v ^ 2)) := by
      refine int_mono _ _ (cont_e s) ((cont_we s).add (cont_ve s)) (fun v _ _ => ?_)
      have h2 : 1 ≤ (1 + v ^ 2)⁻¹ + v ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right (w_le v) (sq_nonneg v)
        have h4 := w_mul v
        linarith
      have h5 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-s * v ^ 2)).le
      linarith
    rw [intervalIntegral.integral_add ((cont_we s).intervalIntegrable 0 1)
      ((cont_ve s).intervalIntegrable 0 1)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 c0_pos.le
    rw [kFun_eq]
    unfold tFun
    linarith
  · unfold tFun
    refine mul_le_mul_of_nonneg_left ?_ c0_pos.le
    refine int_mono _ _ (cont_ve s) (cont_e s) (fun v hv0 hv1 => ?_)
    have hv2 : v ^ 2 ≤ 1 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hv2 (Real.exp_pos (-s * v ^ 2)).le
    linarith

private theorem jFun_pos (s : ℝ) : 0 < jFun s := by
  unfold jFun
  exact mul_pos c0_pos (Real.exp_pos _)

private theorem hasDerivAt_jFun (s : ℝ) : HasDerivAt jFun (-jFun s) s := by
  have h0 : HasDerivAt (fun y : ℝ => -y) (-1) s := (hasDerivAt_id' s).neg
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-s) * -1) s := h0.exp
  have h2 : HasDerivAt (fun y : ℝ => c0Const * Real.exp (-y))
      (c0Const * (Real.exp (-s) * -1)) s := h1.const_mul c0Const
  have e : c0Const * (Real.exp (-s) * -1) = -jFun s := by
    unfold jFun
    ring
  exact h2.congr_deriv e

private theorem tFun_le_c0 (s : ℝ) (hs : 0 ≤ s) : tFun s ≤ c0Const := by
  have h : (∫ v in (0 : ℝ)..1, Real.exp (-s * v ^ 2)) ≤ ∫ _v in (0 : ℝ)..1, (1 : ℝ) := by
    refine int_mono _ _ (cont_e s) continuous_const (fun v _ _ => ?_)
    rw [Real.exp_le_one_iff]
    have := mul_nonneg hs (sq_nonneg v)
    linarith
  rw [int_one] at h
  have h2 := mul_le_mul_of_nonneg_left h c0_pos.le
  unfold tFun
  linarith

private theorem tFun_le_jFun (s : ℝ) (hs : s ≤ 0) : tFun s ≤ jFun s := by
  have h : (∫ v in (0 : ℝ)..1, Real.exp (-s * v ^ 2)) ≤
      ∫ _v in (0 : ℝ)..1, Real.exp (-s) := by
    refine int_mono _ _ (cont_e s) continuous_const (fun v hv0 hv1 => ?_)
    apply Real.exp_le_exp.mpr
    have hv2 : v ^ 2 ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_left hv2 (neg_nonneg.mpr hs)
    linarith
  rw [int_one] at h
  unfold tFun jFun
  exact mul_le_mul_of_nonneg_left h c0_pos.le

private theorem kFun_zero : c0Const * kFun 0 = 3 / 2 := by
  have h : (∫ v in (0 : ℝ)..1, (1 + v ^ 2)⁻¹ * Real.exp (-(0 : ℝ) * v ^ 2)) = Real.pi / 4 := by
    rw [int_congr (fun v => (1 + v ^ 2)⁻¹ * Real.exp (-(0 : ℝ) * v ^ 2))
      (fun v => (1 + v ^ 2)⁻¹) (fun v => by simp)]
    rw [integral_inv_one_add_sq, Real.arctan_one, Real.arctan_zero, sub_zero]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [kFun_eq, h]
  calc c0Const * (c0Const * (Real.pi / 4)) = c0Const ^ 2 * Real.pi / 4 := by ring
    _ = 3 / 2 := by
      rw [c0_sq, div_mul_cancel₀ _ hp]
      norm_num

private theorem conservation (s : ℝ) :
    2 * jFun s * kFun s + 2 * s * (tFun s) ^ 2 = 3 := by
  have hd : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ => 2 * (jFun y * kFun y) + 2 * (y * (tFun y * tFun y))) 0 x := by
    intro x
    obtain ⟨τ, h1, h2, -, -⟩ := tFun_facts x
    have a1 : HasDerivAt (fun y : ℝ => jFun y * kFun y)
        (-jFun x * kFun x + jFun x * (kFun x - tFun x)) x :=
      (hasDerivAt_jFun x).mul (hasDerivAt_kFun x)
    have a2 : HasDerivAt (fun y : ℝ => tFun y * tFun y) (-τ * tFun x + tFun x * -τ) x :=
      h1.mul h1
    have a3 : HasDerivAt (fun y : ℝ => y * (tFun y * tFun y))
        (1 * (tFun x * tFun x) + x * (-τ * tFun x + tFun x * -τ)) x :=
      (hasDerivAt_id' x).mul a2
    have a4 : HasDerivAt (fun y : ℝ => 2 * (jFun y * kFun y))
        (2 * (-jFun x * kFun x + jFun x * (kFun x - tFun x))) x := a1.const_mul 2
    have a5 : HasDerivAt (fun y : ℝ => 2 * (y * (tFun y * tFun y)))
        (2 * (1 * (tFun x * tFun x) + x * (-τ * tFun x + tFun x * -τ))) x := a3.const_mul 2
    have a6 : HasDerivAt
        (fun y : ℝ => 2 * (jFun y * kFun y) + 2 * (y * (tFun y * tFun y)))
        (2 * (-jFun x * kFun x + jFun x * (kFun x - tFun x)) +
          2 * (1 * (tFun x * tFun x) + x * (-τ * tFun x + tFun x * -τ))) x := a4.add a5
    exact a6.congr_deriv (by linear_combination (-2 * tFun x) * h2)
  have hdf : Differentiable ℝ
      (fun y : ℝ => 2 * (jFun y * kFun y) + 2 * (y * (tFun y * tFun y))) :=
    fun x => (hd x).differentiableAt
  have h : 2 * (jFun s * kFun s) + 2 * (s * (tFun s * tFun s)) =
      2 * (jFun 0 * kFun 0) + 2 * (0 * (tFun 0 * tFun 0)) :=
    is_const_of_deriv_eq_zero hdf (fun x => (hd x).deriv) s 0
  have hj : jFun 0 = c0Const := by
    unfold jFun
    simp
  have hk := kFun_zero
  rw [hj] at h
  linarith
/-! ### The weight `M` and the primitive `P` -/

private theorem MFun_facts (s : ℝ) : (kFun s) ^ 2 / 3 ≤ MFun s ∧ MFun s ≤ (tFun s) ^ 2 / 3 := by
  have h1 := mul_le_mul_of_nonneg_left (kFun_le_tFun s) (kFun_pos s).le
  have h2 := sq_nonneg (tFun s - kFun s)
  unfold MFun
  constructor <;> linarith

private theorem MFun_pos (s : ℝ) : 0 < MFun s := by
  have h1 := (MFun_facts s).1
  have h2 := pow_pos (kFun_pos s) 2
  linarith

private theorem sqrtM_pos (s : ℝ) : 0 < Real.sqrt (MFun s) := Real.sqrt_pos.mpr (MFun_pos s)

private theorem sqrtM_sq (s : ℝ) : Real.sqrt (MFun s) ^ 2 = MFun s :=
  Real.sq_sqrt (MFun_pos s).le

private theorem sqrtM_le (s : ℝ) : Real.sqrt (MFun s) ≤ tFun s := by
  have ht : 0 < tFun s := lt_of_lt_of_le (kFun_pos s) (kFun_le_tFun s)
  apply le_of_sq_le_sq _ ht.le
  rw [sqrtM_sq]
  have h1 := (MFun_facts s).2
  have h2 := sq_nonneg (tFun s)
  linarith

private theorem cont_sqrtM : Continuous fun s : ℝ => Real.sqrt (MFun s) := by
  have hk : Continuous kFun :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_kFun s).continuousAt
  have ht : Continuous tFun := continuous_iff_continuousAt.mpr fun s => by
    obtain ⟨τ, h, -⟩ := tFun_facts s
    exact h.continuousAt
  have hM : Continuous MFun := by
    have h : Continuous fun s : ℝ => (2 * kFun s * tFun s - (kFun s) ^ 2) / 3 :=
      (((continuous_const.mul hk).mul ht).sub (hk.pow 2)).div_const 3
    exact h
  exact Real.continuous_sqrt.comp hM

private theorem hasDerivAt_PFun (s : ℝ) : HasDerivAt PFun (Real.sqrt (MFun s)) s :=
  intervalIntegral.integral_hasDerivAt_right (cont_sqrtM.intervalIntegrable 0 s)
    (cont_sqrtM.stronglyMeasurableAtFilter _ _) cont_sqrtM.continuousAt

private theorem PFun_zero : PFun 0 = 0 := by
  unfold PFun
  exact intervalIntegral.integral_same

/-! ### Monotonicity on half-lines, in `HasDerivAt` form -/

private theorem mono_right (f f' : ℝ → ℝ) (u : ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x, u ≤ x → 0 ≤ f' x) (s : ℝ) (hs : u ≤ s) : f u ≤ f s := by
  have hm : MonotoneOn f (Set.Ici u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici u)
    · exact fun x _ => (hf x).continuousAt.continuousWithinAt
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf x).deriv]
      exact h x (interior_subset hx)
  exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs

private theorem mono_left (f f' : ℝ → ℝ) (u : ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x, x ≤ u → f' x ≤ 0) (s : ℝ) (hs : s ≤ u) : f u ≤ f s := by
  have hm : AntitoneOn f (Set.Iic u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic u)
    · exact fun x _ => (hf x).continuousAt.continuousWithinAt
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf x).deriv]
      exact h x (interior_subset hx)
  exact hm (Set.mem_Iic.mpr hs) (Set.mem_Iic.mpr le_rfl) hs

private theorem PFun_mono {a b : ℝ} (h : a ≤ b) : PFun a ≤ PFun b :=
  mono_right PFun (fun x => Real.sqrt (MFun x)) a hasDerivAt_PFun
    (fun x _ => (sqrtM_pos x).le) b h

private theorem jFun_anti {a b : ℝ} (h : a ≤ b) : jFun b ≤ jFun a := by
  unfold jFun
  refine mul_le_mul_of_nonneg_left ?_ c0_pos.le
  exact Real.exp_le_exp.mpr (by linarith)

/-! ### Growth of `P` -/

private theorem growth_right (s : ℝ) (hs : 0 ≤ s) : (PFun s) ^ 2 ≤ 16 * (1 + s) := by
  have hb : ∀ x : ℝ, 0 ≤ x → Real.sqrt (MFun x) * Real.sqrt (1 + x) ≤ 2 := by
    intro x hx
    have hx1 : 0 ≤ 1 + x := by linarith
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, sqrtM_sq, Real.sq_sqrt hx1]
    have h1 := (MFun_facts x).2
    have h2 := conservation x
    have h3 := mul_pos (jFun_pos x) (kFun_pos x)
    have ht : 0 < tFun x := lt_of_lt_of_le (kFun_pos x) (kFun_le_tFun x)
    have h4 : (tFun x) ^ 2 ≤ (3 / 2) ^ 2 :=
      pow_le_pow_left₀ ht.le ((tFun_le_c0 x hx).trans c0_le) 2
    have h5 := mul_le_mul_of_nonneg_right h1 hx1
    linarith
  have hm : MonotoneOn (fun x : ℝ => 4 * Real.sqrt (1 + x) - PFun x) (Set.Ici 0) := by
    have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun x : ℝ => 4 * Real.sqrt (1 + x) - PFun x)
        (4 * (1 / (2 * Real.sqrt (1 + x))) - Real.sqrt (MFun x)) x := by
      intro x hx
      have hx1 : (1 + x) ≠ 0 := ne_of_gt (by linarith)
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
      have h2 : HasDerivAt (fun y : ℝ => Real.sqrt (1 + y)) (1 / (2 * Real.sqrt (1 + x))) x :=
        h1.sqrt hx1
      have h3 : HasDerivAt (fun y : ℝ => 4 * Real.sqrt (1 + y))
          (4 * (1 / (2 * Real.sqrt (1 + x)))) x := h2.const_mul 4
      exact h3.sub (hasDerivAt_PFun x)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hd x hx0).deriv]
      have hq : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr (by linarith)
      have h1 : Real.sqrt (MFun x) ≤ 2 / Real.sqrt (1 + x) := (le_div_iff₀ hq).mpr (hb x hx0)
      have h2 : 4 * (1 / (2 * Real.sqrt (1 + x))) = 2 / Real.sqrt (1 + x) :=
        four_half _ hq
      rw [h2]
      linarith
  have h1 : 4 * Real.sqrt (1 + 0) - PFun 0 ≤ 4 * Real.sqrt (1 + s) - PFun s :=
    hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  rw [PFun_zero] at h1
  have h2 := Real.sqrt_nonneg (1 + 0)
  have h3 : PFun s ≤ 4 * Real.sqrt (1 + s) := by linarith
  have h4 : 0 ≤ PFun s := by
    have := PFun_mono hs
    rwa [PFun_zero] at this
  have h5 := pow_le_pow_left₀ h4 h3 2
  rw [mul_pow, Real.sq_sqrt (by linarith)] at h5
  linarith

private theorem growth_left (s : ℝ) (hs : s ≤ 0) : (PFun s) ^ 2 ≤ (jFun s) ^ 2 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => PFun y + jFun y)
      (Real.sqrt (MFun x) + -jFun x) x := fun x => (hasDerivAt_PFun x).add (hasDerivAt_jFun x)
  have h1 : PFun 0 + jFun 0 ≤ PFun s + jFun s :=
    mono_left (fun y : ℝ => PFun y + jFun y) (fun x => Real.sqrt (MFun x) + -jFun x) 0 hd
      (fun x hx => by
        have h2 := (sqrtM_le x).trans (tFun_le_jFun x hx)
        linarith) s hs
  have h2 := jFun_pos 0
  have h3 : PFun s ≤ 0 := by
    have := PFun_mono hs
    rwa [PFun_zero] at this
  rw [PFun_zero] at h1
  have h4 := pow_le_pow_left₀ (neg_nonneg.mpr h3) (by linarith : -PFun s ≤ jFun s) 2
  rwa [neg_sq] at h4

/-! ### The abstract calibration argument -/

private theorem calib (P B N j p N' : ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hP : ∀ x, HasDerivAt P (p x) x) (hp : ∀ x, 0 < p x)
    (hB : ∀ x, HasDerivAt B (N x * p x) x)
    (hj : ∀ x, HasDerivAt j (-j x) x) (hj0 : ∀ x, 0 < j x)
    (hN : ∀ x, HasDerivAt N (N' x) x) (hN' : ∀ x, N' x ≤ 9 / 4 * p x + K * j x)
    (u s : ℝ) :
    B s - B u - N u * (P s - P u) ≤
      5 / 4 * (P s - P u) ^ 2 + 2 * K ^ 2 * (j s - j u) ^ 2 := by
  have hG : ∀ x, HasDerivAt (fun y : ℝ => 9 / 4 * P y - K * j y - N y)
      (9 / 4 * p x - K * -j x - N' x) x := fun x =>
    (((hP x).const_mul (9 / 4)).sub ((hj x).const_mul K)).sub (hN x)
  have hGm : ∀ a b : ℝ, a ≤ b →
      9 / 4 * P a - K * j a - N a ≤ 9 / 4 * P b - K * j b - N b := fun a b hab =>
    mono_right (fun y : ℝ => 9 / 4 * P y - K * j y - N y)
      (fun x => 9 / 4 * p x - K * -j x - N' x) a hG
      (fun x _ => by
        have := hN' x
        linarith) b hab
  have hPm : ∀ a b : ℝ, a ≤ b → P a ≤ P b := fun a b hab =>
    mono_right P p a hP (fun x _ => (hp x).le) b hab
  have hΦ : ∀ x, HasDerivAt
      (fun y : ℝ => 9 / 8 * ((P y - P u) * (P y - P u)) + K * ((j u - j y) * (P y - P u)) -
        (B y - B u - N u * (P y - P u)))
      (p x * (9 / 4 * (P x - P u) + K * (j u - j x) - (N x - N u)) +
        K * j x * (P x - P u)) x := by
    intro x
    have a1 : HasDerivAt (fun y : ℝ => P y - P u) (p x) x := (hP x).sub_const (P u)
    have a2 : HasDerivAt (fun y : ℝ => (P y - P u) * (P y - P u))
        (p x * (P x - P u) + (P x - P u) * p x) x := a1.mul a1
    have a3 : HasDerivAt (fun y : ℝ => j u - j y) (-(-j x)) x := (hj x).const_sub (j u)
    have a4 : HasDerivAt (fun y : ℝ => (j u - j y) * (P y - P u))
        (-(-j x) * (P x - P u) + (j u - j x) * p x) x := a3.mul a1
    have a5 : HasDerivAt (fun y : ℝ => B y - B u) (N x * p x) x := (hB x).sub_const (B u)
    have a6 : HasDerivAt (fun y : ℝ => N u * (P y - P u)) (N u * p x) x := a1.const_mul (N u)
    have a7 : HasDerivAt (fun y : ℝ => B y - B u - N u * (P y - P u))
        (N x * p x - N u * p x) x := a5.sub a6
    have a8 : HasDerivAt (fun y : ℝ => 9 / 8 * ((P y - P u) * (P y - P u)))
        (9 / 8 * (p x * (P x - P u) + (P x - P u) * p x)) x := a2.const_mul (9 / 8)
    have a9 : HasDerivAt (fun y : ℝ => K * ((j u - j y) * (P y - P u)))
        (K * (-(-j x) * (P x - P u) + (j u - j x) * p x)) x := a4.const_mul K
    have a10 : HasDerivAt (fun y : ℝ => 9 / 8 * ((P y - P u) * (P y - P u)) +
        K * ((j u - j y) * (P y - P u)))
        (9 / 8 * (p x * (P x - P u) + (P x - P u) * p x) +
          K * (-(-j x) * (P x - P u) + (j u - j x) * p x)) x := a8.add a9
    have a11 : HasDerivAt
        (fun y : ℝ => 9 / 8 * ((P y - P u) * (P y - P u)) + K * ((j u - j y) * (P y - P u)) -
          (B y - B u - N u * (P y - P u)))
        (9 / 8 * (p x * (P x - P u) + (P x - P u) * p x) +
          K * (-(-j x) * (P x - P u) + (j u - j x) * p x) - (N x * p x - N u * p x)) x :=
      a10.sub a7
    exact a11.congr_deriv (by ring)
  have key : 9 / 8 * ((P u - P u) * (P u - P u)) + K * ((j u - j u) * (P u - P u)) -
        (B u - B u - N u * (P u - P u)) ≤
      9 / 8 * ((P s - P u) * (P s - P u)) + K * ((j u - j s) * (P s - P u)) -
        (B s - B u - N u * (P s - P u)) := by
    rcases le_total u s with hus | hsu
    · refine mono_right _ _ u hΦ (fun x hx => ?_) s hus
      have h1 := hGm u x hx
      have h2 := hPm u x hx
      exact add_nonneg (mul_nonneg (hp x).le (by linarith))
        (mul_nonneg (mul_nonneg hK (hj0 x).le) (by linarith))
    · refine mono_left _ _ u hΦ (fun x hx => ?_) s hsu
      have h1 := hGm x u hx
      have h2 := hPm x u hx
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hp x).le (by linarith))
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK (hj0 x).le) (by linarith))
  apply young (B s - B u - N u * (P s - P u)) (P s - P u) (j s - j u) K
  linarith

/-! ### Curvature bound -/

private theorem hasDerivAt_FFun (s : ℝ) :
    HasDerivAt FFun (2 * kFun s * (kFun s - tFun s) / 3) s := by
  have h1 : HasDerivAt (fun y : ℝ => kFun y * kFun y)
      ((kFun s - tFun s) * kFun s + kFun s * (kFun s - tFun s)) s :=
    (hasDerivAt_kFun s).mul (hasDerivAt_kFun s)
  have h2 : HasDerivAt (fun y : ℝ => kFun y * kFun y / 3)
      (((kFun s - tFun s) * kFun s + kFun s * (kFun s - tFun s)) / 3) s := h1.div_const 3
  have e : FFun = fun y : ℝ => kFun y * kFun y / 3 := by
    funext y
    unfold FFun
    ring
  rw [e]
  exact h2.congr_deriv (by ring)

private def Bder (q s : ℝ) : ℝ := 2 + 2 * kFun s * (kFun s - tFun s) / 3 - 2 * q * jFun s

private theorem hasDerivAt_Bu (q s : ℝ) :
    HasDerivAt (fun r : ℝ => 2 * r + FFun r + 2 * q * jFun r) (Bder q s) s := by
  have h1 : HasDerivAt (fun r : ℝ => 2 * r) (2 * 1) s := (hasDerivAt_id' s).const_mul 2
  have h2 : HasDerivAt (fun r : ℝ => 2 * r + FFun r)
      (2 * 1 + 2 * kFun s * (kFun s - tFun s) / 3) s := h1.add (hasDerivAt_FFun s)
  have h3 : HasDerivAt (fun r : ℝ => 2 * q * jFun r) (2 * q * -jFun s) s :=
    (hasDerivAt_jFun s).const_mul (2 * q)
  have h4 : HasDerivAt (fun r : ℝ => 2 * r + FFun r + 2 * q * jFun r)
      (2 * 1 + 2 * kFun s * (kFun s - tFun s) / 3 + 2 * q * -jFun s) s := h2.add h3
  refine h4.congr_deriv ?_
  unfold Bder
  ring

private theorem j_sq_bound (s : ℝ) (hs : 1000 ≤ s) : jFun s * s ^ 2 ≤ 3 := by
  have h0 : 0 ≤ s := by linarith
  have h1 := Real.quadratic_le_exp_of_nonneg h0
  have h2 : s ^ 2 ≤ 2 * Real.exp s := by linarith
  have h3 : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-s)).le
  have h5 : Real.exp (-s) * s ^ 2 ≤ 2 := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 c0_pos.le
  have h7 := c0_le
  unfold jFun
  linarith

private theorem kFun_anti {a b : ℝ} (h : a ≤ b) : kFun b ≤ kFun a := by
  have hd : ∀ x, HasDerivAt (fun y : ℝ => -kFun y) (-(kFun x - tFun x)) x :=
    fun x => (hasDerivAt_kFun x).neg
  have h1 : -kFun a ≤ -kFun b :=
    mono_right (fun y : ℝ => -kFun y) (fun x => -(kFun x - tFun x)) a hd
      (fun x _ => by
        have := kFun_le_tFun x
        linarith) b h
  linarith

private theorem kFun_le_jFun (s : ℝ) (hs : s ≤ 1000) : kFun s ≤ Real.exp 1000 * jFun s := by
  have hkt := kFun_le_tFun s
  have hj := jFun_pos s
  rcases le_total s 0 with h0 | h0
  · have h1 := tFun_le_jFun s h0
    have h2 : 1 ≤ Real.exp 1000 := Real.one_le_exp (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right h2 hj.le
    linarith
  · have h1 := tFun_le_c0 s h0
    have h2 : 1 ≤ Real.exp 1000 * Real.exp (-s) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 c0_pos.le
    unfold jFun
    linarith

private def Kc : ℝ :=
  4 * Real.exp 1000 + 6 / kFun 1000 + 12 / (kFun 1000 * jFun 1000)

private theorem Kc_pos : 0 < Kc := by
  have h1 := kFun_pos 1000
  have h2 := jFun_pos 1000
  have h3 := Real.exp_pos 1000
  unfold Kc
  positivity

private theorem curvature (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 3 / 2) (s : ℝ) :
    ∃ N' : ℝ, HasDerivAt (fun r : ℝ => Bder q r / Real.sqrt (MFun r)) N' s ∧
      N' ≤ 9 / 4 * Real.sqrt (MFun s) + Kc * jFun s := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := tFun_facts s
  have hk := hasDerivAt_kFun s
  have b1 : HasDerivAt (fun r : ℝ => kFun r - tFun r) (kFun s - tFun s - -τ) s := hk.sub h1
  have b2 : HasDerivAt (fun r : ℝ => 2 * kFun r) (2 * (kFun s - tFun s)) s := hk.const_mul 2
  have b3 : HasDerivAt (fun r : ℝ => 2 * kFun r * (kFun r - tFun r))
      (2 * (kFun s - tFun s) * (kFun s - tFun s) + 2 * kFun s * (kFun s - tFun s - -τ)) s :=
    b2.mul b1
  have b4 : HasDerivAt (fun r : ℝ => 2 * kFun r * (kFun r - tFun r) / 3)
      ((2 * (kFun s - tFun s) * (kFun s - tFun s) + 2 * kFun s * (kFun s - tFun s - -τ)) / 3) s :=
    b3.div_const 3
  have b5 : HasDerivAt (fun r : ℝ => 2 + 2 * kFun r * (kFun r - tFun r) / 3)
      ((2 * (kFun s - tFun s) * (kFun s - tFun s) + 2 * kFun s * (kFun s - tFun s - -τ)) / 3) s :=
    b4.const_add 2
  have b6 : HasDerivAt (fun r : ℝ => 2 * q * jFun r) (2 * q * -jFun s) s :=
    (hasDerivAt_jFun s).const_mul (2 * q)
  have b7 : HasDerivAt (fun r : ℝ => 2 + 2 * kFun r * (kFun r - tFun r) / 3 - 2 * q * jFun r)
      ((2 * (kFun s - tFun s) * (kFun s - tFun s) + 2 * kFun s * (kFun s - tFun s - -τ)) / 3 -
        2 * q * -jFun s) s := b5.sub b6
  have hB : HasDerivAt (Bder q)
      (2 * ((kFun s - tFun s) ^ 2 + kFun s * (kFun s - tFun s + τ)) / 3 + 2 * q * jFun s) s := by
    have e : Bder q = fun r : ℝ => 2 + 2 * kFun r * (kFun r - tFun r) / 3 - 2 * q * jFun r := by
      funext r
      rfl
    rw [e]
    exact b7.congr_deriv (by ring)
  have c1 : HasDerivAt (fun r : ℝ => 2 * kFun r * tFun r)
      (2 * (kFun s - tFun s) * tFun s + 2 * kFun s * -τ) s := b2.mul h1
  have c2 : HasDerivAt (fun r : ℝ => kFun r * kFun r)
      ((kFun s - tFun s) * kFun s + kFun s * (kFun s - tFun s)) s := hk.mul hk
  have c3 : HasDerivAt (fun r : ℝ => 2 * kFun r * tFun r - kFun r * kFun r)
      (2 * (kFun s - tFun s) * tFun s + 2 * kFun s * -τ -
        ((kFun s - tFun s) * kFun s + kFun s * (kFun s - tFun s))) s := c1.sub c2
  have c4 : HasDerivAt (fun r : ℝ => (2 * kFun r * tFun r - kFun r * kFun r) / 3)
      ((2 * (kFun s - tFun s) * tFun s + 2 * kFun s * -τ -
        ((kFun s - tFun s) * kFun s + kFun s * (kFun s - tFun s))) / 3) s := c3.div_const 3
  have hM : HasDerivAt MFun (-(2 / 3) * ((kFun s - tFun s) ^ 2 + kFun s * τ)) s := by
    have e : MFun = fun r : ℝ => (2 * kFun r * tFun r - kFun r * kFun r) / 3 := by
      funext r
      unfold MFun
      ring
    rw [e]
    exact c4.congr_deriv (by ring)
  have hr := sqrtM_pos s
  have hS : HasDerivAt (fun r : ℝ => Real.sqrt (MFun r))
      (-(2 / 3) * ((kFun s - tFun s) ^ 2 + kFun s * τ) / (2 * Real.sqrt (MFun s))) s :=
    hM.sqrt (MFun_pos s).ne'
  refine ⟨_, hB.fun_div hS hr.ne', ?_⟩
  refine alg_quot _ _ _ _ _ _ (MFun s) hr (sqrtM_sq s) ?_
  have hkp := kFun_pos s
  have hkt := kFun_le_tFun s
  have hj := jFun_pos s
  have hr3 : 0 < Real.sqrt (MFun s) ^ 3 := pow_pos hr 3
  have hMp := MFun_pos s
  rcases le_total 1000 s with hs | hs
  · have h := alg_large s (jFun s) (kFun s) (tFun s) τ q hs hj (j_sq_bound s hs) hkp hkt h3 h2
      (conservation s) hq0 hq
    have h5 : 0 ≤ Kc * jFun s * Real.sqrt (MFun s) ^ 3 :=
      mul_nonneg (mul_nonneg Kc_pos.le hj.le) hr3.le
    unfold Bder
    unfold MFun at h5 ⊢
    linarith
  · have h := alg_small (jFun s) (kFun s) (tFun s) τ q (Real.sqrt (MFun s)) (kFun 1000)
      (jFun 1000) (Real.exp 1000) (kFun_pos 1000) (jFun_pos 1000) (kFun_anti hs) (jFun_anti hs)
      (kFun_le_jFun s hs) hkt (tFun_le_two_kFun s) h3 h4 hq0 hq hr (sqrtM_sq s)
    have h5 : 0 ≤ 9 / 4 * MFun s ^ 2 := by positivity
    have h6 : (2 * ((kFun s - tFun s) ^ 2 + kFun s * (kFun s - tFun s + τ)) / 3 +
          2 * q * jFun s) * MFun s -
        Bder q s * (-(2 / 3) * ((kFun s - tFun s) ^ 2 + kFun s * τ)) / 2 ≤
        Kc * jFun s * Real.sqrt (MFun s) ^ 3 := h
    linarith

private theorem calibration_final (u s : ℝ) (hu : 0 ≤ u) :
    (2 * s + FFun s + 2 * kFun u * jFun s) - (2 * u + FFun u + 2 * kFun u * jFun u) -
      (Bder (kFun u) u / Real.sqrt (MFun u)) * (PFun s - PFun u) ≤
      5 / 4 * (PFun s - PFun u) ^ 2 + 2 * Kc ^ 2 * (jFun s - jFun u) ^ 2 := by
  have hq0 := (kFun_pos u).le
  have hq : kFun u ≤ 3 / 2 := ((kFun_le_tFun u).trans (tFun_le_c0 u hu)).trans c0_le
  choose N' hN hN' using curvature (kFun u) hq0 hq
  exact calib PFun (fun r : ℝ => 2 * r + FFun r + 2 * kFun u * jFun r)
    (fun r : ℝ => Bder (kFun u) r / Real.sqrt (MFun r)) jFun
    (fun r : ℝ => Real.sqrt (MFun r)) N' Kc Kc_pos.le hasDerivAt_PFun sqrtM_pos
    (fun x => (hasDerivAt_Bu (kFun u) x).congr_deriv
      (div_mul_cancel₀ _ (sqrtM_pos x).ne').symm)
    hasDerivAt_jFun jFun_pos hN hN' u s

/-- **Section 9 exact scalar identities and calibration remainder bound (`eq:calibration`, `eq:scalarcost`):**
1. `k'(s) = k(s) - t(s)`, `2 s t'(s) = j(s) - t(s)`, `2 j(s) k(s) + 2 s t(s)² = 3`, `F(s) - F'(s) = M(s) > 0`;
2. `P'(s) = √(M(s)) > 0`, `P(s)² ≤ C (1 + max s 0 + j(s)²)`, and asymptotic lower bound for `M(s)`;
3. For `B_u(s) = 2 s + F(s) + 2 k(u) j(s)` and `u ≥ 0`,
   `B_u(s) - B_u(u) - (B_u'(u) / P'(u)) * (P(s) - P(u)) ≤ (5/4) (P(s) - P(u))² + C (j(s) - j(u))²`. -/
theorem section_9_scalar_identities :
    ∃ C : ℝ, 0 < C ∧
      (∀ s : ℝ, deriv kFun s = kFun s - tFun s ∧
        2 * s * deriv tFun s = jFun s - tFun s ∧
        2 * jFun s * kFun s + 2 * s * (tFun s) ^ 2 = 3 ∧
        FFun s - deriv FFun s = MFun s ∧
        0 < MFun s ∧
        deriv PFun s = Real.sqrt (MFun s) ∧
        (PFun s) ^ 2 ≤ C * (1 + max s 0 + (jFun s) ^ 2)) ∧
      (∀ u s : ℝ, 0 ≤ u →
        let Bu := fun r => 2 * r + FFun r + 2 * kFun u * jFun r
        Bu s - Bu u - (deriv Bu u / deriv PFun u) * (PFun s - PFun u) ≤
          (5 / 4) * (PFun s - PFun u) ^ 2 + C * (jFun s - jFun u) ^ 2) := by
  have hK : 0 ≤ 2 * Kc ^ 2 := by positivity
  refine ⟨16 + 2 * Kc ^ 2, by linarith, fun s => ⟨(hasDerivAt_kFun s).deriv, ?_, conservation s,
    ?_, MFun_pos s, (hasDerivAt_PFun s).deriv, ?_⟩, ?_⟩
  · obtain ⟨τ, h1, h2, -, -⟩ := tFun_facts s
    rw [h1.deriv]
    linarith
  · rw [(hasDerivAt_FFun s).deriv]
    unfold FFun MFun
    ring
  · have hj2 := sq_nonneg (jFun s)
    rcases le_total 0 s with hs | hs
    · rw [max_eq_left hs]
      have h1 := growth_right s hs
      have h2 := mul_nonneg hK (by linarith : 0 ≤ 1 + s + jFun s ^ 2)
      linarith
    · rw [max_eq_right hs]
      have h1 := growth_left s hs
      have h2 := mul_nonneg hK (by linarith : 0 ≤ 1 + 0 + jFun s ^ 2)
      linarith
  · intro u s hu
    have h := calibration_final u s hu
    have hd : deriv (fun r : ℝ => 2 * r + FFun r + 2 * kFun u * jFun r) u = Bder (kFun u) u :=
      (hasDerivAt_Bu (kFun u) u).deriv
    have hp : deriv PFun u = Real.sqrt (MFun u) := (hasDerivAt_PFun u).deriv
    have h2 := sq_nonneg (jFun s - jFun u)
    show (2 * s + FFun s + 2 * kFun u * jFun s) - (2 * u + FFun u + 2 * kFun u * jFun u) -
      (deriv (fun r : ℝ => 2 * r + FFun r + 2 * kFun u * jFun r) u / deriv PFun u) *
        (PFun s - PFun u) ≤
      (5 / 4) * (PFun s - PFun u) ^ 2 + (16 + 2 * Kc ^ 2) * (jFun s - jFun u) ^ 2
    rw [hd, hp]
    linarith

end EntropyNearCube.Proofs
