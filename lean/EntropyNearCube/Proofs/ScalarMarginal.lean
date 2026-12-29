-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Defs
public import EntropyNearCube.Proofs.Common
public import EntropyNearCube.External.Brunn.PDEFoundation.FunctionalInequalities.PrekopaLeindler.Induction

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace EntropyNearCube.Proofs

/-- A 1D centered variance-one log-concave density `p : ℝ → ℝ`. -/
structure ScalarLogConcave (p : ℝ → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ p z
  integrable : Integrable p volume
  mass : (∫ z : ℝ, p z) = 1
  logConcave : ∀ x y t : ℝ, 0 < t → t < 1 →
    p x ^ (1 - t) * p y ^ t ≤ p ((1 - t) * x + t * y)
  mean_zero : (∫ z : ℝ, z * p z) = 0
  var_one : (∫ z : ℝ, z ^ 2 * p z) = 1

/-! ### Part 1: 1D Log-Concave Boundedness, Superlevel Compactness, Exponential Tails, Moments -/

private lemma scalarLogConcave_bounded {p : ℝ → ℝ} (hp : ScalarLogConcave p) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℝ, p z ≤ M := by
  have hpos_set : 0 < volume {z : ℝ | 0 < p z} := by
    by_contra h
    have h0 : volume {z : ℝ | 0 < p z} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
    have hae : p =ᵐ[volume] 0 := by
      filter_upwards [ae_iff.mpr (show volume {z : ℝ | ¬ p z = 0} = 0 by
        exact measure_mono_null (fun z hz => lt_of_le_of_ne (hp.nonneg z) (Ne.symm hz)) h0)] with z hz
      exact hz
    have hint0 : (∫ z : ℝ, p z) = 0 := by rw [integral_congr_ae hae]; simp
    linarith [hp.mass]
  have hunion : {z : ℝ | 0 < p z} = ⋃ k : ℕ, {z : ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ p z} := by
    ext z; simp only [mem_setOf_eq, mem_iUnion]
    exact ⟨fun hz => by rcases exists_nat_one_div_lt hz with ⟨k, hk⟩; exact ⟨k, hk.le⟩,
      fun ⟨k, hk⟩ => lt_of_lt_of_le (by positivity) hk⟩
  have hex_k : ∃ k : ℕ, 0 < volume {z : ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ p z} := by
    by_contra h; push Not at h
    have h0 : volume {z : ℝ | 0 < p z} = 0 := by
      rw [hunion]; exact measure_iUnion_null fun k => nonpos_iff_eq_zero.mp (h k)
    exact hpos_set.ne' h0
  rcases hex_k with ⟨k, hk_pos⟩
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let p' := hp.integrable.aestronglyMeasurable.mk p
  have hp'_meas : Measurable p' := hp.integrable.aestronglyMeasurable.measurable_mk
  have hp'_ae : p =ᵐ[volume] p' := hp.integrable.aestronglyMeasurable.ae_eq_mk
  let S : Set ℝ := {z : ℝ | δ ≤ p' z}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const hp'_meas
  have hS_ae : (S : Set ℝ) =ᵐ[volume] {z : ℝ | δ ≤ p z} := by
    filter_upwards [hp'_ae] with z hz
    exact show (δ ≤ p' z) ↔ (δ ≤ p z) by rw [hz]
  have hS_pos : 0 < volume S := by rwa [measure_congr hS_ae]
  have hS_fin : volume S ≠ ⊤ := by
    have hle : ENNReal.ofReal δ * volume S ≤ ∫⁻ z : ℝ, ENNReal.ofReal (p z) := by
      calc ENNReal.ofReal δ * volume S
          = ∫⁻ _ in S, ENNReal.ofReal δ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ z in S, ENNReal.ofReal (p z) := by
            refine setLIntegral_mono_ae' hS_meas ?_
            filter_upwards [hp'_ae] with z hz hzS
            exact ENNReal.ofReal_le_ofReal (hz ▸ hzS)
        _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (p z) := setLIntegral_le_lintegral S _
    have hlint : (∫⁻ z : ℝ, ENNReal.ofReal (p z)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hp.integrable (ae_of_all _ hp.nonneg),
        hp.mass, ENNReal.ofReal_one]
    rw [hlint] at hle
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ_pos).ne'] at hle
    exact ENNReal.top_ne_one (top_unique hle).symm
  have hvol_pos : 0 < (volume S).toReal := ENNReal.toReal_pos hS_pos.ne' hS_fin
  let M : ℝ := (2 / (Real.sqrt δ * (volume S).toReal)) ^ 2
  refine ⟨M, by positivity, fun y => ?_⟩
  let g : ℝ → ℝ := fun z => p ((1 / 2) * z + (1 / 2) * y)
  have hg_int : Integrable g volume :=
    (hp.integrable.comp_add_right ((1 / 2) * y)).comp_mul_left' (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hg_val : (∫ z : ℝ, g z) = 2 := by
    have h1 := Measure.integral_comp_mul_left (fun z => p (z + (1 / 2) * y)) (1 / 2 : ℝ)
    rw [abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), smul_eq_mul,
      integral_add_right_eq_self p ((1 / 2) * y), hp.mass] at h1
    norm_num at h1; exact h1
  have hlower : Real.sqrt δ * Real.sqrt (p y) * (volume S).toReal ≤ ∫ z : ℝ, g z := by
    have hmono : (∫ _ in S, Real.sqrt δ * Real.sqrt (p y)) ≤ ∫ z in S, g z := by
      refine setIntegral_mono_on_ae (integrableOn_const (hs := hS_fin)) hg_int.integrableOn hS_meas ?_
      filter_upwards [hp'_ae] with z hz hzS
      have hlc := hp.logConcave z y (1 / 2) (by norm_num) (by norm_num)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hlc
      exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hz ▸ hzS)) (Real.sqrt_nonneg _)).trans hlc
    have hle := setIntegral_le_integral (s := S) hg_int (ae_of_all _ fun z => hp.nonneg _)
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono
    linarith
  rw [hg_val] at hlower
  have hrt : Real.sqrt (p y) ≤ 2 / (Real.sqrt δ * (volume S).toReal) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg (p y)) hrt
  rw [Real.mul_self_sqrt (hp.nonneg y), ← sq] at hsq
  exact hsq

private lemma scalarLogConcave_sup_props {p : ℝ → ℝ} (hp : ScalarLogConcave p) :
    0 < densitySup p ∧ ∀ z : ℝ, p z ≤ densitySup p := by
  rcases scalarLogConcave_bounded hp with ⟨M, _, hM⟩
  have hbdd : BddAbove (Set.range p) := ⟨M, by rintro _ ⟨z, rfl⟩; exact hM z⟩
  have hle : ∀ z : ℝ, p z ≤ densitySup p := fun z => le_csSup hbdd ⟨z, rfl⟩
  have hpos : 0 < densitySup p := by
    by_contra h
    have h0 : densitySup p ≤ 0 := not_lt.mp h
    have hp0 : ∀ z, p z = 0 := fun z => le_antisymm ((hle z).trans h0) (hp.nonneg z)
    have hint : (∫ z : ℝ, p z) = 0 := by simp [hp0]
    linarith [hp.mass]
  exact ⟨hpos, hle⟩

private lemma scalarLogConcave_superlevel_bounded {p : ℝ → ℝ} (hp : ScalarLogConcave p)
    {t : ℝ} (ht : 0 < t) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℝ, t ≤ p z → |z| ≤ R := by
  by_cases hne : ∃ z₀ : ℝ, t ≤ p z₀
  · rcases hne with ⟨z₀, hz₀⟩
    have hconv : ∀ {a b : ℝ}, t ≤ p a → t ≤ p b → ∀ z ∈ Icc a b, t ≤ p z := by
      intro a b ha hb z hz
      rcases eq_or_lt_of_le hz.1 with rfl | hza
      · exact ha
      · rcases eq_or_lt_of_le hz.2 with rfl | hzb
        · exact hb
        · let s : ℝ := (z - a) / (b - a)
          have hba : 0 < b - a := by linarith
          have hs0 : 0 < s := div_pos (by linarith) hba
          have hs1 : s < 1 := (div_lt_one hba).mpr (by linarith)
          have hcomb : (1 - s) * a + s * b = z := by dsimp only [s]; field_simp [hba.ne']; ring
          have hlc := hp.logConcave a b s hs0 hs1
          rw [hcomb] at hlc
          have h1 : t ^ (1 - s) ≤ p a ^ (1 - s) := Real.rpow_le_rpow ht.le ha (sub_nonneg.mpr hs1.le)
          have h2 : t ^ s ≤ p b ^ s := Real.rpow_le_rpow ht.le hb hs0.le
          have hmul : t ^ (1 - s) * t ^ s ≤ p a ^ (1 - s) * p b ^ s :=
            mul_le_mul h1 h2 (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (hp.nonneg a) _)
          rw [← Real.rpow_add ht, sub_add_cancel, Real.rpow_one] at hmul
          exact hmul.trans hlc
    have hdiff : ∀ z : ℝ, t ≤ p z → |z - z₀| ≤ 1 / t := by
      intro z hz
      have hsub : Icc (min z z₀) (max z z₀) ⊆ {w : ℝ | t ≤ p w} := by
        intro w hw
        rcases le_total z z₀ with h | h
        · rw [min_eq_left h, max_eq_right h] at hw; exact hconv hz hz₀ w hw
        · rw [min_eq_right h, max_eq_left h] at hw; exact hconv hz₀ hz w hw
      have hle : ENNReal.ofReal t * volume (Icc (min z z₀) (max z z₀)) ≤
          ∫⁻ w : ℝ, ENNReal.ofReal (p w) := by
        calc ENNReal.ofReal t * volume (Icc (min z z₀) (max z z₀))
            = ∫⁻ _ in Icc (min z z₀) (max z z₀), ENNReal.ofReal t := by rw [setLIntegral_const]
          _ ≤ ∫⁻ w in Icc (min z z₀) (max z z₀), ENNReal.ofReal (p w) :=
              setLIntegral_mono' measurableSet_Icc fun w hw => ENNReal.ofReal_le_ofReal (hsub hw)
          _ ≤ ∫⁻ w : ℝ, ENNReal.ofReal (p w) := setLIntegral_le_lintegral _ _
      have hlint : (∫⁻ w : ℝ, ENNReal.ofReal (p w)) = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hp.integrable (ae_of_all _ hp.nonneg),
          hp.mass, ENNReal.ofReal_one]
      rw [hlint, Real.volume_Icc, ← ENNReal.ofReal_mul ht.le] at hle
      have hreal : t * (max z z₀ - min z z₀) ≤ 1 := by
        have := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hle)
        exact this
      have habs : max z z₀ - min z z₀ = |z - z₀| := by
        rcases le_total z z₀ with h | h
        · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      rw [habs] at hreal
      rw [le_div_iff₀ ht]; linarith
    refine ⟨|z₀| + 1 / t + 1, by positivity, fun z hz => ?_⟩
    have h1 := hdiff z hz
    have htri : |z| ≤ |z - z₀| + |z₀| := by
      have := abs_add_le (z - z₀) z₀; simpa using this
    linarith
  · push Not at hne
    exact ⟨1, zero_lt_one, fun z hz => absurd hz (not_le.mpr (hne z))⟩

private lemma scalarLogConcave_exp_tail {p : ℝ → ℝ} (hp : ScalarLogConcave p) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ z : ℝ, p z ≤ A * Real.exp (-c * |z|) := by
  obtain ⟨hH_pos, hH_le⟩ := scalarLogConcave_sup_props hp
  set H := densitySup p
  have hex : ∃ z₀ : ℝ, H / 2 < p z₀ := by
    rcases exists_lt_of_lt_csSup (Set.range_nonempty p) (show H / 2 < H by linarith) with ⟨y, ⟨z₀, rfl⟩, hy⟩
    exact ⟨z₀, hy⟩
  rcases hex with ⟨z₀, hz₀⟩
  have hpz0 : 0 < p z₀ := by linarith
  rcases scalarLogConcave_superlevel_bounded hp (show 0 < p z₀ / Real.exp 1 by positivity) with
    ⟨R, hR_pos, hR⟩
  let K : ℝ := R + |z₀| + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨H * Real.exp 1, 1 / K, by positivity, by positivity, fun z => ?_⟩
  rcases (hp.nonneg z).eq_or_lt with hz0 | hzp
  · rw [← hz0]; positivity
  · by_cases hle : p z ≤ p z₀
    · let t : ℝ := Real.log (p z₀) - Real.log (p z)
      have ht_nn : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hzp hle)
      let r : ℝ := 1 / (1 + t)
      have hr0 : 0 < r := by positivity
      have hr1 : r ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hw_bound : |r * z + (1 - r) * z₀| ≤ R := by
        apply hR
        rcases hr1.eq_or_lt with hr_eq | hr_lt
        · have ht0 : t = 0 := by
            have : (1 : ℝ) / (1 + t) = 1 := hr_eq
            have : 1 + t = 1 := by field_simp [show (1 + t) ≠ 0 by linarith] at this; linarith
            linarith
          have hp_eq : p z = p z₀ := by
            have : Real.log (p z) = Real.log (p z₀) := by dsimp only [t] at ht0; linarith
            exact (Real.log_injOn_pos hzp hpz0) this
          rw [hr_eq]; simp only [one_mul, sub_self, zero_mul, add_zero, hp_eq]
          exact div_le_self hpz0.le (Real.one_le_exp zero_le_one)
        · have hlc := hp.logConcave z₀ z r hr0 hr_lt
          have harg : (1 - r) * z₀ + r * z = r * z + (1 - r) * z₀ := by ring
          rw [harg] at hlc
          have hpow : p z₀ ^ (1 - r) * p z ^ r = p z₀ * Real.exp (-(r * t)) := by
            rw [Real.rpow_def_of_pos hpz0, Real.rpow_def_of_pos hzp, ← Real.exp_add]
            have hrew : Real.log (p z₀) * (1 - r) + Real.log (p z) * r =
                Real.log (p z₀) + -(r * t) := by dsimp only [t]; ring
            rw [hrew, Real.exp_add, Real.exp_log hpz0]
          rw [hpow] at hlc
          have hrt : r * t ≤ 1 := by
            dsimp only [r]; rw [one_div, inv_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
          have hexp : Real.exp (-1) ≤ Real.exp (-(r * t)) := Real.exp_le_exp.mpr (by linarith)
          have hdiv : p z₀ / Real.exp 1 = p z₀ * Real.exp (-1) := by rw [Real.exp_neg, div_eq_mul_inv]
          rw [hdiv]
          exact (mul_le_mul_of_nonneg_left hexp hpz0.le).trans hlc
      have hz_le : |z| ≤ K * (1 + t) := by
        have htri : |r * z| ≤ |r * z + (1 - r) * z₀| + |(1 - r) * z₀| := by
          have := abs_add_le (r * z + (1 - r) * z₀) (-((1 - r) * z₀))
          simpa [abs_neg] using this
        rw [abs_mul, abs_of_pos hr0, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr1)] at htri
        have h1 : r * |z| ≤ R + |z₀| := by nlinarith [abs_nonneg z₀]
        have h2 : r * |z| ≤ K := by dsimp only [K]; linarith
        dsimp only [r] at h2
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (by linarith)] at h2
        linarith
      have ht_ge : |z| / K - 1 ≤ t := by
        have := (div_le_iff₀ hK_pos).mpr (by linarith : |z| ≤ (1 + t) * K)
        linarith
      have hlog : Real.log (p z) ≤ Real.log (p z₀) + 1 - |z| / K := by dsimp only [t] at ht_ge; linarith
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log hzp, show Real.log (p z₀) + 1 - |z| / K = Real.log (p z₀) + (1 + -(1 / K * |z|)) by ring,
        Real.exp_add, Real.exp_log hpz0, Real.exp_add] at hexp
      have hneg : -(1 / K) * |z| = -(1 / K * |z|) := by ring
      rw [hneg, mul_assoc]
      exact hexp.trans (mul_le_mul_of_nonneg_right (hH_le z₀) (by positivity))
    · have hz_ge : p z₀ / Real.exp 1 ≤ p z :=
        (div_le_self hpz0.le (Real.one_le_exp zero_le_one)).trans (le_of_not_ge hle)
      have hzR : |z| ≤ R := hR z hz_ge
      have h1 : 1 - (1 / K) * |z| ≥ 0 := by
        have : (1 / K) * |z| ≤ 1 := by
          rw [one_div, inv_mul_eq_div, div_le_one hK_pos]; dsimp only [K]; linarith [abs_nonneg z₀]
        linarith
      have hexp : 1 ≤ Real.exp 1 * Real.exp (-(1 / K) * |z|) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      calc p z ≤ H := hH_le z
        _ = H * 1 := (mul_one H).symm
        _ ≤ H * (Real.exp 1 * Real.exp (-(1 / K) * |z|)) := mul_le_mul_of_nonneg_left hexp hH_pos.le
        _ = H * Real.exp 1 * Real.exp (-(1 / K) * |z|) := by ring

private lemma integrable_abs_pow_mul_exp_neg_abs {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun z : ℝ => |z| ^ k * Real.exp (-c * |z|)) volume := by
  have h1 : Integrable (fun z : ℝ => Real.exp (-(c / 2) * |z|)) volume := by
    have hpos : IntegrableOn (fun z : ℝ => Real.exp (-(c / 2) * z)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hioi : IntegrableOn (fun z : ℝ => Real.exp (-(c / 2) * |z|)) (Ioi 0) volume :=
      hpos.congr_fun (fun z hz => by rw [abs_of_pos (mem_Ioi.mp hz)]) measurableSet_Ioi
    have hiio : IntegrableOn (fun z : ℝ => Real.exp (-(c / 2) * |z|)) (Iio 0) volume := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi 0) (f := fun z : ℝ => Real.exp (-(c / 2) * |z|))
      have hpre : (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext z; simp
      rw [hpre] at hmp
      exact (hmp.mpr hioi).congr_fun (fun z _ => by simp [Function.comp_apply, abs_neg]) measurableSet_Iio
    have hiic : IntegrableOn (fun z : ℝ => Real.exp (-(c / 2) * |z|)) (Iic 0) volume := by
      rw [show Iic (0 : ℝ) = Iio 0 ∪ {0} by ext z; simp [le_iff_lt_or_eq]]
      exact hiio.union (integrableOn_singleton (hx := by simp))
    have hunion := hiic.union hioi
    rwa [Iic_union_Ioi, integrableOn_univ] at hunion
  let C : ℝ := (Nat.factorial k : ℝ) / (c / 2) ^ k
  refine (h1.const_mul C).mono'
    (((continuous_abs.pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg z) k) (Real.exp_nonneg _))]
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (c / 2) * |z|) (k + 1)
  have hterm : ((c / 2) * |z|) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp ((c / 2) * |z|) :=
    (Finset.single_le_sum (f := fun i => ((c / 2) * |z|) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum
  have hpoly : |z| ^ k * Real.exp (-(c / 2) * |z|) ≤ C := by
    rw [show -(c / 2) * |z| = -((c / 2) * |z|) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hpow_pos : (0 : ℝ) < (c / 2) ^ k := by positivity
    rw [mul_pow, div_le_iff₀ hfac_pos] at hterm
    dsimp only [C]
    rw [div_mul_eq_mul_div, le_div_iff₀ hpow_pos]
    linarith
  have hexp : Real.exp (-c * |z|) = Real.exp (-(c / 2) * |z|) * Real.exp (-(c / 2) * |z|) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)

private lemma scalarLogConcave_integrable_pow {p : ℝ → ℝ} (hp : ScalarLogConcave p) (k : ℕ) :
    Integrable (fun z : ℝ => |z| ^ k * p z) volume := by
  rcases scalarLogConcave_exp_tail hp with ⟨A, c, hA, hc, htail⟩
  refine ((integrable_abs_pow_mul_exp_neg_abs hc k).const_mul A).mono'
    (((continuous_abs.pow k).aestronglyMeasurable).mul hp.integrable.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg z) k) (hp.nonneg z))]
  have := mul_le_mul_of_nonneg_left (htail z) (pow_nonneg (abs_nonneg z) k)
  linarith

private lemma scalarLogConcave_integrable_zpow {p : ℝ → ℝ} (hp : ScalarLogConcave p) (k : ℕ) :
    Integrable (fun z : ℝ => z ^ k * p z) volume := by
  refine (scalarLogConcave_integrable_pow hp k).mono'
    (((continuous_pow k).aestronglyMeasurable).mul hp.integrable.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hp.nonneg z)]

/-! ### Part 2: Marginals of `IsotropicLogConcave` and `EvenIsotropicLogConcave` -/

private def succAboveSubtypeEquiv {m : ℕ} (i : Fin (m + 1)) :
    Fin m ≃ {j : Fin (m + 1) // j ≠ i} :=
  Equiv.ofBijective (fun j : Fin m => ⟨i.succAbove j, i.succAbove_ne j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => i.succAbove_right_injective (congrArg Subtype.val h),
        by simp [Fintype.card_fin, Fintype.card_subtype_compl]⟩)

private lemma marginalDensity_eq_piFinSuccAbove {m : ℕ} (f : Vec (m + 1) → ℝ) (i : Fin (m + 1))
    (t : ℝ) :
    marginalDensity f i t =
      ∫ w : Vec m, f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm (t, w)) := by
  unfold marginalDensity
  let σ : Fin m ≃ {j : Fin (m + 1) // j ≠ i} := succAboveSubtypeEquiv i
  let e : ({j : Fin (m + 1) // j ≠ i} → ℝ) ≃ᵐ Vec m :=
    (MeasurableEquiv.piCongrLeft (fun _ : {j : Fin (m + 1) // j ≠ i} => ℝ) σ).symm
  have hmp : MeasurePreserving e volume volume :=
    (measurePreserving_piCongrLeft (fun _ : {j : Fin (m + 1) // j ≠ i} => (volume : Measure ℝ)) σ).symm
  have hcomp : ∀ y : {j : Fin (m + 1) // j ≠ i} → ℝ,
      insertCoord i t y =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm (t, e y) := by
    intro y
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [insertCoord, ↓reduceDIte, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
    · obtain ⟨k, hk⟩ := σ.surjective ⟨j, hj⟩
      have hjk : i.succAbove k = j := congrArg Subtype.val hk
      rw [← hjk]
      simp only [insertCoord, i.succAbove_ne k, ↓reduceDIte,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_succAbove]
      have hek : e y k = y (σ k) := by
        change (Equiv.piCongrLeft (fun _ : {j : Fin (m + 1) // j ≠ i} => ℝ) σ).symm y k = y (σ k)
        rfl
      rw [hek]
      exact congrArg y (by ext; simp [σ, succAboveSubtypeEquiv])
  simp_rw [hcomp]
  exact hmp.integral_comp' (fun w : Vec m => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm (t, w)))

/-- A nonnegative log-concave function on `Vec m` equals a measurable function (its indicator on the
open interior of its positive set) almost everywhere. -/
private lemma logConcave_ae_eq_indicator_interior {m : ℕ} {g : Vec m → ℝ}
    (hnn : ∀ w, 0 ≤ g w)
    (hlc : ∀ w₁ w₂ : Vec m, ∀ s : ℝ, 0 < s → s < 1 →
      g w₁ ^ (1 - s) * g w₂ ^ s ≤ g ((1 - s) • w₁ + s • w₂)) :
    let U := interior {w : Vec m | 0 < g w}
    Measurable (U.indicator g) ∧ (U.indicator g) =ᵐ[volume] g := by
  intro U
  have hconv : Convex ℝ {w : Vec m | 0 < g w} := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hw₂
    · rcases hb.eq_or_lt with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hw₁
      · have hb_lt : b < 1 := by linarith
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hw₁ _) (Real.rpow_pos_of_pos hw₂ _))
          (hlc w₁ w₂ b hb' hb_lt)
  have hconc : ConcaveOn ℝ {w : Vec m | 0 < g w} (fun w => Real.log (g w)) := by
    refine ⟨hconv, fun w₁ hw₁ w₂ hw₂ a b ha hb hab => ?_⟩
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    · rcases hb.eq_or_lt with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1; simp
      · have hb_lt : b < 1 := by linarith
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        have hpos : 0 < g w₁ ^ (1 - b) * g w₂ ^ b :=
          mul_pos (Real.rpow_pos_of_pos hw₁ _) (Real.rpow_pos_of_pos hw₂ _)
        have hle := Real.log_le_log hpos (hlc w₁ w₂ b hb' hb_lt)
        rw [Real.log_mul (Real.rpow_pos_of_pos hw₁ _).ne' (Real.rpow_pos_of_pos hw₂ _).ne',
          Real.log_rpow hw₁, Real.log_rpow hw₂] at hle
        simp only [smul_eq_mul]; linarith
  have hcontU : ContinuousOn g U := by
    have hlogU : ContinuousOn (fun w => Real.log (g w)) U := hconc.continuousOn_interior
    refine (Real.continuous_exp.comp_continuousOn hlogU).congr fun w hw => ?_
    exact (Real.exp_log (interior_subset hw)).symm
  have hmeas : Measurable (U.indicator g) := by
    classical
    refine measurable_of_isOpen fun s hs => ?_
    have hpre : (U.indicator g) ⁻¹' s = (U ∩ g ⁻¹' s) ∪ if (0 : ℝ) ∈ s then Uᶜ else ∅ := by
      ext w; simp only [mem_preimage, mem_union, mem_inter_iff]
      by_cases hw : w ∈ U
      · rw [Set.indicator_of_mem hw]; split_ifs <;> simp [hw]
      · rw [Set.indicator_of_notMem hw]; split_ifs with h0 <;> simp [hw, h0]
    rw [hpre]
    have h1 : MeasurableSet (U ∩ g ⁻¹' s) :=
      (hcontU.isOpen_inter_preimage isOpen_interior hs).measurableSet
    have h2 : MeasurableSet (if (0 : ℝ) ∈ s then Uᶜ else ∅) := by
      split_ifs
      · exact isOpen_interior.measurableSet.compl
      · exact MeasurableSet.empty
    exact h1.union h2
  have hae : (U.indicator g) =ᵐ[volume] g := by
    have hnull : volume (frontier {w : Vec m | 0 < g w}) = 0 := hconv.addHaar_frontier volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw
    by_cases hwU : w ∈ U
    · rw [Set.indicator_of_mem hwU]
    · rw [Set.indicator_of_notMem hwU]
      by_cases hwpos : w ∈ {w : Vec m | 0 < g w}
      · exact False.elim (hw ⟨subset_closure hwpos, hwU⟩)
      · exact (le_antisymm (not_lt.mp hwpos) (hnn w)).symm
  exact ⟨hmeas, hae⟩

/-- Marginals of an `IsotropicLogConcave` density satisfy `ScalarLogConcave`,
have finite fourth moment matching `fourthGap`, and when `f` is even, `marginalDensity f i`
is even with maximum `p_i(0) = densitySup p_i > 0`. -/
theorem marginalDensity_scalarLogConcave {n : ℕ} {f : Vec n → ℝ}
    (hf : IsotropicLogConcave f) (i : Fin n) :
    ScalarLogConcave (marginalDensity f i) ∧
    (∫ z : ℝ, z ^ 4 * marginalDensity f i z) = ∫ x : Vec n, (x i) ^ 4 * f x := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp : MeasurePreserving e volume (volume : Measure (ℝ × Vec m)) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp_symm : MeasurePreserving e.symm (volume : Measure (ℝ × Vec m)) volume := hmp.symm
    have hmarg : ∀ t : ℝ, marginalDensity f i t = ∫ w : Vec m, f (e.symm (t, w)) :=
      fun t => marginalDensity_eq_piFinSuccAbove f i t
    have hnn : ∀ t : ℝ, 0 ≤ marginalDensity f i t := fun t =>
      integral_nonneg fun y => hf.nonneg _
    have hf_prod : Integrable (fun p : ℝ × Vec m => f (e.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hmp_symm.integrable_comp_of_integrable hf.integrable
    have hp_int : Integrable (marginalDensity f i) volume := by
      have h1 := hf_prod.integral_prod_left
      exact h1.congr (ae_of_all _ fun t => (hmarg t).symm)
    have hp_mass : (∫ t : ℝ, marginalDensity f i t) = 1 := by
      simp_rw [hmarg]
      rw [← integral_prod _ hf_prod, ← Measure.volume_eq_prod]
      exact (hmp_symm.integral_comp' f).trans hf.mass
    -- `x_i^2 * f` and `x_i * f` are integrable from `hf.cov_eq_id i i = 1`
    have hx2_int : Integrable (fun x : Vec (m + 1) => (x i) ^ 2 * f x) volume := by
      have hval : (∫ x : Vec (m + 1), (x i) ^ 2 * f x) = 1 := by
        have h := hf.cov_eq_id i i
        simp only [↓reduceIte] at h
        simpa [sq] using h
      exact Integrable.of_integral_ne_zero (hval ▸ one_ne_zero)
    have hx1_int : Integrable (fun x : Vec (m + 1) => x i * f x) volume := by
      refine (hx2_int.add hf.integrable).mono'
        (((continuous_apply i).aestronglyMeasurable).mul hf.integrable.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (|x i| - 1), sq_abs (x i), hf.nonneg x]
    have hx2_prod : Integrable (fun p : ℝ × Vec m => p.1 ^ 2 * f (e.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      have h := hmp_symm.integrable_comp_of_integrable hx2_int
      exact h.congr (ae_of_all _ fun p => by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])
    have hx1_prod : Integrable (fun p : ℝ × Vec m => p.1 * f (e.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      have h := hmp_symm.integrable_comp_of_integrable hx1_int
      exact h.congr (ae_of_all _ fun p => by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])
    have hp_mean : (∫ t : ℝ, t * marginalDensity f i t) = 0 := by
      simp_rw [hmarg, ← integral_const_mul]
      rw [← integral_prod _ hx1_prod, ← Measure.volume_eq_prod]
      have hrew : (fun p : ℝ × Vec m => p.1 * f (e.symm p)) = fun p => (e.symm p) i * f (e.symm p) := by
        ext p; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hrew, hmp_symm.integral_comp' (fun x => x i * f x), hf.mean_zero i]
    have hp_var : (∫ t : ℝ, t ^ 2 * marginalDensity f i t) = 1 := by
      simp_rw [hmarg, ← integral_const_mul]
      rw [← integral_prod _ hx2_prod, ← Measure.volume_eq_prod]
      have hrew : (fun p : ℝ × Vec m => p.1 ^ 2 * f (e.symm p)) = fun p => (e.symm p) i ^ 2 * f (e.symm p) := by
        ext p; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hrew, hmp_symm.integral_comp' (fun x => (x i) ^ 2 * f x)]
      have h := hf.cov_eq_id i i; simp only [↓reduceIte] at h; simpa [sq] using h
    -- Prékopa–Leindler log-concavity of `marginalDensity f i`
    have hcombo_symm : ∀ (s t₁ t₂ : ℝ) (w₁ w₂ : Vec m),
        e.symm ((1 - s) * t₁ + s * t₂, (1 - s) • w₁ + s • w₂) =
          (1 - s) • e.symm (t₁, w₁) + s • e.symm (t₂, w₂) := by
      intro s t₁ t₂ w₁ w₂
      funext j
      by_cases hj : j = i
      · subst hj; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · obtain ⟨k, hk⟩ := (succAboveSubtypeEquiv i).surjective ⟨j, hj⟩
        have hjk : i.succAbove k = j := congrArg Subtype.val hk
        rw [← hjk]
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hpl_lintegral : ∀ t₁ t₂ s : ℝ, 0 < s → s < 1 →
        (∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t₁, w)))) ^ (1 - s) *
          (∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t₂, w)))) ^ s ≤
        ∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm ((1 - s) * t₁ + s * t₂, w))) := by
      intro t₁ t₂ s hs0 hs1
      let g : ℝ → Vec m → ℝ := fun t w => f (e.symm (t, w))
      have hg_lc : ∀ t, ∀ w₁ w₂ : Vec m, ∀ u : ℝ, 0 < u → u < 1 →
          g t w₁ ^ (1 - u) * g t w₂ ^ u ≤ g t ((1 - u) • w₁ + u • w₂) := by
        intro t w₁ w₂ u hu0 hu1
        have h := hf.logConcave (e.symm (t, w₁)) (e.symm (t, w₂)) u hu0 hu1
        have heq : (1 - u) • e.symm (t, w₁) + u • e.symm (t, w₂) = e.symm (t, (1 - u) • w₁ + u • w₂) := by
          rw [← hcombo_symm u t t w₁ w₂]; congr 1; ext <;> [ring; rfl]
        rwa [heq] at h
      have hU := fun t => logConcave_ae_eq_indicator_interior (fun w => hf.nonneg (e.symm (t, w))) (hg_lc t)
      let h_fn : ℝ → Vec m → ℝ := fun t => (interior {w : Vec m | 0 < g t w}).indicator (g t)
      have hU_combo : ∀ {w₁ w₂ : Vec m},
          w₁ ∈ interior {w : Vec m | 0 < g t₁ w} →
          w₂ ∈ interior {w : Vec m | 0 < g t₂ w} →
          (1 - s) • w₁ + s • w₂ ∈ interior {w : Vec m | 0 < g ((1 - s) * t₁ + s * t₂) w} := by
        intro w₁ w₂ hw₁ hw₂
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hw₁ hw₂ ⊢
        rcases hw₁ with ⟨r₁, hr₁, hball₁⟩
        rcases hw₂ with ⟨r₂, hr₂, hball₂⟩
        refine ⟨min ((1 - s) * r₁) (s * r₂), by positivity, fun z hz => ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hz
        let d := z - ((1 - s) • w₁ + s • w₂)
        have hnorm_d : ‖d‖ < min ((1 - s) * r₁) (s * r₂) := hz
        let u₁ := w₁ + (1 / (1 - s)) • d
        have hu₁ : u₁ ∈ Metric.ball w₁ r₁ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : u₁ - w₁ = (1 / (1 - s)) • d := by dsimp only [u₁]; abel
          rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (1 - s))]
          have hlt : ‖d‖ < (1 - s) * r₁ := lt_of_lt_of_le hnorm_d (min_le_left _ _)
          rw [one_div, inv_mul_lt_iff₀ (sub_pos.mpr hs1)]; exact hlt
        have hw₂_mem : w₂ ∈ Metric.ball w₂ r₂ := Metric.mem_ball_self hr₂
        have hz_eq : z = (1 - s) • u₁ + s • w₂ := by
          dsimp only [u₁, d]; funext k
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          field_simp [(sub_pos.mpr hs1).ne']; ring
        have hpos1 : 0 < g t₁ u₁ := hball₁ hu₁
        have hpos2 : 0 < g t₂ w₂ := hball₂ hw₂_mem
        show 0 < g ((1 - s) * t₁ + s * t₂) z
        rw [hz_eq]
        dsimp only [g]
        rw [hcombo_symm s t₁ t₂ u₁ w₂]
        exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hpos1 _) (Real.rpow_pos_of_pos hpos2 _))
          (hf.logConcave _ _ s hs0 hs1)
      have hpl := PDE.PrekopaLeindlerProof.ennreal_vec m (l := 1 - s) (sub_pos.mpr hs1) (by linarith)
        (f := fun w => ENNReal.ofReal (h_fn t₁ w))
        (g := fun w => ENNReal.ofReal (h_fn t₂ w))
        (k := fun w => ENNReal.ofReal (h_fn ((1 - s) * t₁ + s * t₂) w))
        (ENNReal.measurable_ofReal.comp (hU t₁).1)
        (ENNReal.measurable_ofReal.comp (hU t₂).1)
        (ENNReal.measurable_ofReal.comp (hU ((1 - s) * t₁ + s * t₂)).1)
        (fun w₁ w₂ => by
          rw [show 1 - (1 - s) = s by ring]
          by_cases hw₁ : w₁ ∈ interior {w : Vec m | 0 < g t₁ w}
          · by_cases hw₂ : w₂ ∈ interior {w : Vec m | 0 < g t₂ w}
            · have hw3 := hU_combo hw₁ hw₂
              dsimp only [h_fn, g]
              rw [Set.indicator_of_mem hw₁, Set.indicator_of_mem hw₂, Set.indicator_of_mem hw3,
                ENNReal.ofReal_rpow_of_nonneg (hf.nonneg (e.symm (t₁, w₁))) (sub_nonneg.mpr hs1.le),
                ENNReal.ofReal_rpow_of_nonneg (hf.nonneg (e.symm (t₂, w₂))) hs0.le,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf.nonneg (e.symm (t₁, w₁))) _)]
              apply ENNReal.ofReal_le_ofReal
              rw [hcombo_symm s t₁ t₂ w₁ w₂]
              exact hf.logConcave _ _ s hs0 hs1
            · dsimp only [h_fn]
              rw [Set.indicator_of_notMem hw₂, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hs0, mul_zero]
              exact bot_le
          · dsimp only [h_fn]
            rw [Set.indicator_of_notMem hw₁, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (sub_pos.mpr hs1), zero_mul]
            exact bot_le)
      rw [show 1 - (1 - s) = s by ring] at hpl
      have heq1 : (∫⁻ w : Vec m, ENNReal.ofReal (h_fn t₁ w)) =
          ∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t₁, w))) :=
        lintegral_congr_ae ((hU t₁).2.mono fun w hw => by dsimp only [h_fn, g] at hw ⊢; rw [hw])
      have heq2 : (∫⁻ w : Vec m, ENNReal.ofReal (h_fn t₂ w)) =
          ∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t₂, w))) :=
        lintegral_congr_ae ((hU t₂).2.mono fun w hw => by dsimp only [h_fn, g] at hw ⊢; rw [hw])
      have heq3 : (∫⁻ w : Vec m, ENNReal.ofReal (h_fn ((1 - s) * t₁ + s * t₂) w)) =
          ∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm ((1 - s) * t₁ + s * t₂, w))) :=
        lintegral_congr_ae ((hU ((1 - s) * t₁ + s * t₂)).2.mono fun w hw => by dsimp only [h_fn, g] at hw ⊢; rw [hw])
      rwa [heq1, heq2, heq3] at hpl
    -- Every slice has finite `lintegral` (hence is integrable)
    have hslice_lt_top : ∀ t : ℝ, (∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t, w)))) < ⊤ := by
      have htot : (∫⁻ t : ℝ, ∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t, w)))) = 1 := by
        rw [← lintegral_prod (f := fun p : ℝ × Vec m => ENNReal.ofReal (f (e.symm p)))
            (ENNReal.measurable_ofReal.comp_aemeasurable hf_prod.aemeasurable),
          ← Measure.volume_eq_prod, ← ofReal_integral_eq_lintegral_ofReal
            (by rwa [Measure.volume_eq_prod]) (ae_of_all _ fun p => hf.nonneg _),
          hmp_symm.integral_comp' f, hf.mass, ENNReal.ofReal_one]
      have hex_pos : ∃ t₂ : ℝ, 0 < (∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t₂, w)))) ∧
          (∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t₂, w)))) < ⊤ := by
        by_contra h
        push Not at h
        have hae_fin : ∀ᵐ t : ℝ, (∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t, w)))) < ⊤ :=
          ae_lt_top' ((ENNReal.measurable_ofReal.comp_aemeasurable hf_prod.aemeasurable).lintegral_prod_right')
            (by rw [htot]; exact ENNReal.one_ne_top)
        have hae_zero : ∀ᵐ t : ℝ, (∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t, w)))) = 0 := by
          filter_upwards [hae_fin] with t ht
          by_contra hne
          exact not_lt.mpr (h t (pos_iff_ne_zero.mpr hne)) ht
        have h0 : (∫⁻ t : ℝ, ∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t, w)))) = 0 :=
          lintegral_eq_zero_iff' ((ENNReal.measurable_ofReal.comp_aemeasurable hf_prod.aemeasurable).lintegral_prod_right')
            |>.mpr hae_zero
        rw [htot] at h0; exact one_ne_zero h0
      rcases hex_pos with ⟨t₂, ht₂_pos, ht₂_fin⟩
      intro t₁
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hne : t₁ ≠ t₂ := fun heq => (heq ▸ htop ▸ ht₂_fin).false
      have hioo : ∀ t ∈ Ioo (min t₁ t₂) (max t₁ t₂),
          (∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t, w)))) = ⊤ := by
        intro t ht
        let s : ℝ := (t - t₁) / (t₂ - t₁)
        have hs0 : 0 < s := by
          rcases lt_or_gt_of_ne hne with h | h
          · rw [min_eq_left h.le, max_eq_right h.le] at ht
            exact div_pos (by linarith [ht.1]) (by linarith)
          · rw [min_eq_right h.le, max_eq_left h.le] at ht
            exact div_pos_of_neg_of_neg (by linarith [ht.2]) (by linarith)
        have hs1 : s < 1 := by
          rcases lt_or_gt_of_ne hne with h | h
          · rw [min_eq_left h.le, max_eq_right h.le] at ht
            exact (div_lt_one (by linarith)).mpr (by linarith [ht.2])
          · rw [min_eq_right h.le, max_eq_left h.le] at ht
            dsimp only [s]; rw [div_lt_one_of_neg (by linarith)]; linarith [ht.1]
        have hcomb : (1 - s) * t₁ + s * t₂ = t := by
          dsimp only [s]; field_simp [sub_ne_zero.mpr hne.symm]; ring
        have hpl := hpl_lintegral t₁ t₂ s hs0 hs1
        rw [hcomb, htop, ENNReal.top_rpow_of_pos (sub_pos.mpr hs1),
          ENNReal.top_mul (ENNReal.rpow_pos ht₂_pos ht₂_fin.ne).ne'] at hpl
        exact top_unique hpl
      have hvol_pos : 0 < volume (Ioo (min t₁ t₂) (max t₁ t₂)) := by
        rw [Real.volume_Ioo, ENNReal.ofReal_pos]
        rcases lt_or_gt_of_ne hne with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; linarith
        · rw [min_eq_right h.le, max_eq_left h.le]; linarith
      have hge : ⊤ ≤ ∫⁻ t : ℝ, ∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t, w))) := by
        calc ⊤ = ⊤ * volume (Ioo (min t₁ t₂) (max t₁ t₂)) := (ENNReal.top_mul hvol_pos.ne').symm
          _ = ∫⁻ _ in Ioo (min t₁ t₂) (max t₁ t₂), (⊤ : ℝ≥0∞) := by rw [setLIntegral_const]
          _ = ∫⁻ t in Ioo (min t₁ t₂) (max t₁ t₂), ∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t, w))) :=
              setLIntegral_congr_fun measurableSet_Ioo fun t ht => (hioo t ht).symm
          _ ≤ ∫⁻ t : ℝ, ∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t, w))) := setLIntegral_le_lintegral _ _
      rw [htot] at hge
      exact ENNReal.top_ne_one (top_unique hge).symm
    have hp_lc : ∀ t₁ t₂ s : ℝ, 0 < s → s < 1 →
        marginalDensity f i t₁ ^ (1 - s) * marginalDensity f i t₂ ^ s ≤
          marginalDensity f i ((1 - s) * t₁ + s * t₂) := by
      intro t₁ t₂ s hs0 hs1
      have hslice_eq : ∀ t : ℝ, ENNReal.ofReal (marginalDensity f i t) =
          ∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t, w))) := by
        intro t
        have hlc_t : ∀ w₁ w₂ : Vec m, ∀ u : ℝ, 0 < u → u < 1 →
            f (e.symm (t, w₁)) ^ (1 - u) * f (e.symm (t, w₂)) ^ u ≤
              f (e.symm (t, (1 - u) • w₁ + u • w₂)) := by
          intro w₁ w₂ u hu0 hu1
          have h := hf.logConcave (e.symm (t, w₁)) (e.symm (t, w₂)) u hu0 hu1
          have heq : (1 - u) • e.symm (t, w₁) + u • e.symm (t, w₂) = e.symm (t, (1 - u) • w₁ + u • w₂) := by
            rw [← hcombo_symm u t t w₁ w₂]; congr 1; ext <;> [ring; rfl]
          rwa [heq] at h
        obtain ⟨hm, hae⟩ := logConcave_ae_eq_indicator_interior (fun w => hf.nonneg (e.symm (t, w))) hlc_t
        have haesm : AEStronglyMeasurable (fun w : Vec m => f (e.symm (t, w))) volume :=
          hm.aestronglyMeasurable.congr hae
        have hint : Integrable (fun w : Vec m => f (e.symm (t, w))) volume := by
          refine ⟨haesm, ?_⟩
          rw [HasFiniteIntegral]
          have heq : (∫⁻ w : Vec m, ‖f (e.symm (t, w))‖ₑ) =
              ∫⁻ w : Vec m, ENNReal.ofReal (f (e.symm (t, w))) := by
            refine lintegral_congr fun w => ?_
            rw [Real.enorm_eq_ofReal (hf.nonneg _)]
          rw [heq]; exact hslice_lt_top t
        rw [hmarg t, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w => hf.nonneg _)]
      have hpl := hpl_lintegral t₁ t₂ s hs0 hs1
      rw [← hslice_eq t₁, ← hslice_eq t₂, ← hslice_eq ((1 - s) * t₁ + s * t₂)] at hpl
      rw [ENNReal.ofReal_rpow_of_nonneg (hnn t₁) (sub_nonneg.mpr hs1.le),
        ENNReal.ofReal_rpow_of_nonneg (hnn t₂) hs0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hnn t₁) _)] at hpl
      exact (ENNReal.ofReal_le_ofReal_iff (hnn _)).mp hpl
    have hp_slc : ScalarLogConcave (marginalDensity f i) :=
      ⟨hnn, hp_int, hp_mass, hp_lc, hp_mean, hp_var⟩
    -- 4th moment equality via Tonelli + `scalarLogConcave_integrable_zpow hp_slc 4`
    have hp4_int : Integrable (fun t : ℝ => t ^ 4 * marginalDensity f i t) volume :=
      scalarLogConcave_integrable_zpow hp_slc 4
    have hx4_prod : Integrable (fun p : ℝ × Vec m => p.1 ^ 4 * f (e.symm p)) (volume.prod volume) := by
      have haesm : AEStronglyMeasurable (fun p : ℝ × Vec m => p.1 ^ 4 * f (e.symm p)) (volume.prod volume) :=
        ((continuous_pow 4).comp continuous_fst).aestronglyMeasurable.mul hf_prod.aestronglyMeasurable
      refine ⟨haesm, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ p : ℝ × Vec m, ‖p.1 ^ 4 * f (e.symm p)‖ₑ ∂(volume.prod volume)) =
          ∫⁻ p : ℝ × Vec m, ENNReal.ofReal (p.1 ^ 4 * f (e.symm p)) ∂(volume.prod volume) :=
        lintegral_congr fun p => Real.enorm_eq_ofReal (mul_nonneg (by positivity) (hf.nonneg _))
      rw [heq, lintegral_prod (f := fun p : ℝ × Vec m => ENNReal.ofReal (p.1 ^ 4 * f (e.symm p)))
        (ENNReal.measurable_ofReal.comp_aemeasurable haesm.aemeasurable)]
      have hfib : ∀ᵐ t : ℝ, (∫⁻ w : Vec m, ENNReal.ofReal (t ^ 4 * f (e.symm (t, w)))) =
          ENNReal.ofReal (t ^ 4 * marginalDensity f i t) := by
        filter_upwards [hf_prod.prod_right_ae] with t ht
        rw [hmarg t, ← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (ht.const_mul (t ^ 4))
            (ae_of_all _ fun w => mul_nonneg (by positivity) (hf.nonneg _))]
      rw [lintegral_congr_ae hfib,
        ← ofReal_integral_eq_lintegral_ofReal hp4_int
          (ae_of_all _ fun t => mul_nonneg (by positivity) (hnn t))]
      exact ENNReal.ofReal_lt_top
    have h4_eq : (∫ z : ℝ, z ^ 4 * marginalDensity f i z) = ∫ x : Vec (m + 1), (x i) ^ 4 * f x := by
      simp_rw [hmarg, ← integral_const_mul]
      rw [← integral_prod _ hx4_prod, ← Measure.volume_eq_prod]
      have hrew : (fun p : ℝ × Vec m => p.1 ^ 4 * f (e.symm p)) = fun p => (e.symm p) i ^ 4 * f (e.symm p) := by
        ext p; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hrew, hmp_symm.integral_comp' (fun x => (x i) ^ 4 * f x)]
    exact ⟨hp_slc, h4_eq⟩

theorem marginalDensity_even_peak {n : ℕ} {f : Vec n → ℝ}
    (hf : EvenIsotropicLogConcave f) (i : Fin n) :
    (∀ t, marginalDensity f i (-t) = marginalDensity f i t) ∧
    0 < marginalDensity f i 0 ∧
    densitySup (marginalDensity f i) = marginalDensity f i 0 := by
  have hp : ScalarLogConcave (marginalDensity f i) :=
    (marginalDensity_scalarLogConcave hf.toIsotropicLogConcave i).1
  have heven : ∀ t, marginalDensity f i (-t) = marginalDensity f i t := by
    intro t
    unfold marginalDensity
    have hneg : ∀ y : {j : Fin n // j ≠ i} → ℝ,
        insertCoord i (-t) (-y) = -(insertCoord i t y) := by
      intro y; funext j; by_cases hj : j = i
      · subst hj; simp [insertCoord]
      · simp [insertCoord, hj]
    have hmp : MeasurePreserving (MeasurableEquiv.neg ({j : Fin n // j ≠ i} → ℝ)) volume volume :=
      Measure.measurePreserving_neg volume
    rw [← hmp.integral_comp' (fun y => f (insertCoord i (-t) y))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change f (insertCoord i (-t) (-y)) = f (insertCoord i t y)
    rw [hneg y, hf.even]
  have hpeak : ∀ t : ℝ, marginalDensity f i t ≤ marginalDensity f i 0 := by
    intro t
    have hlc := hp.logConcave t (-t) (1 / 2) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, heven t,
      show (1 / 2 : ℝ) * t + 1 / 2 * -t = 0 by ring, ← Real.sqrt_eq_rpow,
      Real.mul_self_sqrt (hp.nonneg t)] at hlc
    exact hlc
  obtain ⟨hsup_pos, hsup_le⟩ := scalarLogConcave_sup_props hp
  have hsup_eq : densitySup (marginalDensity f i) = marginalDensity f i 0 :=
    le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hpeak t))
      (hsup_le 0)
  exact ⟨heven, hsup_eq ▸ hsup_pos, hsup_eq⟩

/-! ### Part 3: Scalar Deficit Identity (eq. (3.1)) -/

/-- **Section 3, eq. (3.1):** Deficit identity and nonnegativity for a 1D variance-one
log-concave density `p`: with `H = densitySup p` and `a = 1 / (2 H)`,
`d(Z) = ∫_{|z| ≤ a} (a² - z²)(H - p(z)) dz + ∫_{|z| > a} (z² - a²) p(z) dz ≥ 0`,
and `2 √3 ∫ (|z| - √3)_+ p(z) dz ≤ d(Z)`. -/
theorem scalar_deficit_identity {p : ℝ → ℝ} (hp : ScalarLogConcave p) :
    let H := densitySup p
    let a := 1 / (2 * H)
    0 < H ∧ (∀ z, p z ≤ H) ∧ a ≤ Real.sqrt 3 ∧
    scalarDeficit p =
      (∫ z in Icc (-a) a, (a ^ 2 - z ^ 2) * (H - p z)) +
      (∫ z in {z : ℝ | a < |z|}, (z ^ 2 - a ^ 2) * p z) ∧
    0 ≤ scalarDeficit p ∧
    2 * Real.sqrt 3 * (∫ z : ℝ, max (|z| - Real.sqrt 3) 0 * p z) ≤ scalarDeficit p := by
  dsimp only
  obtain ⟨hH_pos, hH_le⟩ := scalarLogConcave_sup_props hp
  set H := densitySup p
  set a := 1 / (2 * H)
  have ha_pos : 0 < a := by positivity
  have h2aH : 2 * a * H = 1 := by dsimp only [a]; field_simp [hH_pos.ne']
  have hdef_eq : scalarDeficit p = 1 - a ^ 2 / 3 := by
    unfold scalarDeficit
    dsimp only [a, H]; field_simp [hH_pos.ne']; ring
  have hcompl : (Icc (-a) a)ᶜ = {z : ℝ | a < |z|} := by
    ext z; simp only [mem_compl_iff, mem_Icc, mem_setOf_eq, not_and_or, not_le, lt_abs]
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  have hz2_int : Integrable (fun z : ℝ => z ^ 2 * p z) volume := scalarLogConcave_integrable_zpow hp 2
  have hdiff_int : Integrable (fun z : ℝ => (z ^ 2 - a ^ 2) * p z) volume := by
    have h := hz2_int.sub (hp.integrable.const_mul (a ^ 2))
    exact h.congr (ae_of_all _ fun z => by dsimp only [Pi.sub_apply]; ring)
  have hsplit : (∫ z : ℝ, (z ^ 2 - a ^ 2) * p z) =
      (∫ z in Icc (-a) a, (z ^ 2 - a ^ 2) * p z) + (∫ z in {z : ℝ | a < |z|}, (z ^ 2 - a ^ 2) * p z) := by
    rw [← hcompl, integral_add_compl measurableSet_Icc hdiff_int]
  have hlhs_val : (∫ z : ℝ, (z ^ 2 - a ^ 2) * p z) = 1 - a ^ 2 := by
    have hrew : (fun z : ℝ => (z ^ 2 - a ^ 2) * p z) = fun z => z ^ 2 * p z - a ^ 2 * p z := by
      ext z; ring
    rw [hrew, integral_sub hz2_int (hp.integrable.const_mul (a ^ 2)), integral_const_mul,
      hp.var_one, hp.mass, mul_one]
  have hunif_eval : (∫ z in Icc (-a) a, (a ^ 2 - z ^ 2) * H) = (2 / 3) * a ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
    have hd : ∀ z ∈ uIcc (-a) a,
        HasDerivAt (fun z : ℝ => (a ^ 2 * z - z ^ 3 / 3) * H) ((a ^ 2 - z ^ 2) * H) z := by
      intro z _
      have h1 : HasDerivAt (fun z : ℝ => a ^ 2 * z) (a ^ 2) z := by
        simpa using (hasDerivAt_id' z).const_mul (a ^ 2)
      have h2 : HasDerivAt (fun z : ℝ => z ^ 3 / 3) (z ^ 2) z := by
        convert (hasDerivAt_pow 3 z).div_const 3 using 1; ring
      exact (h1.sub h2).mul_const H
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.sub (continuous_pow 2)).mul continuous_const).intervalIntegrable _ _)]
    have : ((a ^ 2 * a - a ^ 3 / 3) * H - (a ^ 2 * -a - (-a) ^ 3 / 3) * H) =
        (2 / 3) * a ^ 2 * (2 * a * H) := by ring
    rw [this, h2aH, mul_one]
  have hinner_split : (∫ z in Icc (-a) a, (a ^ 2 - z ^ 2) * (H - p z)) =
      (2 / 3) * a ^ 2 - ∫ z in Icc (-a) a, (a ^ 2 - z ^ 2) * p z := by
    have hrew : (fun z : ℝ => (a ^ 2 - z ^ 2) * (H - p z)) =
        fun z => (a ^ 2 - z ^ 2) * H - (a ^ 2 - z ^ 2) * p z := by ext z; ring
    have hint1 : IntegrableOn (fun z : ℝ => (a ^ 2 - z ^ 2) * H) (Icc (-a) a) volume :=
      ((continuous_const.sub (continuous_pow 2)).mul continuous_const).continuousOn.integrableOn_Icc
    have hint2 : IntegrableOn (fun z : ℝ => (a ^ 2 - z ^ 2) * p z) (Icc (-a) a) volume :=
      (hdiff_int.neg).integrableOn.congr_fun (fun z _ => by simp; ring) measurableSet_Icc
    rw [hrew, integral_sub hint1 hint2, hunif_eval]
  have hneg_in : (∫ z in Icc (-a) a, (a ^ 2 - z ^ 2) * p z) =
      -(∫ z in Icc (-a) a, (z ^ 2 - a ^ 2) * p z) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Icc fun z _ => by ring
  have hid : scalarDeficit p =
      (∫ z in Icc (-a) a, (a ^ 2 - z ^ 2) * (H - p z)) +
      (∫ z in {z : ℝ | a < |z|}, (z ^ 2 - a ^ 2) * p z) := by
    linarith
  have hnn1 : 0 ≤ ∫ z in Icc (-a) a, (a ^ 2 - z ^ 2) * (H - p z) :=
    setIntegral_nonneg measurableSet_Icc fun z hz =>
      mul_nonneg (by nlinarith [hz.1, hz.2]) (sub_nonneg.mpr (hH_le z))
  have hnn2 : 0 ≤ ∫ z in {z : ℝ | a < |z|}, (z ^ 2 - a ^ 2) * p z :=
    setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable) fun z hz => by
      have hgt : a < |z| := hz
      have hsq : a ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; nlinarith [abs_nonneg z]
      exact mul_nonneg (by linarith) (hp.nonneg z)
  have hdef_nn : 0 ≤ scalarDeficit p := by linarith
  have ha_le : a ≤ Real.sqrt 3 := by
    have ha2 : a ^ 2 ≤ 3 := by linarith
    have := Real.sqrt_le_sqrt ha2
    rwa [Real.sqrt_sq ha_pos.le] at this
  have htail_bd : 2 * Real.sqrt 3 * (∫ z : ℝ, max (|z| - Real.sqrt 3) 0 * p z) ≤ scalarDeficit p := by
    have hmax_int : Integrable (fun z : ℝ => max (|z| - Real.sqrt 3) 0 * p z) volume := by
      refine (scalarLogConcave_integrable_pow hp 1).mono'
        ((((continuous_abs.sub continuous_const).max continuous_const).aestronglyMeasurable).mul
          hp.integrable.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hp.nonneg z)), pow_one]
      exact mul_le_mul_of_nonneg_right (max_le (by linarith [Real.sqrt_nonneg 3]) (abs_nonneg z)) (hp.nonneg z)
    have hmeas_gt : MeasurableSet {z : ℝ | a < |z|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hzero_in : (∫ z in Icc (-a) a, max (|z| - Real.sqrt 3) 0 * p z) = 0 := by
      have hcongr : (∫ z in Icc (-a) a, max (|z| - Real.sqrt 3) 0 * p z) =
          ∫ _z in Icc (-a) a, (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Icc fun z hz => by
          have habs : |z| ≤ a := abs_le.mpr hz
          rw [max_eq_right (by linarith), zero_mul]
      rw [hcongr]; simp
    have hsplit_m : (∫ z : ℝ, max (|z| - Real.sqrt 3) 0 * p z) =
        ∫ z in {z : ℝ | a < |z|}, max (|z| - Real.sqrt 3) 0 * p z := by
      have h := integral_add_compl (s := Icc (-a) a) measurableSet_Icc hmax_int
      rw [hcompl, hzero_in, zero_add] at h; exact h.symm
    rw [hsplit_m, ← integral_const_mul]
    have hmono : (∫ z in {z : ℝ | a < |z|}, 2 * Real.sqrt 3 * (max (|z| - Real.sqrt 3) 0 * p z)) ≤
        ∫ z in {z : ℝ | a < |z|}, (z ^ 2 - a ^ 2) * p z := by
      refine setIntegral_mono_on (hmax_int.const_mul _).integrableOn hdiff_int.integrableOn hmeas_gt fun z hz => ?_
      have hgt : a < |z| := hz
      by_cases h3 : Real.sqrt 3 ≤ |z|
      · rw [max_eq_left (sub_nonneg.mpr h3)]
        have ha2 : a ^ 2 ≤ 3 := by
          have := mul_self_le_mul_self ha_pos.le ha_le
          rwa [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), ← sq] at this
        have hsq : z ^ 2 - a ^ 2 ≥ 2 * Real.sqrt 3 * (|z| - Real.sqrt 3) := by
          have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          nlinarith [sq_abs z, sq_nonneg (|z| - Real.sqrt 3)]
        have hmul := mul_le_mul_of_nonneg_right hsq (hp.nonneg z)
        linarith
      · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h3)), zero_mul, mul_zero]
        have hsq : a ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; nlinarith [abs_nonneg z]
        exact mul_nonneg (by linarith) (hp.nonneg z)
    linarith
  exact ⟨hH_pos, hH_le, ha_le, hid, hdef_nn, htail_bd⟩

/-! ### Part 4: Quantile Transport Bound (eq. (3.2)) -/

/-- Pushforward of a 1D density `p` by its CDF `F(z) = ∫_{-∞}^z p` is `Uniform([0, 1])`. -/
private lemma cdf_pushforward_uniform {p : ℝ → ℝ} (hp : ScalarLogConcave p) :
    let μ : Measure ℝ := volume.withDensity (fun z => ENNReal.ofReal (p z))
    let F : ℝ → ℝ := fun z => ∫ t in Iic z, p t
    μ.map F = volume.restrict (Icc (0 : ℝ) 1) := by
  intro μ F
  have hmeas_p : AEMeasurable (fun z => ENNReal.ofReal (p z)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hp.integrable.aemeasurable
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp.integrable (ae_of_all _ hp.nonneg),
      hp.mass, ENNReal.ofReal_one]
  have hF_mono : Monotone F := fun a b hab =>
    setIntegral_mono_set hp.integrable.integrableOn (ae_of_all _ hp.nonneg)
      (Eventually.of_forall fun _ h => Iic_subset_Iic.mpr hab h)
  have hF_nn : ∀ z, 0 ≤ F z := fun z => setIntegral_nonneg measurableSet_Iic fun t _ => hp.nonneg t
  have hF_le1 : ∀ z, F z ≤ 1 := fun z =>
    (setIntegral_le_integral hp.integrable (ae_of_all _ hp.nonneg)).trans_eq hp.mass
  obtain ⟨hH_pos, hH_le⟩ := scalarLogConcave_sup_props hp
  set H := densitySup p
  have hF_lip : ∀ a b : ℝ, a ≤ b → F b - F a ≤ H * (b - a) := by
    intro a b hab
    have hsplit : F b - F a = ∫ t in Ioc a b, p t := by
      dsimp only [F]
      rw [← Iic_union_Ioc_eq_Iic hab,
        setIntegral_union (Set.disjoint_left.mpr fun t (h1 : t ∈ Iic a) (h2 : t ∈ Ioc a b) => not_lt.mpr h1 h2.1) measurableSet_Ioc hp.integrable.integrableOn hp.integrable.integrableOn]
      ring
    rw [hsplit]
    calc ∫ t in Ioc a b, p t
        ≤ ∫ _t in Ioc a b, H :=
          setIntegral_mono_on hp.integrable.integrableOn
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t _ => hH_le t
      _ = H * (b - a) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / H, by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr (hF_mono hxy))]
      have h1 := hF_lip x y hxy
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hy
      have := (lt_div_iff₀ hH_pos).mp hy; linarith
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hF_mono hyx))]
      have h1 := hF_lip y x hyx
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hy
      have := (lt_div_iff₀ hH_pos).mp hy; linarith
  have hF_top : Tendsto F atTop (𝓝 1) := by
    rw [← hp.mass]
    -- Use monotone convergence on `Iic z` via `tendsto_integral_filter_of_dominated_convergence`
    have hdom : Tendsto (fun z : ℝ => ∫ t : ℝ, (Iic z).indicator p t) atTop (𝓝 (∫ t : ℝ, p t)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t => p t)
        (Eventually.of_forall fun z => hp.integrable.aestronglyMeasurable.indicator measurableSet_Iic)
        (Eventually.of_forall fun z => ae_of_all _ fun t => by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => hp.nonneg _) _)]
          exact Set.indicator_le_self' (fun _ _ => hp.nonneg _) t)
        hp.integrable (ae_of_all _ fun t => tendsto_const_nhds.congr' (by
          filter_upwards [Ici_mem_atTop t] with z hz
          exact (Set.indicator_of_mem (show t ∈ Iic z from hz) p).symm))
    exact hdom.congr fun z => integral_indicator measurableSet_Iic
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have hdom : Tendsto (fun z : ℝ => ∫ t : ℝ, (Iic z).indicator p t) atBot (𝓝 (∫ _t : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t => p t)
        (Eventually.of_forall fun z => hp.integrable.aestronglyMeasurable.indicator measurableSet_Iic)
        (Eventually.of_forall fun z => ae_of_all _ fun t => by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => hp.nonneg _) _)]
          exact Set.indicator_le_self' (fun _ _ => hp.nonneg _) t)
        hp.integrable (ae_of_all _ fun t => tendsto_const_nhds.congr' (by
          filter_upwards [Iio_mem_atBot t] with z hz
          exact (Set.indicator_of_notMem (not_le.mpr hz) p).symm))
    simp only [integral_zero] at hdom
    exact hdom.congr fun z => integral_indicator measurableSet_Iic
  have hμ_Iic : ∀ z : ℝ, μ (Iic z) = ENNReal.ofReal (F z) := fun z => by
    rw [withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hp.integrable.integrableOn (ae_of_all _ hp.nonneg)]
  have hμ_Iio : ∀ z : ℝ, μ (Iio z) = ENNReal.ofReal (F z) := fun z => by
    have hdiff : Iic z = Iio z ∪ {z} := (Iio_union_right (a := z)).symm
    have hsing : μ {z} = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton z), Measure.restrict_singleton,
        Real.volume_singleton, zero_smul, lintegral_zero_measure]
    rw [← hμ_Iic z, hdiff, measure_union (by simp) (measurableSet_singleton z), hsing, add_zero]
  haveI : IsFiniteMeasure (μ.map F) :=
    ⟨by rw [Measure.map_apply hF_cont.measurable MeasurableSet.univ, preimage_univ, measure_univ]; exact ENNReal.one_lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_Iic (μ.map F) (volume.restrict (Icc (0 : ℝ) 1)) fun u => ?_
  rw [Measure.map_apply hF_cont.measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  by_cases hu0 : u < 0
  · have hpre : F ⁻¹' Iic u = ∅ := by ext z; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]; linarith [hF_nn z]
    have hinter : Iic u ∩ Icc (0 : ℝ) 1 = ∅ := by ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]; intro h; linarith
    rw [hpre, hinter, measure_empty, measure_empty]
  · push Not at hu0
    by_cases hu1 : 1 ≤ u
    · have hpre : F ⁻¹' Iic u = univ := by ext z; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]; linarith [hF_le1 z]
      have hinter : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 1 := inter_eq_right.mpr fun t ht => ht.2.trans hu1
      rw [hpre, hinter, measure_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
    · push Not at hu1
      have hinter : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 u := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hu1.le⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero]
      by_cases hu_zero : u = 0
      · subst hu_zero
        rw [ENNReal.ofReal_zero]
        have hzero_set : ∀ z : ℝ, F z ≤ 0 → F z = 0 := fun z hz => le_antisymm hz (hF_nn z)
        have hne_or : (F ⁻¹' Iic 0) = ∅ ∨ (F ⁻¹' Iic 0).Nonempty := Set.eq_empty_or_nonempty _
        rcases hne_or with hempty | hne
        · rw [hempty, measure_empty]
        · have hbdd : BddAbove (F ⁻¹' Iic 0) := by
            have hlt1 := hF_top.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
            rw [eventually_atTop] at hlt1
            rcases hlt1 with ⟨B, hB⟩
            exact ⟨B, fun z hz => le_of_not_gt fun hgt => by linarith [hB z hgt.le, mem_Iic.mp hz]⟩
          let z₀ := sSup (F ⁻¹' Iic 0)
          have hz0_eq : F z₀ = 0 := by
            have hclosed : IsClosed (F ⁻¹' Iic 0) := isClosed_Iic.preimage hF_cont
            exact hzero_set z₀ (hclosed.csSup_mem hne hbdd)
          have hsub : F ⁻¹' Iic 0 ⊆ Iic z₀ := fun z hz => le_csSup hbdd hz
          exact le_antisymm ((measure_mono hsub).trans (by rw [hμ_Iic z₀, hz0_eq, ENNReal.ofReal_zero])) bot_le
      · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
        -- `F ⁻¹' Iic u` is nonempty and bounded above; its supremum `z₀` satisfies `F z₀ = u` and `Iic z₀ = F ⁻¹' Iic u`!
        have hne : (F ⁻¹' Iic u).Nonempty := by
          have hlt := hF_bot.eventually (Iio_mem_nhds hu_pos)
          rw [eventually_atBot] at hlt
          rcases hlt with ⟨A, hA⟩
          exact ⟨A, (hA A le_rfl).le⟩
        have hbdd : BddAbove (F ⁻¹' Iic u) := by
          have hgt := hF_top.eventually (Ioi_mem_nhds hu1)
          rw [eventually_atTop] at hgt
          rcases hgt with ⟨B, hB⟩
          exact ⟨B, fun z hz => le_of_not_gt fun hgt' => by linarith [hB z hgt'.le, mem_Iic.mp hz]⟩
        let z₀ := sSup (F ⁻¹' Iic u)
        have hclosed : IsClosed (F ⁻¹' Iic u) := isClosed_Iic.preimage hF_cont
        have hz0_le : F z₀ ≤ u := hclosed.csSup_mem hne hbdd
        have hz0_ge : u ≤ F z₀ := by
          by_contra hlt; push Not at hlt
          have hopen := hF_cont.continuousAt.eventually (Iio_mem_nhds hlt)
          rw [Metric.eventually_nhds_iff] at hopen
          rcases hopen with ⟨δ, hδ, hδ_lt⟩
          have hmem : z₀ + δ / 2 ∈ F ⁻¹' Iic u := by
            have hd : dist (z₀ + δ / 2) z₀ < δ := by
              rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
            exact (hδ_lt hd).le
          linarith [le_csSup hbdd hmem]
        have hz0_eq : F z₀ = u := le_antisymm hz0_le hz0_ge
        have hset_eq : F ⁻¹' Iic u = Iic z₀ := by
          ext z; constructor
          · intro hz; exact le_csSup hbdd hz
          · intro hz; exact (hF_mono hz).trans hz0_le
        rw [hset_eq, hμ_Iic z₀, hz0_eq]

/-- **Section 3, eq. (3.2):** Quantile transport bound `W_2²(law p, U) ≤ C d(Z)`
(using `1D` pushforward by `S(z) = √3 (2 F(z) - 1)`). -/
theorem quantile_transport_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ → ℝ), ScalarLogConcave p →
        w2Sq (lawOfDensity (fun x : Vec 1 => p (x 0))) (uniformCubeMeasure 1) ≤
          C * scalarDeficit p := by
  refine ⟨4, by norm_num, fun p hp => ?_⟩
  obtain ⟨hH_pos, hH_le, ha_le, _, hdef_nn, _⟩ := scalar_deficit_identity hp
  set H := densitySup p
  set a := 1 / (2 * H)
  have ha_pos : 0 < a := by positivity
  have h2aH : 2 * a * H = 1 := by dsimp only [a]; field_simp [hH_pos.ne']
  let μ : Measure ℝ := volume.withDensity (fun z => ENNReal.ofReal (p z))
  let F : ℝ → ℝ := fun z => ∫ t in Iic z, p t
  let V : ℝ → ℝ := fun z => a * (2 * F z - 1)
  let S : ℝ → ℝ := fun z => Real.sqrt 3 * (2 * F z - 1)
  have hmeas_p : AEMeasurable (fun z => ENNReal.ofReal (p z)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hp.integrable.aemeasurable
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp.integrable (ae_of_all _ hp.nonneg),
      hp.mass, ENNReal.ofReal_one]
  have hF_mono : Monotone F := fun x y hxy =>
    setIntegral_mono_set hp.integrable.integrableOn (ae_of_all _ hp.nonneg)
      (Eventually.of_forall fun _ h => Iic_subset_Iic.mpr hxy h)
  have hF_nn : ∀ z, 0 ≤ F z := fun z => setIntegral_nonneg measurableSet_Iic fun t _ => hp.nonneg t
  have hF_le1 : ∀ z, F z ≤ 1 := fun z =>
    (setIntegral_le_integral hp.integrable (ae_of_all _ hp.nonneg)).trans_eq hp.mass
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]; intro x ε hε
    refine ⟨ε / H, by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hlip : ∀ u v : ℝ, u ≤ v → F v - F u ≤ H * (v - u) := fun u v huv => by
      have hs : F v - F u = ∫ t in Ioc u v, p t := by
        dsimp only [F]; rw [← Iic_union_Ioc_eq_Iic huv,
          setIntegral_union (Set.disjoint_left.mpr fun t (h1 : t ∈ Iic u) (h2 : t ∈ Ioc u v) => not_lt.mpr h1 h2.1) measurableSet_Ioc hp.integrable.integrableOn hp.integrable.integrableOn]; ring
      rw [hs]
      calc ∫ t in Ioc u v, p t ≤ ∫ _t in Ioc u v, H :=
            setIntegral_mono_on hp.integrable.integrableOn (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun t _ => hH_le t
        _ = H * (v - u) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr huv), mul_comm]
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (hF_mono h))]
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hy
      have := (lt_div_iff₀ hH_pos).mp hy; linarith [hlip x y h]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hF_mono h))]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hy
      have := (lt_div_iff₀ hH_pos).mp hy; linarith [hlip y x h]
  have hV_cont : Continuous V := continuous_const.mul ((continuous_const.mul hF_cont).sub continuous_const)
  have hS_cont : Continuous S := continuous_const.mul ((continuous_const.mul hF_cont).sub continuous_const)
  have hV_mono : Monotone V := fun x y hxy => by dsimp only [V]; nlinarith [hF_mono hxy]
  have hSubV_mono : Monotone (fun z => z - V z) := by
    intro x y hxy
    have hFy : F y - F x ≤ H * (y - x) := by
      have hs : F y - F x = ∫ t in Ioc x y, p t := by
        dsimp only [F]; rw [← Iic_union_Ioc_eq_Iic hxy,
          setIntegral_union (Set.disjoint_left.mpr fun t (h1 : t ∈ Iic x) (h2 : t ∈ Ioc x y) => not_lt.mpr h1 h2.1) measurableSet_Ioc hp.integrable.integrableOn hp.integrable.integrableOn]; ring
      rw [hs]
      calc ∫ t in Ioc x y, p t ≤ ∫ _t in Ioc x y, H :=
            setIntegral_mono_on hp.integrable.integrableOn (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun t _ => hH_le t
        _ = H * (y - x) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), mul_comm]
    have hVy : V y - V x ≤ y - x := by
      have : V y - V x = 2 * a * (F y - F x) := by dsimp only [V]; ring
      rw [this]; nlinarith
    linarith
  -- Moments of `V` under `μ` via `cdf_pushforward_uniform`
  have hF_push : μ.map F = volume.restrict (Icc (0 : ℝ) 1) := cdf_pushforward_uniform hp
  have hV_mean : (∫ z, V z ∂μ) = 0 := by
    change (∫ z, a * (2 * F z - 1) ∂μ) = 0
    rw [← integral_map (f := fun u : ℝ => a * (2 * u - 1)) hF_cont.measurable.aemeasurable
      (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).aestronglyMeasurable,
      hF_push, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => a * (u ^ 2 - u)) (a * (2 * u - 1)) u := fun u _ => by
      have h := (hasDerivAt_pow 2 u).sub (hasDerivAt_id' u)
      convert h.const_mul a using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).intervalIntegrable _ _)]
    norm_num
  have hV_sq : (∫ z, (V z) ^ 2 ∂μ) = a ^ 2 / 3 := by
    change (∫ z, (a * (2 * F z - 1)) ^ 2 ∂μ) = a ^ 2 / 3
    rw [← integral_map (f := fun u : ℝ => (a * (2 * u - 1)) ^ 2) hF_cont.measurable.aemeasurable
      ((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).pow 2).aestronglyMeasurable,
      hF_push, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => a ^ 2 * (2 * u - 1) ^ 3 / 6) ((a * (2 * u - 1)) ^ 2) u := fun u _ => by
      have h1 : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 u := by simpa using ((hasDerivAt_id' u).const_mul 2).sub_const 1
      have h2 := (h1.pow 3).const_mul (a ^ 2) |>.div_const 6
      convert h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).pow 2).intervalIntegrable _ _)]
    ring
  -- `z` and `z^2` integrability and integrals under `μ`
  have hz_int_μ : Integrable (fun z : ℝ => z) μ := by
    rw [integrable_withDensity_iff_integrable_smul₀' (f := fun z => ENNReal.ofReal (p z))
      hmeas_p (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact (scalarLogConcave_integrable_zpow hp 1).congr (ae_of_all _ fun z => by
      dsimp only; rw [ENNReal.toReal_ofReal (hp.nonneg z), smul_eq_mul, pow_one, mul_comm])
  have hz2_int_μ : Integrable (fun z : ℝ => z ^ 2) μ := by
    rw [integrable_withDensity_iff_integrable_smul₀' (f := fun z => ENNReal.ofReal (p z))
      hmeas_p (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact (scalarLogConcave_integrable_zpow hp 2).congr (ae_of_all _ fun z => by
      dsimp only; rw [ENNReal.toReal_ofReal (hp.nonneg z), smul_eq_mul, mul_comm])
  have hz_mean_μ : (∫ z : ℝ, z ∂μ) = 0 := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun z => ENNReal.ofReal (p z))
      hmeas_p (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hp.nonneg _), smul_eq_mul, mul_comm] using hp.mean_zero
  have hz2_mean_μ : (∫ z : ℝ, z ^ 2 ∂μ) = 1 := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun z => ENNReal.ofReal (p z))
      hmeas_p (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hp.nonneg _), smul_eq_mul, mul_comm] using hp.var_one
  have hV_bd : ∀ z, |V z| ≤ a := fun z => by
    dsimp only [V]; rw [abs_mul, abs_of_pos ha_pos]
    have : |2 * F z - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hF_nn z], by linarith [hF_le1 z]⟩
    nlinarith
  have hV_int_μ : Integrable V μ :=
    (integrable_const a).mono' hV_cont.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hV_bd z)
  have hV2_int_μ : Integrable (fun z => (V z) ^ 2) μ :=
    (integrable_const (a ^ 2)).mono' (hV_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (V z)]
      exact sq_le_sq' (by linarith [abs_nonneg (V z), hV_bd z]) (hV_bd z))
  have hVz_int_μ : Integrable (fun z => V z * z) μ :=
    (hz_int_μ.abs.const_mul a).mono' (hV_cont.mul continuous_id).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hV_bd z) (abs_nonneg z))
  -- Chebyshev association inequality: `0 ≤ ∫ V z * (z - V z) ∂μ`
  have hcheb : 0 ≤ ∫ z, V z * (z - V z) ∂μ := by
    let g₁ : ℝ → ℝ := V
    let g₂ : ℝ → ℝ := fun z => z - V z
    have hprod_int : Integrable (fun p : ℝ × ℝ => (g₁ p.1 - g₁ p.2) * (g₂ p.1 - g₂ p.2)) (μ.prod μ) := by
      have h1 : Integrable (fun p : ℝ × ℝ => g₁ p.1 * g₂ p.1) (μ.prod μ) :=
        ((hVz_int_μ.sub hV2_int_μ).congr (ae_of_all _ fun z =>
          (by dsimp only [g₁, g₂, Pi.sub_apply]; ring : V z * z - V z ^ 2 = g₁ z * g₂ z))).comp_fst μ
      have h2 : Integrable (fun p : ℝ × ℝ => g₁ p.2 * g₂ p.2) (μ.prod μ) :=
        ((hVz_int_μ.sub hV2_int_μ).congr (ae_of_all _ fun z =>
          (by dsimp only [g₁, g₂, Pi.sub_apply]; ring : V z * z - V z ^ 2 = g₁ z * g₂ z))).comp_snd μ
      have h3 : Integrable (fun p : ℝ × ℝ => g₁ p.1 * g₂ p.2) (μ.prod μ) :=
        hV_int_μ.mul_prod (hz_int_μ.sub hV_int_μ)
      have h4 : Integrable (fun p : ℝ × ℝ => g₁ p.2 * g₂ p.1) (μ.prod μ) :=
        (hz_int_μ.sub hV_int_μ).mul_prod hV_int_μ |>.congr (ae_of_all _ fun p => mul_comm _ _)
      exact (((h1.sub h3).sub h4).add h2).congr (ae_of_all _ fun p => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
    have hnn_int : 0 ≤ ∫ p : ℝ × ℝ, (g₁ p.1 - g₁ p.2) * (g₂ p.1 - g₂ p.2) ∂(μ.prod μ) := by
      refine integral_nonneg fun p => ?_
      rcases le_total p.1 p.2 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hV_mono h)) (sub_nonpos.mpr (hSubV_mono h))
      · exact mul_nonneg (sub_nonneg.mpr (hV_mono h)) (sub_nonneg.mpr (hSubV_mono h))
    have hexp : (∫ p : ℝ × ℝ, (g₁ p.1 - g₁ p.2) * (g₂ p.1 - g₂ p.2) ∂(μ.prod μ)) =
        2 * ∫ z, g₁ z * g₂ z ∂μ := by
      have hrew : (fun p : ℝ × ℝ => (g₁ p.1 - g₁ p.2) * (g₂ p.1 - g₂ p.2)) =
          fun p => (g₁ p.1 * g₂ p.1 - g₁ p.1 * g₂ p.2 - g₁ p.2 * g₂ p.1) + g₁ p.2 * g₂ p.2 := by
        ext p; ring
      have h1 : Integrable (fun p : ℝ × ℝ => g₁ p.1 * g₂ p.1) (μ.prod μ) :=
        ((hVz_int_μ.sub hV2_int_μ).congr (ae_of_all _ fun z =>
          (by dsimp only [g₁, g₂, Pi.sub_apply]; ring : V z * z - V z ^ 2 = g₁ z * g₂ z))).comp_fst μ
      have h2 : Integrable (fun p : ℝ × ℝ => g₁ p.2 * g₂ p.2) (μ.prod μ) :=
        ((hVz_int_μ.sub hV2_int_μ).congr (ae_of_all _ fun z =>
          (by dsimp only [g₁, g₂, Pi.sub_apply]; ring : V z * z - V z ^ 2 = g₁ z * g₂ z))).comp_snd μ
      have h3 : Integrable (fun p : ℝ × ℝ => g₁ p.1 * g₂ p.2) (μ.prod μ) :=
        hV_int_μ.mul_prod (hz_int_μ.sub hV_int_μ)
      have h4 : Integrable (fun p : ℝ × ℝ => g₁ p.2 * g₂ p.1) (μ.prod μ) :=
        ((hz_int_μ.sub hV_int_μ).mul_prod hV_int_μ).congr (ae_of_all _ fun p => mul_comm _ _)
      have hadd := integral_add ((h1.sub h3).sub h4) h2
      have hsub1 := integral_sub (h1.sub h3) h4
      have hsub2 := integral_sub h1 h3
      dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub1 hsub2
      rw [hrew, hadd, hsub1, hsub2]
      have hi1 : (∫ p : ℝ × ℝ, g₁ p.1 * g₂ p.1 ∂(μ.prod μ)) = ∫ z, g₁ z * g₂ z ∂μ := by
        rw [integral_prod _ h1]; simp [integral_const]
      have hi2 : (∫ p : ℝ × ℝ, g₁ p.2 * g₂ p.2 ∂(μ.prod μ)) = ∫ z, g₁ z * g₂ z ∂μ := by
        rw [integral_prod_symm _ h2]; simp [integral_const]
      have hi3 : (∫ p : ℝ × ℝ, g₁ p.1 * g₂ p.2 ∂(μ.prod μ)) = 0 := by
        rw [integral_prod_mul, hV_mean, zero_mul]
      have hi4 : (∫ p : ℝ × ℝ, g₁ p.2 * g₂ p.1 ∂(μ.prod μ)) = 0 := by
        have h := integral_prod_mul (μ := μ) (ν := μ) g₂ g₁
        have heq : (∫ p : ℝ × ℝ, g₁ p.2 * g₂ p.1 ∂(μ.prod μ)) =
            ∫ p : ℝ × ℝ, g₂ p.1 * g₁ p.2 ∂(μ.prod μ) :=
          integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)
        rw [heq, h, hV_mean, mul_zero]
      rw [hi1, hi2, hi3, hi4]; ring
    linarith
  -- `∫ (z - V z)^2 ∂μ ≤ d` and `∫ (V z - S z)^2 ∂μ ≤ d`
  have hZV_le : (∫ z, (z - V z) ^ 2 ∂μ) ≤ scalarDeficit p := by
    have hdef_eq : scalarDeficit p = 1 - a ^ 2 / 3 := by
      unfold scalarDeficit; dsimp only [a, H]; field_simp [hH_pos.ne']; ring
    have hrew : (fun z => (z - V z) ^ 2) = fun z => z ^ 2 - 2 * (V z * (z - V z)) - (V z) ^ 2 := by
      ext z; ring
    have hVzV : Integrable (fun z => V z * (z - V z)) μ :=
      (hVz_int_μ.sub hV2_int_μ).congr (ae_of_all _ fun z => by dsimp only [Pi.sub_apply]; ring)
    have hsub1 := integral_sub (hz2_int_μ.sub (hVzV.const_mul 2)) hV2_int_μ
    have hsub2 := integral_sub hz2_int_μ (hVzV.const_mul 2)
    dsimp only [Pi.sub_apply] at hsub1 hsub2
    rw [hrew, hsub1, hsub2, integral_const_mul, hz2_mean_μ, hV_sq, hdef_eq]
    linarith
  have hVS_le : (∫ z, (V z - S z) ^ 2 ∂μ) ≤ scalarDeficit p := by
    have hrew : (fun z => (V z - S z) ^ 2) = fun z => ((Real.sqrt 3 - a) / a) ^ 2 * (V z) ^ 2 := by
      ext z; dsimp only [V, S]; field_simp [ha_pos.ne']; ring
    rw [hrew, integral_const_mul, hV_sq]
    have hcalc : ((Real.sqrt 3 - a) / a) ^ 2 * (a ^ 2 / 3) = (Real.sqrt 3 - a) ^ 2 / 3 := by
      field_simp [ha_pos.ne']
    rw [hcalc]
    have hdef_eq : scalarDeficit p = 1 - a ^ 2 / 3 := by
      unfold scalarDeficit; dsimp only [a, H]; field_simp [hH_pos.ne']; ring
    have hdiff : Real.sqrt 3 - a ≤ Real.sqrt 3 * scalarDeficit p := by
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hprod : (Real.sqrt 3 - a) * (Real.sqrt 3 + a) = 3 * scalarDeficit p := by
        rw [hdef_eq]; nlinarith
      have hpos : Real.sqrt 3 ≤ Real.sqrt 3 + a := by linarith
      have hle : (Real.sqrt 3 - a) * Real.sqrt 3 ≤ (Real.sqrt 3 - a) * (Real.sqrt 3 + a) :=
        mul_le_mul_of_nonneg_left hpos (sub_nonneg.mpr ha_le)
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    have hsq := mul_self_le_mul_self (sub_nonneg.mpr ha_le) hdiff
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hd_le1 : scalarDeficit p ≤ 1 := by rw [hdef_eq]; nlinarith [sq_nonneg a]
    nlinarith
  have hZS_le : (∫ z, (z - S z) ^ 2 ∂μ) ≤ 4 * scalarDeficit p := by
    have hZV_int : Integrable (fun z => (z - V z) ^ 2) μ :=
      ((hz2_int_μ.add hV2_int_μ).const_mul 2).mono' ((continuous_id.sub hV_cont).pow 2).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (z + V z)])
    have hVS_int : Integrable (fun z => (V z - S z) ^ 2) μ :=
      (hV2_int_μ.const_mul (((Real.sqrt 3 - a) / a) ^ 2)).congr (ae_of_all _ fun z => by
        dsimp only [V, S]; field_simp [ha_pos.ne']; ring)
    have hZS_int : Integrable (fun z => (z - S z) ^ 2) μ :=
      ((hZV_int.add hVS_int).const_mul 2).mono' ((continuous_id.sub hS_cont).pow 2).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
          have : z - S z = (z - V z) + (V z - S z) := by ring
          rw [this]; nlinarith [sq_nonneg ((z - V z) - (V z - S z))])
    have hmono := integral_mono hZS_int ((hZV_int.add hVS_int).const_mul 2) fun z => by
      dsimp only [Pi.add_apply]
      have : z - S z = (z - V z) + (V z - S z) := by ring
      rw [this]; nlinarith [sq_nonneg ((z - V z) - (V z - S z))]
    have hadd := integral_add hZV_int hVS_int
    dsimp only [Pi.add_apply] at hadd hmono
    rw [integral_const_mul, hadd] at hmono
    linarith
  -- Pushforward `(μ.map S) = uniformIntervalMeasure`
  have hS_push : μ.map S = uniformIntervalMeasure := by
    have hS_comp : S = (fun u : ℝ => Real.sqrt 3 * (2 * u - 1)) ∘ F := rfl
    have hlin_m : Measurable (fun u : ℝ => Real.sqrt 3 * (2 * u - 1)) := by fun_prop
    rw [hS_comp, ← Measure.map_map hlin_m hF_cont.measurable, hF_push]
    have : IsFiniteMeasure ((volume.restrict (Icc (0 : ℝ) 1)).map (fun u : ℝ => Real.sqrt 3 * (2 * u - 1))) :=
      ⟨by rw [Measure.map_apply hlin_m MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
        Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    refine Measure.ext_of_Iic _ _ fun t => ?_
    rw [Measure.map_apply hlin_m measurableSet_Iic, Measure.restrict_apply (hlin_m measurableSet_Iic)]
    have hpre : (fun u : ℝ => Real.sqrt 3 * (2 * u - 1)) ⁻¹' Iic t =
        Iic ((t / Real.sqrt 3 + 1) / 2) := by
      ext u; simp only [mem_preimage, mem_Iic]
      have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      constructor <;> intro h
      · have := (le_div_iff₀' h3).mpr h; linarith
      · exact (le_div_iff₀' h3).mp (by linarith)
    rw [hpre]
    have hRHS : uniformIntervalMeasure (Iic t) =
        ENNReal.ofReal (max 0 (min 1 ((t / Real.sqrt 3 + 1) / 2))) := by
      unfold uniformIntervalMeasure
      have hmeas_u : Measurable (fun s : ℝ => ENNReal.ofReal (uniformIntervalDensity s)) := by
        have heq : uniformIntervalDensity =
            (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => 1 / (2 * Real.sqrt 3)) := by
          ext s; simp [uniformIntervalDensity, Set.indicator, abs_le]
        rw [heq]; exact ENNReal.measurable_ofReal.comp (measurable_const.indicator measurableSet_Icc)
      rw [withDensity_apply _ measurableSet_Iic]
      have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hrew : (∫⁻ s in Iic t, ENNReal.ofReal (uniformIntervalDensity s)) =
          ENNReal.ofReal (1 / (2 * Real.sqrt 3)) * volume (Iic t ∩ Icc (-Real.sqrt 3) (Real.sqrt 3)) := by
        have heq : (fun s : ℝ => ENNReal.ofReal (uniformIntervalDensity s)) =
            (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => ENNReal.ofReal (1 / (2 * Real.sqrt 3))) := by
          ext s; by_cases hs : s ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
          · rw [Set.indicator_of_mem hs]; simp [uniformIntervalDensity, abs_le.mpr hs]
          · rw [Set.indicator_of_notMem hs]; simp [uniformIntervalDensity, show ¬ |s| ≤ Real.sqrt 3 by rwa [abs_le]]
        rw [heq, lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
          setLIntegral_const, inter_comm]
      rw [hrew]
      by_cases h1 : t < -Real.sqrt 3
      · have hinter : Iic t ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) = ∅ := by ext s; simp; intro h _; linarith
        have hneg : (t / Real.sqrt 3 + 1) / 2 ≤ 0 := by
          have : t / Real.sqrt 3 < -1 := (div_lt_iff₀ h3).mpr (by linarith); linarith
        rw [hinter, measure_empty, mul_zero, min_eq_right (by linarith), max_eq_left hneg, ENNReal.ofReal_zero]
      · push Not at h1
        by_cases h2 : Real.sqrt 3 ≤ t
        · have hinter : Iic t ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) = Icc (-Real.sqrt 3) (Real.sqrt 3) :=
            inter_eq_right.mpr fun s hs => hs.2.trans h2
          have hge1 : 1 ≤ (t / Real.sqrt 3 + 1) / 2 := by
            have : 1 ≤ t / Real.sqrt 3 := (le_div_iff₀ h3).mpr (by linarith); linarith
          rw [hinter, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), min_eq_left hge1,
            max_eq_right (by norm_num)]
          congr 1; field_simp [h3.ne']; ring
        · push Not at h2
          have hinter : Iic t ∩ Icc (-Real.sqrt 3) (Real.sqrt 3) = Icc (-Real.sqrt 3) t := by
            ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc]
            exact ⟨fun ⟨a, b, _⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a, b.trans h2.le⟩⟩
          have hlo : 0 ≤ (t / Real.sqrt 3 + 1) / 2 := by
            have : -1 ≤ t / Real.sqrt 3 := (le_div_iff₀ h3).mpr (by linarith); linarith
          have hhi : (t / Real.sqrt 3 + 1) / 2 ≤ 1 := by
            have : t / Real.sqrt 3 ≤ 1 := (div_le_iff₀ h3).mpr (by linarith); linarith
          rw [hinter, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), min_eq_right hhi,
            max_eq_right hlo]
          congr 1; field_simp [h3.ne']; ring
    rw [hRHS]
    set u := (t / Real.sqrt 3 + 1) / 2
    by_cases hu0 : u ≤ 0
    · have hinter : Iic u ∩ Icc (0 : ℝ) 1 ⊆ {0} := fun s hs => by
        simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_singleton_iff] at hs ⊢; linarith
      rw [min_eq_right (by linarith), max_eq_left hu0, ENNReal.ofReal_zero]
      exact le_antisymm ((measure_mono hinter).trans (by simp)) bot_le
    · push Not at hu0
      by_cases hu1 : 1 ≤ u
      · have hinter : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 1 := inter_eq_right.mpr fun s hs => hs.2.trans hu1
        rw [hinter, Real.volume_Icc, sub_zero, min_eq_left hu1, max_eq_right (by norm_num)]
      · push Not at hu1
        have hinter : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 u := by
          ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun ⟨a, b, _⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a, b.trans hu1.le⟩⟩
        rw [hinter, Real.volume_Icc, sub_zero, min_eq_right hu1.le, max_eq_right hu0.le]
  -- Lift coupling `(z, S z)` from `ℝ` to `Vec 1`
  let e1 : Vec 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp1 : MeasurePreserving e1 volume volume := volume_preserving_funUnique (Fin 1) ℝ
  -- Direct construction of coupling `π` on `Vec 1 × Vec 1`
  let φ : ℝ → Vec 1 × Vec 1 := fun z => (fun _ => z, fun _ => S z)
  have hφ_m : Measurable φ :=
    (measurable_pi_iff.mpr fun _ => measurable_id).prodMk (measurable_pi_iff.mpr fun _ => hS_cont.measurable)
  let π : Measure (Vec 1 × Vec 1) := μ.map φ
  have hπ_prob : IsProbabilityMeasure π := isProbabilityMeasure_map_of_measurable μ hφ_m
  have hπ1 : π.map Prod.fst = lawOfDensity (fun x : Vec 1 => p (x 0)) := by
    rw [Measure.map_map measurable_fst hφ_m]
    ext s hs
    unfold lawOfDensity
    rw [Measure.map_apply (measurable_fst.comp hφ_m) hs, withDensity_apply _ hs,
      withDensity_apply _ ((measurable_fst.comp hφ_m) hs)]
    have hpre_eq : (Prod.fst ∘ φ) = e1.symm := by ext z i; fin_cases i; rfl
    rw [hpre_eq, ← hmp1.symm.setLIntegral_comp_preimage_emb e1.symm.measurableEmbedding
      (fun x : Vec 1 => ENNReal.ofReal (p (x 0))) s]
    rfl
  have hπ2 : π.map Prod.snd = uniformCubeMeasure 1 := by
    rw [Measure.map_map measurable_snd hφ_m]
    have hcomp : (Prod.snd ∘ φ) = e1.symm ∘ S := by ext z i; fin_cases i; rfl
    rw [hcomp, ← Measure.map_map e1.symm.measurable hS_cont.measurable, hS_push]
    unfold uniformCubeMeasure
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e1.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e1.symm ⁻¹' Set.univ.pi s = s 0 := by
      ext t; simp only [mem_preimage, mem_univ_pi, mem_univ, true_implies]
      exact ⟨fun h => h 0, fun h i => by fin_cases i; exact h⟩
    rw [hpre, Fin.prod_univ_one]
  have hcost_eq : ∀ z : ℝ, eucSqNorm ((φ z).1 - (φ z).2) = (z - S z) ^ 2 := fun z => by
    simp [eucSqNorm, φ]
  have hZS_int : Integrable (fun z : ℝ => (z - S z) ^ 2) μ := by
    have hS_bd : ∀ z, |S z| ≤ Real.sqrt 3 := fun z => by
      dsimp only [S]; rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      have : |2 * F z - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hF_nn z], by linarith [hF_le1 z]⟩
      nlinarith [Real.sqrt_nonneg 3]
    refine ((hz2_int_μ.add (integrable_const (3 : ℝ))).const_mul 2).mono'
      ((continuous_id.sub hS_cont).pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
    have hS2 : (S z) ^ 2 ≤ 3 := by
      rw [← sq_abs (S z)]
      have := mul_self_le_mul_self (abs_nonneg (S z)) (hS_bd z)
      rwa [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), ← sq] at this
    nlinarith [sq_nonneg (z + S z)]
  have hπ_int : Integrable (fun w : Vec 1 × Vec 1 => eucSqNorm (w.1 - w.2)) π :=
    (integrable_map_measure (measurable_eucSqNorm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      hφ_m.aemeasurable).mpr (hZS_int.congr (ae_of_all _ fun z => (hcost_eq z).symm))
  have hπ_cost : (∫ w, eucSqNorm (w.1 - w.2) ∂π) = ∫ z, (z - S z) ^ 2 ∂μ := by
    dsimp only [π]
    rw [integral_map (f := fun w : Vec 1 × Vec 1 => eucSqNorm (w.1 - w.2)) hφ_m.aemeasurable
      (measurable_eucSqNorm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hcost_eq)
  exact (w2SqWith_le_of_coupling (fun x y => eucSqNorm_nonneg _) π hπ1 hπ2 hπ_int).trans
    (hπ_cost.le.trans hZS_le)

/-! ### Part 5: Smooth Scalar Estimates (eqs. (3.3)–(3.6)) -/

private lemma scalar_smooth_r_convex {p : ℝ → ℝ} (hp : ScalarLogConcave p)
    (hp_pos : ∀ z, 0 < p z) :
    ConvexOn ℝ univ (fun z => Real.log (densitySup p / p z)) := by
  obtain ⟨hH_pos, _⟩ := scalarLogConcave_sup_props hp
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simp [smul_eq_mul]
  · rcases hb.eq_or_lt with rfl | hb'
    · have ha1 : a = 1 := by linarith
      subst ha1; simp [smul_eq_mul]
    · have hb_lt : b < 1 := by linarith
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      have hlc := hp.logConcave x y b hb' hb_lt
      have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (hp_pos x) _) (Real.rpow_pos_of_pos (hp_pos y) _)) hlc
      rw [Real.log_mul (Real.rpow_pos_of_pos (hp_pos x) _).ne' (Real.rpow_pos_of_pos (hp_pos y) _).ne',
        Real.log_rpow (hp_pos x), Real.log_rpow (hp_pos y)] at hlog
      simp only [smul_eq_mul, Real.log_div hH_pos.ne' (hp_pos _).ne']
      linarith

private lemma scalar_smooth_tail {p : ℝ → ℝ} (hp : ScalarLogConcave p)
    (hd_le : scalarDeficit p ≤ 1 / 10000) :
    (∫ z in {z : ℝ | 1 / (2 * densitySup p) < |z|}, p z) ≤ 4 * Real.sqrt (scalarDeficit p) := by
    obtain ⟨hH_pos, hH_le, ha_le, hdef_id, hdef_nn, _⟩ := scalar_deficit_identity hp
    set H := densitySup p
    set a := 1 / (2 * H)
    set d := scalarDeficit p
    set σ := Real.sqrt d
    have ha_pos : 0 < a := by positivity
    have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg d
    have hσ_sq : σ ^ 2 = d := Real.sq_sqrt hdef_nn
    have hdef_eq : d = 1 - a ^ 2 / 3 := by
      dsimp only [d, scalarDeficit, a, H]; field_simp [hH_pos.ne']; ring
    have ha2_ge : (29997 : ℝ) / 10000 ≤ a ^ 2 := by linarith
    have ha_ge : (17 : ℝ) / 10 ≤ a := by nlinarith [ha_pos]
    have hH_le_1 : H ≤ 1 / 3 := by
      have : 1 / (2 * H) ≥ 17 / 10 := ha_ge
      rw [ge_iff_le, le_div_iff₀ (by positivity)] at this; linarith
    have hmeas_gt : MeasurableSet {z : ℝ | a < |z|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hnn_in : 0 ≤ ∫ z in Icc (-a) a, (a ^ 2 - z ^ 2) * (H - p z) :=
      setIntegral_nonneg measurableSet_Icc fun z hz =>
        mul_nonneg (by nlinarith [hz.1, hz.2]) (sub_nonneg.mpr (hH_le z))
    have hnn_out : 0 ≤ ∫ z in {z : ℝ | a < |z|}, (z ^ 2 - a ^ 2) * p z :=
      setIntegral_nonneg hmeas_gt fun z hz => by
        have : a < |z| := hz
        have : a ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; nlinarith [abs_nonneg z]
        exact mul_nonneg (by linarith) (hp.nonneg z)
    by_cases hσ0 : σ = 0
    · have hd0 : d = 0 := by rw [← hσ_sq, hσ0]; norm_num
      have hout0 : (∫ z in {z : ℝ | a < |z|}, (z ^ 2 - a ^ 2) * p z) = 0 := by linarith
      have hae0 : ∀ᵐ z ∂(volume.restrict {z : ℝ | a < |z|}), (z ^ 2 - a ^ 2) * p z = 0 := by
        have hint_out : IntegrableOn (fun z => (z ^ 2 - a ^ 2) * p z) {z : ℝ | a < |z|} volume :=
          ((scalarLogConcave_integrable_zpow hp 2).sub (hp.integrable.const_mul (a ^ 2))).integrableOn.congr_fun
            (fun z _ => by dsimp only [Pi.sub_apply]; ring) hmeas_gt
        exact (integral_eq_zero_iff_of_nonneg_ae (by
          filter_upwards [ae_restrict_mem hmeas_gt] with z hz
          have : a < |z| := hz
          have : a ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; nlinarith [abs_nonneg z]
          exact mul_nonneg (by linarith) (hp.nonneg z)) hint_out).mp hout0
      have hp0 : ∀ᵐ z ∂(volume.restrict {z : ℝ | a < |z|}), p z = 0 := by
        filter_upwards [hae0, ae_restrict_mem hmeas_gt] with z hz hgt
        have : a < |z| := hgt
        have hpos : 0 < z ^ 2 - a ^ 2 := by rw [← sq_abs z]; nlinarith [abs_nonneg z]
        exact (mul_eq_zero.mp hz).resolve_left hpos.ne'
      rw [integral_congr_ae hp0, integral_zero, hσ0, mul_zero]
    · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nn (Ne.symm hσ0)
      let S₁ : Set ℝ := {z : ℝ | a < |z| ∧ |z| ≤ a + σ}
      let S₂ : Set ℝ := {z : ℝ | a + σ < |z|}
      have hS₁_m : MeasurableSet S₁ :=
        (measurableSet_lt measurable_const continuous_abs.measurable).inter
          (measurableSet_le continuous_abs.measurable measurable_const)
      have hS₂_m : MeasurableSet S₂ :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hunion : {z : ℝ | a < |z|} = S₁ ∪ S₂ := by
        ext z; simp only [mem_setOf_eq, mem_union, S₁, S₂]
        exact ⟨fun h => by by_cases h' : |z| ≤ a + σ; exact Or.inl ⟨h, h'⟩; exact Or.inr (lt_of_not_ge h'),
          fun h => h.elim And.left (fun h2 => by linarith)⟩
      have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun z h1 h2 => not_lt.mpr h1.2 h2
      rw [hunion, setIntegral_union hdisj hS₂_m hp.integrable.integrableOn hp.integrable.integrableOn]
      have hS₁_sub : S₁ ⊆ Ioc a (a + σ) ∪ Ico (-(a + σ)) (-a) := by
        intro z hz; simp only [S₁, mem_setOf_eq] at hz; rcases le_total 0 z with h0 | h0
        · rw [abs_of_nonneg h0] at hz; exact Or.inl ⟨hz.1, hz.2⟩
        · rw [abs_of_nonpos h0] at hz; exact Or.inr ⟨by linarith [hz.2], by linarith [hz.1]⟩
      have hS₁_vol : (volume S₁).toReal ≤ 2 * σ := by
        have hle := measure_mono (μ := volume) hS₁_sub
        have hu := measure_union_le (μ := volume) (Ioc a (a + σ)) (Ico (-(a + σ)) (-a))
        have h1 : volume (Ioc a (a + σ)) = ENNReal.ofReal σ := by rw [Real.volume_Ioc]; ring_nf
        have h2 : volume (Ico (-(a + σ)) (-a)) = ENNReal.ofReal σ := by rw [Real.volume_Ico]; ring_nf
        have htot : volume S₁ ≤ ENNReal.ofReal (2 * σ) :=
          (hle.trans hu).trans (by rw [h1, h2, ← ENNReal.ofReal_add hσ_nn hσ_nn, two_mul])
        exact (ENNReal.toReal_le_of_le_ofReal (by positivity) htot)
      have hpart1 : (∫ z in S₁, p z) ≤ 2 * H * σ := by
        have hfin : volume S₁ ≠ ⊤ := by
          have : volume S₁ ≤ ENNReal.ofReal (2 * σ) := by
            have := (measure_mono (μ := volume) hS₁_sub).trans (measure_union_le _ _)
            rw [Real.volume_Ioc, Real.volume_Ico] at this
            simpa [show a + σ - a = σ by ring, show -a - -(a + σ) = σ by ring,
              ← ENNReal.ofReal_add hσ_nn hσ_nn, two_mul] using this
          exact ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne this
        calc ∫ z in S₁, p z
            ≤ ∫ _z in S₁, H := setIntegral_mono_on hp.integrable.integrableOn
              (integrableOn_const (hs := hfin)) hS₁_m fun z _ => hH_le z
          _ = (volume S₁).toReal * H := by rw [setIntegral_const, smul_eq_mul, Measure.real]
          _ ≤ (2 * σ) * H := mul_le_mul_of_nonneg_right hS₁_vol hH_pos.le
          _ = 2 * H * σ := by ring
      have hpart2 : (∫ z in S₂, p z) ≤ σ / (2 * a) := by
        have hint_out : IntegrableOn (fun z => (z ^ 2 - a ^ 2) * p z) S₂ volume :=
          ((scalarLogConcave_integrable_zpow hp 2).sub (hp.integrable.const_mul (a ^ 2))).integrableOn.congr_fun
            (fun z _ => by dsimp only [Pi.sub_apply]; ring) hS₂_m
        have h1 : (∫ z in S₂, (2 * a * σ) * p z) ≤ ∫ z in S₂, (z ^ 2 - a ^ 2) * p z := by
          refine setIntegral_mono_on (hp.integrable.const_mul _).integrableOn hint_out hS₂_m fun z hz => ?_
          have hgt : a + σ < |z| := hz
          have hsq : 2 * a * σ ≤ z ^ 2 - a ^ 2 := by rw [← sq_abs z]; nlinarith [sq_nonneg σ]
          exact mul_le_mul_of_nonneg_right hsq (hp.nonneg z)
        rw [integral_const_mul] at h1
        have hsub_out : S₂ ⊆ {z : ℝ | a < |z|} := fun z hz => by
          have hgt : a + σ < |z| := hz; exact show a < |z| by linarith
        have hle_d : (∫ z in S₂, (z ^ 2 - a ^ 2) * p z) ≤ d := by
          have hint_gt : IntegrableOn (fun z => (z ^ 2 - a ^ 2) * p z) {z : ℝ | a < |z|} volume :=
            ((scalarLogConcave_integrable_zpow hp 2).sub (hp.integrable.const_mul (a ^ 2))).integrableOn.congr_fun
              (fun z _ => by dsimp only [Pi.sub_apply]; ring) hmeas_gt
          have h2 := setIntegral_mono_set hint_gt (by
            filter_upwards [ae_restrict_mem hmeas_gt] with z hz
            have : a < |z| := hz
            have : a ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; nlinarith [abs_nonneg z]
            exact mul_nonneg (by linarith) (hp.nonneg z)) (Eventually.of_forall fun _ h => hsub_out h)
          linarith
        rw [le_div_iff₀ (by positivity)]
        have : (∫ z in S₂, p z) * (2 * a) * σ = (2 * a * σ) * ∫ z in S₂, p z := by ring
        nlinarith [hσ_sq]
      have h1 : 2 * H * σ ≤ σ := by nlinarith
      have h2 : σ / (2 * a) ≤ σ := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
private lemma scalar_smooth_interior {p : ℝ → ℝ} (hp : ScalarLogConcave p)
    (hp_c2 : ContDiff ℝ 2 p) (hp_pos : ∀ z, 0 < p z)
    (hd_le : scalarDeficit p ≤ 1 / 10000) :
    let H := densitySup p
    let r : ℝ → ℝ := fun z => Real.log (H / p z)
    ∀ z ∈ Icc (-1 : ℝ) 1, r z + |deriv r z| ≤ 200 * scalarDeficit p := by
    dsimp only
    obtain ⟨hH_pos, hH_le, ha_le, hdef_id, hdef_nn, _⟩ := scalar_deficit_identity hp
    set H := densitySup p
    set a := 1 / (2 * H)
    set d := scalarDeficit p
    let r : ℝ → ℝ := fun z => Real.log (H / p z)
    have ha_pos : 0 < a := by positivity
    have hdef_eq : d = 1 - a ^ 2 / 3 := by
      dsimp only [d, scalarDeficit, a, H]; field_simp [hH_pos.ne']; ring
    have ha2_ge : (29997 : ℝ) / 10000 ≤ a ^ 2 := by linarith
    have ha_ge : (17 : ℝ) / 10 ≤ a := by nlinarith [ha_pos]
    have h3_lt : Real.sqrt 3 < (174 : ℝ) / 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 174 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hH_ge : (1 : ℝ) / 4 ≤ H := by
      have : 1 / (2 * H) ≤ 174 / 100 := ha_le.trans h3_lt.le
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have hmeas_gt : MeasurableSet {z : ℝ | a < |z|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hr_nn : ∀ z, 0 ≤ r z := fun z =>
      Real.log_nonneg ((one_le_div (hp_pos z)).mpr (hH_le z))
    have hr_conv : ConvexOn ℝ univ r := scalar_smooth_r_convex hp hp_pos
    have hr_diff : Differentiable ℝ r := fun z =>
      ((differentiableAt_const H).div (hp_c2.differentiable (by norm_num) z) (hp_pos z).ne').log
        (div_pos hH_pos (hp_pos z)).ne'
    have hnn_out : 0 ≤ ∫ z in {z : ℝ | a < |z|}, (z ^ 2 - a ^ 2) * p z :=
      setIntegral_nonneg hmeas_gt fun z hz => by
        have : a < |z| := hz
        have : a ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; nlinarith [abs_nonneg z]
        exact mul_nonneg (by linarith) (hp.nonneg z)
    have hpt_on : ∀ u v : ℝ, u < v → Icc u v ⊆ Icc (-a) a →
        (∀ z ∈ Icc u v, (1 / 2 : ℝ) ≤ a ^ 2 - z ^ 2) →
        ∃ z₀ ∈ Icc u v, H - p z₀ ≤ (2 / (v - u)) * d := by
      intro u v huv hsub hquad
      by_contra hnone; push Not at hnone
      have hint_in : IntegrableOn (fun z => (a ^ 2 - z ^ 2) * (H - p z)) (Icc (-a) a) volume :=
        (((continuous_const.sub (continuous_pow 2)).mul (continuous_const.sub hp_c2.continuous)).continuousOn).integrableOn_Icc
      have h1 : (∫ z in Icc u v, (1 / 2 : ℝ) * ((2 / (v - u)) * d)) <
          ∫ z in Icc u v, (a ^ 2 - z ^ 2) * (H - p z) := by
        have hcont_g : ContinuousOn (fun z => (a ^ 2 - z ^ 2) * (H - p z)) (Icc u v) :=
          ((continuous_const.sub (continuous_pow 2)).mul (continuous_const.sub hp_c2.continuous)).continuousOn
        have hlt_pt : ∀ z ∈ Icc u v, (1 / 2 : ℝ) * ((2 / (v - u)) * d) < (a ^ 2 - z ^ 2) * (H - p z) := fun z hz => by
          have h1' := hquad z hz
          have h2' := hnone z hz
          nlinarith [sub_nonneg.mpr (hH_le z)]
        have hcompact : IsCompact (Icc u v) := isCompact_Icc
        obtain ⟨z_min, hz_min, hmin⟩ := hcompact.exists_isMinOn ⟨u, left_mem_Icc.mpr huv.le⟩ hcont_g
        have hgap : (1 / 2 : ℝ) * ((2 / (v - u)) * d) < (a ^ 2 - z_min ^ 2) * (H - p z_min) := hlt_pt z_min hz_min
        have hle_min : (∫ _z in Icc u v, (a ^ 2 - z_min ^ 2) * (H - p z_min)) ≤
            ∫ z in Icc u v, (a ^ 2 - z ^ 2) * (H - p z) :=
          setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
            hcont_g.integrableOn_Icc measurableSet_Icc fun z hz => hmin hz
        rw [setIntegral_const, smul_eq_mul, Measure.real,
          Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le)] at hle_min ⊢
        have hstrict := mul_lt_mul_of_pos_left hgap (sub_pos.mpr huv)
        linarith
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le)] at h1
      have hlhs : (v - u) * ((1 / 2 : ℝ) * (2 / (v - u) * d)) = d := by
        field_simp [(sub_pos.mpr huv).ne']
      have hmono := setIntegral_mono_set hint_in (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        exact mul_nonneg (by nlinarith [hz.1, hz.2]) (sub_nonneg.mpr (hH_le z)))
        (Eventually.of_forall fun _ h => hsub h)
      linarith
    obtain ⟨zp, hzp_mem, hzp_bd⟩ := hpt_on (5 / 4) (3 / 2) (by norm_num)
      (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (fun z hz => by nlinarith [hz.1, hz.2])
    obtain ⟨zm, hzm_mem, hzm_bd⟩ := hpt_on (-3 / 2) (-5 / 4) (by norm_num)
      (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (fun z hz => by nlinarith [hz.1, hz.2])
    have hr_of_gap : ∀ z : ℝ, H - p z ≤ 8 * d → r z ≤ 36 * d := by
      intro z hz
      have hpz_ge : (24 / 100 : ℝ) ≤ p z := by linarith
      have hlog : r z ≤ (H - p z) / p z := by
        dsimp only [r]
        have h := Real.log_le_sub_one_of_pos (div_pos hH_pos (hp_pos z))
        have heq : H / p z - 1 = (H - p z) / p z := by field_simp [(hp_pos z).ne']
        rwa [heq] at h
      have hdiv : (H - p z) / p z ≤ (8 * d) / (24 / 100) := by
        exact div_le_div₀ (by linarith) hz (by norm_num) hpz_ge
      linarith
    have hrzp : r zp ≤ 36 * d := hr_of_gap zp (by norm_num at hzp_bd; linarith)
    have hrzm : r zm ≤ 36 * d := hr_of_gap zm (by norm_num at hzm_bd; linarith)
    intro z hz
    have hzm_lt : zm < z := by linarith [hzm_mem.2, hz.1]
    have hzp_gt : z < zp := by linarith [hzp_mem.1, hz.2]
    -- Convexity of `r`: `r z ≤ max (r zm) (r zp) ≤ 36 d`
    have hrz_le : r z ≤ 36 * d := by
      let t : ℝ := (z - zm) / (zp - zm)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hcomb : (1 - t) • zm + t • zp = z := by
        simp only [smul_eq_mul]; dsimp only [t]; field_simp [show zp - zm ≠ 0 by linarith]; ring
      have hc := hr_conv.2 (mem_univ zm) (mem_univ zp) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
      rw [hcomb] at hc
      simp only [smul_eq_mul] at hc
      nlinarith
    -- Derivative bound from convexity: `(r z - r zm) / (z - zm) ≤ deriv r z ≤ (r zp - r z) / (zp - z)`
    have hderiv_le : deriv r z ≤ (r zp - r z) / (zp - z) := by
      have hlim : Tendsto (fun w : ℝ => (r w - r z) / (w - z)) (𝓝[>] z) (𝓝 (deriv r z)) := by
        have hd := (hr_diff z).hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope] at hd
        exact (hd.mono_left (nhdsWithin_mono z (fun w (hw : w ∈ Ioi z) => (hw.ne' : w ∈ ({z} : Set ℝ)ᶜ)))).congr fun w => by
          simp [slope_def_field]
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hzp_gt] with w hw
      exact hr_conv.secant_mono (mem_univ z) (mem_univ w) (mem_univ zp) hw.1.ne' hzp_gt.ne' hw.2.le
    have hderiv_ge : (r z - r zm) / (z - zm) ≤ deriv r z := by
      have hlim : Tendsto (fun w : ℝ => (r w - r z) / (w - z)) (𝓝[<] z) (𝓝 (deriv r z)) := by
        have hd := (hr_diff z).hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope] at hd
        exact (hd.mono_left (nhdsWithin_mono z (fun w (hw : w ∈ Iio z) => (hw.ne : w ∈ ({z} : Set ℝ)ᶜ)))).congr fun w => by
          simp [slope_def_field]
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hzm_lt] with w hw
      have h := hr_conv.secant_mono (mem_univ z) (mem_univ zm) (mem_univ w) hzm_lt.ne hw.2.ne hw.1.le
      have heq1 : (r zm - r z) / (zm - z) = (r z - r zm) / (z - zm) := by
        field_simp [show zm - z ≠ 0 by linarith, show z - zm ≠ 0 by linarith]; ring
      rwa [heq1] at h
    have hupper_d : deriv r z ≤ 144 * d := by
      have h1 : (r zp - r z) / (zp - z) ≤ (36 * d) / (1 / 4) := by
        exact div_le_div₀ (by linarith) (by linarith [hr_nn z]) (by norm_num) (by linarith [hzp_mem.1, hz.2])
      linarith
    have hlower_d : -(144 * d) ≤ deriv r z := by
      have h1 : -(36 * d) / (1 / 4) ≤ (r z - r zm) / (z - zm) := by
        have hnum : -(36 * d) ≤ r z - r zm := by linarith [hr_nn z]
        have hden : (1 / 4 : ℝ) ≤ z - zm := by linarith [hzm_mem.2, hz.1]
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      linarith
    have habs_d : |deriv r z| ≤ 144 * d := abs_le.mpr ⟨hlower_d, hupper_d⟩
    linarith
private lemma scalar_smooth_far_pos {p : ℝ → ℝ} (hp : ScalarLogConcave p)
    (hp_c2 : ContDiff ℝ 2 p) (hp_pos : ∀ z, 0 < p z)
    {H a d σ : ℝ} (hH_pos : 0 < H) (hH_le : ∀ z, p z ≤ H)
    (ha_le : a ≤ Real.sqrt 3) (ha_ge : (17 : ℝ) / 10 ≤ a)
    (h3_lt : Real.sqrt 3 < (174 : ℝ) / 100) (hH_ge : (1 : ℝ) / 4 ≤ H)
    (hdef_nn : 0 ≤ d) (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1 / 100) (hσ_eq : σ = Real.sqrt d)
    (hdef_id : d = (∫ z in Icc (-a) a, (a ^ 2 - z ^ 2) * (H - p z)) +
      ∫ z in {z : ℝ | a < |z|}, (z ^ 2 - a ^ 2) * p z)
    (w : ℝ) (hw2 : 2 ≤ w) :
    (1 / 1000) * (1 + w) / σ ≤ Real.log (H / p w) := by
  let L : ℝ := 20
  let rq : ℝ → ℝ := fun t => Real.log (H / p t)
  have hrq_nn : ∀ t, 0 ≤ rq t := fun t => Real.log_nonneg ((one_le_div (hp_pos t)).mpr (hH_le t))
  have hrq_conv : ConvexOn ℝ univ rq := by
    refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ hsum => ?_⟩
    simp only [smul_eq_mul, rq]
    rcases ht₁.eq_or_lt with rfl | ht1p
    · have : t₂ = 1 := by linarith
      subst this; simp
    rcases ht₂.eq_or_lt with rfl | ht2p
    · have : t₁ = 1 := by linarith
      subst this; simp
    have hlc := hp.logConcave x y t₂ ht2p (by linarith)
    rw [show 1 - t₂ = t₁ by linarith] at hlc
    have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (hp_pos x) t₁) (Real.rpow_pos_of_pos (hp_pos y) t₂)) hlc
    rw [Real.log_mul (Real.rpow_pos_of_pos (hp_pos x) t₁).ne' (Real.rpow_pos_of_pos (hp_pos y) t₂).ne',
      Real.log_rpow (hp_pos x), Real.log_rpow (hp_pos y)] at hlog
    rw [Real.log_div hH_pos.ne' (hp_pos _).ne', Real.log_div hH_pos.ne' (hp_pos x).ne',
      Real.log_div hH_pos.ne' (hp_pos y).ne']
    have hHsum : t₁ * Real.log H + t₂ * Real.log H = Real.log H := by
      rw [← add_mul, hsum, one_mul]
    linarith
  have hq_in_int : IntegrableOn (fun t => (a ^ 2 - t ^ 2) * (H - p t)) (Icc (-a) a) volume :=
    (((continuous_const (y := a ^ 2)).sub (continuous_pow 2)).mul
      ((continuous_const (y := H)).sub hp_c2.continuous)).continuousOn.integrableOn_Icc
  have hq_out_int : IntegrableOn (fun t => (t ^ 2 - a ^ 2) * p t) {t : ℝ | a < |t|} volume := by
    have hrew : (fun t => (t ^ 2 - a ^ 2) * p t) = fun t => t ^ 2 * p t - a ^ 2 * p t := by ext t; ring
    rw [hrew]; exact ((scalarLogConcave_integrable_zpow hp 2).sub (hp.integrable.const_mul (a ^ 2))).integrableOn
  have hex1 : ∃ z₁ ∈ Icc (a - L * σ) (a - σ), H - p z₁ ≤ H / 2 := by
    by_contra h; push Not at h
    have hsub : Icc (a - L * σ) (a - σ) ⊆ Icc (-a) a := fun t ht => ⟨by dsimp only [L] at ht; linarith [ht.1], by linarith [ht.2]⟩
    have hcont : ContinuousOn (fun t => H - p t) (Icc (a - L * σ) (a - σ)) :=
      ((continuous_const (y := H)).sub hp_c2.continuous).continuousOn
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨a - σ, right_mem_Icc.mpr (by dsimp only [L]; linarith)⟩ hcont
    have hgt : H / 2 < H - p t₀ := h t₀ ht₀
    have hle : (∫ _t in Icc (a - L * σ) (a - σ), (H - p t₀)) ≤ ∫ t in Icc (a - L * σ) (a - σ), (H - p t) :=
      setIntegral_mono_on (integrableOn_const (μ := volume) (hs := measure_Icc_lt_top.ne))
        hcont.integrableOn_Icc measurableSet_Icc fun t ht => hmin ht
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by dsimp only [L]; linarith),
      show a - σ - (a - L * σ) = 19 * σ by dsimp only [L]; ring] at hle
    have hwt : 3 * σ * (∫ t in Icc (a - L * σ) (a - σ), (H - p t)) ≤
        ∫ t in Icc (-a) a, (a ^ 2 - t ^ 2) * (H - p t) := by
      rw [← integral_const_mul]
      have h1 : (∫ t in Icc (a - L * σ) (a - σ), 3 * σ * (H - p t)) ≤
          ∫ t in Icc (a - L * σ) (a - σ), (a ^ 2 - t ^ 2) * (H - p t) :=
        setIntegral_mono_on (hcont.integrableOn_Icc.const_mul (3 * σ))
          (hq_in_int.mono_set hsub) measurableSet_Icc fun t ht => by
            have hnn : 0 ≤ H - p t := sub_nonneg.mpr (hH_le t)
            have ht_pos : 0 ≤ t := by dsimp only [L] at ht; linarith [ht.1]
            have hgap : 3 * σ ≤ a ^ 2 - t ^ 2 := by nlinarith [ht.2, ha_ge, hσ_le, hσ_pos]
            exact mul_le_mul_of_nonneg_right hgap hnn
      have h2 := setIntegral_mono_set hq_in_int
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            exact mul_nonneg (by nlinarith [ht.1, ht.2]) (sub_nonneg.mpr (hH_le t)))
        (Eventually.of_forall fun _ h => hsub h)
      exact h1.trans h2
    have htail_nn : 0 ≤ ∫ t in {t : ℝ | a < |t|}, (t ^ 2 - a ^ 2) * p t :=
      setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable) fun t ht => by
        have hsq : a ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith [show a < |t| from ht]
        exact mul_nonneg (by linarith) (hp.nonneg t)
    have hbd_in : (∫ t in Icc (a - L * σ) (a - σ), (H - p t)) ≤ σ / 3 := by
      have hdsq : d = σ ^ 2 := by rw [hσ_eq, Real.sq_sqrt hdef_nn]
      have : 3 * σ * (∫ t in Icc (a - L * σ) (a - σ), (H - p t)) ≤ σ ^ 2 := by linarith
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith
    have hstrict : 19 * σ * (H / 2) < 19 * σ * (H - p t₀) :=
      mul_lt_mul_of_pos_left hgt (by positivity)
    have hlow : σ / 3 < 19 * σ * (H / 2) := by nlinarith [hH_ge, hσ_pos]
    linarith
  have hex2 : ∃ z₂ ∈ Icc (a + σ) (a + L * σ), p z₂ ≤ H / 4 := by
    by_contra h; push Not at h
    have hsub : Icc (a + σ) (a + L * σ) ⊆ {t : ℝ | a < |t|} := fun t ht => by
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [mem_setOf_eq, abs_of_pos ht_pos]; linarith [ht.1]
    obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := a + σ) (b := a + L * σ)).exists_isMinOn
      ⟨a + σ, left_mem_Icc.mpr (by dsimp only [L]; linarith)⟩ hp_c2.continuous.continuousOn
    have hgt : H / 4 < p t₀ := h t₀ ht₀
    have hle : (∫ _t in Icc (a + σ) (a + L * σ), p t₀) ≤ ∫ t in Icc (a + σ) (a + L * σ), p t :=
      setIntegral_mono_on (integrableOn_const (μ := volume) (hs := measure_Icc_lt_top.ne))
        hp.integrable.integrableOn measurableSet_Icc fun t ht => hmin ht
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by dsimp only [L]; linarith),
      show a + L * σ - (a + σ) = 19 * σ by dsimp only [L]; ring] at hle
    have hwt : 3 * σ * (∫ t in Icc (a + σ) (a + L * σ), p t) ≤
        ∫ t in {t : ℝ | a < |t|}, (t ^ 2 - a ^ 2) * p t := by
      rw [← integral_const_mul]
      have h1 : (∫ t in Icc (a + σ) (a + L * σ), 3 * σ * p t) ≤
          ∫ t in Icc (a + σ) (a + L * σ), (t ^ 2 - a ^ 2) * p t :=
        setIntegral_mono_on (hp.integrable.integrableOn.const_mul (3 * σ))
          (hq_out_int.mono_set hsub) measurableSet_Icc fun t ht => by
            have hgap : 3 * σ ≤ t ^ 2 - a ^ 2 := by nlinarith [ht.1, ha_ge, hσ_pos]
            exact mul_le_mul_of_nonneg_right hgap (hp.nonneg t)
      have h2 := setIntegral_mono_set hq_out_int
        (by filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const continuous_abs.measurable)] with t ht
            have hsq : a ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith [show a < |t| from ht]
            exact mul_nonneg (by linarith) (hp.nonneg t))
        (Eventually.of_forall fun _ h => hsub h)
      exact h1.trans h2
    have hin_nn : 0 ≤ ∫ t in Icc (-a) a, (a ^ 2 - t ^ 2) * (H - p t) :=
      setIntegral_nonneg measurableSet_Icc fun t ht =>
        mul_nonneg (by nlinarith [ht.1, ht.2]) (sub_nonneg.mpr (hH_le t))
    have hbd_out : (∫ t in Icc (a + σ) (a + L * σ), p t) ≤ σ / 3 := by
      have hdsq : d = σ ^ 2 := by rw [hσ_eq, Real.sq_sqrt hdef_nn]
      have : 3 * σ * (∫ t in Icc (a + σ) (a + L * σ), p t) ≤ σ ^ 2 := by linarith
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith
    have hstrict : 19 * σ * (H / 4) < 19 * σ * p t₀ :=
      mul_lt_mul_of_pos_left hgt (by positivity)
    have hlow : σ / 3 < 19 * σ * (H / 4) := by nlinarith [hH_ge, hσ_pos]
    linarith
  rcases hex1 with ⟨z₁, hz₁, hz₁_bd⟩
  rcases hex2 with ⟨z₂, hz₂, hz₂_bd⟩
  have hgap_r : Real.log 2 ≤ rq z₂ - rq z₁ := by
    have hr1 : rq z₁ ≤ Real.log 2 := by
      dsimp only [rq]; apply Real.log_le_log (div_pos hH_pos (hp_pos z₁))
      rw [div_le_iff₀ (hp_pos z₁)]; linarith
    have hr2 : Real.log 4 ≤ rq z₂ := by
      dsimp only [rq]; apply Real.log_le_log (by norm_num)
      rw [le_div_iff₀ (hp_pos z₂)]; linarith
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hz12 : z₁ < z₂ := by linarith [hz₁.2, hz₂.1]
  have hz2w : z₂ < w := by dsimp only [L] at hz₂; linarith [hz₂.2, ha_le, h3_lt]
  have hsec := hrq_conv.secant_mono (mem_univ z₁) (mem_univ z₂) (mem_univ w) hz12.ne' (by linarith) hz2w.le
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hslope : 1 / (80 * σ) ≤ (rq w - rq z₁) / (w - z₁) := by
    have hden : z₂ - z₁ ≤ 40 * σ := by dsimp only [L] at hz₁ hz₂; linarith [hz₁.1, hz₂.2]
    have h1 : (1 / 2 : ℝ) / (40 * σ) ≤ (rq z₂ - rq z₁) / (z₂ - z₁) :=
      div_le_div₀ (by linarith) (hlog2.trans hgap_r) (by linarith) hden
    have h2 : (1 / 2 : ℝ) / (40 * σ) = 1 / (80 * σ) := by ring
    linarith
  have hdist_w : (1 / 12 : ℝ) * (1 + w) ≤ w - z₁ := by
    have hz1_le : z₁ ≤ 174 / 100 := by linarith [hz₁.2, ha_le, h3_lt]
    nlinarith
  have hrw_ge : (w - z₁) / (80 * σ) ≤ rq w := by
    have h := (le_div_iff₀ (show 0 < w - z₁ by linarith)).mp hslope
    have hrew : 1 / (80 * σ) * (w - z₁) = (w - z₁) / (80 * σ) := by ring
    linarith [hrq_nn z₁]
  have hfinal : (1 / 1000) * (1 + w) / σ ≤ (w - z₁) / (80 * σ) := by
    rw [div_le_div_iff₀ hσ_pos (by positivity)]; nlinarith
  exact hfinal.trans hrw_ge

private lemma scalar_smooth_far {p : ℝ → ℝ} (hp : ScalarLogConcave p)
    (hp_c2 : ContDiff ℝ 2 p) (hp_pos : ∀ z, 0 < p z)
    (hd_le : scalarDeficit p ≤ 1 / 10000) :
    let H := densitySup p
    let σ := Real.sqrt (scalarDeficit p)
    let r : ℝ → ℝ := fun z => Real.log (H / p z)
    ∀ z : ℝ, 2 ≤ |z| → (1 / 1000) * (1 + |z|) / σ ≤ r z := by
    dsimp only
    obtain ⟨hH_pos, hH_le, ha_le, hdef_id, hdef_nn, _⟩ := scalar_deficit_identity hp
    set H := densitySup p
    set a := 1 / (2 * H)
    set d := scalarDeficit p
    set σ := Real.sqrt d
    let r : ℝ → ℝ := fun z => Real.log (H / p z)
    have ha_pos : 0 < a := by positivity
    have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg d
    have hσ_le : σ ≤ 1 / 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 100)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have hdef_eq : d = 1 - a ^ 2 / 3 := by
      dsimp only [d, scalarDeficit, a, H]; field_simp [hH_pos.ne']; ring
    have ha2_ge : (29997 : ℝ) / 10000 ≤ a ^ 2 := by linarith
    have ha_ge : (17 : ℝ) / 10 ≤ a := by nlinarith [ha_pos]
    have h3_lt : Real.sqrt 3 < (174 : ℝ) / 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 174 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hH_ge : (1 : ℝ) / 4 ≤ H := by
      have : 1 / (2 * H) ≤ 174 / 100 := ha_le.trans h3_lt.le
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have hcompl : (Icc (-a) a)ᶜ = {z : ℝ | a < |z|} := by
      ext z; simp only [mem_compl_iff, mem_Icc, mem_setOf_eq, not_and_or, not_le, lt_abs]
      constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
    have hr_nn : ∀ z, 0 ≤ r z := fun z =>
      Real.log_nonneg ((one_le_div (hp_pos z)).mpr (hH_le z))
    have hr_conv : ConvexOn ℝ univ r := scalar_smooth_r_convex hp hp_pos
    have htail_mass : (∫ z in {z : ℝ | a < |z|}, p z) ≤ 4 * σ := scalar_smooth_tail hp hd_le
    intro z hz2
    by_cases hσ0 : σ = 0
    · rw [hσ0, div_zero]; exact hr_nn z
    · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nn (Ne.symm hσ0)
      -- Mass deficit inside `[-a, a]`: `∫_{|z| ≤ a} (H - p) = ∫_{|z| > a} p ≤ 4 σ`
      have hin_gap : (∫ t in Icc (-a) a, (H - p t)) ≤ 4 * σ := by
        have h1 : (∫ t in Icc (-a) a, (H - p t)) = 1 - ∫ t in Icc (-a) a, p t := by
          rw [integral_sub (integrableOn_const (hs := measure_Icc_lt_top.ne)) hp.integrable.integrableOn,
            setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith), show a - -a = 2 * a by ring,
            show 2 * a * H = 1 by dsimp only [a]; field_simp [hH_pos.ne']]
        have h2 := integral_add_compl (s := Icc (-a) a) measurableSet_Icc hp.integrable
        rw [hcompl, hp.mass] at h2
        linarith
      let L : ℝ := 20
      have hLσ_lt : L * σ ≤ 1 / 5 := by dsimp only [L]; linarith
      rcases le_total 0 z with h0 | h0
      · rw [abs_of_nonneg h0] at hz2 ⊢
        exact scalar_smooth_far_pos hp hp_c2 hp_pos hH_pos hH_le ha_le ha_ge h3_lt hH_ge
          hdef_nn hσ_pos hσ_le rfl hdef_id z hz2
      · rw [abs_of_nonpos h0] at hz2 ⊢
        let q : ℝ → ℝ := fun t => p (-t)
        have hq : ScalarLogConcave q := by
          refine ⟨fun t => hp.nonneg (-t), hp.integrable.comp_neg, ?_, ?_, ?_, ?_⟩
          · simpa [q] using (integral_neg_eq_self p volume).trans hp.mass
          · intro x y t ht0 ht1
            have := hp.logConcave (-x) (-y) t ht0 ht1
            simpa [q, mul_neg, neg_add, add_comm] using this
          · have hneg : (∫ t : ℝ, t * p (-t)) = -(∫ t : ℝ, t * p t) := by
              have h1 := integral_neg_eq_self (fun t : ℝ => t * p t) volume
              simp only [neg_mul, integral_neg] at h1; linarith
            dsimp only [q]; rw [hneg, hp.mean_zero, neg_zero]
          · have hneg : (∫ t : ℝ, t ^ 2 * p (-t)) = ∫ t : ℝ, t ^ 2 * p t := by
              have h1 := integral_neg_eq_self (fun t : ℝ => t ^ 2 * p t) volume
              simpa [neg_sq] using h1
            dsimp only [q]; rw [hneg, hp.var_one]
        have hq_c2 : ContDiff ℝ 2 q := hp_c2.comp contDiff_neg
        have hq_pos : ∀ t, 0 < q t := fun t => hp_pos (-t)
        have hq_def : d = (∫ t in Icc (-a) a, (a ^ 2 - t ^ 2) * (H - q t)) +
            ∫ t in {t : ℝ | a < |t|}, (t ^ 2 - a ^ 2) * q t := by
          have hin_eq : (∫ t in Icc (-a) a, (a ^ 2 - t ^ 2) * (H - q t)) =
              ∫ t in Icc (-a) a, (a ^ 2 - t ^ 2) * (H - p t) := by
            have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
              (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t => (a ^ 2 - t ^ 2) * (H - p t)) (Icc (-a) a)
            have hpre : (Neg.neg ⁻¹' Icc (-a) a) = Icc (-a) a := by
              ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
            rw [hpre] at h; rw [← h]
            refine setIntegral_congr_fun measurableSet_Icc fun t _ => by simp [q]
          have hout_eq : (∫ t in {t : ℝ | a < |t|}, (t ^ 2 - a ^ 2) * q t) =
              ∫ t in {t : ℝ | a < |t|}, (t ^ 2 - a ^ 2) * p t := by
            have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
              (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t => (t ^ 2 - a ^ 2) * p t) {t : ℝ | a < |t|}
            have hpre : (Neg.neg ⁻¹' {t : ℝ | a < |t|}) = {t : ℝ | a < |t|} := by ext t; simp
            rw [hpre] at h; rw [← h]
            refine setIntegral_congr_fun (measurableSet_lt measurable_const continuous_abs.measurable) fun t _ => by simp [q]
          rw [hin_eq, hout_eq]; exact hdef_id
        have hres := scalar_smooth_far_pos hq hq_c2 hq_pos hH_pos (fun t => hH_le (-t)) ha_le ha_ge h3_lt hH_ge
          hdef_nn hσ_pos hσ_le rfl hq_def (-z) hz2
        simpa [q, r] using hres
private lemma scalar_smooth_two_density_T_bound {p : ℝ → ℝ} (hp : ScalarLogConcave p)
    (hp_c2 : ContDiff ℝ 2 p) (hd_le : scalarDeficit p ≤ 1 / 10000) :
    let H := densitySup p
    let T : ℝ → ℝ := fun t => ∫ y in {y : ℝ | t ≤ |y|}, p y
    Integrable (fun z => (H - p z) * T |z|) volume ∧
      (∫ z : ℝ, (H - p z) * T |z|) ≤ 32 * scalarDeficit p := by
    dsimp only
    obtain ⟨hH_pos, hH_le, ha_le, hdef_id, hdef_nn, _⟩ := scalar_deficit_identity hp
    set H := densitySup p
    set a := 1 / (2 * H)
    set d := scalarDeficit p
    set σ := Real.sqrt d
    let T : ℝ → ℝ := fun t => ∫ y in {y : ℝ | t ≤ |y|}, p y
    have ha_pos : 0 < a := by positivity
    have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg d
    have hσ_sq : σ ^ 2 = d := Real.sq_sqrt hdef_nn
    have hdef_eq : d = 1 - a ^ 2 / 3 := by
      dsimp only [d, scalarDeficit, a, H]; field_simp [hH_pos.ne']; ring
    have ha2_ge : (29997 : ℝ) / 10000 ≤ a ^ 2 := by linarith
    have ha_ge : (17 : ℝ) / 10 ≤ a := by nlinarith [ha_pos]
    have hH_le_1 : H ≤ 1 / 3 := by
      have : 1 / (2 * H) ≥ 17 / 10 := ha_ge
      rw [ge_iff_le, le_div_iff₀ (by positivity)] at this; linarith
    have hmeas_gt : MeasurableSet {z : ℝ | a < |z|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hcompl : (Icc (-a) a)ᶜ = {z : ℝ | a < |z|} := by
      ext z; simp only [mem_compl_iff, mem_Icc, mem_setOf_eq, not_and_or, not_le, lt_abs]
      constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
    have hnn_in : 0 ≤ ∫ z in Icc (-a) a, (a ^ 2 - z ^ 2) * (H - p z) :=
      setIntegral_nonneg measurableSet_Icc fun z hz =>
        mul_nonneg (by nlinarith [hz.1, hz.2]) (sub_nonneg.mpr (hH_le z))
    have hnn_out : 0 ≤ ∫ z in {z : ℝ | a < |z|}, (z ^ 2 - a ^ 2) * p z :=
      setIntegral_nonneg hmeas_gt fun z hz => by
        have : a < |z| := hz
        have : a ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; nlinarith [abs_nonneg z]
        exact mul_nonneg (by linarith) (hp.nonneg z)
    have htail_mass : (∫ z in {z : ℝ | a < |z|}, p z) ≤ 4 * σ := scalar_smooth_tail hp hd_le
    have hT_nn : ∀ t, 0 ≤ T t := fun t => setIntegral_nonneg
      (measurableSet_le measurable_const continuous_abs.measurable) fun y _ => hp.nonneg y
    have hT_le1 : ∀ t, T t ≤ 1 := fun t =>
      (setIntegral_le_integral hp.integrable (ae_of_all _ hp.nonneg)).trans_eq hp.mass
    have hT_anti : Antitone T := fun s t hst =>
      setIntegral_mono_set hp.integrable.integrableOn (ae_of_all _ hp.nonneg)
        (Eventually.of_forall fun y (hy : t ≤ |y|) => hst.trans hy)
    have hT_out_int : IntegrableOn (fun z : ℝ => T |z|) {z : ℝ | a < |z|} volume := by
      have hinv2 : IntegrableOn (fun z : ℝ => (1 : ℝ) / z ^ 2) {z : ℝ | a < |z|} volume := by
        have hpos : IntegrableOn (fun z : ℝ => z ^ (-(2 : ℝ))) (Ioi a) volume :=
          integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) ha_pos
        have hi_pos : IntegrableOn (fun z : ℝ => (1 : ℝ) / z ^ 2) (Ioi a) volume :=
          hpos.congr_fun (fun z hz => by
            have hzp : 0 < z := ha_pos.trans (mem_Ioi.mp hz)
            dsimp only
            rw [Real.rpow_neg hzp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div])
            measurableSet_Ioi
        have hi_neg : IntegrableOn (fun z : ℝ => (1 : ℝ) / z ^ 2) (Iio (-a)) volume := by
          have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
            (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi a) (f := fun z : ℝ => (1 : ℝ) / z ^ 2)
          have hpre : (Neg.neg ⁻¹' Ioi a) = Iio (-a) := by ext z; simp [lt_neg]
          rw [hpre] at hmp
          exact (hmp.mpr hi_pos).congr_fun (fun z _ => by simp [Function.comp_apply]) measurableSet_Iio
        have hun : {z : ℝ | a < |z|} = Iio (-a) ∪ Ioi a := by ext z; simp [lt_abs, lt_neg]; tauto
        rw [hun]; exact hi_neg.union hi_pos
      refine hinv2.mono' ((hT_anti.measurable.comp continuous_abs.measurable).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hmeas_gt] with z hz
      rw [Real.norm_of_nonneg (hT_nn |z|)]
      have hgt : a < |z| := hz
      have hz2_pos : 0 < z ^ 2 := by rw [← sq_abs z]; nlinarith [hgt, ha_pos]
      have hmarkov : z ^ 2 * T |z| ≤ 1 := by
        dsimp only [T]; rw [← integral_const_mul, ← hp.var_one]
        have h1 : (∫ y in {y : ℝ | |z| ≤ |y|}, z ^ 2 * p y) ≤ ∫ y in {y : ℝ | |z| ≤ |y|}, y ^ 2 * p y := by
          refine setIntegral_mono_on (hp.integrable.const_mul _).integrableOn
            (scalarLogConcave_integrable_zpow hp 2).integrableOn
            (measurableSet_le measurable_const continuous_abs.measurable) fun y hy => ?_
          have hle : |z| ≤ |y| := hy
          have hsq : z ^ 2 ≤ y ^ 2 := by rw [← sq_abs z, ← sq_abs y]; nlinarith [abs_nonneg z]
          exact mul_le_mul_of_nonneg_right hsq (hp.nonneg y)
        exact h1.trans (setIntegral_le_integral (scalarLogConcave_integrable_zpow hp 2)
          (ae_of_all _ fun y => mul_nonneg (sq_nonneg y) (hp.nonneg y)))
      rw [le_div_iff₀ hz2_pos]; linarith
    have hT_in_int : IntegrableOn (fun z : ℝ => (H - p z) * T |z|) (Icc (-a) a) volume := by
      refine (integrableOn_const (C := H) (hs := measure_Icc_lt_top.ne)).mono'
        (((continuous_const.sub hp_c2.continuous).measurable.mul
          (hT_anti.measurable.comp continuous_abs.measurable)).aestronglyMeasurable) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (hH_le z)) (hT_nn |z|))]
      have h1 : H - p z ≤ H := by linarith [hp.nonneg z]
      have h2 := hT_le1 |z|
      nlinarith [hT_nn |z|, sub_nonneg.mpr (hH_le z)]
    have hT_out_prod : IntegrableOn (fun z : ℝ => (H - p z) * T |z|) {z : ℝ | a < |z|} volume := by
      refine (hT_out_int.const_mul H).mono'
        (((continuous_const.sub hp_c2.continuous).measurable.mul
          (hT_anti.measurable.comp continuous_abs.measurable)).aestronglyMeasurable) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (hH_le z)) (hT_nn |z|))]
      exact mul_le_mul_of_nonneg_right (by linarith [hp.nonneg z]) (hT_nn |z|)
    have hfull_int : Integrable (fun z => (H - p z) * T |z|) volume := by
      rw [← integrableOn_univ, ← union_compl_self (Icc (-a) a), hcompl]
      exact hT_in_int.union hT_out_prod
    have hsplit : (∫ z : ℝ, (H - p z) * T |z|) =
        (∫ z in Icc (-a) a, (H - p z) * T |z|) + ∫ z in {z : ℝ | a < |z|}, (H - p z) * T |z| := by
      rw [← hcompl, integral_add_compl measurableSet_Icc hfull_int]
    have hbd1 : (∫ z in Icc (-a) a, (H - p z) * T |z|) ≤ 18 * d := by
      have hin_gap : (∫ z in Icc (-a) a, (H - p z)) ≤ 4 * σ := by
        have h1 : (∫ z in Icc (-a) a, (H - p z)) = 1 - ∫ z in Icc (-a) a, p z := by
          rw [integral_sub (integrableOn_const (hs := measure_Icc_lt_top.ne)) hp.integrable.integrableOn,
            setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith), show a - -a = 2 * a by ring,
            show 2 * a * H = 1 by dsimp only [a]; field_simp [hH_pos.ne']]
        have h2 := integral_add_compl (s := Icc (-a) a) measurableSet_Icc hp.integrable
        rw [hcompl, hp.mass] at h2; linarith
      have hT_le_in : ∀ z ∈ Icc (-a) a, T |z| ≤ 4 * σ + 2 * H * (a - |z|) := by
        intro z hz
        have habs : |z| ≤ a := abs_le.mpr hz
        let S₁ := {y : ℝ | |z| ≤ |y| ∧ |y| ≤ a}
        have hun : {y : ℝ | |z| ≤ |y|} = S₁ ∪ {y : ℝ | a < |y|} := by
          ext y; simp only [mem_setOf_eq, mem_union, S₁]
          exact ⟨fun h => by by_cases h' : |y| ≤ a; exact Or.inl ⟨h, h'⟩; exact Or.inr (lt_of_not_ge h'),
            fun h => h.elim And.left (fun h2 => by linarith)⟩
        have hdisj : Disjoint S₁ {y : ℝ | a < |y|} := Set.disjoint_left.mpr fun y h1 h2 => not_lt.mpr h1.2 h2
        dsimp only [T]
        rw [hun, setIntegral_union hdisj hmeas_gt hp.integrable.integrableOn hp.integrable.integrableOn]
        have hS₁_sub : S₁ ⊆ Icc |z| a ∪ Icc (-a) (-|z|) := by
          intro y hy; simp only [S₁, mem_setOf_eq] at hy; rcases le_total 0 y with h0 | h0
          · rw [abs_of_nonneg h0] at hy; exact Or.inl hy
          · rw [abs_of_nonpos h0] at hy; exact Or.inr ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have hS₁_m : MeasurableSet S₁ :=
          (measurableSet_le measurable_const continuous_abs.measurable).inter
            (measurableSet_le continuous_abs.measurable measurable_const)
        have hvol : volume S₁ ≤ ENNReal.ofReal (2 * (a - |z|)) := by
          have := (measure_mono (μ := volume) hS₁_sub).trans (measure_union_le _ _)
          rw [Real.volume_Icc, Real.volume_Icc, show -|z| - -a = a - |z| by ring,
            ← ENNReal.ofReal_add (sub_nonneg.mpr habs) (sub_nonneg.mpr habs), ← two_mul] at this
          exact this
        have hpart1 : (∫ y in S₁, p y) ≤ 2 * H * (a - |z|) := by
          calc ∫ y in S₁, p y
              ≤ ∫ _y in S₁, H := setIntegral_mono_on hp.integrable.integrableOn
                (integrableOn_const (hs := ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne hvol))
                hS₁_m fun y _ => hH_le y
            _ = (volume S₁).toReal * H := by rw [setIntegral_const, smul_eq_mul, Measure.real]
            _ ≤ (2 * (a - |z|)) * H := mul_le_mul_of_nonneg_right
                (ENNReal.toReal_le_of_le_ofReal (by linarith) hvol) hH_pos.le
            _ = 2 * H * (a - |z|) := by ring
        linarith
      have hmono : (∫ z in Icc (-a) a, (H - p z) * T |z|) ≤
          ∫ z in Icc (-a) a, (4 * σ * (H - p z) + (2 * H / a) * ((a ^ 2 - z ^ 2) * (H - p z))) := by
        refine setIntegral_mono_on hT_in_int
          (((continuous_const.mul (continuous_const.sub hp_c2.continuous)).add
            (continuous_const.mul ((continuous_const.sub (continuous_pow 2)).mul
              (continuous_const.sub hp_c2.continuous)))).continuousOn.integrableOn_Icc)
          measurableSet_Icc fun z hz => ?_
        have h1 := hT_le_in z hz
        have h2 : a - |z| ≤ (a ^ 2 - z ^ 2) / a := by
          rw [le_div_iff₀ ha_pos]; rw [← sq_abs z]; nlinarith [abs_nonneg z, abs_le.mpr hz]
        have hnn : 0 ≤ H - p z := sub_nonneg.mpr (hH_le z)
        have hmul := mul_le_mul_of_nonneg_left h1 hnn
        have h3 : (H - p z) * (2 * H * (a - |z|)) ≤ (2 * H / a) * ((a ^ 2 - z ^ 2) * (H - p z)) := by
          have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hnn (by positivity : 0 ≤ 2 * H))
          have heq : (H - p z) * (2 * H) * ((a ^ 2 - z ^ 2) / a) =
              (2 * H / a) * ((a ^ 2 - z ^ 2) * (H - p z)) := by ring
          linarith
        linarith
      have hadd_in := integral_add
        (((continuous_const (y := 4 * σ)).mul ((continuous_const (y := H)).sub hp_c2.continuous)).continuousOn.integrableOn_Icc (μ := volume) (a := -a) (b := a))
        (((continuous_const (y := 2 * H / a)).mul (((continuous_const (y := a ^ 2)).sub (continuous_pow 2)).mul
          ((continuous_const (y := H)).sub hp_c2.continuous))).continuousOn.integrableOn_Icc (μ := volume) (a := -a) (b := a))
      dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at hadd_in
      rw [hadd_in, integral_const_mul, integral_const_mul] at hmono
      have hterm1 : 4 * σ * ∫ z in Icc (-a) a, (H - p z) ≤ 16 * d := by
        have := mul_le_mul_of_nonneg_left hin_gap (by positivity : 0 ≤ 4 * σ)
        nlinarith [hσ_sq]
      have hterm2 : (2 * H / a) * ∫ z in Icc (-a) a, (a ^ 2 - z ^ 2) * (H - p z) ≤ 2 * d := by
        have hc : 2 * H / a ≤ 2 := by rw [div_le_iff₀ ha_pos]; linarith
        have hi : (∫ z in Icc (-a) a, (a ^ 2 - z ^ 2) * (H - p z)) ≤ d := by linarith
        nlinarith
      linarith
    have hbd2 : (∫ z in {z : ℝ | a < |z|}, (H - p z) * T |z|) ≤ 2 * d := by
      have h1 : (∫ z in {z : ℝ | a < |z|}, (H - p z) * T |z|) ≤ H * ∫ z in {z : ℝ | a < |z|}, T |z| := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hT_out_prod (hT_out_int.const_mul H) hmeas_gt fun z _ =>
          mul_le_mul_of_nonneg_right (by linarith [hp.nonneg z]) (hT_nn |z|)
      have hton : (∫ z in {z : ℝ | a < |z|}, T |z|) = 2 * ∫ y in {y : ℝ | a < |y|}, (|y| - a) * p y := by
        have hlhs : ENNReal.ofReal (∫ z in {z : ℝ | a < |z|}, T |z|) =
            ∫⁻ z in {z : ℝ | a < |z|}, ∫⁻ y in {y : ℝ | |z| ≤ |y|}, ENNReal.ofReal (p y) := by
          rw [ofReal_integral_eq_lintegral_ofReal hT_out_int (ae_of_all _ fun z => hT_nn |z|)]
          refine setLIntegral_congr_fun hmeas_gt fun z _ => ?_
          rw [ofReal_integral_eq_lintegral_ofReal hp.integrable.integrableOn (ae_of_all _ hp.nonneg)]
        have hind_eq : (∫⁻ z in {z : ℝ | a < |z|}, ∫⁻ y in {y : ℝ | |z| ≤ |y|}, ENNReal.ofReal (p y)) =
            ∫⁻ y in {y : ℝ | a < |y|}, ENNReal.ofReal (2 * (|y| - a) * p y) := by
          let S_zy : Set (ℝ × ℝ) := {q : ℝ × ℝ | a < |q.1| ∧ |q.1| ≤ |q.2|}
          have hset_m : MeasurableSet S_zy :=
            (measurableSet_lt measurable_const (continuous_abs.comp continuous_fst).measurable).inter
              (measurableSet_le (continuous_abs.comp continuous_fst).measurable
                (continuous_abs.comp continuous_snd).measurable)
          have hfn_m : Measurable (fun q : ℝ × ℝ => S_zy.indicator (fun q => ENNReal.ofReal (p q.2)) q) :=
            (ENNReal.measurable_ofReal.comp (hp_c2.continuous.measurable.comp measurable_snd)).indicator hset_m
          have hL : (∫⁻ z in {z : ℝ | a < |z|}, ∫⁻ y in {y : ℝ | |z| ≤ |y|}, ENNReal.ofReal (p y)) =
              ∫⁻ z : ℝ, ∫⁻ y : ℝ, S_zy.indicator (fun q => ENNReal.ofReal (p q.2)) (z, y) := by
            rw [← lintegral_indicator hmeas_gt]
            refine lintegral_congr fun z => ?_
            by_cases hz : a < |z|
            · rw [Set.indicator_of_mem hz, ← lintegral_indicator (measurableSet_le measurable_const continuous_abs.measurable)]
              refine lintegral_congr fun y => ?_
              by_cases hy : |z| ≤ |y|
              · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (s := S_zy) ⟨hz, hy⟩]
              · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (s := S_zy) (fun h => hy h.2)]
            · rw [Set.indicator_of_notMem hz]
              symm; refine lintegral_eq_zero_iff (hfn_m.comp measurable_prodMk_left) |>.mpr (ae_of_all _ fun y => ?_)
              dsimp only [Function.comp_apply, Pi.zero_apply]
              rw [Set.indicator_of_notMem (s := S_zy) (fun h => hz h.1)]
          rw [hL, lintegral_lintegral_swap (f := fun z y => S_zy.indicator (fun q => ENNReal.ofReal (p q.2)) (z, y))
              hfn_m.aemeasurable, ← lintegral_indicator hmeas_gt]
          refine lintegral_congr fun y => ?_
          by_cases hy : a < |y|
          · rw [Set.indicator_of_mem hy]
            have hfib : (fun z : ℝ => S_zy.indicator (fun q => ENNReal.ofReal (p q.2)) (z, y)) =
                (Ioc a |y| ∪ Ico (-|y|) (-a)).indicator (fun _ => ENNReal.ofReal (p y)) := by
              ext z
              have hiff : (a < |z| ∧ |z| ≤ |y|) ↔ z ∈ Ioc a |y| ∪ Ico (-|y|) (-a) := by
                simp only [mem_union, mem_Ioc, mem_Ico]
                rcases le_total 0 z with h0 | h0
                · rw [abs_of_nonneg h0]; constructor
                  · exact Or.inl
                  · rintro (h | h); exact h; linarith
                · rw [abs_of_nonpos h0]; constructor
                  · intro h; exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
                  · rintro (h | h); linarith; exact ⟨by linarith [h.2], by linarith [h.1]⟩
              by_cases h : a < |z| ∧ |z| ≤ |y|
              · rw [Set.indicator_of_mem (s := S_zy) h, Set.indicator_of_mem (hiff.mp h)]
              · rw [Set.indicator_of_notMem (s := S_zy) h, Set.indicator_of_notMem (fun h' => h (hiff.mpr h'))]
            rw [hfib, lintegral_indicator (measurableSet_Ioc.union measurableSet_Ico), setLIntegral_const]
            have hdisj : Disjoint (Ioc a |y|) (Ico (-|y|) (-a)) :=
              Set.disjoint_left.mpr fun z h1 h2 => by linarith [h1.1, h2.2]
            rw [measure_union hdisj measurableSet_Ico, Real.volume_Ioc, Real.volume_Ico,
              show -a - -|y| = |y| - a by ring, ← ENNReal.ofReal_add (by linarith) (by linarith),
              ← two_mul, ← ENNReal.ofReal_mul (hp.nonneg y), mul_comm (p y)]
          · rw [Set.indicator_of_notMem hy]
            refine lintegral_eq_zero_iff (hfn_m.comp measurable_prodMk_right) |>.mpr (ae_of_all _ fun z => ?_)
            dsimp only [Function.comp_apply, Pi.zero_apply]
            rw [Set.indicator_of_notMem (s := S_zy) (fun h => hy (lt_of_lt_of_le h.1 h.2))]
        have hya_int : IntegrableOn (fun y : ℝ => (|y| - a) * p y) {y : ℝ | a < |y|} volume := by
          refine (scalarLogConcave_integrable_pow hp 1).integrableOn.mono'
            (((continuous_abs.sub continuous_const).mul hp_c2.continuous).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem hmeas_gt] with y hy
          have hgt : a < |y| := hy
          rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (hp.nonneg y)), pow_one]
          exact mul_le_mul_of_nonneg_right (by linarith) (hp.nonneg y)
        have hR_eq : (∫⁻ y in {y : ℝ | a < |y|}, ENNReal.ofReal (2 * (|y| - a) * p y)) =
            ENNReal.ofReal (2 * ∫ y in {y : ℝ | a < |y|}, (|y| - a) * p y) := by
          rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hya_int.const_mul 2) (by
            filter_upwards [ae_restrict_mem hmeas_gt] with y hy
            have : a < |y| := hy; exact mul_nonneg (by norm_num) (mul_nonneg (by linarith) (hp.nonneg y)))]
          refine setLIntegral_congr_fun hmeas_gt fun y _ => by ring_nf
        rw [hind_eq, hR_eq] at hlhs
        exact (ENNReal.ofReal_eq_ofReal_iff
          (setIntegral_nonneg hmeas_gt fun z _ => hT_nn |z|)
          (mul_nonneg (by norm_num) (setIntegral_nonneg hmeas_gt fun y hy =>
            mul_nonneg (by have : a < |y| := hy; linarith) (hp.nonneg y)))).mp hlhs
      have hya_le : 2 * ∫ y in {y : ℝ | a < |y|}, (|y| - a) * p y ≤ d / a := by
        have hint_out : IntegrableOn (fun y => (y ^ 2 - a ^ 2) * p y) {y : ℝ | a < |y|} volume :=
          ((scalarLogConcave_integrable_zpow hp 2).sub (hp.integrable.const_mul (a ^ 2))).integrableOn.congr_fun
            (fun y _ => by dsimp only [Pi.sub_apply]; ring) hmeas_gt
        have hya_int : IntegrableOn (fun y : ℝ => (|y| - a) * p y) {y : ℝ | a < |y|} volume := by
          refine (scalarLogConcave_integrable_pow hp 1).integrableOn.mono'
            (((continuous_abs.sub continuous_const).mul hp_c2.continuous).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem hmeas_gt] with y hy
          have hgt : a < |y| := hy
          rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (hp.nonneg y)), pow_one]
          exact mul_le_mul_of_nonneg_right (by linarith) (hp.nonneg y)
        have hmono : (∫ y in {y : ℝ | a < |y|}, (2 * a) * ((|y| - a) * p y)) ≤
            ∫ y in {y : ℝ | a < |y|}, (y ^ 2 - a ^ 2) * p y := by
          refine setIntegral_mono_on (hya_int.const_mul (2 * a)) hint_out hmeas_gt fun y hy => ?_
          have hgt : a < |y| := hy
          have hsq : 2 * a * (|y| - a) ≤ y ^ 2 - a ^ 2 := by rw [← sq_abs y]; nlinarith [sq_nonneg (|y| - a)]
          have hmul := mul_le_mul_of_nonneg_right hsq (hp.nonneg y)
          linarith
        rw [integral_const_mul] at hmono
        rw [le_div_iff₀ ha_pos]; linarith
      have hH_div : H * (d / a) ≤ 2 * d := by
        have : H / a ≤ 2 := by rw [div_le_iff₀ ha_pos]; linarith
        have : H * (d / a) = (H / a) * d := by ring
        rw [this]; nlinarith
      linarith [mul_le_mul_of_nonneg_left (hton.le.trans hya_le) hH_pos.le]
    exact ⟨hfull_int, by linarith⟩

private lemma scalar_smooth_two_density {p : ℝ → ℝ} (hp : ScalarLogConcave p)
    (hp_c2 : ContDiff ℝ 2 p) (hp_pos : ∀ z, 0 < p z)
    (hd_le : scalarDeficit p ≤ 1 / 10000) :
    let H := densitySup p
    let M : ℝ → ℝ := fun z => H ^ 2 / (p 0 * p z)
    (∫ z : ℝ, ∫ y : ℝ, p z * p y * (min (M z) (M y) - 1)) ≤ 400 * scalarDeficit p := by
    dsimp only
    obtain ⟨hH_pos, hH_le, ha_le, hdef_id, hdef_nn, _⟩ := scalar_deficit_identity hp
    set H := densitySup p
    set a := 1 / (2 * H)
    set d := scalarDeficit p
    set σ := Real.sqrt d
    let r : ℝ → ℝ := fun z => Real.log (H / p z)
    let M : ℝ → ℝ := fun z => H ^ 2 / (p 0 * p z)
    have ha_pos : 0 < a := by positivity
    have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg d
    have hσ_sq : σ ^ 2 = d := Real.sq_sqrt hdef_nn
    have hdef_eq : d = 1 - a ^ 2 / 3 := by
      dsimp only [d, scalarDeficit, a, H]; field_simp [hH_pos.ne']; ring
    have ha2_ge : (29997 : ℝ) / 10000 ≤ a ^ 2 := by linarith
    have ha_ge : (17 : ℝ) / 10 ≤ a := by nlinarith [ha_pos]
    have hH_le_1 : H ≤ 1 / 3 := by
      have : 1 / (2 * H) ≥ 17 / 10 := ha_ge
      rw [ge_iff_le, le_div_iff₀ (by positivity)] at this; linarith
    have hmeas_gt : MeasurableSet {z : ℝ | a < |z|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hcompl : (Icc (-a) a)ᶜ = {z : ℝ | a < |z|} := by
      ext z; simp only [mem_compl_iff, mem_Icc, mem_setOf_eq, not_and_or, not_le, lt_abs]
      constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
    have hnn_in : 0 ≤ ∫ z in Icc (-a) a, (a ^ 2 - z ^ 2) * (H - p z) :=
      setIntegral_nonneg measurableSet_Icc fun z hz =>
        mul_nonneg (by nlinarith [hz.1, hz.2]) (sub_nonneg.mpr (hH_le z))
    have hnn_out : 0 ≤ ∫ z in {z : ℝ | a < |z|}, (z ^ 2 - a ^ 2) * p z :=
      setIntegral_nonneg hmeas_gt fun z hz => by
        have : a < |z| := hz
        have : a ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; nlinarith [abs_nonneg z]
        exact mul_nonneg (by linarith) (hp.nonneg z)
    have htail_mass : (∫ z in {z : ℝ | a < |z|}, p z) ≤ 4 * σ := scalar_smooth_tail hp hd_le
    have hint_reg := scalar_smooth_interior hp hp_c2 hp_pos hd_le
    have hr0 : r 0 ≤ 200 * d := by
      have h := hint_reg 0 ⟨by norm_num, by norm_num⟩
      linarith [abs_nonneg (deriv r 0)]
    have hH0_le : H / p 0 ≤ 1 + 250 * d := by
      have h1 : H / p 0 = Real.exp (r 0) := by dsimp only [r]; rw [Real.exp_log (div_pos hH_pos (hp_pos 0))]
      rw [h1]
      have h2 := Real.exp_le_exp.mpr hr0
      have h3 : Real.exp (200 * d) ≤ 1 + 250 * d := by
        have hsmall : 200 * d ≤ 1 / 50 := by linarith
        have hbound := Real.add_one_le_exp (-(200 * d))
        rw [Real.exp_neg] at hbound
        have hpos : 0 < 1 - 200 * d := by linarith
        have hinv : Real.exp (200 * d) ≤ 1 / (1 - 200 * d) := by
          rw [le_div_iff₀ hpos]
          have := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (200 * d)).le
          rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at this; linarith
        have hrat : 1 / (1 - 200 * d) ≤ 1 + 250 * d := by
          rw [div_le_iff₀ hpos]; nlinarith
        exact hinv.trans hrat
      exact h2.trans h3
    -- Define `T(t) = ∫_{|y| ≥ t} p(y) dy` for `t ≥ 0`
    let T : ℝ → ℝ := fun t => ∫ y in {y : ℝ | t ≤ |y|}, p y
    have hT_nn : ∀ t, 0 ≤ T t := fun t => setIntegral_nonneg
      (measurableSet_le measurable_const continuous_abs.measurable) fun y _ => hp.nonneg y
    have hT_le1 : ∀ t, T t ≤ 1 := fun t =>
      (setIntegral_le_integral hp.integrable (ae_of_all _ hp.nonneg)).trans_eq hp.mass
    -- Pointwise: `p z * p y * (min (M z) (M y) - 1) ≤ (250 d) * p z * p y + (1 + 250 d) * (p z * p y * (min (H / p z) (H / p y) - 1))`
    have hpt_M : ∀ z y : ℝ,
        p z * p y * (min (M z) (M y) - 1) ≤
          250 * d * (p z * p y) + (1 + 250 * d) * (p z * p y * (min (H / p z) (H / p y) - 1)) := by
      intro z y
      have hMz : M z = (H / p 0) * (H / p z) := by dsimp only [M]; ring
      have hMy : M y = (H / p 0) * (H / p y) := by dsimp only [M]; ring
      have hmin : min (M z) (M y) = (H / p 0) * min (H / p z) (H / p y) := by
        rw [hMz, hMy, mul_min_of_nonneg _ _ (div_pos hH_pos (hp_pos 0)).le]
      have hmin_ge1 : 1 ≤ min (H / p z) (H / p y) :=
        le_min ((one_le_div (hp_pos z)).mpr (hH_le z)) ((one_le_div (hp_pos y)).mpr (hH_le y))
      have hstep : min (M z) (M y) - 1 ≤ 250 * d + (1 + 250 * d) * (min (H / p z) (H / p y) - 1) := by
        rw [hmin]
        have := mul_le_mul_of_nonneg_right hH0_le (by linarith : 0 ≤ min (H / p z) (H / p y))
        linarith
      have hmul := mul_le_mul_of_nonneg_left hstep (mul_nonneg (hp.nonneg z) (hp.nonneg y))
      linarith
    -- On `|z| ≤ |y|`, `p z * p y * (min (H / p z) (H / p y) - 1) ≤ (H - p z) * p y`;
    -- on `|y| < |z|`, `≤ (H - p y) * p z`.
    -- Actually, wait: `min (H / p z) (H / p y) ≤ H / p z` ALWAYS and `≤ H / p y` ALWAYS!
    -- So for ALL `(z, y)`:
    -- `p z * p y * (min (H / p z) (H / p y) - 1) ≤ if |z| ≤ |y| then (H - p z) * p y else (H - p y) * p z`!
    have hpt_split : ∀ z y : ℝ,
        p z * p y * (min (H / p z) (H / p y) - 1) ≤
          (if |z| ≤ |y| then (H - p z) * p y else 0) + (if |y| ≤ |z| then (H - p y) * p z else 0) := by
      intro z y
      have h1 : p z * p y * (min (H / p z) (H / p y) - 1) ≤ (H - p z) * p y := by
        have hle := min_le_left (H / p z) (H / p y)
        have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hle 1) (mul_nonneg (hp.nonneg z) (hp.nonneg y))
        have heq : p z * p y * (H / p z - 1) = (H - p z) * p y := by field_simp [(hp_pos z).ne']
        linarith
      have h2 : p z * p y * (min (H / p z) (H / p y) - 1) ≤ (H - p y) * p z := by
        have hle := min_le_right (H / p z) (H / p y)
        have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hle 1) (mul_nonneg (hp.nonneg z) (hp.nonneg y))
        have heq : p z * p y * (H / p y - 1) = (H - p y) * p z := by field_simp [(hp_pos y).ne']
        linarith
      have hnn1 : 0 ≤ (H - p z) * p y := mul_nonneg (sub_nonneg.mpr (hH_le z)) (hp.nonneg y)
      have hnn2 : 0 ≤ (H - p y) * p z := mul_nonneg (sub_nonneg.mpr (hH_le y)) (hp.nonneg z)
      rcases le_total |z| |y| with h | h
      · rw [if_pos h]; split_ifs <;> linarith
      · rw [if_pos h]; split_ifs <;> linarith
    have hT_int_bound : Integrable (fun z => (H - p z) * T |z|) volume ∧
        (∫ z : ℝ, (H - p z) * T |z|) ≤ 32 * d :=
      scalar_smooth_two_density_T_bound hp hp_c2 hd_le
    -- Now integrate `hpt_M` and `hpt_split` over `(z, y) ∈ ℝ × ℝ`!
    have hM_ge1 : ∀ z : ℝ, 1 ≤ M z := fun z => by
      dsimp only [M]
      rw [one_le_div (mul_pos (hp_pos 0) (hp_pos z))]
      nlinarith [hH_le 0, hH_le z, hp_pos 0, hp_pos z]
    have hS1_m : MeasurableSet {q : ℝ × ℝ | |q.1| ≤ |q.2|} :=
      measurableSet_le (continuous_abs.comp continuous_fst).measurable (continuous_abs.comp continuous_snd).measurable
    have hS2_m : MeasurableSet {q : ℝ × ℝ | |q.2| ≤ |q.1|} :=
      measurableSet_le (continuous_abs.comp continuous_snd).measurable (continuous_abs.comp continuous_fst).measurable
    have hterm1_int : Integrable (fun q : ℝ × ℝ => if |q.1| ≤ |q.2| then (H - p q.1) * p q.2 else 0) (volume.prod volume) := by
      have hm : Measurable (fun q : ℝ × ℝ => if |q.1| ≤ |q.2| then (H - p q.1) * p q.2 else 0) :=
        Measurable.ite hS1_m (((continuous_const.sub hp_c2.continuous).comp continuous_fst).measurable.mul
          (hp_c2.continuous.comp continuous_snd).measurable) measurable_const
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hnn : ∀ q : ℝ × ℝ, 0 ≤ if |q.1| ≤ |q.2| then (H - p q.1) * p q.2 else 0 := fun q => by
        split_ifs
        · exact mul_nonneg (sub_nonneg.mpr (hH_le q.1)) (hp.nonneg q.2)
        · exact le_rfl
      have heq : (∫⁻ q : ℝ × ℝ, ‖if |q.1| ≤ |q.2| then (H - p q.1) * p q.2 else 0‖ₑ ∂(volume.prod volume)) =
          ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (if |q.1| ≤ |q.2| then (H - p q.1) * p q.2 else 0) ∂(volume.prod volume) :=
        lintegral_congr fun q => Real.enorm_eq_ofReal (hnn q)
      rw [heq, lintegral_prod (f := fun q : ℝ × ℝ => ENNReal.ofReal (if |q.1| ≤ |q.2| then (H - p q.1) * p q.2 else 0))
        (ENNReal.measurable_ofReal.comp hm).aemeasurable]
      have hfib : ∀ z : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (if |z| ≤ |y| then (H - p z) * p y else 0)) =
          ENNReal.ofReal ((H - p z) * T |z|) := fun z => by
        have hrew : (fun y : ℝ => ENNReal.ofReal (if |z| ≤ |y| then (H - p z) * p y else 0)) =
            ({y : ℝ | |z| ≤ |y|}).indicator (fun y => ENNReal.ofReal ((H - p z) * p y)) := by
          ext y; by_cases h : |z| ≤ |y|
          · rw [if_pos h, Set.indicator_of_mem h]
          · rw [if_neg h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]
        rw [hrew, lintegral_indicator (measurableSet_le measurable_const continuous_abs.measurable),
          ← ofReal_integral_eq_lintegral_ofReal (hp.integrable.const_mul (H - p z)).integrableOn
            (ae_of_all _ fun y => mul_nonneg (sub_nonneg.mpr (hH_le z)) (hp.nonneg y)),
          integral_const_mul]
      simp_rw [hfib]
      rw [← ofReal_integral_eq_lintegral_ofReal hT_int_bound.1
        (ae_of_all _ fun z => mul_nonneg (sub_nonneg.mpr (hH_le z)) (hT_nn |z|))]
      exact ENNReal.ofReal_lt_top
    have hterm2_int : Integrable (fun q : ℝ × ℝ => if |q.2| ≤ |q.1| then (H - p q.2) * p q.1 else 0) (volume.prod volume) := by
      have hswap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      exact hswap.integrable_comp_of_integrable hterm1_int
    have hterm1_val : (∫ q : ℝ × ℝ, (if |q.1| ≤ |q.2| then (H - p q.1) * p q.2 else 0) ∂(volume.prod volume)) =
        ∫ z : ℝ, (H - p z) * T |z| := by
      rw [integral_prod _ hterm1_int]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have hrew : (fun y : ℝ => if |z| ≤ |y| then (H - p z) * p y else 0) =
          ({y : ℝ | |z| ≤ |y|}).indicator (fun y => (H - p z) * p y) := by
        ext y; by_cases h : |z| ≤ |y| <;> simp [Set.indicator, h]
      dsimp only
      rw [hrew, integral_indicator (measurableSet_le measurable_const continuous_abs.measurable),
        integral_const_mul]
    have hterm2_val : (∫ q : ℝ × ℝ, (if |q.2| ≤ |q.1| then (H - p q.2) * p q.1 else 0) ∂(volume.prod volume)) =
        ∫ z : ℝ, (H - p z) * T |z| := by
      rw [integral_prod_symm _ hterm2_int]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have hrew : (fun z : ℝ => if |y| ≤ |z| then (H - p y) * p z else 0) =
          ({z : ℝ | |y| ≤ |z|}).indicator (fun z => (H - p y) * p z) := by
        ext z; by_cases h : |y| ≤ |z| <;> simp [Set.indicator, h]
      dsimp only
      rw [hrew, integral_indicator (measurableSet_le measurable_const continuous_abs.measurable),
        integral_const_mul]
    have hpp_int : Integrable (fun q : ℝ × ℝ => p q.1 * p q.2) (volume.prod volume) :=
      hp.integrable.mul_prod hp.integrable
    have hM_cont : Continuous M :=
      continuous_const.div (continuous_const.mul hp_c2.continuous) fun z => (mul_pos (hp_pos 0) (hp_pos z)).ne'
    have hmain_int : Integrable (fun q : ℝ × ℝ => p q.1 * p q.2 * (min (M q.1) (M q.2) - 1)) (volume.prod volume) := by
      refine ((hpp_int.const_mul (250 * d)).add ((hterm1_int.add hterm2_int).const_mul (1 + 250 * d))).mono'
        ((((hp_c2.continuous.comp continuous_fst).mul (hp_c2.continuous.comp continuous_snd)).mul
          (((hM_cont.comp continuous_fst).min (hM_cont.comp continuous_snd)).sub continuous_const)).aestronglyMeasurable)
        (ae_of_all _ fun q => ?_)
      have hnn : 0 ≤ p q.1 * p q.2 * (min (M q.1) (M q.2) - 1) :=
        mul_nonneg (mul_nonneg (hp.nonneg q.1) (hp.nonneg q.2)) (sub_nonneg.mpr (le_min (hM_ge1 q.1) (hM_ge1 q.2)))
      rw [Real.norm_of_nonneg hnn]
      dsimp only [Pi.add_apply]
      have h1 := hpt_M q.1 q.2
      have h2 := hpt_split q.1 q.2
      have hpos : 0 ≤ 1 + 250 * d := by linarith
      nlinarith
    rw [← integral_prod _ hmain_int]
    have hmono := integral_mono hmain_int
      ((hpp_int.const_mul (250 * d)).add ((hterm1_int.add hterm2_int).const_mul (1 + 250 * d))) fun q => by
        dsimp only [Pi.add_apply]
        have h1 := hpt_M q.1 q.2
        have h2 := hpt_split q.1 q.2
        have hpos : 0 ≤ 1 + 250 * d := by linarith
        nlinarith
    have hadd1 := integral_add (hpp_int.const_mul (250 * d)) ((hterm1_int.add hterm2_int).const_mul (1 + 250 * d))
    have hadd2 := integral_add hterm1_int hterm2_int
    dsimp only [Pi.add_apply] at hmono hadd1 hadd2
    rw [hadd1, integral_const_mul, integral_const_mul, hadd2, hterm1_val, hterm2_val,
      integral_prod_mul, hp.mass, mul_one] at hmono
    have h250 : 1 + 250 * d ≤ 2 := by linarith
    have hT_bd := hT_int_bound.2
    have hT_nn_int : 0 ≤ ∫ z : ℝ, (H - p z) * T |z| :=
      integral_nonneg fun z => mul_nonneg (sub_nonneg.mpr (hH_le z)) (hT_nn |z|)
    nlinarith

/-- **Section 3, eqs. (3.3)–(3.6):** Tail mass, interior regularity of `r = log(H / p)`,
far linear growth, and two-density integral bound for smooth positive `p` with small `d`. -/
theorem scalar_smooth_estimates :
    ∃ (d₀ C₁ C₂ C₃ c₄ C₅ : ℝ),
      0 < d₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < c₄ ∧ 0 < C₅ ∧
      ∀ (p : ℝ → ℝ), ScalarLogConcave p →
        ContDiff ℝ 2 p → (∀ z, 0 < p z) → scalarDeficit p ≤ d₀ →
        let H := densitySup p
        let a := 1 / (2 * H)
        let d := scalarDeficit p
        let σ := Real.sqrt d
        let r : ℝ → ℝ := fun z => Real.log (H / p z)
        let M : ℝ → ℝ := fun z => H ^ 2 / (p 0 * p z)
        (∫ z in {z : ℝ | a < |z|}, p z) ≤ C₁ * σ ∧
        (∀ z ∈ Icc (-1 : ℝ) 1, r z + |deriv r z| ≤ C₂ * d) ∧
        (∀ z : ℝ, 2 ≤ |z| → c₄ * (1 + |z|) / σ ≤ r z) ∧
        (∫ z : ℝ, ∫ y : ℝ, p z * p y * (min (M z) (M y) - 1)) ≤ C₅ * d := by
  refine ⟨1 / 10000, 4, 200, 1, 1 / 1000, 400,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun p hp hp_c2 hp_pos hd_le => ?_⟩
  exact ⟨scalar_smooth_tail hp hd_le,
    scalar_smooth_interior hp hp_c2 hp_pos hd_le,
    scalar_smooth_far hp hp_c2 hp_pos hd_le,
    scalar_smooth_two_density hp hp_c2 hp_pos hd_le⟩

/-! ### Part 6: Lemma 3.1 (`lem:four`, Section 3) -/

private lemma even_scalarLogConcave_antitone {p : ℝ → ℝ} (hp : ScalarLogConcave p)
    (heven : ∀ z, p (-z) = p z) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    p y ≤ p x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hy_pos : 0 < y := by linarith
    let s : ℝ := (x + y) / (2 * y)
    have hs0 : 0 < s := div_pos (by linarith) (by linarith)
    have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hcomb : (1 - s) * (-y) + s * y = x := by dsimp only [s]; field_simp [hy_pos.ne']; ring
    have hlc := hp.logConcave (-y) y s hs0 hs1
    rw [hcomb, heven y] at hlc
    rcases (hp.nonneg y).eq_or_lt with hy0 | hyp
    · rw [← hy0]; exact hp.nonneg x
    · rw [← Real.rpow_add hyp, sub_add_cancel, Real.rpow_one] at hlc
      exact hlc

/-- Elementary 1-variable upper bound for `x^{-1/2}` on `x ≥ 3/4`:
`1 / √x ≤ 1 / √3 - (1 / (6 √3)) (x - 3) + 2 (x - 3)²`. -/
private lemma inv_sqrt_taylor_bound {x : ℝ} (hx : (3 : ℝ) / 4 ≤ x) :
    1 / Real.sqrt x ≤ 1 / Real.sqrt 3 - (1 / (6 * Real.sqrt 3)) * (x - 3) + 2 * (x - 3) ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrt_x : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hxsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
  -- Multiply by `√x * (6 √3) > 0`? Simpler: exact factorization!
  -- `1/√x - 1/√3 + (x - 3)/(6 √3) = (√x - √3)² * (√3 (2 √x + √3) + ...)`
  -- Let `u = √x ≥ √3 / 2`, `r = √3`. Then `x - 3 = u² - r² = (u - r)(u + r)`.
  -- `1/u - 1/r + (u² - r²)/(6 r) = (u - r)² * (u² + 2 r u + 3 r² - 6 r / u ...)` — check!
  -- Actually: `1/u - 1/r + (u² - r²)/(2 r³) = (u - r)² * (u + 2 r) / (2 r³ u)`!!
  -- VERIFY: `(u - r)² (u + 2 r) = (u² - 2 r u + r²)(u + 2 r) = u³ - 3 r² u + 2 r³`
  -- Divide by `2 r³ u`: `u² / (2 r³) - 3 / (2 r) + 1 / u = (u² - r²) / (2 r³) - 1 / r + 1 / u`!!
  -- Since `r³ = 3 √3`, `2 r³ = 6 √3`! EXACT IDENTITY!!
  set u := Real.sqrt x
  set r := Real.sqrt 3
  have hr3 : r ^ 3 = 3 * r := by dsimp only [r]; rw [pow_succ, h3sq]
  have hident : 1 / u - (1 / r - (1 / (6 * r)) * (x - 3)) =
      (u - r) ^ 2 * (u + 2 * r) / (6 * r * u) := by
    have hx_eq : x = u ^ 2 := hxsq.symm
    have h3_eq : (3 : ℝ) = r ^ 2 := h3sq.symm
    rw [hx_eq, h3_eq]
    field_simp [hrt_x.ne', h3_pos.ne']
    nlinarith [h3sq, hr3]
  -- And `(u - r)² * (u + 2 r) / (6 r u) ≤ 2 (u² - r²)² = 2 (u - r)² (u + r)²`!
  -- Cancel `(u - r)² ≥ 0`: need `u + 2 r ≤ 12 r u (u + r)²`!
  -- Since `u ≥ r / 2 ≥ 1/2` and `r ≥ 1`, `12 r u (u + r)² ≥ 12 * 1 * (1/2) * (u + r) * (3/2) ≥ 9 (u + r) ≥ u + 2 r`!
  have hu_ge : (1 / 2 : ℝ) ≤ u := by
    dsimp only [u]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hr_ge : (1 : ℝ) ≤ r := by
    dsimp only [r]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hdom : (u - r) ^ 2 * (u + 2 * r) / (6 * r * u) ≤ 2 * (x - 3) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hfac : (x - 3) ^ 2 = (u - r) ^ 2 * (u + r) ^ 2 := by
      have : x - 3 = (u - r) * (u + r) := by nlinarith [hxsq, h3sq]
      rw [this, mul_pow]
    rw [hfac]
    have hcomp : u + 2 * r ≤ 2 * (u + r) ^ 2 * (6 * r * u) := by
      have h1 : 3 ≤ 6 * r * u := by nlinarith
      have h2 : (u + r) ^ 2 ≥ (3 / 2 : ℝ) * (u + r) := by nlinarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hcomp (sq_nonneg (u - r))
    linarith
  linarith

private lemma lemma_3_1_layer_cake {p : ℝ → ℝ} (hp : ScalarLogConcave p)
    (heven : ∀ z, p (-z) = p z) :
    let H := p 0
    let b : ℝ → ℝ := fun s => sSup {t : ℝ | 0 ≤ t ∧ s ≤ p t}
    ∀ k : ℕ, Even k →
      IntegrableOn (fun s => 2 * b s ^ (k + 1)) (Ioo 0 H) volume ∧
      (∫ s in Ioo 0 H, 2 * b s ^ (k + 1)) = ((k : ℝ) + 1) * ∫ z : ℝ, z ^ k * p z := by
  dsimp only
  obtain ⟨hH_pos, hH_le, _, _, _, _⟩ := scalar_deficit_identity hp
  have hH_eq : densitySup p = p 0 := by
    have hpeak : ∀ z : ℝ, p z ≤ p 0 := fun z => by
      have hlc := hp.logConcave z (-z) (1 / 2) (by norm_num) (by norm_num)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, heven z,
        show (1 / 2 : ℝ) * z + 1 / 2 * -z = 0 by ring, ← Real.sqrt_eq_rpow,
        Real.mul_self_sqrt (hp.nonneg z)] at hlc
      exact hlc
    exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hpeak z))
      (hH_le 0)
  set H := p 0
  have hH_le' : ∀ z, p z ≤ H := fun z => hH_eq ▸ hH_le z
  have hanti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → p y ≤ p x :=
    fun hx hxy => even_scalarLogConcave_antitone hp heven hx hxy
  let b : ℝ → ℝ := fun s => sSup {t : ℝ | 0 ≤ t ∧ s ≤ p t}
  have hb_bdd : ∀ s : ℝ, 0 < s → BddAbove {t : ℝ | 0 ≤ t ∧ s ≤ p t} := fun s hs => by
    rcases scalarLogConcave_superlevel_bounded hp hs with ⟨R, _, hR⟩
    exact ⟨R, fun t ht => (le_abs_self t).trans (hR t ht.2)⟩
  have hb_ne : ∀ s : ℝ, s ≤ H → ({t : ℝ | 0 ≤ t ∧ s ≤ p t}).Nonempty := fun s hs => ⟨0, le_rfl, hs⟩
  have hb_nn : ∀ s : ℝ, 0 < s → s ≤ H → 0 ≤ b s := fun s hs hsH =>
    le_csSup (hb_bdd s hs) ⟨le_rfl, hsH⟩
  have hb_lt_imp : ∀ {s t : ℝ}, 0 < s → s ≤ H → 0 ≤ t → t < b s → s ≤ p t := by
    intro s t hs hsH ht hlt
    rcases exists_lt_of_lt_csSup (hb_ne s hsH) hlt with ⟨u, ⟨_, hsu⟩, htu⟩
    exact hsu.trans (hanti ht htu.le)
  have hb_gt_imp : ∀ {s t : ℝ}, 0 < s → b s < t → p t < s := by
    intro s t hs hgt
    by_contra hle; push Not at hle
    have ht0 : 0 ≤ t := by
      by_contra hneg; push Not at hneg
      have := hle.trans (hH_le' t)
      have := hb_nn s hs this
      linarith
    exact not_le.mpr hgt (le_csSup (hb_bdd s hs) ⟨ht0, hle⟩)
  have hb_anti : AntitoneOn b (Ioo 0 H) := fun s₁ hs₁ s₂ hs₂ h12 =>
    csSup_le_csSup (hb_bdd s₁ hs₁.1) (hb_ne s₂ hs₂.2.le) fun t ht => ⟨ht.1, h12.trans ht.2⟩
  let b_ext : ℝ → ℝ := (Ioo 0 H).indicator b
  have hb_ext_meas : Measurable b_ext := by
    refine measurable_of_Ioi fun c => ?_
    have hsub_meas : ∀ a : ℝ, MeasurableSet {s : ℝ | s ∈ Ioo 0 H ∧ a < b s} := fun a => by
      by_cases hne : ({s : ℝ | s ∈ Ioo 0 H ∧ a < b s}).Nonempty
      · have hbdd : BddAbove {s : ℝ | s ∈ Ioo 0 H ∧ a < b s} := ⟨H, fun s hs => hs.1.2.le⟩
        let s₀ := sSup {s : ℝ | s ∈ Ioo 0 H ∧ a < b s}
        have hs0_leH : s₀ ≤ H := csSup_le hne fun s hs => hs.1.2.le
        have h1 : Ioo 0 s₀ ⊆ {s : ℝ | s ∈ Ioo 0 H ∧ a < b s} := fun s hs => by
          rcases exists_lt_of_lt_csSup hne hs.2 with ⟨s₁, hs₁, hss₁⟩
          exact ⟨⟨hs.1, hs.2.trans_le hs0_leH⟩, hs₁.2.trans_le (hb_anti ⟨hs.1, hs.2.trans_le hs0_leH⟩ hs₁.1 hss₁.le)⟩
        by_cases hmem : s₀ ∈ {s : ℝ | s ∈ Ioo 0 H ∧ a < b s}
        · rw [show {s : ℝ | s ∈ Ioo 0 H ∧ a < b s} = Ioc 0 s₀ from
            Set.Subset.antisymm (fun s hs => ⟨hs.1.1, le_csSup hbdd hs⟩) fun s hs =>
              hs.2.eq_or_lt.elim (fun h => h ▸ hmem) (fun h => h1 ⟨hs.1, h⟩)]
          exact measurableSet_Ioc
        · rw [show {s : ℝ | s ∈ Ioo 0 H ∧ a < b s} = Ioo 0 s₀ from
            Set.Subset.antisymm (fun s hs => ⟨hs.1.1, lt_of_le_of_ne (le_csSup hbdd hs) (fun h => hmem (h ▸ hs))⟩) h1]
          exact measurableSet_Ioo
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact MeasurableSet.empty
    by_cases hc : 0 ≤ c
    · have heq : b_ext ⁻¹' Ioi c = {s : ℝ | s ∈ Ioo 0 H ∧ c < b s} := by
        ext s; simp only [mem_preimage, mem_Ioi, b_ext, mem_setOf_eq]
        by_cases hs : s ∈ Ioo 0 H
        · rw [Set.indicator_of_mem hs]; exact ⟨fun h => ⟨hs, h⟩, And.right⟩
        · rw [Set.indicator_of_notMem hs]; exact ⟨fun h => absurd h (not_lt.mpr hc), fun h => absurd h.1 hs⟩
      rw [heq]; exact hsub_meas c
    · push Not at hc
      have heq : b_ext ⁻¹' Ioi c = (Ioo 0 H)ᶜ ∪ {s : ℝ | s ∈ Ioo 0 H ∧ c < b s} := by
        ext s; simp only [mem_preimage, mem_Ioi, b_ext, mem_union, mem_compl_iff, mem_setOf_eq]
        by_cases hs : s ∈ Ioo 0 H
        · rw [Set.indicator_of_mem hs]; simp [hs]
        · rw [Set.indicator_of_notMem hs]; simp [hs, hc]
      rw [heq]; exact measurableSet_Ioo.compl.union (hsub_meas c)
  intro k hk_even
  have hp_m : Measurable (fun t : ℝ => (Ioi (0 : ℝ)).indicator (fun t => p t) t) := by
    refine measurable_of_Ioi fun c => ?_
    have hsub_m : ∀ a : ℝ, MeasurableSet {t : ℝ | 0 < t ∧ a < p t} := fun a => by
      by_cases hne : ({t : ℝ | 0 < t ∧ a < p t}).Nonempty
      · by_cases ha_pos : 0 < a
        · have hbdd : BddAbove {t : ℝ | 0 < t ∧ a < p t} := by
            rcases scalarLogConcave_superlevel_bounded hp ha_pos with ⟨R, _, hR⟩
            exact ⟨R, fun t ht => (le_abs_self t).trans (hR t ht.2.le)⟩
          let t₀ := sSup {t : ℝ | 0 < t ∧ a < p t}
          have h1 : Ioo 0 t₀ ⊆ {t : ℝ | 0 < t ∧ a < p t} := fun t ht => by
            rcases exists_lt_of_lt_csSup hne ht.2 with ⟨t₁, ht₁, htt₁⟩
            exact ⟨ht.1, ht₁.2.trans_le (hanti ht.1.le htt₁.le)⟩
          by_cases hmem : t₀ ∈ {t : ℝ | 0 < t ∧ a < p t}
          · rw [show {t : ℝ | 0 < t ∧ a < p t} = Ioc 0 t₀ from
              Set.Subset.antisymm (fun t ht => ⟨ht.1, le_csSup hbdd ht⟩) fun t ht =>
                ht.2.eq_or_lt.elim (fun h => h ▸ hmem) (fun h => h1 ⟨ht.1, h⟩)]
            exact measurableSet_Ioc
          · rw [show {t : ℝ | 0 < t ∧ a < p t} = Ioo 0 t₀ from
              Set.Subset.antisymm (fun t ht => ⟨ht.1, lt_of_le_of_ne (le_csSup hbdd ht) (fun h => hmem (h ▸ ht))⟩) h1]
            exact measurableSet_Ioo
        · push Not at ha_pos
          by_cases ha0 : a < 0
          · rw [show {t : ℝ | 0 < t ∧ a < p t} = Ioi 0 from by
              ext t; simp only [mem_setOf_eq, mem_Ioi]; exact ⟨And.left, fun ht => ⟨ht, ha0.trans_le (hp.nonneg t)⟩⟩]
            exact measurableSet_Ioi
          · have ha_eq : a = 0 := le_antisymm ha_pos (not_lt.mp ha0)
            subst ha_eq
            have hu : {t : ℝ | 0 < t ∧ 0 < p t} = ⋃ m : ℕ, {t : ℝ | 0 < t ∧ (1 : ℝ) / ((m : ℝ) + 1) < p t} := by
              ext t; simp only [mem_setOf_eq, mem_iUnion]
              exact ⟨fun ⟨ht, hp_t⟩ => by rcases exists_nat_one_div_lt hp_t with ⟨m, hm⟩; exact ⟨m, ht, hm⟩,
                fun ⟨m, ht, hm⟩ => ⟨ht, lt_trans (by positivity) hm⟩⟩
            rw [hu]
            refine MeasurableSet.iUnion fun m => ?_
            let a' : ℝ := 1 / ((m : ℝ) + 1)
            by_cases hne' : ({t : ℝ | 0 < t ∧ a' < p t}).Nonempty
            · have hbdd : BddAbove {t : ℝ | 0 < t ∧ a' < p t} := by
                rcases scalarLogConcave_superlevel_bounded hp (by positivity : 0 < a') with ⟨R, _, hR⟩
                exact ⟨R, fun t ht => (le_abs_self t).trans (hR t ht.2.le)⟩
              let t₀ := sSup {t : ℝ | 0 < t ∧ a' < p t}
              have h1 : Ioo 0 t₀ ⊆ {t : ℝ | 0 < t ∧ a' < p t} := fun t ht => by
                rcases exists_lt_of_lt_csSup hne' ht.2 with ⟨t₁, ht₁, htt₁⟩
                exact ⟨ht.1, ht₁.2.trans_le (hanti ht.1.le htt₁.le)⟩
              by_cases hmem : t₀ ∈ {t : ℝ | 0 < t ∧ a' < p t}
              · rw [show {t : ℝ | 0 < t ∧ a' < p t} = Ioc 0 t₀ from
                  Set.Subset.antisymm (fun t ht => ⟨ht.1, le_csSup hbdd ht⟩) fun t ht =>
                    ht.2.eq_or_lt.elim (fun h => h ▸ hmem) (fun h => h1 ⟨ht.1, h⟩)]
                exact measurableSet_Ioc
              · rw [show {t : ℝ | 0 < t ∧ a' < p t} = Ioo 0 t₀ from
                  Set.Subset.antisymm (fun t ht => ⟨ht.1, lt_of_le_of_ne (le_csSup hbdd ht) (fun h => hmem (h ▸ ht))⟩) h1]
                exact measurableSet_Ioo
            · rw [Set.not_nonempty_iff_eq_empty.mp hne']; exact MeasurableSet.empty
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact MeasurableSet.empty
    by_cases hc : 0 ≤ c
    · have heq : (Ioi (0 : ℝ)).indicator p ⁻¹' Ioi c = {t : ℝ | 0 < t ∧ c < p t} := by
        ext t; simp only [mem_preimage, mem_Ioi, mem_setOf_eq]
        by_cases ht : 0 < t
        · rw [Set.indicator_of_mem ht]; exact ⟨fun h => ⟨ht, h⟩, And.right⟩
        · rw [Set.indicator_of_notMem ht]; exact ⟨fun h => absurd h (not_lt.mpr hc), fun h => absurd h.1 ht⟩
      rw [heq]; exact hsub_m c
    · push Not at hc
      have heq : (Ioi (0 : ℝ)).indicator p ⁻¹' Ioi c = (Ioi (0 : ℝ))ᶜ ∪ {t : ℝ | 0 < t ∧ c < p t} := by
        ext t; simp only [mem_preimage, mem_Ioi, mem_union, mem_compl_iff, mem_setOf_eq]
        by_cases ht : 0 < t
        · rw [Set.indicator_of_mem ht]; simp [ht]
        · rw [Set.indicator_of_notMem ht]; simp [ht, hc]
      rw [heq]; exact measurableSet_Ioi.compl.union (hsub_m c)
  let E : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Ioo 0 H ∧ 0 < q.2 ∧ q.1 ≤ (Ioi (0 : ℝ)).indicator p q.2}
  have hE_m : MeasurableSet E :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioi.preimage measurable_snd).inter
        (measurableSet_le measurable_fst (hp_m.comp measurable_snd)))
  let Φ : ℝ × ℝ → ℝ≥0∞ := E.indicator (fun q => ENNReal.ofReal (q.2 ^ k))
  have hΦ_m : Measurable Φ :=
    (ENNReal.measurable_ofReal.comp ((continuous_pow k).comp continuous_snd).measurable).indicator hE_m
  have hLHS : (∫⁻ s : ℝ, ∫⁻ t : ℝ, Φ (s, t)) =
      ∫⁻ s in Ioo 0 H, ENNReal.ofReal (b s ^ (k + 1) / ((k : ℝ) + 1)) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioo 0 H
    · rw [Set.indicator_of_mem hs]
      have hfib_ae : (fun t : ℝ => Φ (s, t)) =ᵐ[volume]
          (Ioo 0 (b s)).indicator (fun t => ENNReal.ofReal (t ^ k)) := by
        filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := b s))] with t ht_ne
        dsimp only [Φ]
        by_cases ht0 : 0 < t
        · rcases lt_or_gt_of_ne (show t ≠ b s from ht_ne) with hlt | hgt
          · have hle : s ≤ p t := hb_lt_imp hs.1 hs.2.le ht0.le hlt
            rw [Set.indicator_of_mem (s := E) ⟨hs, ht0, by rw [Set.indicator_of_mem ht0]; exact hle⟩,
              Set.indicator_of_mem (s := Ioo 0 (b s)) ⟨ht0, hlt⟩]
          · have hlt' : p t < s := hb_gt_imp hs.1 hgt
            rw [Set.indicator_of_notMem (s := E) (fun h => not_lt.mpr h.2.2 (by rw [Set.indicator_of_mem ht0]; exact hlt')),
              Set.indicator_of_notMem (s := Ioo 0 (b s)) (fun h => not_lt.mpr h.2.le hgt)]
        · rw [Set.indicator_of_notMem (s := E) (fun h => ht0 h.2.1),
            Set.indicator_of_notMem (s := Ioo 0 (b s)) (fun h => ht0 h.1)]
      rw [lintegral_congr_ae hfib_ae, lintegral_indicator measurableSet_Ioo]
      have hbs_nn : 0 ≤ b s := hb_nn s hs.1 hs.2.le
      have hint_pow : IntegrableOn (fun t : ℝ => t ^ k) (Ioo 0 (b s)) volume :=
        (continuous_pow k).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_pow (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact pow_nonneg ht.1.le k)]
      congr 1
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hbs_nn,
        integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
    · rw [Set.indicator_of_notMem hs]
      refine lintegral_eq_zero_iff (hΦ_m.comp measurable_prodMk_left) |>.mpr (ae_of_all _ fun t => ?_)
      dsimp only [Φ, Function.comp_apply, Pi.zero_apply]
      rw [Set.indicator_of_notMem (s := E) (fun h => hs h.1)]
  have hRHS : (∫⁻ t : ℝ, ∫⁻ s : ℝ, Φ (s, t)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ k * p t) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht]
      have hfib_eq : (fun s : ℝ => Φ (s, t)) =
          (Ioo 0 H ∩ Iic (p t)).indicator (fun _ => ENNReal.ofReal (t ^ k)) := by
        ext s; dsimp only [Φ]; by_cases hs : s ∈ Ioo 0 H ∩ Iic (p t)
        · rw [Set.indicator_of_mem (s := E) ⟨hs.1, ht, by rw [Set.indicator_of_mem ht]; exact hs.2⟩,
            Set.indicator_of_mem hs]
        · rw [Set.indicator_of_notMem (s := E) (fun h => hs ⟨h.1, by have := h.2.2; rwa [Set.indicator_of_mem ht] at this⟩),
            Set.indicator_of_notMem hs]
      rw [hfib_eq, lintegral_indicator (measurableSet_Ioo.inter measurableSet_Iic), setLIntegral_const]
      have hvol : volume (Ioo 0 H ∩ Iic (p t)) = ENNReal.ofReal (p t) := by
        rcases (hH_le' t).eq_or_lt with heq | hlt
        · have hinter : Ioo 0 H ∩ Iic (p t) = Ioo 0 H :=
            inter_eq_left.mpr fun s hs => hs.2.le.trans heq.ge
          rw [hinter, Real.volume_Ioo, sub_zero, heq]
        · have hinter : Ioo 0 H ∩ Iic (p t) = Ioc 0 (p t) := by
            ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans_lt hlt⟩, h2⟩⟩
          rw [hinter, Real.volume_Ioc, sub_zero]
      rw [hvol, ← ENNReal.ofReal_mul (pow_nonneg ht.le k)]
    · rw [Set.indicator_of_notMem ht]
      refine lintegral_eq_zero_iff (hΦ_m.comp measurable_prodMk_right) |>.mpr (ae_of_all _ fun s => ?_)
      dsimp only [Φ, Function.comp_apply, Pi.zero_apply]
      rw [Set.indicator_of_notMem (s := E) (fun h => ht h.2.1)]
  have hton := lintegral_lintegral_swap (μ := volume) (ν := volume) (f := fun s t => Φ (s, t)) hΦ_m.aemeasurable
  rw [hLHS, hRHS] at hton
  have hz_int : Integrable (fun z : ℝ => z ^ k * p z) volume := scalarLogConcave_integrable_zpow hp k
  have hhalf_int : (∫ t in Ioi (0 : ℝ), t ^ k * p t) = (1 / 2) * ∫ z : ℝ, z ^ k * p z := by
    have hsplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hz_int
    rw [compl_Iic, integral_Iic_eq_integral_Iio] at hsplit
    have hneg : (∫ t in Iio (0 : ℝ), t ^ k * p t) = ∫ t in Ioi (0 : ℝ), t ^ k * p t := by
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t : ℝ => t ^ k * p t) (Iio 0)
      have hpre : (Neg.neg ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext y; simp
      rw [hpre] at h; rw [← h]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [hk_even.neg_pow, heven t]
    linarith
  have hR_fin : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ k * p t)) =
      ENNReal.ofReal ((1 / 2) * ∫ z : ℝ, z ^ k * p z) := by
    rw [← hhalf_int, ← ofReal_integral_eq_lintegral_ofReal hz_int.integrableOn (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (pow_nonneg ht.le k) (hp.nonneg t))]
  rw [hR_fin] at hton
  have hb_pow_int : IntegrableOn (fun s => 2 * b s ^ (k + 1)) (Ioo 0 H) volume := by
    have haesm : AEStronglyMeasurable (fun s => 2 * b s ^ (k + 1)) (volume.restrict (Ioo 0 H)) := by
      have h1 : Measurable (fun s => 2 * b_ext s ^ (k + 1)) := measurable_const.mul (hb_ext_meas.pow_const (k + 1))
      refine h1.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simp [b_ext, hs]
    refine ⟨haesm, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ s in Ioo 0 H, ‖2 * b s ^ (k + 1)‖ₑ) =
        ENNReal.ofReal (2 * ((k : ℝ) + 1)) * ∫⁻ s in Ioo 0 H, ENNReal.ofReal (b s ^ (k + 1) / ((k : ℝ) + 1)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hbs : 0 ≤ b s := hb_nn s hs.1 hs.2.le
      rw [Real.enorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
    rw [heq, hton]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hval_eq : (∫ s in Ioo 0 H, 2 * b s ^ (k + 1)) = ((k : ℝ) + 1) * ∫ z : ℝ, z ^ k * p z := by
    have h1 : ENNReal.ofReal (∫ s in Ioo 0 H, b s ^ (k + 1) / ((k : ℝ) + 1)) =
        ENNReal.ofReal ((1 / 2) * ∫ z : ℝ, z ^ k * p z) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        ((hb_pow_int.div_const (2 * ((k : ℝ) + 1))).congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
          field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have := hb_nn s hs.1 hs.2.le; positivity)]
      exact hton
    have hreal := (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioo fun s hs => by have := hb_nn s hs.1 hs.2.le; positivity)
      (mul_nonneg (by norm_num) (integral_nonneg fun z => mul_nonneg (hk_even.pow_nonneg z) (hp.nonneg z)))).mp h1
    have h2 : (∫ s in Ioo 0 H, 2 * b s ^ (k + 1)) =
        2 * ((k : ℝ) + 1) * ∫ s in Ioo 0 H, b s ^ (k + 1) / ((k : ℝ) + 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
    rw [h2, hreal]; ring
  exact ⟨hb_pow_int, hval_eq⟩

private lemma lemma_3_1_vol_hi {H R ε : ℝ} {b : ℝ → ℝ}
    (hH_pos : 0 < H) (hR_pos : 0 < R) (hR2 : R ^ 2 = 3)
    (hb_nn : ∀ s, 0 < s → s ≤ H → 0 ≤ b s)
    (hb1_int : IntegrableOn (fun s => 2 * b s) (Ioo 0 H) volume)
    (hb3_int : IntegrableOn (fun s => 2 * b s ^ 3) (Ioo 0 H) volume)
    (hvar_int : IntegrableOn (fun s => 2 * b s * (b s ^ 2 - 3) ^ 2) (Ioo 0 H) volume)
    (hb1_val : (∫ s in Ioo 0 H, 2 * b s) = 1)
    (hb3_val : (∫ s in Ioo 0 H, 2 * b s ^ 3) = 3)
    (hvar_eq : (∫ s in Ioo 0 H, 2 * b s * (b s ^ 2 - 3) ^ 2) = 5 * ε)
    (hS_lt_m : MeasurableSet {s : ℝ | s ∈ Ioo 0 H ∧ b s < R / 2})
    (hS_ge_m : MeasurableSet {s : ℝ | s ∈ Ioo 0 H ∧ R / 2 ≤ b s})
    (hvol_lo : (volume {s : ℝ | s ∈ Ioo 0 H ∧ b s < R / 2}).toReal ≤ 1100 * ε)
    (hR_gt : (17 : ℝ) / 10 < R) (hε_nn : 0 ≤ ε) :
    2 * H ≤ 1 / R + 2220 * ε := by
  let S_lo := {s : ℝ | s ∈ Ioo 0 H ∧ b s < R / 2}
  let S_hi := {s : ℝ | s ∈ Ioo 0 H ∧ R / 2 ≤ b s}
  have hunion_lh : Ioo 0 H = S_lo ∪ S_hi := by
    ext s; simp only [mem_union, mem_setOf_eq, S_lo, S_hi]
    exact ⟨fun hs => (lt_or_ge (b s) (R / 2)).elim (fun h => Or.inl ⟨hs, h⟩) (fun h => Or.inr ⟨hs, h⟩),
      fun h => h.elim And.left And.left⟩
  have hdisj_lh : Disjoint S_lo S_hi := Set.disjoint_left.mpr fun s h1 h2 => not_lt.mpr h2.2 h1.2
  have hS_lo_sub : S_lo ⊆ Ioo 0 H := fun _ h => h.1
  have hS_hi_sub : S_hi ⊆ Ioo 0 H := fun _ h => h.1
  have hR_eq : R = Real.sqrt 3 := by rw [← hR2, Real.sqrt_sq hR_pos.le]
  have hf1 : volume S_lo ≠ ⊤ := ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono hS_lo_sub)
  have hf2 : volume S_hi ≠ ⊤ := ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono hS_hi_sub)
  have hsum : (volume S_lo).toReal + (volume S_hi).toReal = H := by
    rw [← ENNReal.toReal_add hf1 hf2, ← measure_union hdisj_lh hS_ge_m, ← hunion_lh,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hH_pos.le]
  have hint_diff : IntegrableOn (fun s => 2 * b s * (b s ^ 2 - 3)) S_hi volume := by
    have hrew : (fun s => 2 * b s * (b s ^ 2 - 3)) = fun s => 2 * b s ^ 3 - 3 * (2 * b s) := by ext s; ring
    rw [hrew]; exact (hb3_int.mono_set hS_hi_sub).sub ((hb1_int.mono_set hS_hi_sub).const_mul 3)
  have hvol_hi : 2 * (volume S_hi).toReal ≤
      (1 / R) * (∫ s in S_hi, 2 * b s) - (1 / (6 * R)) * (∫ s in S_hi, 2 * b s * (b s ^ 2 - 3)) +
        2 * (∫ s in S_hi, 2 * b s * (b s ^ 2 - 3) ^ 2) := by
    have hmono := setIntegral_mono_on (integrableOn_const (C := (2 : ℝ)) (hs := hf2))
      ((((hb1_int.mono_set hS_hi_sub).const_mul (1 / R)).sub (hint_diff.const_mul (1 / (6 * R)))).add
        ((hvar_int.mono_set hS_hi_sub).const_mul 2)) hS_ge_m fun s hs => by
      have hbs_ge : R / 2 ≤ b s := hs.2
      have hbs_pos : 0 < b s := by linarith
      have hsq_ge : (3 : ℝ) / 4 ≤ b s ^ 2 := by nlinarith [hR2]
      have htay := inv_sqrt_taylor_bound hsq_ge
      rw [Real.sqrt_sq hbs_pos.le, ← hR_eq] at htay
      have hmul := mul_le_mul_of_nonneg_left htay (by linarith : 0 ≤ 2 * b s)
      have hlhs : 2 * b s * (1 / b s) = 2 := by field_simp [hbs_pos.ne']
      dsimp only [Pi.add_apply, Pi.sub_apply]
      linarith
    rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm _ (2 : ℝ)] at hmono
    have hadd := integral_add
      (((hb1_int.mono_set hS_hi_sub).const_mul (1 / R)).sub (hint_diff.const_mul (1 / (6 * R))))
      ((hvar_int.mono_set hS_hi_sub).const_mul 2)
    have hsub := integral_sub
      ((hb1_int.mono_set hS_hi_sub).const_mul (1 / R)) (hint_diff.const_mul (1 / (6 * R)))
    dsimp only [Pi.add_apply, Pi.sub_apply] at hmono hadd hsub
    rw [hadd, hsub, integral_const_mul (1 / R) (fun s => 2 * b s),
      integral_const_mul (1 / (6 * R)) (fun s => 2 * b s * (b s ^ 2 - 3)),
      integral_const_mul (2 : ℝ) (fun s => 2 * b s * (b s ^ 2 - 3) ^ 2)] at hmono
    exact hmono
  have hS_hi_1 : (∫ s in S_hi, 2 * b s) ≤ 1 := by
    rw [← hb1_val]
    exact setIntegral_mono_set hb1_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (by norm_num) (hb_nn s hs.1 hs.2.le)) (Eventually.of_forall fun _ h => hS_hi_sub h)
  have hS_hi_var : (∫ s in S_hi, 2 * b s * (b s ^ 2 - 3) ^ 2) ≤ 5 * ε := by
    rw [← hvar_eq]
    exact setIntegral_mono_set hvar_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (mul_nonneg (by norm_num) (hb_nn s hs.1 hs.2.le)) (sq_nonneg _))
      (Eventually.of_forall fun _ h => hS_hi_sub h)
  have hS_hi_diff : -(15 * ε) ≤ ∫ s in S_hi, 2 * b s * (b s ^ 2 - 3) := by
    have hfull_diff : (∫ s in Ioo 0 H, 2 * b s * (b s ^ 2 - 3)) = 0 := by
      have hrew : (fun s => 2 * b s * (b s ^ 2 - 3)) = fun s => 2 * b s ^ 3 - 3 * (2 * b s) := by ext s; ring
      have hsub := integral_sub hb3_int (hb1_int.const_mul 3)
      rw [hrew, hsub, integral_const_mul (3 : ℝ), hb3_val, hb1_val]; ring
    have hint_all : IntegrableOn (fun s => 2 * b s * (b s ^ 2 - 3)) (Ioo 0 H) volume := by
      have hrew : (fun s => 2 * b s * (b s ^ 2 - 3)) = fun s => 2 * b s ^ 3 - 3 * (2 * b s) := by ext s; ring
      rw [hrew]; exact hb3_int.sub (hb1_int.const_mul 3)
    rw [hunion_lh, setIntegral_union hdisj_lh hS_ge_m
      (hint_all.mono_set hS_lo_sub) (hint_all.mono_set hS_hi_sub)] at hfull_diff
    have hlo_le0 : (∫ s in S_lo, 2 * b s * (b s ^ 2 - 3)) ≤ 0 :=
      setIntegral_nonpos hS_lt_m fun s hs => by
        have hnn := hb_nn s hs.1.1 hs.1.2.le
        have hneg : b s ^ 2 - 3 ≤ 0 := by nlinarith [hs.2, hR2]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    linarith
  have h1 : (1 / R) * (∫ s in S_hi, 2 * b s) ≤ 1 / R := by
    simpa using mul_le_mul_of_nonneg_left hS_hi_1 (by positivity : 0 ≤ 1 / R)
  have h2 : -(1 / (6 * R)) * (∫ s in S_hi, 2 * b s * (b s ^ 2 - 3)) ≤ 10 * ε := by
    have : (1 / (6 * R)) * (15 * ε) ≤ 10 * ε := by
      have : 1 / (6 * R) ≤ 1 / 6 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hS_hi_diff (by positivity : 0 ≤ 1 / (6 * R))
    linarith
  linarith

private lemma lemma_3_1_vol_lo {p : ℝ → ℝ} (hp : ScalarLogConcave p) (heven : ∀ z, p (-z) = p z)
    {H R ε : ℝ} {b : ℝ → ℝ}
    (hH_pos' : 0 < H) (hH_eq0 : H = p 0) (hH_le' : ∀ z, p z ≤ H)
    (hanti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → p y ≤ p x)
    (hR_pos : 0 < R) (hR2 : R ^ 2 = 3) (hR_gt : (17 : ℝ) / 10 < R) (hR_lt : R < 2)
    (hε_nn : 0 ≤ ε) (hε_big : ε < 1 / 10000)
    (hb_nn : ∀ s, 0 < s → s ≤ H → 0 ≤ b s)
    (hb1_int : IntegrableOn (fun s => 2 * b s) (Ioo 0 H) volume)
    (hvar_int : IntegrableOn (fun s => 2 * b s * (b s ^ 2 - 3) ^ 2) (Ioo 0 H) volume)
    (hb1_val : (∫ s in Ioo 0 H, 2 * b s) = 1)
    (hvar_eq : (∫ s in Ioo 0 H, 2 * b s * (b s ^ 2 - 3) ^ 2) = 5 * ε)
    (hp_ge_vol : ∀ t : ℝ, 0 ≤ t → (volume {s : ℝ | s ∈ Ioo 0 H ∧ t < b s}).toReal ≤ p t)
    (hp_le_vol : ∀ t : ℝ, 0 ≤ t → p t ≤ (volume {s : ℝ | s ∈ Ioo 0 H ∧ t ≤ b s}).toReal)
    (hS_le_m : ∀ c : ℝ, MeasurableSet {s : ℝ | s ∈ Ioo 0 H ∧ b s ≤ c})
    (hS_gt_m : ∀ c : ℝ, MeasurableSet {s : ℝ | s ∈ Ioo 0 H ∧ c < b s})
    (hS_ge_m : ∀ c : ℝ, MeasurableSet {s : ℝ | s ∈ Ioo 0 H ∧ c ≤ b s}) :
    (volume {s : ℝ | s ∈ Ioo 0 H ∧ b s < R / 2}).toReal ≤ 1100 * ε := by
  have hcheb_le : ∀ (c : ℝ) (hc : 0 < c) (S : Set ℝ), MeasurableSet S → S ⊆ Ioo 0 H →
      (∀ s ∈ S, c ≤ (b s ^ 2 - 3) ^ 2) →
      (∫ s in S, 2 * b s) ≤ 5 * ε / c := by
    intro c hc S hSm hSsub hge
    have h1 : c * (∫ s in S, 2 * b s) ≤ ∫ s in S, 2 * b s * (b s ^ 2 - 3) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hb1_int.mono_set hSsub).const_mul c) (hvar_int.mono_set hSsub) hSm fun s hs => ?_
      have hbs : 0 ≤ b s := hb_nn s (hSsub hs).1 (hSsub hs).2.le
      have hmul := mul_le_mul_of_nonneg_left (hge s hs) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbs)
      linarith
    have h2 : (∫ s in S, 2 * b s * (b s ^ 2 - 3) ^ 2) ≤ 5 * ε := by
      rw [← hvar_eq]
      exact setIntegral_mono_set hvar_int (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact mul_nonneg (mul_nonneg (by norm_num) (hb_nn s hs.1 hs.2.le)) (sq_nonneg _))
        (Eventually.of_forall fun _ h => hSsub h)
    rw [le_div_iff₀ hc]; linarith
  have hmass_34 : (∫ s in {s : ℝ | s ∈ Ioo 0 H ∧ b s ≤ 3 * R / 4}, 2 * b s) ≤ 5 * ε := by
    refine (hcheb_le 1 zero_lt_one _ (hS_le_m _) (fun _ h => h.1) fun s hs => ?_).trans (by ring_nf; exact le_rfl)
    have hnn := hb_nn s hs.1.1 hs.1.2.le
    have hsq : b s ^ 2 ≤ 27 / 16 := by nlinarith [hs.2, hR2]
    nlinarith
  have hmass_big : (∫ s in {s : ℝ | s ∈ Ioo 0 H ∧ 2 * R < b s}, 2 * b s) ≤ 5 * ε := by
    refine (hcheb_le 1 zero_lt_one _ (hS_gt_m _) (fun _ h => h.1) fun s hs => ?_).trans (by ring_nf; exact le_rfl)
    have hsq : 12 ≤ b s ^ 2 := by nlinarith [hs.2, hR2]
    nlinarith
  have hp34_ge : (1 : ℝ) / 16 ≤ p (3 * R / 4) := by
    let Smid := {s : ℝ | s ∈ Ioo 0 H ∧ 3 * R / 4 < b s ∧ b s ≤ 2 * R}
    have hSmid_sub : Smid ⊆ Ioo 0 H := fun _ h => h.1
    have hSmid_m : MeasurableSet Smid :=
      (hS_gt_m (3 * R / 4)).inter (hS_le_m (2 * R)) |>.congr (by ext s; simp [Smid])
    have hunion : Ioo 0 H = {s : ℝ | s ∈ Ioo 0 H ∧ b s ≤ 3 * R / 4} ∪
        (Smid ∪ {s : ℝ | s ∈ Ioo 0 H ∧ 2 * R < b s}) := by
      ext s; simp only [mem_union, mem_setOf_eq, Smid]; constructor
      · intro hs
        by_cases h1 : b s ≤ 3 * R / 4
        · exact Or.inl ⟨hs, h1⟩
        · by_cases h2 : b s ≤ 2 * R
          · exact Or.inr (Or.inl ⟨hs, lt_of_not_ge h1, h2⟩)
          · exact Or.inr (Or.inr ⟨hs, lt_of_not_ge h2⟩)
      · rintro (h | h | h); exact h.1; exact h.1; exact h.1
    have hmid_mass : (1 / 2 : ℝ) ≤ ∫ s in Smid, 2 * b s := by
      have hd1 : Disjoint {s : ℝ | s ∈ Ioo 0 H ∧ b s ≤ 3 * R / 4}
          (Smid ∪ {s : ℝ | s ∈ Ioo 0 H ∧ 2 * R < b s}) :=
        Set.disjoint_left.mpr fun s h1 h2 => h2.elim (fun h => not_lt.mpr h1.2 h.2.1) (fun h => by linarith [h1.2, h.2])
      have hd2 : Disjoint Smid {s : ℝ | s ∈ Ioo 0 H ∧ 2 * R < b s} :=
        Set.disjoint_left.mpr fun s h1 h2 => not_lt.mpr h1.2.2 h2.2
      have hsplit := hb1_val
      rw [hunion, setIntegral_union hd1 (hSmid_m.union (hS_gt_m _))
          (hb1_int.mono_set fun _ h => h.1) (hb1_int.mono_set fun s hs => hs.elim And.left And.left),
        setIntegral_union hd2 (hS_gt_m _) (hb1_int.mono_set hSmid_sub) (hb1_int.mono_set fun _ h => h.1)] at hsplit
      linarith
    have hvol_mid : (1 / 2 : ℝ) ≤ (4 * R) * (volume Smid).toReal := by
      have hfin : volume Smid ≠ ⊤ := ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono hSmid_sub)
      have hle : (∫ s in Smid, 2 * b s) ≤ ∫ _s in Smid, (4 * R) :=
        setIntegral_mono_on (hb1_int.mono_set hSmid_sub) (integrableOn_const (hs := hfin)) hSmid_m
          fun s hs => by linarith [hs.2.2]
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
      linarith
    have hvol_le : (volume Smid).toReal ≤ (volume {s : ℝ | s ∈ Ioo 0 H ∧ 3 * R / 4 < b s}).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => h.1))
        (measure_mono fun s (hs : s ∈ Smid) => ⟨hs.1, hs.2.1⟩)
    have hp_ge := hp_ge_vol (3 * R / 4) (by positivity)
    nlinarith
  have hdiff_12_34 : p (R / 2) - p (3 * R / 4) ≤ 5 * ε := by
    let Sband := {s : ℝ | s ∈ Ioo 0 H ∧ R / 2 ≤ b s ∧ b s ≤ 3 * R / 4}
    have hSband_sub : Sband ⊆ Ioo 0 H := fun _ h => h.1
    have hSband_m : MeasurableSet Sband :=
      (hS_ge_m (R / 2)).inter (hS_le_m (3 * R / 4)) |>.congr (by ext s; simp [Sband])
    have hsub : {s : ℝ | s ∈ Ioo 0 H ∧ R / 2 ≤ b s} ⊆
        {s : ℝ | s ∈ Ioo 0 H ∧ 3 * R / 4 < b s} ∪ Sband := fun s hs => by
      by_cases h : 3 * R / 4 < b s
      · exact Or.inl ⟨hs.1, h⟩
      · exact Or.inr ⟨hs.1, hs.2, le_of_not_gt h⟩
    have hvol_add : (volume {s : ℝ | s ∈ Ioo 0 H ∧ R / 2 ≤ b s}).toReal ≤
        (volume {s : ℝ | s ∈ Ioo 0 H ∧ 3 * R / 4 < b s}).toReal + (volume Sband).toReal := by
      have hf1 : volume {s : ℝ | s ∈ Ioo 0 H ∧ 3 * R / 4 < b s} ≠ ⊤ :=
        ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => h.1)
      have hf2 : volume Sband ≠ ⊤ :=
        ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono hSband_sub)
      have hle := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) hle
      rwa [ENNReal.toReal_add hf1 hf2] at htr
    have hband_vol : R * (volume Sband).toReal ≤ 5 * ε := by
      have hf2 : volume Sband ≠ ⊤ :=
        ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono hSband_sub)
      have h1 : (∫ _s in Sband, R) ≤ ∫ s in Sband, 2 * b s :=
        setIntegral_mono_on (integrableOn_const (hs := hf2)) (hb1_int.mono_set hSband_sub) hSband_m
          fun s hs => by linarith [hs.2.1]
      rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
      have h2 : (∫ s in Sband, 2 * b s) ≤ ∫ s in {s : ℝ | s ∈ Ioo 0 H ∧ b s ≤ 3 * R / 4}, 2 * b s :=
        setIntegral_mono_set (hb1_int.mono_set fun _ h => h.1) (by
          filter_upwards [ae_restrict_mem (hS_le_m _)] with s hs
          exact mul_nonneg (by norm_num) (hb_nn s hs.1.1 hs.1.2.le))
          (Eventually.of_forall fun s (hs : s ∈ Sband) => ⟨hs.1, hs.2.2⟩)
      linarith
    have hp12 := hp_le_vol (R / 2) (by positivity)
    have hp34 := hp_ge_vol (3 * R / 4) (by positivity)
    nlinarith [ENNReal.toReal_nonneg (a := volume Sband)]
  have hH_sub_p12 : H - p (R / 2) ≤ 1100 * ε := by
    have hlc := hp.logConcave 0 (3 * R / 4) (2 / 3) (by norm_num) (by norm_num)
    rw [show (1 - (2 : ℝ) / 3) * 0 + (2 / 3) * (3 * R / 4) = R / 2 by ring,
      show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num, ← hH_eq0] at hlc
    have hp12_ge : (1 : ℝ) / 16 ≤ p (R / 2) := hp34_ge.trans (hanti (by positivity) (by linarith))
    have hp12_pos : 0 < p (R / 2) := by linarith
    have hp34_pos : 0 < p (3 * R / 4) := by linarith
    have hcube : H * p (3 * R / 4) ^ 2 ≤ p (R / 2) ^ 3 := by
      have hpow := pow_le_pow_left₀ (by positivity) hlc 3
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hH_pos'.le, ← Real.rpow_mul hp34_pos.le] at hpow
      norm_num at hpow
      simpa [Real.rpow_one, Real.rpow_two] using hpow
    have hfactor : (H - p (R / 2)) * p (3 * R / 4) ^ 2 ≤ p (R / 2) * (p (R / 2) + p (3 * R / 4)) * (p (R / 2) - p (3 * R / 4)) := by
      nlinarith
    have hden_ge : (1 : ℝ) / 256 ≤ p (3 * R / 4) ^ 2 := by nlinarith
    have hp12_tight : p (R / 2) ≤ 3 / 5 := by
      have h1 : (∫ _z in Icc (-(R / 2)) (R / 2), p (R / 2)) ≤ ∫ z in Icc (-(R / 2)) (R / 2), p z :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hp.integrable.integrableOn
          measurableSet_Icc fun z hz => by
            have habs : |z| ≤ R / 2 := abs_le.mpr hz
            rcases le_total 0 z with h0 | h0
            · rw [abs_of_nonneg h0] at habs; exact hanti h0 habs
            · rw [abs_of_nonpos h0] at habs; rw [← heven z]; exact hanti (by linarith) habs
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)] at h1
      have h2 := (setIntegral_le_integral (s := Icc (-(R / 2)) (R / 2)) hp.integrable (ae_of_all _ hp.nonneg)).trans_eq hp.mass
      nlinarith
    have hp34_tight : p (3 * R / 4) ≤ 3 / 5 := (hanti (by positivity) (by linarith)).trans hp12_tight
    have hprod_tight : p (R / 2) * (p (R / 2) + p (3 * R / 4)) * (p (R / 2) - p (3 * R / 4)) ≤ 4 * ε := by
      have h1 : p (R / 2) * (p (R / 2) + p (3 * R / 4)) ≤ 4 / 5 := by nlinarith
      have h2 : 0 ≤ p (R / 2) - p (3 * R / 4) := sub_nonneg.mpr (hanti (by positivity) (by linarith))
      nlinarith
    nlinarith [sub_nonneg.mpr (hH_le' (R / 2))]
  let S_lo := {s : ℝ | s ∈ Ioo 0 H ∧ b s < R / 2}
  let S_hi := {s : ℝ | s ∈ Ioo 0 H ∧ R / 2 ≤ b s}
  have hunion_lh : Ioo 0 H = S_lo ∪ S_hi := by
    ext s; simp only [mem_union, mem_setOf_eq, S_lo, S_hi]
    exact ⟨fun hs => (lt_or_ge (b s) (R / 2)).elim (fun h => Or.inl ⟨hs, h⟩) (fun h => Or.inr ⟨hs, h⟩),
      fun h => h.elim And.left And.left⟩
  have hdisj_lh : Disjoint S_lo S_hi := Set.disjoint_left.mpr fun s h1 h2 => not_lt.mpr h2.2 h1.2
  have hf1 : volume S_lo ≠ ⊤ := ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ (h : _ ∈ S_lo) => h.1)
  have hf2 : volume S_hi ≠ ⊤ := ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ (h : _ ∈ S_hi) => h.1)
  have hsum : (volume S_lo).toReal + (volume S_hi).toReal = H := by
    rw [← ENNReal.toReal_add hf1 hf2, ← measure_union hdisj_lh (hS_ge_m (R / 2)), ← hunion_lh,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hH_pos'.le]
  have hhi_ge : p (R / 2) ≤ (volume S_hi).toReal := hp_le_vol (R / 2) (by positivity)
  linarith

/-- **Lemma 3.1 (`lem:four`, Section 3):** For an even variance-one log-concave density `p`,
`0 ≤ E[Z⁴] - 9/5` and `d(Z) ≤ C (E[Z⁴] - 9/5)` with an absolute constant `C`. -/
theorem lemma_3_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ → ℝ), ScalarLogConcave p → (∀ z, p (-z) = p z) →
        0 ≤ (∫ z : ℝ, z ^ 4 * p z) - 9 / 5 ∧
        scalarDeficit p ≤ C * ((∫ z : ℝ, z ^ 4 * p z) - 9 / 5) := by
  refine ⟨10000, by norm_num, fun p hp heven => ?_⟩
  obtain ⟨hH_pos, hH_le, ha_le, _, hdef_nn, _⟩ := scalar_deficit_identity hp
  have hH_eq : densitySup p = p 0 := by
    have hpeak : ∀ z : ℝ, p z ≤ p 0 := fun z => by
      have hlc := hp.logConcave z (-z) (1 / 2) (by norm_num) (by norm_num)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, heven z,
        show (1 / 2 : ℝ) * z + 1 / 2 * -z = 0 by ring, ← Real.sqrt_eq_rpow,
        Real.mul_self_sqrt (hp.nonneg z)] at hlc
      exact hlc
    exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hpeak z))
      (hH_le 0)
  set H := p 0
  have hH_pos' : 0 < H := hH_eq ▸ hH_pos
  have hH_le' : ∀ z, p z ≤ H := fun z => hH_eq ▸ hH_le z
  have hanti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → p y ≤ p x :=
    fun hx hxy => even_scalarLogConcave_antitone hp heven hx hxy
  let b : ℝ → ℝ := fun s => sSup {t : ℝ | 0 ≤ t ∧ s ≤ p t}
  have hb_bdd : ∀ s : ℝ, 0 < s → BddAbove {t : ℝ | 0 ≤ t ∧ s ≤ p t} := fun s hs => by
    rcases scalarLogConcave_superlevel_bounded hp hs with ⟨R, _, hR⟩
    exact ⟨R, fun t ht => (le_abs_self t).trans (hR t ht.2)⟩
  have hb_ne : ∀ s : ℝ, s ≤ H → ({t : ℝ | 0 ≤ t ∧ s ≤ p t}).Nonempty := fun s hs => ⟨0, le_rfl, hs⟩
  have hb_nn : ∀ s : ℝ, 0 < s → s ≤ H → 0 ≤ b s := fun s hs hsH =>
    le_csSup (hb_bdd s hs) ⟨le_rfl, hsH⟩
  have hb_lt_imp : ∀ {s t : ℝ}, 0 < s → s ≤ H → 0 ≤ t → t < b s → s ≤ p t := by
    intro s t hs hsH ht hlt
    rcases exists_lt_of_lt_csSup (hb_ne s hsH) hlt with ⟨u, ⟨_, hsu⟩, htu⟩
    exact hsu.trans (hanti ht htu.le)
  have hb_anti : AntitoneOn b (Ioo 0 H) := fun s₁ hs₁ s₂ hs₂ h12 =>
    csSup_le_csSup (hb_bdd s₁ hs₁.1) (hb_ne s₂ hs₂.2.le) fun t ht => ⟨ht.1, h12.trans ht.2⟩
  let b_ext : ℝ → ℝ := (Ioo 0 H).indicator b
  have hb_ext_meas : Measurable b_ext := by
    refine measurable_of_Ioi fun c => ?_
    have hsub_meas : ∀ a : ℝ, MeasurableSet {s : ℝ | s ∈ Ioo 0 H ∧ a < b s} := fun a => by
      by_cases hne : ({s : ℝ | s ∈ Ioo 0 H ∧ a < b s}).Nonempty
      · have hbdd : BddAbove {s : ℝ | s ∈ Ioo 0 H ∧ a < b s} := ⟨H, fun s hs => hs.1.2.le⟩
        let s₀ := sSup {s : ℝ | s ∈ Ioo 0 H ∧ a < b s}
        have hs0_leH : s₀ ≤ H := csSup_le hne fun s hs => hs.1.2.le
        have h1 : Ioo 0 s₀ ⊆ {s : ℝ | s ∈ Ioo 0 H ∧ a < b s} := fun s hs => by
          rcases exists_lt_of_lt_csSup hne hs.2 with ⟨s₁, hs₁, hss₁⟩
          exact ⟨⟨hs.1, hs.2.trans_le hs0_leH⟩, hs₁.2.trans_le (hb_anti ⟨hs.1, hs.2.trans_le hs0_leH⟩ hs₁.1 hss₁.le)⟩
        by_cases hmem : s₀ ∈ {s : ℝ | s ∈ Ioo 0 H ∧ a < b s}
        · rw [show {s : ℝ | s ∈ Ioo 0 H ∧ a < b s} = Ioc 0 s₀ from
            Set.Subset.antisymm (fun s hs => ⟨hs.1.1, le_csSup hbdd hs⟩) fun s hs =>
              hs.2.eq_or_lt.elim (fun h => h ▸ hmem) (fun h => h1 ⟨hs.1, h⟩)]
          exact measurableSet_Ioc
        · rw [show {s : ℝ | s ∈ Ioo 0 H ∧ a < b s} = Ioo 0 s₀ from
            Set.Subset.antisymm (fun s hs => ⟨hs.1.1, lt_of_le_of_ne (le_csSup hbdd hs) (fun h => hmem (h ▸ hs))⟩) h1]
          exact measurableSet_Ioo
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact MeasurableSet.empty
    by_cases hc : 0 ≤ c
    · have heq : b_ext ⁻¹' Ioi c = {s : ℝ | s ∈ Ioo 0 H ∧ c < b s} := by
        ext s; simp only [mem_preimage, mem_Ioi, b_ext, mem_setOf_eq]
        by_cases hs : s ∈ Ioo 0 H
        · rw [Set.indicator_of_mem hs]; exact ⟨fun h => ⟨hs, h⟩, And.right⟩
        · rw [Set.indicator_of_notMem hs]; exact ⟨fun h => absurd h (not_lt.mpr hc), fun h => absurd h.1 hs⟩
      rw [heq]; exact hsub_meas c
    · push Not at hc
      have heq : b_ext ⁻¹' Ioi c = (Ioo 0 H)ᶜ ∪ {s : ℝ | s ∈ Ioo 0 H ∧ c < b s} := by
        ext s; simp only [mem_preimage, mem_Ioi, b_ext, mem_union, mem_compl_iff, mem_setOf_eq]
        by_cases hs : s ∈ Ioo 0 H
        · rw [Set.indicator_of_mem hs]; simp [hs]
        · rw [Set.indicator_of_notMem hs]; simp [hs, hc]
      rw [heq]; exact measurableSet_Ioo.compl.union (hsub_meas c)
  have hlayer := lemma_3_1_layer_cake hp heven
  obtain ⟨hb1_int, hb1_val⟩ := hlayer 0 Even.zero
  obtain ⟨hb3_int, hb3_val⟩ := hlayer 2 even_two
  obtain ⟨hb5_int, hb5_val⟩ := hlayer 4 (by decide)
  simp only [pow_zero, one_mul, pow_one, Nat.cast_zero, zero_add, hp.mass, mul_one] at hb1_int hb1_val
  simp only [Nat.cast_ofNat, hp.var_one] at hb3_int hb3_val
  norm_num at hb3_val
  set ε := (∫ z : ℝ, z ^ 4 * p z) - 9 / 5
  have hvar_eq : (∫ s in Ioo 0 H, 2 * b s * (b s ^ 2 - 3) ^ 2) = 5 * ε := by
    have hrew : (fun s => 2 * b s * (b s ^ 2 - 3) ^ 2) =
        fun s => 2 * b s ^ 5 - 6 * (2 * b s ^ 3) + 9 * (2 * b s) := by ext s; ring
    have hrew1 : (∫ s in Ioo 0 H, 2 * b s * (b s ^ 2 - 3) ^ 2) =
        (∫ s in Ioo 0 H, 2 * b s ^ 5) - 6 * (∫ s in Ioo 0 H, 2 * b s ^ 3) + 9 * (∫ s in Ioo 0 H, 2 * b s) := by
      have hadd := integral_add (hb5_int.sub (hb3_int.const_mul 6)) (hb1_int.const_mul 9)
      have hsub := integral_sub hb5_int (hb3_int.const_mul 6)
      have hcm1 : (∫ s in Ioo 0 H, 6 * (2 * b s ^ 3)) = 6 * ∫ s in Ioo 0 H, 2 * b s ^ 3 :=
        integral_const_mul 6 _
      have hcm2 : (∫ s in Ioo 0 H, 9 * (2 * b s)) = 9 * ∫ s in Ioo 0 H, 2 * b s :=
        integral_const_mul 9 _
      dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
      rw [hrew, hadd, hsub, hcm1, hcm2]
    rw [hrew1, hb5_val, hb3_val, hb1_val]; dsimp only [ε]; norm_num; ring
  have hε_nn : 0 ≤ ε := by
    have hnn : 0 ≤ ∫ s in Ioo 0 H, 2 * b s * (b s ^ 2 - 3) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun s hs =>
        mul_nonneg (mul_nonneg (by norm_num) (hb_nn s hs.1 hs.2.le)) (sq_nonneg _)
    linarith
  refine ⟨hε_nn, ?_⟩
  -- Case 1: Large `ε ≥ 1 / 10000`
  by_cases hε_big : 1 / 10000 ≤ ε
  · have hd_le1 : scalarDeficit p ≤ 1 := by
      unfold scalarDeficit
      have hpos : 0 ≤ 1 / (12 * densitySup p ^ 2) := by positivity
      linarith
    linarith
  push Not at hε_big
  -- Case 2: Small `ε < 1 / 10000`
  set R := Real.sqrt 3
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by norm_num)
  have hR2 : R ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR_gt : (17 : ℝ) / 10 < R := by
    dsimp only [R]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hR_lt : R < 2 := by
    dsimp only [R]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hvar_int : IntegrableOn (fun s => 2 * b s * (b s ^ 2 - 3) ^ 2) (Ioo 0 H) volume := by
    have hrew : (fun s => 2 * b s * (b s ^ 2 - 3) ^ 2) =
        fun s => 2 * b s ^ 5 - 6 * (2 * b s ^ 3) + 9 * (2 * b s) := by ext s; ring
    rw [hrew]; exact (hb5_int.sub (hb3_int.const_mul 6)).add (hb1_int.const_mul 9)
  -- Universal level-set bounds: `∫_{t < b s} 1 ≤ p t ≤ ∫_{t ≤ b s} 1` for `t ≥ 0`
  have hp_ge_vol : ∀ t : ℝ, 0 ≤ t → (volume {s : ℝ | s ∈ Ioo 0 H ∧ t < b s}).toReal ≤ p t := by
    intro t ht
    have hsub : {s : ℝ | s ∈ Ioo 0 H ∧ t < b s} ⊆ Ioc 0 (p t) := fun s hs =>
      ⟨hs.1.1, hb_lt_imp hs.1.1 hs.1.2.le ht hs.2⟩
    have hle := (measure_mono (μ := volume) hsub).trans (by rw [Real.volume_Ioc, sub_zero])
    exact ENNReal.toReal_le_of_le_ofReal (hp.nonneg t) hle
  have hp_le_vol : ∀ t : ℝ, 0 ≤ t → p t ≤ (volume {s : ℝ | s ∈ Ioo 0 H ∧ t ≤ b s}).toReal := by
    intro t ht
    have hsub : Ioo 0 (p t) ⊆ {s : ℝ | s ∈ Ioo 0 H ∧ t ≤ b s} := fun s hs =>
      ⟨⟨hs.1, hs.2.trans_le (hH_le' t)⟩, le_csSup (hb_bdd s hs.1) ⟨ht, hs.2.le⟩⟩
    have hfin : volume {s : ℝ | s ∈ Ioo 0 H ∧ t ≤ b s} ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun s hs => hs.1)
    have hle := measure_mono (μ := volume) hsub
    rw [Real.volume_Ioo, sub_zero] at hle
    have := ENNReal.toReal_mono hfin hle
    rwa [ENNReal.toReal_ofReal (hp.nonneg t)] at this
  -- Measurable sets for `b s` thresholds
  have hS_lt_m : ∀ c : ℝ, MeasurableSet {s : ℝ | s ∈ Ioo 0 H ∧ b s < c} := fun c => by
    have : {s : ℝ | s ∈ Ioo 0 H ∧ b s < c} = Ioo 0 H ∩ b_ext ⁻¹' Iio c := by
      ext s; simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Iio, b_ext]
      by_cases hs : s ∈ Ioo 0 H <;> simp [hs]
    rw [this]; exact measurableSet_Ioo.inter (hb_ext_meas measurableSet_Iio)
  have hS_le_m : ∀ c : ℝ, MeasurableSet {s : ℝ | s ∈ Ioo 0 H ∧ b s ≤ c} := fun c => by
    have : {s : ℝ | s ∈ Ioo 0 H ∧ b s ≤ c} = Ioo 0 H ∩ b_ext ⁻¹' Iic c := by
      ext s; simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Iic, b_ext]
      by_cases hs : s ∈ Ioo 0 H <;> simp [hs]
    rw [this]; exact measurableSet_Ioo.inter (hb_ext_meas measurableSet_Iic)
  have hS_gt_m : ∀ c : ℝ, MeasurableSet {s : ℝ | s ∈ Ioo 0 H ∧ c < b s} := fun c => by
    have : {s : ℝ | s ∈ Ioo 0 H ∧ c < b s} = Ioo 0 H ∩ b_ext ⁻¹' Ioi c := by
      ext s; simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ioi, b_ext]
      by_cases hs : s ∈ Ioo 0 H <;> simp [hs]
    rw [this]; exact measurableSet_Ioo.inter (hb_ext_meas measurableSet_Ioi)
  have hS_ge_m : ∀ c : ℝ, MeasurableSet {s : ℝ | s ∈ Ioo 0 H ∧ c ≤ b s} := fun c => by
    have : {s : ℝ | s ∈ Ioo 0 H ∧ c ≤ b s} = Ioo 0 H ∩ b_ext ⁻¹' Ici c := by
      ext s; simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, b_ext]
      by_cases hs : s ∈ Ioo 0 H <;> simp [hs]
    rw [this]; exact measurableSet_Ioo.inter (hb_ext_meas measurableSet_Ici)
  have hvol_lo : (volume {s : ℝ | s ∈ Ioo 0 H ∧ b s < R / 2}).toReal ≤ 1100 * ε :=
    lemma_3_1_vol_lo hp heven hH_pos' rfl hH_le' hanti hR_pos hR2 hR_gt hR_lt hε_nn hε_big
      hb_nn hb1_int hvar_int hb1_val hvar_eq hp_ge_vol hp_le_vol hS_le_m hS_gt_m hS_ge_m
  -- Combine: `2 H = 2 (vol S_lo + vol S_hi) ≤ 1 / R + 2220 * ε`!
  have h2H_le : 2 * H ≤ 1 / R + 2220 * ε :=
    lemma_3_1_vol_hi hH_pos' hR_pos hR2 hb_nn hb1_int hb3_int hvar_int hb1_val hb3_val hvar_eq
      (hS_lt_m (R / 2)) (hS_ge_m (R / 2)) hvol_lo hR_gt hε_nn
  -- Convert `2 H ≤ 1 / R + 2220 * ε` into `scalarDeficit p = 1 - 1 / (3 * (2 H)^2) ≤ 10000 * ε`!
  have hdef_eq : scalarDeficit p = 1 - 1 / (3 * (2 * H) ^ 2) := by
    unfold scalarDeficit; rw [hH_eq]; field_simp [hH_pos'.ne']; ring
  rw [hdef_eq]
  have h2H_ge : 1 / R ≤ 2 * H := by
    have : 1 / (2 * H) ≤ R := by rw [← hH_eq]; exact ha_le
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ hR_pos]; linarith
  -- `1 - 1 / (3 (2 H)^2) = (3 (2 H)^2 - 1) / (3 (2 H)^2) ≤ (2 H - 1/R) * (2 H + 1/R) / (2 H)^2 ≤ 2 R * (2 H - 1/R)`!
  have hcalc : 1 - 1 / (3 * (2 * H) ^ 2) ≤ 2 * R * (2 * H - 1 / R) := by
    have hpos : 0 < 3 * (2 * H) ^ 2 := by positivity
    rw [sub_le_iff_le_add]
    have h1 : 1 - 1 / (3 * (2 * H) ^ 2) = (3 * (2 * H) ^ 2 - 1) / (3 * (2 * H) ^ 2) := by
      field_simp [hpos.ne']
    have h2 : (3 * (2 * H) ^ 2 - 1) / (3 * (2 * H) ^ 2) ≤ 2 * R * (2 * H - 1 / R) := by
      rw [div_le_iff₀ hpos]
      have hdiff_nn : 0 ≤ 2 * H - 1 / R := sub_nonneg.mpr h2H_ge
      have h3 : 3 * (2 * H) ^ 2 - 1 = 3 * (2 * H - 1 / R) * (2 * H + 1 / R) := by
        field_simp [hR_pos.ne']; nlinarith [hR2]
      rw [h3]
      have h4 : 2 * H + 1 / R ≤ 2 * R * (2 * H) ^ 2 := by
        have h_1 : 1 / R ≤ 2 * H := h2H_ge
        have h_2 : 1 ≤ R * (2 * H) := by rwa [div_le_iff₀ hR_pos, mul_comm] at h_1
        nlinarith [h2H_ge, hR_pos]
      nlinarith
    linarith
  have hfinal : 2 * R * (2 * H - 1 / R) ≤ 10000 * ε := by nlinarith [hR_lt, h2H_le]
  linarith

end EntropyNearCube.Proofs

