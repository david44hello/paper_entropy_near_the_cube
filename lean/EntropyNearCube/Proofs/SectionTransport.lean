-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Proofs.SectionTransportVelocity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff BigOperators

namespace EntropyNearCube.Proofs

/-! ### Proof of `split_smooth_small` (§§4–5) -/

/-- Sheared horizontal slice density `ρ_z(y) = μ_z(y + z • v)`. -/
private def ss_rho {n : ℕ} (V : Vec (n + 1) → ℝ) (p : ℝ → ℝ) (v : Vec n) (z : ℝ)
    (y : Vec n) : ℝ :=
  sliceDensity V p z (y + z • v)

/-- Sheared horizontal slice law `ρ_z`. -/
private def ss_rhoMeas {n : ℕ} (V : Vec (n + 1) → ℝ) (p : ℝ → ℝ) (v : Vec n)
    (z : ℝ) : Measure (Vec n) :=
  lawOfDensity (ss_rho V p v z)

/-- Basic regularity, probability, and finite second moment of `sliceDensity V p z`. -/
private theorem ss_slice_props {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β) {p : ℝ → ℝ} {z : ℝ}
    (hpz : p z = ∫ x : Vec n, Real.exp (-V (Jn z x))) (hp : 0 < p z) :
    (∀ x, 0 < sliceDensity V p z x) ∧
    Continuous (sliceDensity V p z) ∧
    Integrable (sliceDensity V p z) volume ∧
    (∫ x, sliceDensity V p z x) = 1 ∧
    Integrable (fun x => eucSqNorm x * sliceDensity V p z x) volume ∧
    IsProbabilityMeasure (lawOfDensity (sliceDensity V p z)) ∧
    Integrable (fun x => eucSqNorm x) (lawOfDensity (sliceDensity V p z)) := by
  obtain ⟨B, a, hB, ha, hd⟩ := slice_dom hV
  have hβ : 0 < β := lt_of_lt_of_le hV.alpha_pos hV.alpha_le_beta
  have hpos : ∀ x, 0 < sliceDensity V p z x := fun x =>
    div_pos (Real.exp_pos _) hp
  have hle : ∀ x, sliceDensity V p z x ≤ B / p z * Real.exp (-a * eucSqNorm x) := fun x => by
    have h1 : Real.exp (-V (Jn z x)) ≤ B * Real.exp (-a * eucSqNorm x) :=
      le_trans (le_mul_of_one_le_left (Real.exp_pos _).le
        (by linarith [sq_nonneg (partialDeriv V (Fin.natAdd n 0) (Jn z x))])) (hd z x)
    change Real.exp (-V (Jn z x)) / p z ≤ _
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
    exact h1
  have hc : Continuous (sliceDensity V p z) :=
    (Real.continuous_exp.comp ((hV.smooth.continuous.comp
      (continuous_Jn.comp (Continuous.prodMk_right z))).neg)).div_const _
  have hi : Integrable (sliceDensity V p z) volume :=
    ((gaussV n ha).const_mul (B / p z)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hpos x).le]
        exact hle x)
  have hm : (∫ x, sliceDensity V p z x) = 1 := by
    change (∫ x, Real.exp (-V (Jn z x)) / p z) = 1
    rw [integral_div, ← hpz, div_self hp.ne']
  have hsq : Integrable (fun x => eucSqNorm x * sliceDensity V p z x) volume :=
    ((gaussV_sq n ha).const_mul (B / p z)).mono'
      (continuous_eucSqNorm.mul hc).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (eucSqNorm_nonneg _) (hpos x).le)]
        calc eucSqNorm x * sliceDensity V p z x
            ≤ eucSqNorm x * (B / p z * Real.exp (-a * eucSqNorm x)) :=
              mul_le_mul_of_nonneg_left (hle x) (eucSqNorm_nonneg _)
          _ = B / p z * (eucSqNorm x * Real.exp (-a * eucSqNorm x)) := by ring)
  have hprob : IsProbabilityMeasure (lawOfDensity (sliceDensity V p z)) :=
    isProbabilityMeasure_lawOfDensity (fun x => (hpos x).le) hi hm
  have hsq' : Integrable (fun x => eucSqNorm x) (lawOfDensity (sliceDensity V p z)) :=
    (law_int (fun x => (hpos x).le) hi (fun x => eucSqNorm x)).1.2 hsq
  exact ⟨hpos, hc, hi, hm, hsq, hprob, hsq'⟩

/-- Shifting a `lawOfDensity` by `+ a` corresponds to evaluating its density at `· - a`. -/
private theorem ss_lawOfDensity_map_add {n : ℕ} {g : Vec n → ℝ} (h0 : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) (a : Vec n) :
    (lawOfDensity g).map (fun x => x + a) = lawOfDensity (fun x => g (x - a)) := by
  have hmeas : Measurable (fun x : Vec n => x + a) := measurable_id.add_const a
  have hmeas_g : AEMeasurable (fun x : Vec n => ENNReal.ofReal (g x)) volume :=
    hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmp : MeasurePreserving (fun x : Vec n => x + a) volume volume :=
    measurePreserving_add_right volume a
  ext s hs
  rw [Measure.map_apply hmeas hs, lawOfDensity, lawOfDensity,
    withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
  have heq : (∫⁻ x in (fun x => x + a) ⁻¹' s, ENNReal.ofReal (g x)) =
      ∫⁻ x, ((fun x => x + a) ⁻¹' s).indicator (fun x => ENNReal.ofReal (g x)) x :=
    (lintegral_indicator (hmeas hs) _).symm
  rw [heq, ← lintegral_indicator hs]
  have hcomp : ∀ x : Vec n,
      ((fun x => x + a) ⁻¹' s).indicator (fun x => ENNReal.ofReal (g x)) x =
      s.indicator (fun y => ENNReal.ofReal (g (y - a))) (x + a) := fun x => by
    by_cases hx : x + a ∈ s
    · rw [Set.indicator_of_mem (show x ∈ (fun x => x + a) ⁻¹' s from hx),
        Set.indicator_of_mem hx, add_sub_cancel_right]
    · rw [Set.indicator_of_notMem (show x ∉ (fun x => x + a) ⁻¹' s from hx),
        Set.indicator_of_notMem hx]
  calc ∫⁻ x, ((fun x => x + a) ⁻¹' s).indicator (fun x => ENNReal.ofReal (g x)) x
      = ∫⁻ x, s.indicator (fun y => ENNReal.ofReal (g (y - a))) (x + a) :=
        lintegral_congr hcomp
    _ = ∫⁻ y, s.indicator (fun y => ENNReal.ofReal (g (y - a))) y :=
        hmp.lintegral_comp_emb (MeasurableEquiv.addRight a).measurableEmbedding _

/-- Basic properties of `ss_rho` and its shift relation to `centeredSliceDensity`. -/
private theorem ss_rho_props {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β) {p : ℝ → ℝ} (v : Vec n) {z : ℝ}
    (hpz : p z = ∫ x : Vec n, Real.exp (-V (Jn z x))) (hp : 0 < p z) :
    (∀ y, 0 < ss_rho V p v z y) ∧
    Continuous (ss_rho V p v z) ∧
    Integrable (ss_rho V p v z) volume ∧
    (∫ y, ss_rho V p v z y) = 1 ∧
    Integrable (fun y => eucSqNorm y * ss_rho V p v z y) volume ∧
    IsProbabilityMeasure (ss_rhoMeas V p v z) ∧
    Integrable (fun y => eucSqNorm y) (ss_rhoMeas V p v z) ∧
    ss_rhoMeas V p v z =
      (lawOfDensity (centeredSliceDensity V p z)).map
        (fun x => x + (sliceMean V p z - z • v)) := by
  obtain ⟨hpos, hc, hi, hm, hsq, -, -⟩ := ss_slice_props hV hpz hp
  have hrpos : ∀ y, 0 < ss_rho V p v z y := fun y => hpos _
  have hrc : Continuous (ss_rho V p v z) := hc.comp (continuous_id.add continuous_const)
  have hri : Integrable (ss_rho V p v z) volume := hi.comp_add_right (z • v)
  have hrm : (∫ y, ss_rho V p v z y) = 1 :=
    (integral_add_right_eq_self (μ := (volume : Measure (Vec n)))
      (sliceDensity V p z) (z • v)).trans hm
  have hrsq : Integrable (fun y => eucSqNorm y * ss_rho V p v z y) volume := by
    have hI : Integrable (fun x : Vec n =>
        eucSqNorm (x - z • v) * sliceDensity V p z x) volume := by
      refine ((hsq.const_mul 2).add (hi.const_mul (2 * eucSqNorm (z • v)))).mono'
        ((continuous_eucSqNorm.comp (continuous_id.sub continuous_const)).mul hc).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (eucSqNorm_nonneg _) (hpos x).le)]
      calc eucSqNorm (x - z • v) * sliceDensity V p z x
          ≤ 2 * (eucSqNorm x + eucSqNorm (z • v)) * sliceDensity V p z x :=
            mul_le_mul_of_nonneg_right (eucSqNorm_sub_le _ _) (hpos x).le
        _ = 2 * (eucSqNorm x * sliceDensity V p z x) +
              2 * eucSqNorm (z • v) * sliceDensity V p z x := by ring
    exact (hI.comp_add_right (z • v)).congr (ae_of_all _ fun y => by
      change eucSqNorm (y + z • v - z • v) * sliceDensity V p z (y + z • v) = _
      rw [add_sub_cancel_right]; rfl)
  have hrprob : IsProbabilityMeasure (ss_rhoMeas V p v z) :=
    isProbabilityMeasure_lawOfDensity (fun y => (hrpos y).le) hri hrm
  have hrsq' : Integrable (fun y => eucSqNorm y) (ss_rhoMeas V p v z) :=
    (law_int (fun y => (hrpos y).le) hri (fun y => eucSqNorm y)).1.2 hrsq
  have hmap : ss_rhoMeas V p v z =
      (lawOfDensity (centeredSliceDensity V p z)).map
        (fun x => x + (sliceMean V p z - z • v)) := by
    have hci : Integrable (centeredSliceDensity V p z) volume :=
      hi.comp_add_right (sliceMean V p z)
    rw [ss_lawOfDensity_map_add (g := centeredSliceDensity V p z) (fun x => (hpos _).le) hci]
    unfold ss_rhoMeas ss_rho centeredSliceDensity
    congr 1
    funext y
    congr 1
    abel
  exact ⟨hrpos, hrc, hri, hrm, hrsq, hrprob, hrsq', hmap⟩

/-- `W_2²` bound under translating two measures. -/
private theorem ss_w2_shift {n : ℕ} (P Q : Measure (Vec n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable (fun x => eucSqNorm x) P)
    (hQ : Integrable (fun x => eucSqNorm x) Q) (a b : Vec n) :
    w2Sq (P.map (fun x => x + a)) (Q.map (fun x => x + b)) ≤
      2 * w2Sq P Q + 2 * eucSqNorm (a - b) := by
  refine le_of_eps (K := 2) (by norm_num) fun ε hε => ?_
  obtain ⟨π, hπ, h1, h2, hi, hc⟩ := w2_coupling P Q hP hQ hε
  let Φ : Vec n × Vec n → Vec n × Vec n := fun q => (q.1 + a, q.2 + b)
  have hΦ : Measurable Φ :=
    (measurable_fst.add_const a).prodMk (measurable_snd.add_const b)
  have hπ' : IsProbabilityMeasure (π.map Φ) := isProbabilityMeasure_map_of_measurable π hΦ
  have hm_a : Measurable (fun x : Vec n => x + a) := measurable_id.add_const a
  have hm_b : Measurable (fun x : Vec n => x + b) := measurable_id.add_const b
  have m1 : (π.map Φ).map Prod.fst = P.map (fun x => x + a) := by
    rw [Measure.map_map measurable_fst hΦ, ← h1, Measure.map_map hm_a measurable_fst]; rfl
  have m2 : (π.map Φ).map Prod.snd = Q.map (fun x => x + b) := by
    rw [Measure.map_map measurable_snd hΦ, ← h2, Measure.map_map hm_b measurable_snd]; rfl
  have hle : ∀ q : Vec n × Vec n,
      eucSqNorm ((q.1 + a) - (q.2 + b)) ≤ 2 * eucSqNorm (q.1 - q.2) + 2 * eucSqNorm (a - b) := by
    intro q
    have heq : (q.1 + a) - (q.2 + b) = (q.1 - q.2) + (a - b) := by abel
    rw [heq]
    linarith [eucSqNorm_add_le (q.1 - q.2) (a - b)]
  have hb : Integrable (fun q : Vec n × Vec n =>
      2 * eucSqNorm (q.1 - q.2) + 2 * eucSqNorm (a - b)) π :=
    (hi.const_mul 2).add (integrable_const _)
  have hi' : Integrable (fun q : Vec n × Vec n => eucSqNorm ((q.1 + a) - (q.2 + b))) π := by
    refine hb.mono' (measurable_cost.comp hΦ).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
    exact hle q
  have hi_map : Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) (π.map Φ) :=
    (integrable_map_measure measurable_cost.aestronglyMeasurable hΦ.aemeasurable).2 hi'
  calc w2Sq (P.map (fun x => x + a)) (Q.map (fun x => x + b))
      ≤ ∫ z, eucSqNorm (z.1 - z.2) ∂(π.map Φ) :=
        w2SqWith_le_of_coupling (fun _ _ => eucSqNorm_nonneg _) (π.map Φ) m1 m2 hi_map
    _ = ∫ q, eucSqNorm ((q.1 + a) - (q.2 + b)) ∂π :=
        integral_map hΦ.aemeasurable measurable_cost.aestronglyMeasurable
    _ ≤ ∫ q, (2 * eucSqNorm (q.1 - q.2) + 2 * eucSqNorm (a - b)) ∂π :=
        integral_mono hi' hb hle
    _ = 2 * (∫ q, eucSqNorm (q.1 - q.2) ∂π) + 2 * eucSqNorm (a - b) := by
        rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ 2 * w2Sq P Q + 2 * eucSqNorm (a - b) + 2 * ε := by linarith

/-- Smoothness `C^2` of `p` and convexity/derivative properties of `r = log(H / p)`. -/
private theorem ss_p_r_props {p p1 p2 : ℝ → ℝ} (hp_slc : ScalarLogConcave p)
    (hp_pos : ∀ z, 0 < p z) (h1 : ∀ z, HasDerivAt p (p1 z) z)
    (h2 : ∀ z, HasDerivAt p1 (p2 z) z) (h3 : Continuous p2) :
    let H := densitySup p
    let r : ℝ → ℝ := fun z => Real.log (H / p z)
    ContDiff ℝ 2 p ∧
    (∀ z, 0 ≤ r z) ∧
    ConvexOn ℝ univ r ∧
    (∀ z, HasDerivAt r (deriv r z) z) ∧
    (∀ z, HasDerivAt (deriv r) (deriv (deriv r) z) z) ∧
    Continuous r ∧
    Continuous (deriv r) ∧
    Continuous (deriv (deriv r)) ∧
    Monotone (deriv r) ∧
    (∀ z, 0 ≤ deriv (deriv r) z) := by
  intro H r
  obtain ⟨hH0, hH_le, -⟩ := scalar_deficit_identity hp_slc
  have hp_c2 : ContDiff ℝ 2 p := by
    change ContDiff ℝ (1 + 1) p
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun z => (h1 z).differentiableAt, ?_, ?_⟩
    · simp
    · have e1 : deriv p = p1 := funext fun z => (h1 z).deriv
      rw [e1, contDiff_one_iff_deriv]
      exact ⟨fun z => (h2 z).differentiableAt, by
        have e2 : deriv p1 = p2 := funext fun z => (h2 z).deriv
        rw [e2]; exact h3⟩
  have hr0 : ∀ z, 0 ≤ r z := fun z => Real.log_nonneg (by
    rw [le_div_iff₀ (hp_pos z), one_mul]
    exact hH_le z)
  have hd1 : ∀ z, HasDerivAt r (-(p1 z / p z)) z := fun z => by
    have e : r = fun z => Real.log H - Real.log (p z) :=
      funext fun z => Real.log_div hH0.ne' (hp_pos z).ne'
    rw [e]
    exact ((h1 z).log (hp_pos z).ne').const_sub _
  have hd2 : ∀ z, HasDerivAt (fun z => -(p1 z / p z))
      (-((p2 z * p z - p1 z * p1 z) / p z ^ 2)) z := fun z =>
    ((h2 z).div (h1 z) (hp_pos z).ne').neg
  have er1 : deriv r = fun z => -(p1 z / p z) := funext fun z => (hd1 z).deriv
  have hd1' : ∀ z, HasDerivAt r (deriv r z) z := fun z => by rw [er1]; exact hd1 z
  have hd2' : ∀ z, HasDerivAt (deriv r) (deriv (deriv r) z) z := fun z => by
    have h := hd2 z
    rw [← er1] at h
    simpa [h.deriv] using h
  have hcr : Continuous r := continuous_iff_continuousAt.2 fun z => (hd1' z).continuousAt
  have hcr1 : Continuous (deriv r) :=
    continuous_iff_continuousAt.2 fun z => (hd2' z).continuousAt
  have hcr2 : Continuous (deriv (deriv r)) := (log_data hH0 hp_pos h1 h2 h3).2
  have hconv : ConvexOn ℝ univ r := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    rcases hb.eq_or_lt with rfl | hb'
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    have ha_eq : a = 1 - b := by linarith
    have hlc := hp_slc.logConcave x y b hb' (by linarith)
    rw [← ha_eq] at hlc
    have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (hp_pos x) _)
      (Real.rpow_pos_of_pos (hp_pos y) _)) hlc
    rw [Real.log_mul (Real.rpow_pos_of_pos (hp_pos x) _).ne'
        (Real.rpow_pos_of_pos (hp_pos y) _).ne',
      Real.log_rpow (hp_pos x), Real.log_rpow (hp_pos y)] at hlog
    have hH0' : H ≠ 0 := hH0.ne'
    simp only [r, smul_eq_mul, Real.log_div hH0' (hp_pos _).ne']
    have hab1 : a * Real.log H + b * Real.log H = Real.log H := by
      rw [← add_mul, hab, one_mul]
    linarith [mul_comm a (Real.log (p x)), mul_comm b (Real.log (p y))]
  have hmono : Monotone (deriv r) := by
    intro x y hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have h1x : deriv r x * (y - x) ≤ r y - r x := by
      have hsec : ∀ t ∈ Ioo (0 : ℝ) 1,
          (r (x + t * (y - x)) - r x) / t ≤ r y - r x := fun t ⟨ht0, ht1⟩ => by
        have hcv := hconv.2 (mem_univ x) (mem_univ y) (by linarith : 0 ≤ 1 - t) ht0.le
          (by ring)
        have hpt : (1 - t) • x + t • y = x + t * (y - x) := by simp [smul_eq_mul]; ring
        rw [hpt] at hcv
        rw [div_le_iff₀ ht0]
        simp only [smul_eq_mul] at hcv
        linarith
      have hlim : Tendsto (fun t : ℝ => (r (x + t * (y - x)) - r x) / t) (𝓝[>] 0)
          (𝓝 (deriv r x * (y - x))) := by
        have hg : HasDerivAt (fun t : ℝ => r (x + t * (y - x)))
            (deriv r x * (y - x)) 0 := by
          have hlin : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (y - x)).const_add x
          have h0 : x + 0 * (y - x) = x := by ring
          have hc := HasDerivAt.comp (0 : ℝ) (h0 ▸ hd1' x) hlin
          simpa [Function.comp_def] using hc
        have hslope := hg.tendsto_slope_zero_right
        simpa [slope_def_field, sub_zero, div_eq_inv_mul] using hslope
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact hsec t ht
    have h2y : r y - r x ≤ deriv r y * (y - x) := by
      have hsec : ∀ t ∈ Ioo (0 : ℝ) 1,
          r y - r x ≤ (r y - r (y - t * (y - x))) / t := fun t ⟨ht0, ht1⟩ => by
        have hcv := hconv.2 (mem_univ x) (mem_univ y) ht0.le (by linarith : 0 ≤ 1 - t)
          (by ring)
        have hpt : t • x + (1 - t) • y = y - t * (y - x) := by simp [smul_eq_mul]; ring
        rw [hpt] at hcv
        rw [le_div_iff₀ ht0]
        simp only [smul_eq_mul] at hcv
        linarith
      have hlim : Tendsto (fun t : ℝ => (r y - r (y - t * (y - x))) / t) (𝓝[>] 0)
          (𝓝 (deriv r y * (y - x))) := by
        have hg : HasDerivAt (fun t : ℝ => r y - r (y - t * (y - x)))
            (deriv r y * (y - x)) 0 := by
          have hlin : HasDerivAt (fun t : ℝ => y - t * (y - x)) (-(y - x)) 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (y - x)).const_sub y
          have h0 : y - 0 * (y - x) = y := by ring
          have hc1 := (HasDerivAt.comp (0 : ℝ) (h0 ▸ hd1' y) hlin).const_sub (r y)
          have hval : -(deriv r (y - 0 * (y - x)) * -(y - x)) = deriv r y * (y - x) := by
            rw [zero_mul, sub_zero]; ring
          rw [hval] at hc1
          exact hc1
        have hslope := hg.tendsto_slope_zero_right
        simpa [slope_def_field, sub_zero, div_eq_inv_mul] using hslope
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact hsec t ht
    nlinarith
  have hr2_nn : ∀ z, 0 ≤ deriv (deriv r) z := fun z => by
    have hslope := (hd2' z).tendsto_slope_zero_right
    refine ge_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact smul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmono (by linarith)))
  exact ⟨hp_c2, hr0, hconv, hd1', hd2', hcr, hcr1, hcr2, hmono, hr2_nn⟩

/-- For a continuous everywhere-positive scalar log-concave density, `0 < scalarDeficit p`. -/
private theorem ss_deficit_pos {p : ℝ → ℝ} (hp_slc : ScalarLogConcave p)
    (hp_cont : Continuous p) (hp_pos : ∀ z, 0 < p z) :
    0 < scalarDeficit p := by
  obtain ⟨hH0, hH_le, _, hid, _, _⟩ := scalar_deficit_identity hp_slc
  set H := densitySup p
  set a := 1 / (2 * H)
  have ha0 : 0 < a := by positivity
  have h1 : 0 ≤ ∫ z in Icc (-a) a, (a ^ 2 - z ^ 2) * (H - p z) :=
    setIntegral_nonneg measurableSet_Icc fun z hz =>
      mul_nonneg (by nlinarith [hz.1, hz.2]) (sub_nonneg.mpr (hH_le z))
  have hsub : Icc (a + 1) (a + 2) ⊆ {z : ℝ | a < |z|} := fun z hz => by
    show a < |z|
    have : a + 1 ≤ z := hz.1
    rw [abs_of_pos (by linarith)]
    linarith
  have hc_int : Continuous (fun z : ℝ => (z ^ 2 - a ^ 2) * p z) :=
    ((continuous_pow 2).sub continuous_const).mul hp_cont
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : a + 1 ≤ a + 2)) hc_int.continuousOn
  have hm_pos : 0 < (z₀ ^ 2 - a ^ 2) * p z₀ :=
    mul_pos (by nlinarith [hz₀_mem.1]) (hp_pos z₀)
  have htail_int : IntegrableOn (fun z : ℝ => (z ^ 2 - a ^ 2) * p z) {z : ℝ | a < |z|} volume := by
    have hz2 : Integrable (fun z : ℝ => z ^ 2 * p z) volume := by
      -- `scalarDeficit` identity holds; use `hp_slc.var_one` indirectly via `hp_slc`
      by_contra hni
      have := integral_undef hni
      linarith [hp_slc.var_one]
    have hdiff : Integrable (fun z : ℝ => (z ^ 2 - a ^ 2) * p z) volume :=
      (hz2.sub (hp_slc.integrable.const_mul (a ^ 2))).congr (ae_of_all _ fun z => by
        dsimp only [Pi.sub_apply]; ring)
    exact hdiff.integrableOn
  have h2 : 0 < ∫ z in {z : ℝ | a < |z|}, (z ^ 2 - a ^ 2) * p z := by
    have hnn_set : ∀ z ∈ {z : ℝ | a < |z|}, 0 ≤ (z ^ 2 - a ^ 2) * p z := fun z hz => by
      have habs : a < |z| := hz
      have hsq : a ^ 2 < z ^ 2 := by
        rw [← sq_abs z]
        exact sq_lt_sq' (by linarith [abs_nonneg z]) habs
      exact mul_nonneg (by linarith) (hp_pos z).le
    have hle1 : (∫ z in Icc (a + 1) (a + 2), (z ^ 2 - a ^ 2) * p z) ≤
        ∫ z in {z : ℝ | a < |z|}, (z ^ 2 - a ^ 2) * p z :=
      setIntegral_mono_set htail_int
        ((ae_restrict_iff' (measurableSet_lt measurable_const continuous_abs.measurable)).2
          (ae_of_all _ hnn_set))
        (Eventually.of_forall hsub)
    have hle0 : (z₀ ^ 2 - a ^ 2) * p z₀ ≤ ∫ z in Icc (a + 1) (a + 2), (z ^ 2 - a ^ 2) * p z := by
      have hconst : (∫ _ in Icc (a + 1) (a + 2), (z₀ ^ 2 - a ^ 2) * p z₀) =
          (z₀ ^ 2 - a ^ 2) * p z₀ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
        have : (a + 2) - (a + 1) = 1 := by ring
        rw [this, ENNReal.toReal_ofReal zero_le_one, one_mul]
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hc_int.integrableOn_Icc measurableSet_Icc fun z hz => hz₀_min hz
    linarith
  linarith

/-- Weighted Cauchy–Schwarz on an interval:
`(∫_a^b √(g z) dz)² ≤ (∫_a^b w z dz) * (∫_a^b (g z / w z) dz)`. -/
private theorem ss_cs_sqrt {a b : ℝ} (hab : a ≤ b) {g w : ℝ → ℝ}
    (hg_c : Continuous g) (hg0 : ∀ z ∈ Icc a b, 0 ≤ g z)
    (hw_c : Continuous w) (hw0 : ∀ z ∈ Icc a b, 0 < w z) :
    (∫ z in a..b, Real.sqrt (g z)) ^ 2 ≤
      (∫ z in a..b, w z) * (∫ z in a..b, g z / w z) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  set S := ∫ z in a..b, Real.sqrt (g z)
  set W := ∫ z in a..b, w z
  set G := ∫ z in a..b, g z / w z
  have hS0 : 0 ≤ S := intervalIntegral.integral_nonneg hab fun z hz => Real.sqrt_nonneg _
  have hG0 : 0 ≤ G := intervalIntegral.integral_nonneg hab fun z hz =>
    div_nonneg (hg0 z hz) (hw0 z hz).le
  have hW_pos : 0 < W := by
    obtain ⟨z₀, hz₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hw_c.continuousOn
    have hlw : (∫ _ in a..b, w z₀) ≤ W :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const (hw_c.intervalIntegrable a b)
        fun z hz => hmin hz
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlw
    nlinarith [hw0 z₀ hz₀]
  have hgw_int : IntervalIntegrable (fun z => g z / w z) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact hg_c.continuousOn.div hw_c.continuousOn fun z hz => (hw0 z hz).ne'
  have hsq_int : IntervalIntegrable (fun z => Real.sqrt (g z)) volume a b :=
    (Real.continuous_sqrt.comp hg_c).intervalIntegrable a b
  have hkey : ∀ c : ℝ, 0 < c → 2 * c * S ≤ c ^ 2 * W + G := fun c hc => by
    have hpt : ∀ z ∈ Icc a b, 2 * c * Real.sqrt (g z) ≤ c ^ 2 * w z + g z / w z := by
      intro z hz
      have hwz : 0 < w z := hw0 z hz
      have hgz : 0 ≤ g z := hg0 z hz
      have hsq : 0 ≤ (c * Real.sqrt (w z) - Real.sqrt (g z) / Real.sqrt (w z)) ^ 2 :=
        sq_nonneg _
      have he : (c * Real.sqrt (w z) - Real.sqrt (g z) / Real.sqrt (w z)) ^ 2 =
          c ^ 2 * w z + g z / w z - 2 * c * Real.sqrt (g z) := by
        have hsw : Real.sqrt (w z) ≠ 0 := (Real.sqrt_pos.mpr hwz).ne'
        rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hwz.le, Real.sq_sqrt hgz]
        field_simp [hsw]
        ring
      linarith
    have hint := intervalIntegral.integral_mono_on hab (hsq_int.const_mul (2 * c))
      ((hw_c.intervalIntegrable a b).const_mul (c ^ 2) |>.add hgw_int) hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hw_c.intervalIntegrable a b).const_mul _) hgw_int,
      intervalIntegral.integral_const_mul] at hint
    exact hint
  rcases hG0.eq_or_lt with hG_eq | hG_pos
  · have hS_eq : S = 0 := by
      refine le_antisymm ?_ hS0
      by_contra hpos
      push Not at hpos
      have hc : 0 < S / W := div_pos hpos hW_pos
      have hk := hkey (S / W) hc
      rw [← hG_eq, add_zero] at hk
      have hcalc : 2 * (S / W) * S - (S / W) ^ 2 * W = S ^ 2 / W := by
        field_simp [hW_pos.ne']; ring
      have : 0 < S ^ 2 / W := div_pos (sq_pos_of_pos hpos) hW_pos
      linarith
    rw [hS_eq, zero_pow two_ne_zero, ← hG_eq, mul_zero]
  · set c := Real.sqrt (G / W)
    have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hG_pos hW_pos)
    have hk := hkey c hc
    have hc2 : c ^ 2 = G / W := Real.sq_sqrt (div_nonneg hG_pos.le hW_pos.le)
    rw [hc2, div_mul_cancel₀ _ hW_pos.ne'] at hk
    have hS_le : S ≤ Real.sqrt (W * G) := by
      have h1 : c * S ≤ G := by linarith
      have h2 : S ≤ G / c := (le_div_iff₀' hc).mpr h1
      have h3 : G / c = Real.sqrt (W * G) := by
        rw [show c = Real.sqrt G / Real.sqrt W from Real.sqrt_div hG_pos.le W,
          div_div_eq_mul_div, Real.sqrt_mul hW_pos.le]
        have hsG : Real.sqrt G ≠ 0 := (Real.sqrt_pos.mpr hG_pos).ne'
        calc G * Real.sqrt W / Real.sqrt G
            = (Real.sqrt G * Real.sqrt G) * Real.sqrt W / Real.sqrt G := by
              rw [Real.mul_self_sqrt hG_pos.le]
          _ = Real.sqrt W * Real.sqrt G := by
              rw [mul_assoc, mul_comm (Real.sqrt G) (Real.sqrt W), ← mul_assoc, mul_div_assoc,
                div_self hsG, mul_one, mul_comm]
      linarith
    calc S ^ 2 ≤ (Real.sqrt (W * G)) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (W * G)]) hS_le
      _ = W * G := Real.sq_sqrt (mul_nonneg hW_pos.le hG_pos.le)

/-- Elementary `L²` Cauchy–Schwarz for integrals against a measure. -/
private theorem ss_cs_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → ℝ}
    (hA2 : Integrable (fun x => (A x) ^ 2) μ)
    (hB2 : Integrable (fun x => (B x) ^ 2) μ)
    (hAB : Integrable (fun x => A x * B x) μ) :
    (∫ x, A x * B x ∂μ) ^ 2 ≤
      (∫ x, (A x) ^ 2 ∂μ) * (∫ x, (B x) ^ 2 ∂μ) := by
  set a := ∫ x, (A x) ^ 2 ∂μ
  set b := ∫ x, (B x) ^ 2 ∂μ
  set c := ∫ x, A x * B x ∂μ
  have ha : 0 ≤ a := integral_nonneg fun x => sq_nonneg _
  have hb : 0 ≤ b := integral_nonneg fun x => sq_nonneg _
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * c + b := fun t => by
    have hnn : 0 ≤ ∫ x, (t * A x + B x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have heq : (fun x => (t * A x + B x) ^ 2) =
        fun x => (t ^ 2 * (A x) ^ 2 + 2 * t * (A x * B x)) + (B x) ^ 2 := by ext x; ring
    have h1 : Integrable (fun x => t ^ 2 * (A x) ^ 2) μ := hA2.const_mul (t ^ 2)
    have h2 : Integrable (fun x => 2 * t * (A x * B x)) μ := hAB.const_mul (2 * t)
    have h12 : Integrable (fun x => t ^ 2 * (A x) ^ 2 + 2 * t * (A x * B x)) μ := h1.add h2
    rw [heq, integral_add h12 hB2, integral_add h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  rcases ha.eq_or_lt with ha0 | ha_pos
  · rw [← ha0, zero_mul]
    have hc0 : c = 0 := by
      by_contra hne
      have := hq (-(b + 1) / (2 * c))
      rw [← ha0, mul_zero, zero_add] at this
      have hcalc : 2 * (-(b + 1) / (2 * c)) * c = -(b + 1) := by field_simp [hne]
      linarith
    rw [hc0, zero_pow two_ne_zero]
  · have := hq (-c / a)
    have hcalc : (-c / a) ^ 2 * a + 2 * (-c / a) * c + b = b - c ^ 2 / a := by
      field_simp [ha_pos.ne']; ring
    rw [hcalc, sub_nonneg, div_le_iff₀ ha_pos] at this
    nlinarith

/-- Transfer a `π`-a.e. upper bound `f_s (Φ q) ≤ K * h (Φ q)` on the pushforward density
`π.map Φ = lawOfDensity f_s` to a Lebesgue-a.e. bound `f_s w ≤ K * h w`. -/
private theorem ss_ae_density_le_of_map {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {π : Measure Ω} {Φ : Ω → Vec n} (hΦ : Measurable Φ)
    {f_s h : Vec n → ℝ} (hf0 : ∀ w, 0 ≤ f_s w) (hfi : Integrable f_s volume)
    (hh_pos : ∀ w, 0 < h w) (hh_meas : Measurable h)
    {K : ℝ} (hK : 0 ≤ K)
    (hmap : π.map Φ = lawOfDensity f_s)
    (hae : ∀ᵐ q ∂π, f_s (Φ q) ≤ K * h (Φ q)) :
    ∀ᵐ w ∂volume, f_s w ≤ K * h w := by
  have hfm : AEStronglyMeasurable f_s volume := hfi.aestronglyMeasurable
  let f' : Vec n → ℝ := hfm.mk f_s
  have hf'_meas : Measurable f' := hfm.stronglyMeasurable_mk.measurable
  have hf'_ae : f_s =ᵐ[volume] f' := hfm.ae_eq_mk
  have hlaw_eq : lawOfDensity f_s = lawOfDensity f' :=
    withDensity_congr_ae (hf'_ae.mono fun w hw => congrArg ENNReal.ofReal hw)
  have hf'_map : π.map Φ = lawOfDensity f' := hmap.trans hlaw_eq
  have hnull : ∀ᵐ q ∂π, f_s (Φ q) = f' (Φ q) := by
    let E := {w : Vec n | f_s w ≠ f' w}
    have hE0 : volume E = 0 := ae_iff.mp hf'_ae
    obtain ⟨B, hEB, hBm, hB0⟩ := exists_measurable_superset_of_null hE0
    have hπB : π (Φ ⁻¹' B) = 0 := by
      rw [← Measure.map_apply hΦ hBm, hmap, lawOfDensity, withDensity_apply _ hBm,
        Measure.restrict_eq_zero.mpr hB0, lintegral_zero_measure]
    filter_upwards [compl_mem_ae_iff.mpr hπB] with q hq
    by_contra hne
    exact hq (hEB hne)
  let S : Set (Vec n) := {w | K * h w < f' w}
  have hSm : MeasurableSet S := measurableSet_lt (measurable_const.mul hh_meas) hf'_meas
  have hπS : π (Φ ⁻¹' S) = 0 := by
    have hsub : ∀ᵐ q ∂π, q ∉ Φ ⁻¹' S := by
      filter_upwards [hae, hnull] with q hq1 hq2
      show ¬ (K * h (Φ q) < f' (Φ q))
      rw [← hq2]; linarith
    simpa [Set.preimage, not_not] using ae_iff.mp hsub
  have hlawS : (lawOfDensity f') S = 0 := by
    rw [← hf'_map, Measure.map_apply hΦ hSm, hπS]
  rw [lawOfDensity, withDensity_apply _ hSm, lintegral_eq_zero_iff hf'_meas.ennreal_ofReal] at hlawS
  have hvolS : volume S = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hSm] at hlawS
    have hnot : ∀ᵐ w ∂volume, w ∉ S := hlawS.mono fun w hw hwS => by
      have hpos : 0 < f' w := lt_of_le_of_lt (mul_nonneg hK (hh_pos w).le) hwS
      exact (ENNReal.ofReal_pos.mpr hpos).ne' (hw hwS)
    simpa [not_not] using ae_iff.mp hnot
  filter_upwards [hf'_ae, compl_mem_ae_iff.mpr hvolS] with w hw1 hw2
  rw [hw1]
  exact not_lt.mp hw2

/-- Elementary bound `exp u ≤ 1 + 2 u` for `0 ≤ u ≤ 1/2`. -/
private theorem ss_exp_le_one_add_two {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have hle : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  have hmul : Real.exp u * (1 - u) ≤ 1 := by
    calc Real.exp u * (1 - u)
        ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hprod : 1 ≤ (1 + 2 * u) * (1 - u) := by nlinarith
  nlinarith

/-- Mean interpolation bound on `[-1, 1]`:
`|m_z - ((m_1 + m_{-1})/2 + z • v)|² ≤ C_m² (1 + C₂ d)² (2 C₂ d)` via `mccann_interp`. -/
private theorem ss_mean_interp_bound
    (hVillani : VillaniSectionInputs)
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    {C₂ C_m : ℝ} (hC₂ : 0 < C₂) (hCm : 0 < C_m)
    (hmid : ∀ z ∈ Icc (-1 : ℝ) 1,
      Real.log (densitySup p / p z) + |deriv (fun w => Real.log (densitySup p / p w)) z| ≤
        C₂ * scalarDeficit p)
    (hsmall : C₂ * scalarDeficit p ≤ 1 / 2)
    (hcov : ∀ z : ℝ, ∀ u : Vec n, eucSqNorm u = 1 →
      (∫ x, (eucInner u (x - sliceMean V p z)) ^ 2 * sliceDensity V p z x) ≤
        (C_m * (1 + Real.log (densitySup p / p z))) ^ 2)
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    let v : Vec n := (1 / 2 : ℝ) • (sliceMean V p 1 - sliceMean V p (-1))
    let m_int : Vec n := (1 / 2 : ℝ) • (sliceMean V p 1 + sliceMean V p (-1)) + z • v
    eucSqNorm (m_int - sliceMean V p z) ≤
      (C_m * (1 + C₂ * scalarDeficit p)) ^ 2 * (2 * C₂ * scalarDeficit p) := by
  intro v m_int
  have hd_nn : 0 ≤ scalarDeficit p := by
    rw [hp_eq]
    exact (scalar_deficit_identity (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1).2.2.2.2.1
  have hrhs_nn : 0 ≤ (C_m * (1 + C₂ * scalarDeficit p)) ^ 2 * (2 * C₂ * scalarDeficit p) := by
    positivity
  rcases hz.1.eq_or_lt with hzm | hz_gt
  · have hzero : m_int - sliceMean V p z = 0 := by
      subst hzm; funext i; simp only [m_int, v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]; ring
    rw [hzero, eucSqNorm_zero]; exact hrhs_nn
  rcases hz.2.eq_or_lt with hzp | hz_lt
  · have hzero : m_int - sliceMean V p z = 0 := by
      subst hzp; funext i; simp only [m_int, v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]; ring
    rw [hzero, eucSqNorm_zero]; exact hrhs_nn
  obtain ⟨e0, hp_pos, -⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p :=
    hp_eq ▸ (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  obtain ⟨hH0, hH_le, -⟩ := scalar_deficit_identity hp_slc
  set H := densitySup p
  set r : ℝ → ℝ := fun w => Real.log (H / p w)
  have hr_nn : ∀ w, 0 ≤ r w := fun w => Real.log_nonneg (by
    rw [le_div_iff₀ (hp_pos w), one_mul]; exact hH_le w)
  obtain ⟨h0_pos, _, h0_int, h0_mass, h0_sq, _, _⟩ := ss_slice_props hV (e0 (-1)) (hp_pos (-1))
  obtain ⟨h1_pos, _, h1_int, h1_mass, h1_sq, _, _⟩ := ss_slice_props hV (e0 1) (hp_pos 1)
  obtain ⟨hz_pos, hz_cont, hz_int, hz_mass, hz_sq, hz_prob, hz_sq'⟩ :=
    ss_slice_props hV (e0 z) (hp_pos z)
  set s : ℝ := (1 + z) / 2
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  have h1ms : 1 - s = (1 - z) / 2 := by ring
  obtain ⟨π, f_s, hπ_prob, hπ1, hπ2, _, _, hfs_nn, hfs_int, hfs_mass, hfs_map, hfs_ae⟩ :=
    hVillani.mccann_interp (sliceDensity V p (-1)) (sliceDensity V p 1) s hs0 hs1
      (fun x => (h0_pos x).le) h0_int h0_mass h0_sq
      (fun x => (h1_pos x).le) h1_int h1_mass h1_sq
  let K : ℝ := p z / (p (-1) ^ (1 - s) * p 1 ^ s)
  have hK_pos : 0 < K :=
    div_pos (hp_pos z) (mul_pos (Real.rpow_pos_of_pos (hp_pos (-1)) _)
      (Real.rpow_pos_of_pos (hp_pos 1) _))
  have hK_le : K ≤ 1 + 2 * C₂ * scalarDeficit p := by
    have hlogK : Real.log K = (1 - s) * r (-1) + s * r 1 - r z := by
      have hp_eq_r : ∀ w, Real.log (p w) = Real.log H - r w := fun w => by
        simp only [r, Real.log_div hH0.ne' (hp_pos w).ne']; ring
      rw [Real.log_div (hp_pos z).ne'
          (mul_pos (Real.rpow_pos_of_pos (hp_pos (-1)) _)
            (Real.rpow_pos_of_pos (hp_pos 1) _)).ne',
        Real.log_mul (Real.rpow_pos_of_pos (hp_pos (-1)) _).ne'
          (Real.rpow_pos_of_pos (hp_pos 1) _).ne',
        Real.log_rpow (hp_pos (-1)), Real.log_rpow (hp_pos 1),
        hp_eq_r z, hp_eq_r (-1), hp_eq_r 1]
      ring
    have hr_m1 : r (-1) ≤ C₂ * scalarDeficit p := by
      have := hmid (-1) ⟨le_rfl, by norm_num⟩
      dsimp only [r, H]
      linarith [abs_nonneg (deriv (fun w => Real.log (densitySup p / p w)) (-1))]
    have hr_p1 : r 1 ≤ C₂ * scalarDeficit p := by
      have := hmid 1 ⟨by norm_num, le_rfl⟩
      dsimp only [r, H]
      linarith [abs_nonneg (deriv (fun w => Real.log (densitySup p / p w)) 1)]
    have hlogK_le : Real.log K ≤ C₂ * scalarDeficit p := by
      rw [hlogK]
      nlinarith [hr_nn z]
    calc K = Real.exp (Real.log K) := (Real.exp_log hK_pos).symm
      _ ≤ Real.exp (C₂ * scalarDeficit p) := Real.exp_le_exp.mpr hlogK_le
      _ ≤ 1 + 2 * (C₂ * scalarDeficit p) := ss_exp_le_one_add_two (by positivity) hsmall
      _ = 1 + 2 * C₂ * scalarDeficit p := by ring
  let Φ : Vec n × Vec n → Vec n := fun q => (1 - s) • q.1 + s • q.2
  have hΦ_meas : Measurable Φ :=
    (measurable_fst.const_smul (1 - s)).add (measurable_snd.const_smul s)
  have hpt_bound : ∀ q : Vec n × Vec n,
      sliceDensity V p (-1) q.1 ^ (1 - s) * sliceDensity V p 1 q.2 ^ s ≤
        K * sliceDensity V p z (Φ q) := by
    intro q
    unfold sliceDensity
    rw [Real.div_rpow (Real.exp_pos _).le (hp_pos (-1)).le,
      Real.div_rpow (Real.exp_pos _).le (hp_pos 1).le,
      div_mul_div_comm]
    have hlc := hf.logConcave (Jn (-1) q.1) (Jn 1 q.2) s hs0 hs1
    have hcombo : (1 - s) • Jn (-1) q.1 + s • Jn 1 q.2 = Jn z (Φ q) := by
      unfold Jn Φ
      rw [joinVec_combo]
      congr 1
      funext _
      linarith
    rw [hcombo] at hlc
    have hden_pos : 0 < p (-1) ^ (1 - s) * p 1 ^ s :=
      mul_pos (Real.rpow_pos_of_pos (hp_pos (-1)) _) (Real.rpow_pos_of_pos (hp_pos 1) _)
    calc Real.exp (-V (Jn (-1) q.1)) ^ (1 - s) * Real.exp (-V (Jn 1 q.2)) ^ s /
          (p (-1) ^ (1 - s) * p 1 ^ s)
        ≤ Real.exp (-V (Jn z (Φ q))) / (p (-1) ^ (1 - s) * p 1 ^ s) :=
          div_le_div_of_nonneg_right hlc hden_pos.le
      _ = K * (Real.exp (-V (Jn z (Φ q))) / p z) := by
          dsimp only [K]; field_simp [(hp_pos z).ne', hden_pos.ne']
  have hfs_le_ae : ∀ᵐ w ∂volume, f_s w ≤ K * sliceDensity V p z w :=
    ss_ae_density_le_of_map hΦ_meas hfs_nn hfs_int hz_pos hz_cont.measurable hK_pos.le hfs_map
      (hfs_ae.mono fun q hq => hq.trans (hpt_bound q))
  -- Now test `m_int - m_z` against any unit vector `u`
  set a : Vec n := m_int - sliceMean V p z
  by_cases ha0 : eucSqNorm a = 0
  · rw [ha0]; exact hrhs_nn
  have ha_pos : 0 < eucSqNorm a := lt_of_le_of_ne (eucSqNorm_nonneg a) (Ne.symm ha0)
  let u : Vec n := (Real.sqrt (eucSqNorm a))⁻¹ • a
  have hu_norm : eucSqNorm u = 1 := by
    rw [eucSqNorm_smul, inv_pow, Real.sq_sqrt ha_pos.le, inv_mul_cancel₀ ha_pos.ne']
  have hua : eucInner u a = Real.sqrt (eucSqNorm a) := by
    rw [show eucInner u a = _ from eucInner_smul_left _ _ _, eucInner_self]
    calc (Real.sqrt (eucSqNorm a))⁻¹ * eucSqNorm a
        = (Real.sqrt (eucSqNorm a))⁻¹ * (Real.sqrt (eucSqNorm a) * Real.sqrt (eucSqNorm a)) := by
          rw [Real.mul_self_sqrt ha_pos.le]
      _ = Real.sqrt (eucSqNorm a) := by
          rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr ha_pos).ne', one_mul]
  -- Integrability of linear forms under μ_{-1}, μ_1, μ_z, and f_s
  have hlin_int : ∀ (w₀ : ℝ), p w₀ = ∫ x : Vec n, Real.exp (-V (Jn w₀ x)) → 0 < p w₀ →
      Integrable (fun x : Vec n => eucInner u x * sliceDensity V p w₀ x) volume ∧
      (∫ x, eucInner u x * sliceDensity V p w₀ x) = eucInner u (sliceMean V p w₀) := by
    intro w₀ he0 hpw
    obtain ⟨hw_pos, _, hw_int, _, hw_sq, _, _⟩ := ss_slice_props hV he0 hpw
    have hci : ∀ i : Fin n, Integrable (fun x : Vec n => x i * sliceDensity V p w₀ x) volume := by
      intro i
      refine (hw_sq.add hw_int).mono'
        ((continuous_apply i).aestronglyMeasurable.mul hw_int.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_pos x).le]
      have hsq : (x i) ^ 2 ≤ eucSqNorm x :=
        Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have habs : |x i| ≤ eucSqNorm x + 1 := by nlinarith [sq_abs (x i), sq_nonneg (|x i| - 1)]
      calc |x i| * sliceDensity V p w₀ x ≤ (eucSqNorm x + 1) * sliceDensity V p w₀ x :=
            mul_le_mul_of_nonneg_right habs (hw_pos x).le
        _ = eucSqNorm x * sliceDensity V p w₀ x + sliceDensity V p w₀ x := by ring
    have he : (fun x : Vec n => eucInner u x * sliceDensity V p w₀ x) =
        fun x => ∑ i : Fin n, u i * (x i * sliceDensity V p w₀ x) := by
      ext x; simp only [eucInner, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [he]
    refine ⟨integrable_finsetSum _ fun i _ => (hci i).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun i _ => (hci i).const_mul _]
    simp only [integral_const_mul, eucInner, sliceMean]
  have hlin_m1 := hlin_int (-1) (e0 (-1)) (hp_pos (-1))
  have hlin_p1 := hlin_int 1 (e0 1) (hp_pos 1)
  have hlin_z := hlin_int z (e0 z) (hp_pos z)
  have hlin_fs : Integrable (fun w : Vec n => eucInner u w * f_s w) volume := by
    refine ((hz_sq.add hz_int).const_mul K).mono'
      ((measurable_eucInner u).aestronglyMeasurable.mul hfs_int.aestronglyMeasurable) ?_
    filter_upwards [hfs_le_ae] with w hw
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfs_nn w)]
    have hcs : |eucInner u w| ≤ eucSqNorm w + 1 := by
      have h1 : (eucInner u w) ^ 2 ≤ eucSqNorm w := by
        simpa [hu_norm] using eucInner_sq_le u w
      nlinarith [sq_abs (eucInner u w), sq_nonneg (|eucInner u w| - 1)]
    calc |eucInner u w| * f_s w
        ≤ (eucSqNorm w + 1) * (K * sliceDensity V p z w) :=
          mul_le_mul hcs hw (hfs_nn w) (by linarith [eucSqNorm_nonneg w])
      _ = K * (eucSqNorm w * sliceDensity V p z w + sliceDensity V p z w) := by ring
  have hmean_fs : (∫ w, eucInner u w * f_s w) = eucInner u m_int := by
    rw [← (law_int hfs_nn hfs_int (eucInner u)).2, ← hfs_map]
    have hmap_int : (∫ w, eucInner u w ∂(π.map Φ)) = ∫ q, eucInner u (Φ q) ∂π :=
      integral_map hΦ_meas.aemeasurable (measurable_eucInner u).aestronglyMeasurable
    rw [hmap_int]
    have heΦ : (fun q : Vec n × Vec n => eucInner u (Φ q)) =
        fun q => (1 - s) * eucInner u q.1 + s * eucInner u q.2 := by
      ext q; exact eucInner_combo u q.1 q.2 (1 - s) s
    have hq1_int : Integrable (fun q : Vec n × Vec n => eucInner u q.1) π := by
      have h1 : Integrable (eucInner u) (π.map Prod.fst) := by
        rw [hπ1]
        exact (law_int (fun x => (h0_pos x).le) h0_int (eucInner u)).1.2 hlin_m1.1
      exact (integrable_map_measure (measurable_eucInner u).aestronglyMeasurable
        measurable_fst.aemeasurable).1 h1
    have hq2_int : Integrable (fun q : Vec n × Vec n => eucInner u q.2) π := by
      have h2 : Integrable (eucInner u) (π.map Prod.snd) := by
        rw [hπ2]
        exact (law_int (fun x => (h1_pos x).le) h1_int (eucInner u)).1.2 hlin_p1.1
      exact (integrable_map_measure (measurable_eucInner u).aestronglyMeasurable
        measurable_snd.aemeasurable).1 h2
    rw [heΦ, integral_add (hq1_int.const_mul _) (hq2_int.const_mul _),
      integral_const_mul, integral_const_mul]
    have hi1 : (∫ q, eucInner u q.1 ∂π) = eucInner u (sliceMean V p (-1)) := by
      rw [← integral_map measurable_fst.aemeasurable (measurable_eucInner u).aestronglyMeasurable,
        hπ1, (law_int (fun x => (h0_pos x).le) h0_int (eucInner u)).2, hlin_m1.2]
    have hi2 : (∫ q, eucInner u q.2 ∂π) = eucInner u (sliceMean V p 1) := by
      rw [← integral_map measurable_snd.aemeasurable (measurable_eucInner u).aestronglyMeasurable,
        hπ2, (law_int (fun x => (h1_pos x).le) h1_int (eucInner u)).2, hlin_p1.2]
    rw [hi1, hi2]
    have hcombo_m : m_int = (1 - s) • sliceMean V p (-1) + s • sliceMean V p 1 := by
      funext i
      simp only [m_int, v, s, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcombo_m, eucInner_combo]
  -- Now write `eucInner u a = ∫ A * B dμ_z` and apply `ss_cs_integral`
  let μz := lawOfDensity (sliceDensity V p z)
  let A : Vec n → ℝ := fun w => eucInner u (w - sliceMean V p z)
  let B : Vec n → ℝ := fun w => f_s w / sliceDensity V p z w - 1
  have hA2_vol : Integrable (fun w => (A w) ^ 2 * sliceDensity V p z w) volume := by
    have he : ∀ w, (A w) ^ 2 ≤ 2 * (eucSqNorm w + eucSqNorm (sliceMean V p z)) := fun w => by
      have h1 : (A w) ^ 2 ≤ eucSqNorm (w - sliceMean V p z) := by
        simpa [A, hu_norm] using eucInner_sq_le u (w - sliceMean V p z)
      exact h1.trans (eucSqNorm_sub_le w (sliceMean V p z))
    refine ((hz_sq.const_mul 2).add (hz_int.const_mul (2 * eucSqNorm (sliceMean V p z)))).mono'
      ((((measurable_eucInner u).comp (measurable_id.sub_const _)).pow_const 2).aestronglyMeasurable.mul
        hz_cont.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hz_pos w).le)]
    calc (A w) ^ 2 * sliceDensity V p z w
        ≤ 2 * (eucSqNorm w + eucSqNorm (sliceMean V p z)) * sliceDensity V p z w :=
          mul_le_mul_of_nonneg_right (he w) (hz_pos w).le
      _ = 2 * (eucSqNorm w * sliceDensity V p z w) +
            2 * eucSqNorm (sliceMean V p z) * sliceDensity V p z w := by ring
  have hA2 : Integrable (fun w => (A w) ^ 2) μz :=
    (law_int (fun w => (hz_pos w).le) hz_int (fun w => (A w) ^ 2)).1.2 hA2_vol
  have hB_ae_bd : ∀ᵐ w ∂volume, |B w| ≤ K + 1 := by
    filter_upwards [hfs_le_ae] with w hw
    have hq0 : 0 ≤ f_s w / sliceDensity V p z w := div_nonneg (hfs_nn w) (hz_pos w).le
    have hqK : f_s w / sliceDensity V p z w ≤ K := (div_le_iff₀ (hz_pos w)).mpr hw
    rw [abs_le]; constructor <;> linarith
  have hB_meas : AEStronglyMeasurable B volume := by
    have hinv : Continuous (fun w => (sliceDensity V p z w)⁻¹) :=
      hz_cont.inv₀ fun w => (hz_pos w).ne'
    have hmul : AEStronglyMeasurable (fun w => f_s w * (sliceDensity V p z w)⁻¹) volume :=
      hfs_int.aestronglyMeasurable.mul hinv.aestronglyMeasurable
    have hdiv : AEStronglyMeasurable (fun w => f_s w / sliceDensity V p z w) volume := by
      simpa only [div_eq_mul_inv] using hmul
    exact hdiv.sub aestronglyMeasurable_const
  have hB2_vol : Integrable (fun w => (B w) ^ 2 * sliceDensity V p z w) volume := by
    refine (hz_int.const_mul ((K + 1) ^ 2)).mono'
      ((hB_meas.pow 2).mul hz_cont.aestronglyMeasurable) ?_
    filter_upwards [hB_ae_bd] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hz_pos w).le)]
    have hsq : (B w) ^ 2 ≤ (K + 1) ^ 2 := by
      rw [← sq_abs (B w)]
      exact sq_le_sq' (by linarith [abs_nonneg (B w)]) hw
    exact mul_le_mul_of_nonneg_right hsq (hz_pos w).le
  have hB2 : Integrable (fun w => (B w) ^ 2) μz :=
    (law_int (fun w => (hz_pos w).le) hz_int (fun w => (B w) ^ 2)).1.2 hB2_vol
  have hAB_vol : Integrable (fun w => A w * B w * sliceDensity V p z w) volume := by
    have heq : (fun w => A w * B w * sliceDensity V p z w) =
        fun w => (eucInner u w * f_s w - eucInner u (sliceMean V p z) * f_s w) -
          (eucInner u w * sliceDensity V p z w -
            eucInner u (sliceMean V p z) * sliceDensity V p z w) := by
      ext w
      have hA_eq : A w = eucInner u w - eucInner u (sliceMean V p z) := by
        simpa [A, sub_eq_add_neg] using eucInner_combo u w (sliceMean V p z) 1 (-1)
      have hne : sliceDensity V p z w ≠ 0 := (hz_pos w).ne'
      dsimp only [B]
      rw [hA_eq]
      field_simp [hne]
    rw [heq]
    exact (hlin_fs.sub (hfs_int.const_mul _)).sub (hlin_z.1.sub (hz_int.const_mul _))
  have hAB : Integrable (fun w => A w * B w) μz :=
    (law_int (fun w => (hz_pos w).le) hz_int (fun w => A w * B w)).1.2 hAB_vol
  have hAB_val : (∫ w, A w * B w ∂μz) = eucInner u a := by
    rw [(law_int (fun w => (hz_pos w).le) hz_int (fun w => A w * B w)).2]
    have heq : (fun w => A w * B w * sliceDensity V p z w) =
        fun w => (eucInner u w * f_s w - eucInner u (sliceMean V p z) * f_s w) -
          (eucInner u w * sliceDensity V p z w -
            eucInner u (sliceMean V p z) * sliceDensity V p z w) := by
      ext w
      have hA_eq : A w = eucInner u w - eucInner u (sliceMean V p z) := by
        simpa [A, sub_eq_add_neg] using eucInner_combo u w (sliceMean V p z) 1 (-1)
      have hne : sliceDensity V p z w ≠ 0 := (hz_pos w).ne'
      dsimp only [B]
      rw [hA_eq]
      field_simp [hne]
    have h1 : Integrable (fun w => eucInner u w * f_s w - eucInner u (sliceMean V p z) * f_s w) volume :=
      hlin_fs.sub (hfs_int.const_mul _)
    have h2 : Integrable (fun w => eucInner u w * sliceDensity V p z w -
        eucInner u (sliceMean V p z) * sliceDensity V p z w) volume :=
      hlin_z.1.sub (hz_int.const_mul _)
    rw [heq, integral_sub h1 h2, integral_sub hlin_fs (hfs_int.const_mul _),
      integral_sub hlin_z.1 (hz_int.const_mul _),
      integral_const_mul, integral_const_mul, hmean_fs, hlin_z.2, hfs_mass, hz_mass]
    have ha_in : eucInner u a = eucInner u m_int - eucInner u (sliceMean V p z) := by
      simpa [a, sub_eq_add_neg] using eucInner_combo u m_int (sliceMean V p z) 1 (-1)
    rw [ha_in]; ring
  have hA2_bd : (∫ w, (A w) ^ 2 ∂μz) ≤ (C_m * (1 + C₂ * scalarDeficit p)) ^ 2 := by
    rw [(law_int (fun w => (hz_pos w).le) hz_int (fun w => (A w) ^ 2)).2]
    have hr_z : r z ≤ C₂ * scalarDeficit p := by
      have := hmid z hz
      linarith [abs_nonneg (deriv r z)]
    refine (hcov z u hu_norm).trans ?_
    exact sq_le_sq' (by nlinarith [hr_nn z]) (by nlinarith)
  have hB2_bd : (∫ w, (B w) ^ 2 ∂μz) ≤ 2 * C₂ * scalarDeficit p := by
    rw [(law_int (fun w => (hz_pos w).le) hz_int (fun w => (B w) ^ 2)).2]
    have hle_ae : ∀ᵐ w ∂volume,
        (B w) ^ 2 * sliceDensity V p z w ≤ (K - 2) * f_s w + sliceDensity V p z w := by
      filter_upwards [hfs_le_ae] with w hw
      have hne : sliceDensity V p z w ≠ 0 := (hz_pos w).ne'
      have hqK : f_s w / sliceDensity V p z w ≤ K := (div_le_iff₀ (hz_pos w)).mpr hw
      have hsq_le : (f_s w / sliceDensity V p z w) ^ 2 * sliceDensity V p z w ≤ K * f_s w := by
        have h1 : (f_s w / sliceDensity V p z w) ^ 2 * sliceDensity V p z w =
            (f_s w / sliceDensity V p z w) * f_s w := by field_simp [hne]
        rw [h1]
        exact mul_le_mul_of_nonneg_right hqK (hfs_nn w)
      have hexp : (B w) ^ 2 * sliceDensity V p z w =
          (f_s w / sliceDensity V p z w) ^ 2 * sliceDensity V p z w -
            2 * f_s w + sliceDensity V p z w := by
        dsimp only [B]; field_simp [hne]; ring
      linarith
    have hrhs_int : Integrable (fun w => (K - 2) * f_s w + sliceDensity V p z w) volume :=
      (hfs_int.const_mul (K - 2)).add hz_int
    calc ∫ w, (B w) ^ 2 * sliceDensity V p z w
        ≤ ∫ w, ((K - 2) * f_s w + sliceDensity V p z w) :=
          integral_mono_ae hB2_vol hrhs_int hle_ae
      _ = (K - 2) * (∫ w, f_s w) + ∫ w, sliceDensity V p z w := by
          rw [integral_add (hfs_int.const_mul _) hz_int, integral_const_mul]
      _ = K - 1 := by rw [hfs_mass, hz_mass]; ring
      _ ≤ 2 * C₂ * scalarDeficit p := by linarith
  have hcs := ss_cs_integral hA2 hB2 hAB
  rw [hAB_val, hua, Real.sq_sqrt ha_pos.le] at hcs
  exact hcs.trans (mul_le_mul hA2_bd hB2_bd (integral_nonneg fun _ => sq_nonneg _) (by positivity))

/-- Interior slice transport (`eq:two`): `sup_{|z| ≤ 1} W_2²(ρ_z, μ_0) ≤ C_1a d`. -/
private theorem ss_stage1_interior
    (hVillani : VillaniSectionInputs)
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    {C₂ C_v C_m : ℝ} (hC₂ : 0 < C₂) (hCv : 0 < C_v) (hCm : 0 < C_m)
    (hmid : ∀ z ∈ Icc (-1 : ℝ) 1,
      Real.log (densitySup p / p z) + |deriv (fun w => Real.log (densitySup p / p w)) z| ≤
        C₂ * scalarDeficit p)
    (hsmall : C₂ * scalarDeficit p ≤ 1 / 2)
    (hvel : ∀ l b : ℝ, l ≤ b →
      Real.sqrt (w2Sq (lawOfDensity (centeredSliceDensity V p l))
                      (lawOfDensity (centeredSliceDensity V p b))) ≤
        C_v * ∫ z in l..b, (1 + Real.log (densitySup p / p z)) *
          Real.sqrt (deriv (deriv (fun w => Real.log (densitySup p / p w))) z))
    (hcov : ∀ z : ℝ, ∀ u : Vec n, eucSqNorm u = 1 →
      (∫ x, (eucInner u (x - sliceMean V p z)) ^ 2 * sliceDensity V p z x) ≤
        (C_m * (1 + Real.log (densitySup p / p z))) ^ 2)
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    let v : Vec n := (1 / 2 : ℝ) • (sliceMean V p 1 - sliceMean V p (-1))
    w2Sq (ss_rhoMeas V p v z) (lawOfDensity (sliceDensity V p 0)) ≤
      (16 * C_v ^ 2 * C₂ + 36 * C_m ^ 2 * C₂) * scalarDeficit p := by
  intro v
  obtain ⟨e0, hp_pos, p1, p2, h1, h2, h3⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p := by
    rw [hp_eq]; exact (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  obtain ⟨_, hr0, _, hd1, hd2, hcr, hcr1, hcr2, _, hr2_nn⟩ :=
    ss_p_r_props hp_slc hp_pos h1 h2 h3
  set r : ℝ → ℝ := fun w => Real.log (densitySup p / p w)
  have hd_nn : 0 ≤ scalarDeficit p := (scalar_deficit_identity hp_slc).2.2.2.2.1
  -- Centered part: `w2Sq bar_μ_z bar_μ_0 ≤ 8 C_v² C₂ d`
  have hcent : w2Sq (lawOfDensity (centeredSliceDensity V p z))
      (lawOfDensity (centeredSliceDensity V p 0)) ≤
      8 * C_v ^ 2 * C₂ * scalarDeficit p := by
    have hbound_interval : ∀ l b : ℝ, -1 ≤ l → l ≤ b → b ≤ 1 → b - l ≤ 1 →
        w2Sq (lawOfDensity (centeredSliceDensity V p l))
             (lawOfDensity (centeredSliceDensity V p b)) ≤
          8 * C_v ^ 2 * C₂ * scalarDeficit p := by
      intro l b hl hlb hb hlen
      have hv := hvel l b hlb
      have h1r : ∀ t ∈ Icc l b,
          (1 + r t) * Real.sqrt (deriv (deriv r) t) ≤
            (3 / 2) * Real.sqrt (deriv (deriv r) t) := fun t ht => by
        have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨hl.trans ht.1, ht.2.trans hb⟩
        have hrt : r t ≤ C₂ * scalarDeficit p := by
          have := hmid t ht1; linarith [abs_nonneg (deriv r t)]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have hint1 : (∫ t in l..b, (1 + r t) * Real.sqrt (deriv (deriv r) t)) ≤
          (3 / 2) * ∫ t in l..b, Real.sqrt (deriv (deriv r) t) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hlb
          (((continuous_const.add hcr).mul (Real.continuous_sqrt.comp hcr2)).intervalIntegrable l b)
          ((continuous_const.mul (Real.continuous_sqrt.comp hcr2)).intervalIntegrable l b)
          h1r
      have hcs := ss_cs_sqrt hlb hcr2 (fun t _ => hr2_nn t) continuous_const
        (fun _ _ => one_pos)
      simp only [div_one, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
      have hftc : (∫ t in l..b, deriv (deriv r) t) = deriv r b - deriv r l :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd2 t)
          (hcr2.intervalIntegrable l b)
      rw [hftc] at hcs
      have hdl : |deriv r l| ≤ C₂ * scalarDeficit p := by
        have := hmid l ⟨hl, hlb.trans hb⟩; linarith [hr0 l]
      have hdb : |deriv r b| ≤ C₂ * scalarDeficit p := by
        have := hmid b ⟨hl.trans hlb, hb⟩; linarith [hr0 b]
      have hdiff : deriv r b - deriv r l ≤ 2 * C₂ * scalarDeficit p := by
        linarith [(abs_le.mp hdb).2, (abs_le.mp hdl).1]
      have hlen : b - l ≤ 1 := by
        -- we only call `hbound_interval` with `l = 0` or `b = 0`
        linarith
      have hsq_int : (∫ t in l..b, Real.sqrt (deriv (deriv r) t)) ^ 2 ≤
          2 * C₂ * scalarDeficit p := by
        calc (∫ t in l..b, Real.sqrt (deriv (deriv r) t)) ^ 2
            ≤ (b - l) * (deriv r b - deriv r l) := hcs
          _ ≤ 1 * (2 * C₂ * scalarDeficit p) :=
              mul_le_mul hlen hdiff (sub_nonneg.mpr (by
                have hmono := (ss_p_r_props hp_slc hp_pos h1 h2 h3).2.2.2.2.2.2.2.2.1
                exact hmono hlb)) (by norm_num)
          _ = 2 * C₂ * scalarDeficit p := by ring
      have hsqrt_le : Real.sqrt (w2Sq (lawOfDensity (centeredSliceDensity V p l))
          (lawOfDensity (centeredSliceDensity V p b))) ≤
          C_v * ((3 / 2) * ∫ t in l..b, Real.sqrt (deriv (deriv r) t)) :=
        hv.trans (mul_le_mul_of_nonneg_left hint1 hCv.le)
      have hI0 : 0 ≤ ∫ t in l..b, Real.sqrt (deriv (deriv r) t) :=
        intervalIntegral.integral_nonneg hlb fun _ _ => Real.sqrt_nonneg _
      have hsq := sq_le_sq' (by
        have := Real.sqrt_nonneg (w2Sq (lawOfDensity (centeredSliceDensity V p l))
          (lawOfDensity (centeredSliceDensity V p b)))
        nlinarith [mul_nonneg hCv.le hI0]) hsqrt_le
      rw [Real.sq_sqrt (w2Sq_nonneg _ _)] at hsq
      have h94 : (C_v * ((3 / 2) * ∫ t in l..b, Real.sqrt (deriv (deriv r) t))) ^ 2 =
          (9 / 4) * C_v ^ 2 * (∫ t in l..b, Real.sqrt (deriv (deriv r) t)) ^ 2 := by ring
      rw [h94] at hsq
      nlinarith [sq_nonneg C_v, mul_nonneg hC₂.le hd_nn]
    rcases le_total z 0 with hz0 | hz0
    · exact hbound_interval z 0 hz.1 hz0 (by norm_num) (by linarith [hz.1])
    · rw [w2_symm]
      exact hbound_interval 0 z (by norm_num) hz0 hz.2 (by linarith [hz.2])
  -- Mean part: `eucSqNorm (m_z - m_0 - z • v) ≤ 9 C_m² C₂ d`
  have hm_z := ss_mean_interp_bound hVillani hV hf hp_eq hC₂ hCm hmid hsmall hcov hz
  have hm_0 := ss_mean_interp_bound hVillani hV hf hp_eq hC₂ hCm hmid hsmall hcov
    (z := 0) ⟨by norm_num, by norm_num⟩
  have hmean : eucSqNorm ((sliceMean V p z - z • v) - sliceMean V p 0) ≤
      18 * C_m ^ 2 * C₂ * scalarDeficit p := by
    let m_mid : Vec n := (1 / 2 : ℝ) • (sliceMean V p 1 + sliceMean V p (-1))
    have heq : (sliceMean V p z - z • v) - sliceMean V p 0 =
        ((m_mid + (0 : ℝ) • v) - sliceMean V p 0) - ((m_mid + z • v) - sliceMean V p z) := by
      funext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul]; ring
    rw [heq]
    have h2 := eucSqNorm_sub_le ((m_mid + (0 : ℝ) • v) - sliceMean V p 0)
      ((m_mid + z • v) - sliceMean V p z)
    have h12 : (C_m * (1 + C₂ * scalarDeficit p)) ^ 2 ≤ (9 / 4) * C_m ^ 2 := by
      have : (C_m * (1 + C₂ * scalarDeficit p)) ^ 2 = C_m ^ 2 * (1 + C₂ * scalarDeficit p) ^ 2 := by ring
      rw [this]
      have hsq : (1 + C₂ * scalarDeficit p) ^ 2 ≤ 9 / 4 := by
        nlinarith [hsmall, mul_nonneg hC₂.le hd_nn]
      nlinarith [sq_nonneg C_m, hsq]
    have hprod : (C_m * (1 + C₂ * scalarDeficit p)) ^ 2 * (2 * C₂ * scalarDeficit p) ≤
        (9 / 2) * C_m ^ 2 * C₂ * scalarDeficit p := by
      have hmul := mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ 2 * C₂ * scalarDeficit p)
      linarith
    linarith [hm_z, hm_0, h2, hprod]
  -- Combine via `ss_w2_shift`
  obtain ⟨_, _, _, _, _, _, _, hmap_z⟩ := ss_rho_props hV v (e0 z) (hp_pos z)
  obtain ⟨_, _, _, _, _, _, _, hmap_0⟩ := ss_rho_props hV v (e0 0) (hp_pos 0)
  have h0_eq : ss_rhoMeas V p v 0 = lawOfDensity (sliceDensity V p 0) := by
    unfold ss_rhoMeas ss_rho; simp
  rw [← h0_eq, hmap_z, hmap_0]
  have hprob_z := slice_prob hV (e0 z) (hp_pos z)
  have hprob_0 := slice_prob hV (e0 0) (hp_pos 0)
  haveI := hprob_z.1
  haveI := hprob_0.1
  have hsh := ss_w2_shift (lawOfDensity (centeredSliceDensity V p z))
    (lawOfDensity (centeredSliceDensity V p 0)) hprob_z.2 hprob_0.2
    (sliceMean V p z - z • v) (sliceMean V p 0 - (0 : ℝ) • v)
  simp only [zero_smul, sub_zero] at hsh ⊢
  linarith

/-- Tail envelope derivative signs and monotonicity on `[2, ∞)` and `(-∞, -2]`. -/
private theorem ss_stage1_tail_mono
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    {C₂ c₄ : ℝ} (hc₄ : 0 < c₄)
    (hmid : ∀ z ∈ Icc (-1 : ℝ) 1,
      Real.log (densitySup p / p z) + |deriv (fun w => Real.log (densitySup p / p w)) z| ≤
        C₂ * scalarDeficit p)
    (hfar : ∀ z : ℝ, 2 ≤ |z| →
      c₄ * (1 + |z|) / Real.sqrt (scalarDeficit p) ≤ Real.log (densitySup p / p z))
    (hsmall1 : C₂ * scalarDeficit p ≤ 1 / 2)
    (hsmall2 : Real.sqrt (scalarDeficit p) ≤ c₄)
    {K_t : ℝ} (hKt : 0 ≤ K_t) :
    let r : ℝ → ℝ := fun z => Real.log (densitySup p / p z)
    (∀ t : ℝ, 2 ≤ t → 0 < deriv r t) ∧
    (∀ t : ℝ, t ≤ -2 → deriv r t < 0) ∧
    MonotoneOn (fun t => K_t * (1 + r t) ^ 3 * (1 + deriv r t)) (Ici 2) ∧
    AntitoneOn (fun t => K_t * (1 + r t) ^ 3 * (1 - deriv r t)) (Iic (-2)) := by
  intro r
  obtain ⟨_, hp_pos, p1, p2, h1, h2, h3⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p :=
    hp_eq ▸ (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  have hp_cont : Continuous p := continuous_iff_continuousAt.2 fun z => (h1 z).continuousAt
  have hd_pos : 0 < scalarDeficit p := ss_deficit_pos hp_slc hp_cont hp_pos
  set σ := Real.sqrt (scalarDeficit p)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hd_pos
  obtain ⟨_, hr0, _, hd1, _, _, hcr1, _, hmono, _⟩ := ss_p_r_props hp_slc hp_pos h1 h2 h3
  have hr_at0 : r 0 ≤ 1 / 2 := by
    have := hmid 0 ⟨by norm_num, by norm_num⟩; linarith [abs_nonneg (deriv r 0)]
  have hr_far_pos : ∀ t : ℝ, 2 ≤ t → c₄ * (1 + t) / σ ≤ r t := fun t ht => by
    have habs : |t| = t := abs_of_pos (by linarith)
    simpa [habs] using hfar t (by linarith [habs])
  have hr_far_neg : ∀ t : ℝ, t ≤ -2 → c₄ * (1 - t) / σ ≤ r t := fun t ht => by
    have habs : |t| = -t := abs_of_neg (by linarith)
    simpa [habs, sub_eq_add_neg] using hfar t (by linarith [habs])
  have hdr_pos : ∀ t : ℝ, 2 ≤ t → 0 < deriv r t := fun t ht => by
    have hftc : r t - r 0 = ∫ z in (0 : ℝ)..t, deriv r z :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd1 z)
        (hcr1.intervalIntegrable 0 t)).symm
    have hle : r t - r 0 ≤ t * deriv r t := by
      rw [hftc]
      calc ∫ z in (0 : ℝ)..t, deriv r z
          ≤ ∫ _ in (0 : ℝ)..t, deriv r t :=
            intervalIntegral.integral_mono_on (by linarith) (hcr1.intervalIntegrable 0 t)
              intervalIntegrable_const fun z hz => hmono hz.2
        _ = t * deriv r t := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hrt : 3 ≤ r t := by
      have h1 := hr_far_pos t ht
      have h2 : 3 ≤ c₄ * (1 + t) / σ := by rw [le_div_iff₀ hσ_pos]; nlinarith [hsmall2]
      linarith
    nlinarith
  have hdr_neg : ∀ t : ℝ, t ≤ -2 → deriv r t < 0 := fun t ht => by
    have hftc : r 0 - r t = ∫ z in t..(0 : ℝ), deriv r z :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd1 z)
        (hcr1.intervalIntegrable t 0)).symm
    have hle : (-t) * deriv r t ≤ r 0 - r t := by
      rw [hftc]
      calc (-t) * deriv r t = ∫ _ in t..(0 : ℝ), deriv r t := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ z in t..(0 : ℝ), deriv r z :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (hcr1.intervalIntegrable t 0) fun z hz => hmono hz.1
    have hrt : 3 ≤ r t := by
      have h1 := hr_far_neg t ht
      have h2 : 3 ≤ c₄ * (1 - t) / σ := by rw [le_div_iff₀ hσ_pos]; nlinarith [hsmall2]
      linarith
    nlinarith
  refine ⟨hdr_pos, hdr_neg, ?_, ?_⟩
  · intro x hx y hy hxy
    have hrx_le : r x ≤ r y := by
      have hftc : r y - r x = ∫ z in x..y, deriv r z :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd1 z)
          (hcr1.intervalIntegrable x y)).symm
      have hnn : 0 ≤ ∫ z in x..y, deriv r z :=
        intervalIntegral.integral_nonneg hxy fun z hz => (hdr_pos z (hx.trans hz.1)).le
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [hr0 x]) (by linarith) 3) hKt)
      (by linarith [hmono hxy]) (by linarith [hdr_pos x hx])
      (mul_nonneg hKt (pow_nonneg (by linarith [hr0 y]) 3))
  · intro x hx y hy hxy
    have hry_le : r y ≤ r x := by
      have hftc : r y - r x = ∫ z in x..y, deriv r z :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd1 z)
          (hcr1.intervalIntegrable x y)).symm
      have hnp : ∫ z in x..y, deriv r z ≤ 0 := by
        calc ∫ z in x..y, deriv r z
            ≤ ∫ _ in x..y, (0 : ℝ) :=
              intervalIntegral.integral_mono_on hxy (hcr1.intervalIntegrable x y)
                intervalIntegrable_const fun z hz => (hdr_neg z (hz.2.trans hy)).le
          _ = 0 := by simp
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [hr0 y]) (by linarith) 3) hKt)
      (by linarith [hmono hxy]) (by linarith [hdr_neg y hy])
      (mul_nonneg hKt (pow_nonneg (by linarith [hr0 x]) 3))

/-- Shared mean bound on `|t| ≥ 2` for tail estimates. -/
private theorem ss_stage1_tail_mean_pt
    {n : ℕ} {V : Vec (n + 1) → ℝ} {p : ℝ → ℝ}
    {C₂ c₄ C_m : ℝ} (hc₄ : 0 < c₄) (hCm : 0 < C_m)
    (hr0 : ∀ z, 0 ≤ Real.log (densitySup p / p z))
    (hmid : ∀ z ∈ Icc (-1 : ℝ) 1,
      Real.log (densitySup p / p z) + |deriv (fun w => Real.log (densitySup p / p w)) z| ≤
        C₂ * scalarDeficit p)
    (hsmall1 : C₂ * scalarDeficit p ≤ 1 / 2)
    (hmom : ∀ z : ℝ,
      Real.sqrt (eucSqNorm (sliceMean V p z)) ≤ C_m * (1 + Real.log (densitySup p / p z)))
    {t : ℝ} (ht_r : |t| ≤ (1 / c₄) * Real.log (densitySup p / p t)) :
    let v : Vec n := (1 / 2 : ℝ) • (sliceMean V p 1 - sliceMean V p (-1))
    let r : ℝ → ℝ := fun z => Real.log (densitySup p / p z)
    eucSqNorm ((sliceMean V p t - t • v) - sliceMean V p 0) ≤
      30 * C_m ^ 2 * (1 + 1 / c₄ ^ 2) * (1 + r t) ^ 3 := by
  intro v r
  have hr_at0 : r 0 ≤ 1 / 2 := by
    have := hmid 0 ⟨by norm_num, by norm_num⟩; linarith [abs_nonneg (deriv r 0)]
  have hr_at1 : r 1 ≤ 1 / 2 := by
    have := hmid 1 ⟨by norm_num, le_rfl⟩; linarith [abs_nonneg (deriv r 1)]
  have hr_atm1 : r (-1) ≤ 1 / 2 := by
    have := hmid (-1) ⟨le_rfl, by norm_num⟩; linarith [abs_nonneg (deriv r (-1))]
  have hm0_sq : eucSqNorm (sliceMean V p 0) ≤ (3 / 2 * C_m) ^ 2 := by
    have h := hmom 0
    have hle : Real.sqrt (eucSqNorm (sliceMean V p 0)) ≤ 3 / 2 * C_m := by nlinarith
    have := sq_le_sq' (by linarith [Real.sqrt_nonneg (eucSqNorm (sliceMean V p 0))]) hle
    rwa [Real.sq_sqrt (eucSqNorm_nonneg _)] at this
  have hm1_sq : eucSqNorm (sliceMean V p 1) ≤ (3 / 2 * C_m) ^ 2 := by
    have h := hmom 1
    have hle : Real.sqrt (eucSqNorm (sliceMean V p 1)) ≤ 3 / 2 * C_m := by nlinarith
    have := sq_le_sq' (by linarith [Real.sqrt_nonneg (eucSqNorm (sliceMean V p 1))]) hle
    rwa [Real.sq_sqrt (eucSqNorm_nonneg _)] at this
  have hmm1_sq : eucSqNorm (sliceMean V p (-1)) ≤ (3 / 2 * C_m) ^ 2 := by
    have h := hmom (-1)
    have hle : Real.sqrt (eucSqNorm (sliceMean V p (-1))) ≤ 3 / 2 * C_m := by nlinarith
    have := sq_le_sq' (by linarith [Real.sqrt_nonneg (eucSqNorm (sliceMean V p (-1)))]) hle
    rwa [Real.sq_sqrt (eucSqNorm_nonneg _)] at this
  have hv_sq : eucSqNorm v ≤ (3 / 2 * C_m) ^ 2 := by
    dsimp only [v]; rw [eucSqNorm_smul]
    have := eucSqNorm_sub_le (sliceMean V p 1) (sliceMean V p (-1))
    nlinarith
  have hmt_sq : eucSqNorm (sliceMean V p t) ≤ C_m ^ 2 * (1 + r t) ^ 2 := by
    have h := hmom t
    have hr1 : 0 ≤ 1 + r t := by linarith [hr0 t]
    have h1 : 0 ≤ Real.sqrt (eucSqNorm (sliceMean V p t)) := Real.sqrt_nonneg _
    have h2 : 0 ≤ C_m * (1 + r t) := mul_nonneg hCm.le hr1
    have hsq := sq_le_sq' (by linarith) h
    rw [Real.sq_sqrt (eucSqNorm_nonneg _), mul_pow] at hsq
    exact hsq
  have htri : eucSqNorm ((sliceMean V p t - t • v) - sliceMean V p 0) ≤
      4 * eucSqNorm (sliceMean V p t) + 4 * t ^ 2 * eucSqNorm v +
        2 * eucSqNorm (sliceMean V p 0) := by
    have h1 := eucSqNorm_sub_le (sliceMean V p t - t • v) (sliceMean V p 0)
    have h2 := eucSqNorm_sub_le (sliceMean V p t) (t • v)
    rw [eucSqNorm_smul] at h2; linarith
  have ht2 : t ^ 2 ≤ (1 / c₄ ^ 2) * (1 + r t) ^ 2 := by
    have h1 : |t| ≤ (1 / c₄) * (1 + r t) := by
      have : (1 / c₄) * r t ≤ (1 / c₄) * (1 + r t) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_one hc₄.le)
      exact ht_r.trans this
    have hnn : 0 ≤ (1 / c₄) * (1 + r t) :=
      mul_nonneg (div_nonneg zero_le_one hc₄.le) (by linarith [hr0 t])
    have h2 := sq_le_sq' (by linarith [abs_nonneg t]) h1
    calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      _ ≤ ((1 / c₄) * (1 + r t)) ^ 2 := h2
      _ = (1 / c₄ ^ 2) * (1 + r t) ^ 2 := by ring
  have hrt1 : 1 ≤ 1 + r t := by linarith [hr0 t]
  have hsq_le_cube : (1 + r t) ^ 2 ≤ (1 + r t) ^ 3 := by nlinarith
  have h1_le : (1 : ℝ) ≤ (1 + r t) ^ 2 := by nlinarith
  have htv : 4 * t ^ 2 * eucSqNorm v ≤ 9 * C_m ^ 2 * (1 / c₄ ^ 2) * (1 + r t) ^ 2 := by
    have : 4 * (t ^ 2 * eucSqNorm v) ≤ 4 * ((1 / c₄ ^ 2 * (1 + r t) ^ 2) * (3 / 2 * C_m) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ht2 hv_sq (eucSqNorm_nonneg _) (by positivity))
        (by norm_num)
    linarith
  have h0_bound : 2 * eucSqNorm (sliceMean V p 0) ≤ 5 * C_m ^ 2 * (1 + r t) ^ 2 := by
    have h2m : 2 * eucSqNorm (sliceMean V p 0) ≤ 5 * C_m ^ 2 := by nlinarith [hm0_sq]
    exact h2m.trans (le_mul_of_one_le_right (by positivity) h1_le)
  have hsplit : 30 * C_m ^ 2 * (1 + 1 / c₄ ^ 2) * (1 + r t) ^ 2 =
      30 * C_m ^ 2 * (1 + r t) ^ 2 + 30 * C_m ^ 2 * (1 / c₄ ^ 2) * (1 + r t) ^ 2 := by ring
  have hc4_nn : 0 ≤ C_m ^ 2 * (1 / c₄ ^ 2) * (1 + r t) ^ 2 := by positivity
  have hcm_nn : 0 ≤ C_m ^ 2 * (1 + r t) ^ 2 := by positivity
  have hcomb : 4 * eucSqNorm (sliceMean V p t) + 4 * t ^ 2 * eucSqNorm v +
      2 * eucSqNorm (sliceMean V p 0) ≤
      30 * C_m ^ 2 * (1 + 1 / c₄ ^ 2) * (1 + r t) ^ 2 := by linarith
  calc eucSqNorm ((sliceMean V p t - t • v) - sliceMean V p 0)
      ≤ 30 * C_m ^ 2 * (1 + 1 / c₄ ^ 2) * (1 + r t) ^ 2 := htri.trans hcomb
    _ ≤ 30 * C_m ^ 2 * (1 + 1 / c₄ ^ 2) * (1 + r t) ^ 3 :=
        mul_le_mul_of_nonneg_left hsq_le_cube (by positivity)

/-- Positive tail pointwise bound for `t ≥ 2`. -/
private theorem ss_stage1_tail_pos_pt
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    {C₂ c₄ C_v C_m : ℝ} (hc₄ : 0 < c₄) (hCv : 0 < C_v) (hCm : 0 < C_m)
    (hmid : ∀ z ∈ Icc (-1 : ℝ) 1,
      Real.log (densitySup p / p z) + |deriv (fun w => Real.log (densitySup p / p w)) z| ≤
        C₂ * scalarDeficit p)
    (hfar : ∀ z : ℝ, 2 ≤ |z| →
      c₄ * (1 + |z|) / Real.sqrt (scalarDeficit p) ≤ Real.log (densitySup p / p z))
    (hsmall1 : C₂ * scalarDeficit p ≤ 1 / 2)
    (hsmall2 : Real.sqrt (scalarDeficit p) ≤ c₄)
    (hvel : ∀ l b : ℝ, l ≤ b →
      Real.sqrt (w2Sq (lawOfDensity (centeredSliceDensity V p l))
                      (lawOfDensity (centeredSliceDensity V p b))) ≤
        C_v * ∫ z in l..b, (1 + Real.log (densitySup p / p z)) *
          Real.sqrt (deriv (deriv (fun w => Real.log (densitySup p / p w))) z))
    (hmom : ∀ z : ℝ,
      Real.sqrt (eucSqNorm (sliceMean V p z)) ≤ C_m * (1 + Real.log (densitySup p / p z)))
    {t : ℝ} (ht : 2 ≤ t) :
    let v : Vec n := (1 / 2 : ℝ) • (sliceMean V p 1 - sliceMean V p (-1))
    let r : ℝ → ℝ := fun z => Real.log (densitySup p / p z)
    let K_t : ℝ := 16 * C_v ^ 2 * (2 / c₄ + 1) + 60 * C_m ^ 2 * (1 + 1 / c₄ ^ 2)
    w2Sq (ss_rhoMeas V p v t) (lawOfDensity (sliceDensity V p 0)) ≤
      K_t * (1 + r t) ^ 3 * (1 + deriv r t) := by
  intro v r K_t
  obtain ⟨e0, hp_pos, p1, p2, h1, h2, h3⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p :=
    hp_eq ▸ (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  have hp_cont : Continuous p := continuous_iff_continuousAt.2 fun z => (h1 z).continuousAt
  have hd_pos : 0 < scalarDeficit p := ss_deficit_pos hp_slc hp_cont hp_pos
  set σ := Real.sqrt (scalarDeficit p)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hd_pos
  have hd_lt1 : scalarDeficit p ≤ 1 := by
    dsimp only [scalarDeficit]
    linarith [show (0 : ℝ) ≤ 1 / (12 * densitySup p ^ 2) by positivity]
  have hσ_le1 : σ ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hd_lt1
  obtain ⟨_, hr0, hconv, hd1, hd2, hcr, hcr1, hcr2, hmono, hr2_nn⟩ :=
    ss_p_r_props hp_slc hp_pos h1 h2 h3
  have hdr_pos : 0 < deriv r t :=
    (ss_stage1_tail_mono hV hf hp_eq hc₄ hmid hfar hsmall1 hsmall2 (K_t := 0) le_rfl).1 t ht
  have hr_at0 : r 0 ≤ 1 / 2 := by
    have := hmid 0 ⟨by norm_num, by norm_num⟩; linarith [abs_nonneg (deriv r 0)]
  have hdr_at0 : |deriv r 0| ≤ 1 / 2 := by
    have := hmid 0 ⟨by norm_num, by norm_num⟩; linarith [hr0 0]
  have hrt_t : t ≤ (1 / c₄) * r t := by
    have habs : |t| = t := abs_of_pos (by linarith)
    have h1 : c₄ * (1 + t) / σ ≤ r t := by simpa [habs] using hfar t (by linarith [habs])
    have hts : t * σ ≤ t := mul_le_of_le_one_right (by linarith) hσ_le1
    have h2 : c₄ * t ≤ r t := by
      have : c₄ * t ≤ c₄ * (1 + t) / σ := by rw [le_div_iff₀ hσ_pos]; nlinarith [hts, hc₄]
      linarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₄]; linarith
  have hcent : w2Sq (lawOfDensity (centeredSliceDensity V p t))
      (lawOfDensity (centeredSliceDensity V p 0)) ≤
      8 * C_v ^ 2 * (2 / c₄ + 1) * (1 + r t) ^ 3 * (1 + deriv r t) := by
    rw [w2_symm]
    have hv := hvel 0 t (by linarith)
    have hrmax : ∀ z ∈ Icc (0 : ℝ) t, 1 + r z ≤ 2 * (1 + r t) := fun z hz => by
      have hcv := hconv.2 (mem_univ 0) (mem_univ t)
        (div_nonneg (sub_nonneg.mpr hz.2) (by linarith : (0 : ℝ) ≤ t))
        (div_nonneg hz.1 (by linarith : (0 : ℝ) ≤ t))
        (by field_simp [(by linarith : t ≠ 0)]; ring)
      have hpt : ((t - z) / t) • (0 : ℝ) + (z / t) • t = z := by
        simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [(by linarith : t ≠ 0)]
      rw [hpt] at hcv
      simp only [smul_eq_mul] at hcv
      have hle1 : (t - z) / t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hz.1])
      have hle2 : z / t ≤ 1 := (div_le_one (by linarith)).mpr hz.2
      have hrz : r z ≤ r 0 + r t := by
        nlinarith [hr0 0, hr0 t, div_nonneg (sub_nonneg.mpr hz.2) (by linarith : (0 : ℝ) ≤ t),
          div_nonneg hz.1 (by linarith : (0 : ℝ) ≤ t)]
      linarith [hr_at0, hr0 t]
    have hint1 : (∫ z in (0 : ℝ)..t, (1 + r z) * Real.sqrt (deriv (deriv r) z)) ≤
        2 * (1 + r t) * ∫ z in (0 : ℝ)..t, Real.sqrt (deriv (deriv r) z) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by linarith)
        (((continuous_const.add hcr).mul (Real.continuous_sqrt.comp hcr2)).intervalIntegrable 0 t)
        ((continuous_const.mul (Real.continuous_sqrt.comp hcr2)).intervalIntegrable 0 t)
        fun z hz => mul_le_mul_of_nonneg_right (hrmax z hz) (Real.sqrt_nonneg _)
    let w : ℝ → ℝ := fun z => 1 + deriv r z - deriv r 0
    have hw_c : Continuous w := (continuous_const.add hcr1).sub continuous_const
    have hw_pos : ∀ z ∈ Icc (0 : ℝ) t, 0 < w z := fun z hz => by
      dsimp only [w]; linarith [hmono hz.1]
    have hcs := ss_cs_sqrt (by linarith : (0 : ℝ) ≤ t) hcr2 (fun z _ => hr2_nn z) hw_c hw_pos
    have hW_val : (∫ z in (0 : ℝ)..t, w z) = t + (r t - r 0) - t * deriv r 0 := by
      have hdw : ∀ z ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun s => s + r s - s * deriv r 0) (w z) z := fun z _ => by
        have := ((hasDerivAt_id' z).add (hd1 z)).sub ((hasDerivAt_id' z).mul_const (deriv r 0))
        convert this using 1; dsimp only [w]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdw (hw_c.intervalIntegrable 0 t)]; ring
    have hW_le : (∫ z in (0 : ℝ)..t, w z) ≤ (2 / c₄ + 1) * (1 + r t) := by
      rw [hW_val]
      have h1 : -t * deriv r 0 ≤ t := by nlinarith [(abs_le.mp hdr_at0).1]
      have h2 : 2 * t ≤ (2 / c₄) * r t := by
        have : 2 * ((1 / c₄) * r t) = (2 / c₄) * r t := by ring
        linarith
      nlinarith [hr0 0, hr0 t, div_pos (by norm_num : (0 : ℝ) < 2) hc₄]
    have hG_val : (∫ z in (0 : ℝ)..t, deriv (deriv r) z / w z) = Real.log (w t) := by
      have hdl : ∀ z ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun s => Real.log (w s)) (deriv (deriv r) z / w z) z := fun z hz => by
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t)] at hz
        have hw' : HasDerivAt w (deriv (deriv r) z) z := by
          simpa [w] using ((hd2 z).const_add 1).sub_const (deriv r 0)
        exact hw'.log (hw_pos z hz).ne'
      have hgi : IntervalIntegrable (fun z => deriv (deriv r) z / w z) volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t)]
        exact hcr2.continuousOn.div hw_c.continuousOn fun z hz => (hw_pos z hz).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdl hgi]; simp [w]
    have hG_le : (∫ z in (0 : ℝ)..t, deriv (deriv r) z / w z) ≤ 2 * (1 + deriv r t) := by
      rw [hG_val]
      have hlog_le : Real.log (w t) ≤ w t := by
        linarith [Real.log_le_sub_one_of_pos (hw_pos t ⟨by linarith, le_rfl⟩)]
      have hwt : w t ≤ 2 * (1 + deriv r t) := by
        dsimp only [w]; linarith [(abs_le.mp hdr_at0).1, hdr_pos]
      linarith
    have hI0 : 0 ≤ ∫ z in (0 : ℝ)..t, Real.sqrt (deriv (deriv r) z) :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.sqrt_nonneg _
    have hsqrt_le : Real.sqrt (w2Sq (lawOfDensity (centeredSliceDensity V p 0))
        (lawOfDensity (centeredSliceDensity V p t))) ≤
        C_v * (2 * (1 + r t) * ∫ z in (0 : ℝ)..t, Real.sqrt (deriv (deriv r) z)) :=
      hv.trans (mul_le_mul_of_nonneg_left hint1 hCv.le)
    have hsq := sq_le_sq' (by
      have := Real.sqrt_nonneg (w2Sq (lawOfDensity (centeredSliceDensity V p 0))
        (lawOfDensity (centeredSliceDensity V p t)))
      have : 0 ≤ 2 * (1 + r t) := by linarith [hr0 t]
      nlinarith [mul_nonneg hCv.le (mul_nonneg this hI0)]) hsqrt_le
    rw [Real.sq_sqrt (w2Sq_nonneg _ _)] at hsq
    have hcs' : (∫ z in (0 : ℝ)..t, Real.sqrt (deriv (deriv r) z)) ^ 2 ≤
        2 * (2 / c₄ + 1) * (1 + r t) * (1 + deriv r t) := by
      have hG0 : 0 ≤ ∫ z in (0 : ℝ)..t, deriv (deriv r) z / w z :=
        intervalIntegral.integral_nonneg (by linarith) fun z hz =>
          div_nonneg (hr2_nn z) (hw_pos z hz).le
      have hW0 : 0 ≤ (2 / c₄ + 1) * (1 + r t) :=
        mul_nonneg (by positivity) (by linarith [hr0 t])
      calc (∫ z in (0 : ℝ)..t, Real.sqrt (deriv (deriv r) z)) ^ 2
          ≤ (∫ z in (0 : ℝ)..t, w z) * (∫ z in (0 : ℝ)..t, deriv (deriv r) z / w z) := hcs
        _ ≤ ((2 / c₄ + 1) * (1 + r t)) * (2 * (1 + deriv r t)) :=
            mul_le_mul hW_le hG_le hG0 hW0
        _ = 2 * (2 / c₄ + 1) * (1 + r t) * (1 + deriv r t) := by ring
    calc w2Sq (lawOfDensity (centeredSliceDensity V p 0))
          (lawOfDensity (centeredSliceDensity V p t))
        ≤ 4 * C_v ^ 2 * (1 + r t) ^ 2 *
            (∫ z in (0 : ℝ)..t, Real.sqrt (deriv (deriv r) z)) ^ 2 := by linarith
      _ ≤ 4 * C_v ^ 2 * (1 + r t) ^ 2 *
            (2 * (2 / c₄ + 1) * (1 + r t) * (1 + deriv r t)) :=
          mul_le_mul_of_nonneg_left hcs' (by positivity)
      _ = 8 * C_v ^ 2 * (2 / c₄ + 1) * (1 + r t) ^ 3 * (1 + deriv r t) := by ring
  have hmean0 := ss_stage1_tail_mean_pt hc₄ hCm hr0 hmid hsmall1 hmom (t := t)
    (by rwa [abs_of_pos (by linarith : 0 < t)])
  have hmean : eucSqNorm ((sliceMean V p t - t • v) - sliceMean V p 0) ≤
      30 * C_m ^ 2 * (1 + 1 / c₄ ^ 2) * (1 + r t) ^ 3 * (1 + deriv r t) :=
    hmean0.trans (le_mul_of_one_le_right
      (mul_nonneg (by positivity) (pow_nonneg (by linarith [hr0 t]) 3)) (by linarith [hdr_pos]))
  obtain ⟨_, _, _, _, _, _, _, hmap_t⟩ := ss_rho_props hV v (e0 t) (hp_pos t)
  obtain ⟨_, _, _, _, _, _, _, hmap_0⟩ := ss_rho_props hV v (e0 0) (hp_pos 0)
  have h0_eq : ss_rhoMeas V p v 0 = lawOfDensity (sliceDensity V p 0) := by
    unfold ss_rhoMeas ss_rho; simp only [zero_smul, add_zero]
  rw [← h0_eq, hmap_t, hmap_0]
  have hprob_t := slice_prob hV (e0 t) (hp_pos t)
  have hprob_0 := slice_prob hV (e0 0) (hp_pos 0)
  haveI := hprob_t.1
  haveI := hprob_0.1
  have hsh := ss_w2_shift (lawOfDensity (centeredSliceDensity V p t))
    (lawOfDensity (centeredSliceDensity V p 0)) hprob_t.2 hprob_0.2
    (sliceMean V p t - t • v) (sliceMean V p 0 - (0 : ℝ) • v)
  simp only [zero_smul, sub_zero] at hsh ⊢
  have hsum : 2 * (8 * C_v ^ 2 * (2 / c₄ + 1) * (1 + r t) ^ 3 * (1 + deriv r t)) +
      2 * (30 * C_m ^ 2 * (1 + 1 / c₄ ^ 2) * (1 + r t) ^ 3 * (1 + deriv r t)) =
      K_t * (1 + r t) ^ 3 * (1 + deriv r t) := by dsimp only [K_t]; ring
  linarith

/-- Negative tail pointwise bound for `t ≤ -2`. -/
private theorem ss_stage1_tail_neg_pt
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    {C₂ c₄ C_v C_m : ℝ} (hc₄ : 0 < c₄) (hCv : 0 < C_v) (hCm : 0 < C_m)
    (hmid : ∀ z ∈ Icc (-1 : ℝ) 1,
      Real.log (densitySup p / p z) + |deriv (fun w => Real.log (densitySup p / p w)) z| ≤
        C₂ * scalarDeficit p)
    (hfar : ∀ z : ℝ, 2 ≤ |z| →
      c₄ * (1 + |z|) / Real.sqrt (scalarDeficit p) ≤ Real.log (densitySup p / p z))
    (hsmall1 : C₂ * scalarDeficit p ≤ 1 / 2)
    (hsmall2 : Real.sqrt (scalarDeficit p) ≤ c₄)
    (hvel : ∀ l b : ℝ, l ≤ b →
      Real.sqrt (w2Sq (lawOfDensity (centeredSliceDensity V p l))
                      (lawOfDensity (centeredSliceDensity V p b))) ≤
        C_v * ∫ z in l..b, (1 + Real.log (densitySup p / p z)) *
          Real.sqrt (deriv (deriv (fun w => Real.log (densitySup p / p w))) z))
    (hmom : ∀ z : ℝ,
      Real.sqrt (eucSqNorm (sliceMean V p z)) ≤ C_m * (1 + Real.log (densitySup p / p z)))
    {t : ℝ} (ht : t ≤ -2) :
    let v : Vec n := (1 / 2 : ℝ) • (sliceMean V p 1 - sliceMean V p (-1))
    let r : ℝ → ℝ := fun z => Real.log (densitySup p / p z)
    let K_t : ℝ := 16 * C_v ^ 2 * (2 / c₄ + 1) + 60 * C_m ^ 2 * (1 + 1 / c₄ ^ 2)
    w2Sq (ss_rhoMeas V p v t) (lawOfDensity (sliceDensity V p 0)) ≤
      K_t * (1 + r t) ^ 3 * (1 - deriv r t) := by
  intro v r K_t
  obtain ⟨e0, hp_pos, p1, p2, h1, h2, h3⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p :=
    hp_eq ▸ (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  have hp_cont : Continuous p := continuous_iff_continuousAt.2 fun z => (h1 z).continuousAt
  have hd_pos : 0 < scalarDeficit p := ss_deficit_pos hp_slc hp_cont hp_pos
  set σ := Real.sqrt (scalarDeficit p)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hd_pos
  have hd_lt1 : scalarDeficit p ≤ 1 := by
    dsimp only [scalarDeficit]
    linarith [show (0 : ℝ) ≤ 1 / (12 * densitySup p ^ 2) by positivity]
  have hσ_le1 : σ ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hd_lt1
  obtain ⟨_, hr0, hconv, hd1, hd2, hcr, hcr1, hcr2, hmono, hr2_nn⟩ :=
    ss_p_r_props hp_slc hp_pos h1 h2 h3
  have hdr_neg : deriv r t < 0 :=
    (ss_stage1_tail_mono hV hf hp_eq hc₄ hmid hfar hsmall1 hsmall2 (K_t := 0) le_rfl).2.1 t ht
  have hr_at0 : r 0 ≤ 1 / 2 := by
    have := hmid 0 ⟨by norm_num, by norm_num⟩; linarith [abs_nonneg (deriv r 0)]
  have hdr_at0 : |deriv r 0| ≤ 1 / 2 := by
    have := hmid 0 ⟨by norm_num, by norm_num⟩; linarith [hr0 0]
  have hrt_t : -t ≤ (1 / c₄) * r t := by
    have habs : |t| = -t := abs_of_neg (by linarith)
    have h1 : c₄ * (1 - t) / σ ≤ r t := by
      simpa [habs, sub_eq_add_neg] using hfar t (by linarith [habs])
    have hts : (-t) * σ ≤ -t := mul_le_of_le_one_right (by linarith) hσ_le1
    have h2 : c₄ * (-t) ≤ r t := by
      have : c₄ * (-t) ≤ c₄ * (1 - t) / σ := by rw [le_div_iff₀ hσ_pos]; nlinarith [hts, hc₄]
      linarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₄]; linarith
  have hcent : w2Sq (lawOfDensity (centeredSliceDensity V p t))
      (lawOfDensity (centeredSliceDensity V p 0)) ≤
      8 * C_v ^ 2 * (2 / c₄ + 1) * (1 + r t) ^ 3 * (1 - deriv r t) := by
    have hv := hvel t 0 (by linarith)
    have hrmax : ∀ z ∈ Icc t (0 : ℝ), 1 + r z ≤ 2 * (1 + r t) := fun z hz => by
      have ht_ne : (-t) ≠ 0 := by linarith
      have hcv := hconv.2 (mem_univ t) (mem_univ 0)
        (div_nonneg (sub_nonneg.mpr hz.2) (by linarith : (0 : ℝ) ≤ -t))
        (div_nonneg (sub_nonneg.mpr hz.1) (by linarith : (0 : ℝ) ≤ -t))
        (by rw [← add_div]; exact div_self ht_ne |> fun h => by convert h using 2; ring)
      have hpt : ((0 - z) / (-t)) • t + ((z - t) / (-t)) • (0 : ℝ) = z := by
        simp only [smul_eq_mul, mul_zero, add_zero]
        have : (0 - z) * t = z * (-t) := by ring
        rw [div_mul_eq_mul_div, this, mul_div_cancel_right₀ z ht_ne]
      rw [hpt] at hcv
      simp only [smul_eq_mul] at hcv
      have hle1 : (0 - z) / (-t) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hz.1])
      have hle2 : (z - t) / (-t) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hz.2])
      have hrz : r z ≤ r t + r 0 := by
        nlinarith [hr0 0, hr0 t, div_nonneg (sub_nonneg.mpr hz.2) (by linarith : (0 : ℝ) ≤ -t),
          div_nonneg (sub_nonneg.mpr hz.1) (by linarith : (0 : ℝ) ≤ -t)]
      linarith [hr_at0, hr0 t]
    have hint1 : (∫ z in t..(0 : ℝ), (1 + r z) * Real.sqrt (deriv (deriv r) z)) ≤
        2 * (1 + r t) * ∫ z in t..(0 : ℝ), Real.sqrt (deriv (deriv r) z) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by linarith)
        (((continuous_const.add hcr).mul (Real.continuous_sqrt.comp hcr2)).intervalIntegrable t 0)
        ((continuous_const.mul (Real.continuous_sqrt.comp hcr2)).intervalIntegrable t 0)
        fun z hz => mul_le_mul_of_nonneg_right (hrmax z hz) (Real.sqrt_nonneg _)
    let w : ℝ → ℝ := fun z => 1 + deriv r 0 - deriv r z
    have hw_c : Continuous w := (continuous_const.add continuous_const).sub hcr1
    have hw_pos : ∀ z ∈ Icc t (0 : ℝ), 0 < w z := fun z hz => by
      dsimp only [w]; linarith [hmono hz.2]
    have hcs := ss_cs_sqrt (by linarith : t ≤ (0 : ℝ)) hcr2 (fun z _ => hr2_nn z) hw_c hw_pos
    have hW_val : (∫ z in t..(0 : ℝ), w z) = (-t) + (r t - r 0) + (-t) * deriv r 0 := by
      have hdw : ∀ z ∈ uIcc t (0 : ℝ),
          HasDerivAt (fun s => s + s * deriv r 0 - r s) (w z) z := fun z _ => by
        have := ((hasDerivAt_id' z).add ((hasDerivAt_id' z).mul_const (deriv r 0))).sub (hd1 z)
        convert this using 1; dsimp only [w]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdw (hw_c.intervalIntegrable t 0)]; ring
    have hW_le : (∫ z in t..(0 : ℝ), w z) ≤ (2 / c₄ + 1) * (1 + r t) := by
      rw [hW_val]
      have h1 : (-t) * deriv r 0 ≤ -t := by nlinarith [(abs_le.mp hdr_at0).2]
      have h2 : 2 * (-t) ≤ (2 / c₄) * r t := by
        have : 2 * ((1 / c₄) * r t) = (2 / c₄) * r t := by ring
        linarith
      nlinarith [hr0 0, hr0 t, div_pos (by norm_num : (0 : ℝ) < 2) hc₄]
    have hG_val : (∫ z in t..(0 : ℝ), deriv (deriv r) z / w z) = Real.log (w t) := by
      have hdl : ∀ z ∈ uIcc t (0 : ℝ),
          HasDerivAt (fun s => -Real.log (w s)) (deriv (deriv r) z / w z) z := fun z hz => by
        rw [uIcc_of_le (by linarith : t ≤ (0 : ℝ))] at hz
        have hw' : HasDerivAt w (-deriv (deriv r) z) z := by
          simpa [w] using (hd2 z).const_sub (1 + deriv r 0)
        convert (hw'.log (hw_pos z hz).ne').neg using 1
        ring
      have hgi : IntervalIntegrable (fun z => deriv (deriv r) z / w z) volume t 0 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (by linarith : t ≤ (0 : ℝ))]
        exact hcr2.continuousOn.div hw_c.continuousOn fun z hz => (hw_pos z hz).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdl hgi]; simp [w]
    have hG_le : (∫ z in t..(0 : ℝ), deriv (deriv r) z / w z) ≤ 2 * (1 - deriv r t) := by
      rw [hG_val]
      have hlog_le : Real.log (w t) ≤ w t := by
        linarith [Real.log_le_sub_one_of_pos (hw_pos t ⟨le_rfl, by linarith⟩)]
      have hwt : w t ≤ 2 * (1 - deriv r t) := by
        dsimp only [w]; linarith [(abs_le.mp hdr_at0).2, hdr_neg]
      linarith
    have hI0 : 0 ≤ ∫ z in t..(0 : ℝ), Real.sqrt (deriv (deriv r) z) :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.sqrt_nonneg _
    have hsqrt_le : Real.sqrt (w2Sq (lawOfDensity (centeredSliceDensity V p t))
        (lawOfDensity (centeredSliceDensity V p 0))) ≤
        C_v * (2 * (1 + r t) * ∫ z in t..(0 : ℝ), Real.sqrt (deriv (deriv r) z)) :=
      hv.trans (mul_le_mul_of_nonneg_left hint1 hCv.le)
    have hsq := sq_le_sq' (by
      have := Real.sqrt_nonneg (w2Sq (lawOfDensity (centeredSliceDensity V p t))
        (lawOfDensity (centeredSliceDensity V p 0)))
      have : 0 ≤ 2 * (1 + r t) := by linarith [hr0 t]
      nlinarith [mul_nonneg hCv.le (mul_nonneg this hI0)]) hsqrt_le
    rw [Real.sq_sqrt (w2Sq_nonneg _ _)] at hsq
    have hcs' : (∫ z in t..(0 : ℝ), Real.sqrt (deriv (deriv r) z)) ^ 2 ≤
        2 * (2 / c₄ + 1) * (1 + r t) * (1 - deriv r t) := by
      have hG0 : 0 ≤ ∫ z in t..(0 : ℝ), deriv (deriv r) z / w z :=
        intervalIntegral.integral_nonneg (by linarith) fun z hz =>
          div_nonneg (hr2_nn z) (hw_pos z hz).le
      have hW0 : 0 ≤ (2 / c₄ + 1) * (1 + r t) :=
        mul_nonneg (by positivity) (by linarith [hr0 t])
      calc (∫ z in t..(0 : ℝ), Real.sqrt (deriv (deriv r) z)) ^ 2
          ≤ (∫ z in t..(0 : ℝ), w z) * (∫ z in t..(0 : ℝ), deriv (deriv r) z / w z) := hcs
        _ ≤ ((2 / c₄ + 1) * (1 + r t)) * (2 * (1 - deriv r t)) :=
            mul_le_mul hW_le hG_le hG0 hW0
        _ = 2 * (2 / c₄ + 1) * (1 + r t) * (1 - deriv r t) := by ring
    calc w2Sq (lawOfDensity (centeredSliceDensity V p t))
          (lawOfDensity (centeredSliceDensity V p 0))
        ≤ 4 * C_v ^ 2 * (1 + r t) ^ 2 *
            (∫ z in t..(0 : ℝ), Real.sqrt (deriv (deriv r) z)) ^ 2 := by linarith
      _ ≤ 4 * C_v ^ 2 * (1 + r t) ^ 2 *
            (2 * (2 / c₄ + 1) * (1 + r t) * (1 - deriv r t)) :=
          mul_le_mul_of_nonneg_left hcs' (by positivity)
      _ = 8 * C_v ^ 2 * (2 / c₄ + 1) * (1 + r t) ^ 3 * (1 - deriv r t) := by ring
  have hmean0 := ss_stage1_tail_mean_pt hc₄ hCm hr0 hmid hsmall1 hmom (t := t)
    (by rwa [abs_of_neg (by linarith : t < 0)])
  have hmean : eucSqNorm ((sliceMean V p t - t • v) - sliceMean V p 0) ≤
      30 * C_m ^ 2 * (1 + 1 / c₄ ^ 2) * (1 + r t) ^ 3 * (1 - deriv r t) :=
    hmean0.trans (le_mul_of_one_le_right
      (mul_nonneg (by positivity) (pow_nonneg (by linarith [hr0 t]) 3)) (by linarith [hdr_neg]))
  obtain ⟨_, _, _, _, _, _, _, hmap_t⟩ := ss_rho_props hV v (e0 t) (hp_pos t)
  obtain ⟨_, _, _, _, _, _, _, hmap_0⟩ := ss_rho_props hV v (e0 0) (hp_pos 0)
  have h0_eq : ss_rhoMeas V p v 0 = lawOfDensity (sliceDensity V p 0) := by
    unfold ss_rhoMeas ss_rho; simp only [zero_smul, add_zero]
  rw [← h0_eq, hmap_t, hmap_0]
  have hprob_t := slice_prob hV (e0 t) (hp_pos t)
  have hprob_0 := slice_prob hV (e0 0) (hp_pos 0)
  haveI := hprob_t.1
  haveI := hprob_0.1
  have hsh := ss_w2_shift (lawOfDensity (centeredSliceDensity V p t))
    (lawOfDensity (centeredSliceDensity V p 0)) hprob_t.2 hprob_0.2
    (sliceMean V p t - t • v) (sliceMean V p 0 - (0 : ℝ) • v)
  simp only [zero_smul, sub_zero] at hsh ⊢
  have hsum : 2 * (8 * C_v ^ 2 * (2 / c₄ + 1) * (1 + r t) ^ 3 * (1 - deriv r t)) +
      2 * (30 * C_m ^ 2 * (1 + 1 / c₄ ^ 2) * (1 + r t) ^ 3 * (1 - deriv r t)) =
      K_t * (1 + r t) ^ 3 * (1 - deriv r t) := by dsimp only [K_t]; ring
  linarith

/-- Tail integral bounds on `[2, ∞)` and `(-∞, -2]`. -/
private theorem ss_stage1_tail_int
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    {C₂ c₄ K_t : ℝ} (hc₄ : 0 < c₄) (hKt : 0 ≤ K_t)
    (hmid : ∀ z ∈ Icc (-1 : ℝ) 1,
      Real.log (densitySup p / p z) + |deriv (fun w => Real.log (densitySup p / p w)) z| ≤
        C₂ * scalarDeficit p)
    (hfar : ∀ z : ℝ, 2 ≤ |z| →
      c₄ * (1 + |z|) / Real.sqrt (scalarDeficit p) ≤ Real.log (densitySup p / p z))
    (hsmall1 : C₂ * scalarDeficit p ≤ 1 / 2)
    (hsmall2 : Real.sqrt (scalarDeficit p) ≤ c₄) :
    let r : ℝ → ℝ := fun z => Real.log (densitySup p / p z)
    let B_pos : ℝ → ℝ := fun t => K_t * (1 + r t) ^ 3 * (1 + deriv r t)
    let B_neg : ℝ → ℝ := fun t => K_t * (1 + r t) ^ 3 * (1 - deriv r t)
    IntegrableOn (fun t => p t * B_pos t) (Ici 2) volume ∧
    IntegrableOn (fun t => p t * B_neg t) (Iic (-2)) volume ∧
    (∫ t in Ici (2 : ℝ), p t * B_pos t) ≤
      K_t * (densitySup p * (216 * 16 / c₄ ^ 3 + 16 * 216 * 16 / c₄ ^ 2)) * scalarDeficit p ∧
    (∫ t in Iic (-2 : ℝ), p t * B_neg t) ≤
      K_t * (densitySup p * (216 * 16 / c₄ ^ 3 + 16 * 216 * 16 / c₄ ^ 2)) * scalarDeficit p := by
  intro r B_pos B_neg
  obtain ⟨_, hp_pos, p1, p2, h1, h2, h3⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p :=
    hp_eq ▸ (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  obtain ⟨hH0, _, -⟩ := scalar_deficit_identity hp_slc
  have hp_cont : Continuous p := continuous_iff_continuousAt.2 fun z => (h1 z).continuousAt
  have hd_pos : 0 < scalarDeficit p := ss_deficit_pos hp_slc hp_cont hp_pos
  set d := scalarDeficit p
  set σ := Real.sqrt d
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hd_pos
  have hσ2 : σ ^ 2 = d := Real.sq_sqrt hd_pos.le
  obtain ⟨_, hr0, _, hd1, _, hcr, hcr1, _, _, _⟩ := ss_p_r_props hp_slc hp_pos h1 h2 h3
  have hm := ss_stage1_tail_mono hV hf hp_eq hc₄ hmid hfar hsmall1 hsmall2 hKt
  have hdr_pos := hm.1
  have hdr_neg := hm.2.1
  have hr_far_pos : ∀ t : ℝ, 2 ≤ t → c₄ * (1 + t) / σ ≤ r t := fun t ht => by
    have habs : |t| = t := abs_of_pos (by linarith)
    simpa [habs] using hfar t (by linarith [habs])
  have hr_far_neg : ∀ t : ℝ, t ≤ -2 → c₄ * (1 - t) / σ ≤ r t := fun t ht => by
    have habs : |t| = -t := abs_of_neg (by linarith)
    simpa [habs, sub_eq_add_neg] using hfar t (by linarith [habs])
  have hexp_cub : ∀ u : ℝ, 0 ≤ u → (1 + u) ^ 3 * Real.exp (-u) ≤ 216 * Real.exp (-u / 2) := by
    intro u hu
    have h1 : 1 + u ≤ 6 * Real.exp (u / 6) := by linarith [Real.add_one_le_exp (u / 6)]
    have h3 : (1 + u) ^ 3 ≤ 216 * Real.exp (u / 2) := by
      calc (1 + u) ^ 3 ≤ (6 * Real.exp (u / 6)) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
        _ = 216 * (Real.exp (u / 6)) ^ 3 := by ring
        _ = 216 * Real.exp (u / 2) := by rw [← Real.exp_natCast_mul]; congr 2; ring
    have he : Real.exp (u / 2) * Real.exp (-u) = Real.exp (-u / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 + u) ^ 3 * Real.exp (-u)
        ≤ 216 * Real.exp (u / 2) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = 216 * Real.exp (-u / 2) := by rw [mul_assoc, he]
  have hexp_quad : ∀ x : ℝ, 0 < x → Real.exp (-x) ≤ 4 / x ^ 2 := by
    intro x hx
    have h1 : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
    have h2 : x ^ 2 / 4 ≤ Real.exp x := by
      calc x ^ 2 / 4 = (x / 2) ^ 2 := by ring
        _ ≤ (Real.exp (x / 2)) ^ 2 := sq_le_sq' (by linarith [Real.exp_pos (x / 2)]) h1
        _ = Real.exp x := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have hmul : Real.exp (-x) * (x ^ 2 / 4) ≤ 1 := by
      calc Real.exp (-x) * (x ^ 2 / 4)
          ≤ Real.exp (-x) * Real.exp x := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [le_div_iff₀ (sq_pos_of_pos hx)]; linarith
  have hp_exp : ∀ t, p t = densitySup p * Real.exp (-r t) := fun t => by
    simp only [r, Real.exp_neg, Real.exp_log (div_pos hH0 (hp_pos t))]
    field_simp [hH0.ne', (hp_pos t).ne']
  -- Exact antiderivative `Φ(u) = -((1+u)^3 + 3(1+u)^2 + 6(1+u) + 6) * exp(-u)`
  let Φ : ℝ → ℝ := fun u =>
    -((1 + u) ^ 3 + 3 * (1 + u) ^ 2 + 6 * (1 + u) + 6) * Real.exp (-u)
  have hΦ_deriv : ∀ u, HasDerivAt Φ ((1 + u) ^ 3 * Real.exp (-u)) u := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => -((1 + u) ^ 3 + 3 * (1 + u) ^ 2 + 6 * (1 + u) + 6))
        (-(3 * (1 + u) ^ 2 + 6 * (1 + u) + 6)) u := by
      have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 u := by simpa using (hasDerivAt_id' u).const_add 1
      have h3 := ha.pow 3
      have h2 := (ha.pow 2).const_mul 3
      have h1' := ha.const_mul 6
      have hsum := ((h3.add h2).add h1').add (hasDerivAt_const u (6 : ℝ))
      convert hsum.neg using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id' u).neg.exp
    convert h1.mul h2 using 1; ring
  have hΦ_tendsto : Tendsto Φ atTop (𝓝 0) := by
    have hle : ∀ u : ℝ, 0 ≤ u → |Φ u| ≤ 16 * 216 * Real.exp (-u / 2) := fun u hu => by
      have h1 : (1 + u) ^ 3 + 3 * (1 + u) ^ 2 + 6 * (1 + u) + 6 ≤ 16 * (1 + u) ^ 3 := by
        have : 1 ≤ 1 + u := by linarith
        nlinarith [sq_nonneg (1 + u)]
      have hnn : 0 ≤ ((1 + u) ^ 3 + 3 * (1 + u) ^ 2 + 6 * (1 + u) + 6) * Real.exp (-u) :=
        mul_nonneg (by positivity) (Real.exp_pos _).le
      dsimp only [Φ]
      rw [neg_mul, abs_neg, abs_of_nonneg hnn]
      calc ((1 + u) ^ 3 + 3 * (1 + u) ^ 2 + 6 * (1 + u) + 6) * Real.exp (-u)
          ≤ 16 * (1 + u) ^ 3 * Real.exp (-u) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 16 * ((1 + u) ^ 3 * Real.exp (-u)) := by ring
        _ ≤ 16 * (216 * Real.exp (-u / 2)) := mul_le_mul_of_nonneg_left (hexp_cub u hu) (by norm_num)
        _ = 16 * 216 * Real.exp (-u / 2) := by ring
    refine squeeze_zero_norm' (a := fun u => 16 * 216 * Real.exp (-u / 2)) ?_ ?_
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with u hu
      exact hle u hu
    · have h0 : Tendsto (fun u : ℝ => Real.exp (-u / 2)) atTop (𝓝 0) := by
        have : (fun u : ℝ => Real.exp (-u / 2)) = fun u => Real.exp (-(1 / 2) * u) := by
          ext u; congr 1; ring
        rw [this]
        exact Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
      simpa using h0.const_mul (16 * 216 : ℝ)
  -- Positive tail integrals (Term 1 & Term 2)
  set a_exp : ℝ := c₄ / (2 * σ)
  have ha_pos : 0 < a_exp := by positivity
  have hdom_exp : IntegrableOn (fun t : ℝ => 216 * Real.exp (-a_exp * t)) (Ici 2) volume :=
    ((integrableOn_exp_mul_Ioi (by linarith : -a_exp < 0) 2).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul 216
  have hterm1_pos_int : IntegrableOn (fun t => Real.exp (-r t) * (1 + r t) ^ 3) (Ici 2) volume := by
    refine hdom_exp.mono' ((Real.continuous_exp.comp hcr.neg).mul
      ((continuous_const.add hcr).pow 3)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith [hr0 t]) 3))]
    have h1 := hexp_cub (r t) (hr0 t)
    have h2 : -r t / 2 ≤ -a_exp * t := by
      have hrf := hr_far_pos t ht
      have : a_exp * t ≤ r t / 2 := by
        have h1 : c₄ * t / σ ≤ r t :=
          le_trans (div_le_div_of_nonneg_right (by nlinarith) hσ_pos.le) hrf
        have h3 : c₄ * t ≤ r t * σ := (div_le_iff₀ hσ_pos).mp h1
        dsimp only [a_exp]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    calc Real.exp (-r t) * (1 + r t) ^ 3
        = (1 + r t) ^ 3 * Real.exp (-r t) := mul_comm _ _
      _ ≤ 216 * Real.exp (-r t / 2) := h1
      _ ≤ 216 * Real.exp (-a_exp * t) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num)
  have hterm1_pos_bd : (∫ t in Ici (2 : ℝ), Real.exp (-r t) * (1 + r t) ^ 3) ≤
      (216 * 16 / c₄ ^ 3) * d := by
    have hle : (∫ t in Ici (2 : ℝ), Real.exp (-r t) * (1 + r t) ^ 3) ≤
        ∫ t in Ici (2 : ℝ), 216 * Real.exp (-a_exp * t) := by
      refine setIntegral_mono_on hterm1_pos_int hdom_exp measurableSet_Ici fun t ht => ?_
      have h1 := hexp_cub (r t) (hr0 t)
      have h2 : -r t / 2 ≤ -a_exp * t := by
        have hrf := hr_far_pos t ht
        have : c₄ * t / σ ≤ r t := le_trans (div_le_div_of_nonneg_right (by nlinarith) hσ_pos.le) hrf
        have h3 : c₄ * t ≤ r t * σ := (div_le_iff₀ hσ_pos).mp this
        dsimp only [a_exp]; field_simp [hσ_pos.ne']; linarith
      calc Real.exp (-r t) * (1 + r t) ^ 3 = (1 + r t) ^ 3 * Real.exp (-r t) := mul_comm _ _
        _ ≤ 216 * Real.exp (-r t / 2) := h1
        _ ≤ 216 * Real.exp (-a_exp * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num)
    have hval : (∫ t in Ici (2 : ℝ), 216 * Real.exp (-a_exp * t)) =
        216 * (Real.exp (-2 * a_exp) / a_exp) := by
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_exp_mul_Ioi (by linarith : -a_exp < 0) 2]
      congr 1; ring_nf
    have heq2 : Real.exp (-2 * a_exp) ≤ 4 / (2 * a_exp) ^ 2 := by
      have := hexp_quad (2 * a_exp) (by positivity)
      simpa [neg_mul] using this
    have hcalc : 216 * (Real.exp (-2 * a_exp) / a_exp) ≤ (216 * 16 / c₄ ^ 3) * d := by
      have h1 : Real.exp (-2 * a_exp) / a_exp ≤ (4 / (2 * a_exp) ^ 2) / a_exp :=
        div_le_div_of_nonneg_right heq2 ha_pos.le
      have h2 : (4 / (2 * a_exp) ^ 2) / a_exp = 8 * σ ^ 3 / c₄ ^ 3 := by
        dsimp only [a_exp]; field_simp [hc₄.ne', hσ_pos.ne']; ring
      have h3 : 8 * σ ^ 3 / c₄ ^ 3 ≤ 16 / c₄ ^ 3 * d := by
        have hd_lt1 : d ≤ 1 := by
          dsimp only [d, scalarDeficit]
          have : 0 ≤ 1 / (12 * densitySup p ^ 2) := by positivity
          linarith
        have hσ_le1 : σ ≤ 1 := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]
          exact Real.sqrt_le_sqrt hd_lt1
        have hσ3 : σ ^ 3 ≤ d := by
          calc σ ^ 3 = σ * σ ^ 2 := by ring
            _ = σ * d := by rw [hσ2]
            _ ≤ 1 * d := mul_le_mul_of_nonneg_right hσ_le1 hd_pos.le
            _ = d := one_mul d
        have : 8 * σ ^ 3 / c₄ ^ 3 ≤ 8 * d / c₄ ^ 3 :=
          div_le_div_of_nonneg_right (by linarith) (pow_nonneg hc₄.le 3)
        have h8 : 8 * d / c₄ ^ 3 ≤ 16 / c₄ ^ 3 * d := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hc₄.le 3)
        linarith
      have h216 : 216 * (16 / c₄ ^ 3 * d) = (216 * 16 / c₄ ^ 3) * d := by ring
      linarith
    linarith
  -- Term 2 on `[2, ∞)` via exact antiderivative `Φ ∘ r`
  have hr_top : Tendsto r atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((Tendsto.const_mul_atTop (div_pos hc₄ hσ_pos) (tendsto_atTop_add_const_left atTop 1 tendsto_id)))
    filter_upwards [Ici_mem_atTop (2 : ℝ)] with t ht
    have h1 : c₄ / σ * (1 + t) = c₄ * (1 + t) / σ := by ring
    change c₄ / σ * (1 + t) ≤ r t
    linarith [hr_far_pos t ht]
  have hterm2_pos_deriv : ∀ t ∈ Ici (2 : ℝ),
      HasDerivAt (fun s => Φ (r s)) (Real.exp (-r t) * (1 + r t) ^ 3 * deriv r t) t := fun t _ => by
    have h := (hΦ_deriv (r t)).comp t (hd1 t)
    have heq : (1 + r t) ^ 3 * Real.exp (-r t) * deriv r t =
        Real.exp (-r t) * (1 + r t) ^ 3 * deriv r t := by ring
    rwa [heq] at h
  have hterm2_pos_nn : ∀ t ∈ Ioi (2 : ℝ), 0 ≤ Real.exp (-r t) * (1 + r t) ^ 3 * deriv r t :=
    fun t ht => mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith [hr0 t]) 3))
      (hdr_pos t ht.out.le).le
  have hterm2_pos_int : IntegrableOn (fun t => Real.exp (-r t) * (1 + r t) ^ 3 * deriv r t)
      (Ici 2) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_deriv_of_nonneg' hterm2_pos_deriv hterm2_pos_nn (hΦ_tendsto.comp hr_top)
  have hterm2_pos_val : (∫ t in Ici (2 : ℝ), Real.exp (-r t) * (1 + r t) ^ 3 * deriv r t) =
      -Φ (r 2) := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hterm2_pos_deriv hterm2_pos_nn
      (hΦ_tendsto.comp hr_top)
    linarith
  have hPhi_bd : ∀ u : ℝ, 3 * c₄ / σ ≤ u → -Φ u ≤ (16 * 216 * 16 / c₄ ^ 2) * d := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans (by positivity) hu
    have h1 : (1 + u) ^ 3 + 3 * (1 + u) ^ 2 + 6 * (1 + u) + 6 ≤ 16 * (1 + u) ^ 3 := by
      have : 1 ≤ 1 + u := by linarith
      nlinarith [sq_nonneg (1 + u)]
    have h2 : -Φ u ≤ 16 * 216 * Real.exp (-u / 2) := by
      dsimp only [Φ]
      rw [neg_mul, neg_neg]
      calc ((1 + u) ^ 3 + 3 * (1 + u) ^ 2 + 6 * (1 + u) + 6) * Real.exp (-u)
          ≤ 16 * (1 + u) ^ 3 * Real.exp (-u) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 16 * ((1 + u) ^ 3 * Real.exp (-u)) := by ring
        _ ≤ 16 * (216 * Real.exp (-u / 2)) :=
            mul_le_mul_of_nonneg_left (hexp_cub u hu0) (by norm_num)
        _ = 16 * 216 * Real.exp (-u / 2) := by ring
    have h3 : Real.exp (-u / 2) ≤ 16 * d / c₄ ^ 2 := by
      have hu' : c₄ / (2 * σ) ≤ u / 2 := by
        have : c₄ / σ ≤ 3 * c₄ / σ := div_le_div_of_nonneg_right (by linarith) hσ_pos.le
        have : c₄ / σ ≤ u := le_trans this hu
        have hdiv : c₄ / (2 * σ) = (c₄ / σ) / 2 := by ring
        rw [hdiv]; linarith
      have h4 := hexp_quad (c₄ / (2 * σ)) (by positivity)
      have he : Real.exp (-u / 2) ≤ Real.exp (-(c₄ / (2 * σ))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h5 : 4 / (c₄ / (2 * σ)) ^ 2 = 16 * d / c₄ ^ 2 := by
        rw [← hσ2]; field_simp [hc₄.ne', hσ_pos.ne']; ring
      linarith
    calc -Φ u ≤ 16 * 216 * Real.exp (-u / 2) := h2
      _ ≤ 16 * 216 * (16 * d / c₄ ^ 2) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = (16 * 216 * 16 / c₄ ^ 2) * d := by ring
  have hterm2_pos_bd : (∫ t in Ici (2 : ℝ), Real.exp (-r t) * (1 + r t) ^ 3 * deriv r t) ≤
      (16 * 216 * 16 / c₄ ^ 2) * d := by
    rw [hterm2_pos_val]
    refine hPhi_bd (r 2) ?_
    simpa [show (1 : ℝ) + 2 = 3 by norm_num, mul_comm] using hr_far_pos 2 le_rfl
  -- Combine Term 1 + Term 2 for `p t * B_pos t` on `[2, ∞)`
  have hpos_int : IntegrableOn (fun t => p t * B_pos t) (Ici 2) volume := by
    have heq : (fun t => p t * B_pos t) = fun t =>
        (K_t * densitySup p) * (Real.exp (-r t) * (1 + r t) ^ 3 +
          Real.exp (-r t) * (1 + r t) ^ 3 * deriv r t) := by
      ext t; rw [hp_exp t]; dsimp only [B_pos]; ring
    rw [heq]
    exact (hterm1_pos_int.add hterm2_pos_int).const_mul _
  have hpos_bd : (∫ t in Ici (2 : ℝ), p t * B_pos t) ≤
      K_t * (densitySup p * (216 * 16 / c₄ ^ 3 + 16 * 216 * 16 / c₄ ^ 2)) * d := by
    have heq : (fun t => p t * B_pos t) = fun t =>
        (K_t * densitySup p) * (Real.exp (-r t) * (1 + r t) ^ 3 +
          Real.exp (-r t) * (1 + r t) ^ 3 * deriv r t) := by
      ext t; rw [hp_exp t]; dsimp only [B_pos]; ring
    rw [heq, integral_const_mul, integral_add hterm1_pos_int hterm2_pos_int]
    have hKH : 0 ≤ K_t * densitySup p := by positivity
    have hsum : (∫ t in Ici (2 : ℝ), Real.exp (-r t) * (1 + r t) ^ 3) +
        (∫ t in Ici (2 : ℝ), Real.exp (-r t) * (1 + r t) ^ 3 * deriv r t) ≤
        (216 * 16 / c₄ ^ 3 + 16 * 216 * 16 / c₄ ^ 2) * d := by linarith
    calc (K_t * densitySup p) * ((∫ t in Ici (2 : ℝ), Real.exp (-r t) * (1 + r t) ^ 3) +
          (∫ t in Ici (2 : ℝ), Real.exp (-r t) * (1 + r t) ^ 3 * deriv r t))
        ≤ (K_t * densitySup p) * ((216 * 16 / c₄ ^ 3 + 16 * 216 * 16 / c₄ ^ 2) * d) :=
          mul_le_mul_of_nonneg_left hsum hKH
      _ = K_t * (densitySup p * (216 * 16 / c₄ ^ 3 + 16 * 216 * 16 / c₄ ^ 2)) * d := by ring
  -- Negative tail integrals on `(-∞, -2]` via reflection `t ↦ -t` (measure-preserving!)
  let r' : ℝ → ℝ := fun s => r (-s)
  have hr'_far : ∀ s : ℝ, 2 ≤ s → c₄ * (1 + s) / σ ≤ r' s := fun s hs => by
    simpa [r', sub_neg_eq_add] using hr_far_neg (-s) (by linarith)
  have hterm1_neg_ref : IntegrableOn (fun s => Real.exp (-r' s) * (1 + r' s) ^ 3) (Ici 2) volume ∧
      (∫ s in Ici (2 : ℝ), Real.exp (-r' s) * (1 + r' s) ^ 3) ≤ (216 * 16 / c₄ ^ 3) * d := by
    have hcr' : Continuous r' := hcr.comp continuous_neg
    have hint : IntegrableOn (fun s => Real.exp (-r' s) * (1 + r' s) ^ 3) (Ici 2) volume := by
      refine hdom_exp.mono' ((Real.continuous_exp.comp hcr'.neg).mul
        ((continuous_const.add hcr').pow 3)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith [hr0 (-s)]) 3))]
      have h1 := hexp_cub (r' s) (hr0 (-s))
      have h2 : -r' s / 2 ≤ -a_exp * s := by
        have hrf := hr'_far s hs
        have : c₄ * s / σ ≤ r' s := le_trans (div_le_div_of_nonneg_right (by nlinarith) hσ_pos.le) hrf
        have h3 : c₄ * s ≤ r' s * σ := (div_le_iff₀ hσ_pos).mp this
        dsimp only [a_exp]; field_simp [hσ_pos.ne']; linarith
      calc Real.exp (-r' s) * (1 + r' s) ^ 3 = (1 + r' s) ^ 3 * Real.exp (-r' s) := mul_comm _ _
        _ ≤ 216 * Real.exp (-r' s / 2) := h1
        _ ≤ 216 * Real.exp (-a_exp * s) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num)
    refine ⟨hint, ?_⟩
    have hle : (∫ s in Ici (2 : ℝ), Real.exp (-r' s) * (1 + r' s) ^ 3) ≤
        ∫ s in Ici (2 : ℝ), 216 * Real.exp (-a_exp * s) := by
      refine setIntegral_mono_on hint hdom_exp measurableSet_Ici fun s hs => ?_
      have h1 := hexp_cub (r' s) (hr0 (-s))
      have h2 : -r' s / 2 ≤ -a_exp * s := by
        have hrf := hr'_far s hs
        have : c₄ * s / σ ≤ r' s := le_trans (div_le_div_of_nonneg_right (by nlinarith) hσ_pos.le) hrf
        have h3 : c₄ * s ≤ r' s * σ := (div_le_iff₀ hσ_pos).mp this
        dsimp only [a_exp]; field_simp [hσ_pos.ne']; linarith
      calc Real.exp (-r' s) * (1 + r' s) ^ 3 = (1 + r' s) ^ 3 * Real.exp (-r' s) := mul_comm _ _
        _ ≤ 216 * Real.exp (-r' s / 2) := h1
        _ ≤ 216 * Real.exp (-a_exp * s) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num)
    have hval : (∫ s in Ici (2 : ℝ), 216 * Real.exp (-a_exp * s)) =
        216 * (Real.exp (-2 * a_exp) / a_exp) := by
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_exp_mul_Ioi (by linarith : -a_exp < 0) 2]
      congr 1; ring_nf
    have heq2 : Real.exp (-2 * a_exp) ≤ 4 / (2 * a_exp) ^ 2 := by
      simpa [neg_mul] using hexp_quad (2 * a_exp) (by positivity)
    have h1 : Real.exp (-2 * a_exp) / a_exp ≤ (4 / (2 * a_exp) ^ 2) / a_exp :=
      div_le_div_of_nonneg_right heq2 ha_pos.le
    have h2 : (4 / (2 * a_exp) ^ 2) / a_exp = 8 * σ ^ 3 / c₄ ^ 3 := by
      dsimp only [a_exp]; field_simp [hc₄.ne', hσ_pos.ne']; ring
    have hd_lt1 : d ≤ 1 := by
      dsimp only [d, scalarDeficit]; linarith [show (0 : ℝ) ≤ 1 / (12 * densitySup p ^ 2) by positivity]
    have hσ_le1 : σ ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hd_lt1
    have hσ3 : σ ^ 3 ≤ d := by
      calc σ ^ 3 = σ * σ ^ 2 := by ring
        _ = σ * d := by rw [hσ2]
        _ ≤ 1 * d := mul_le_mul_of_nonneg_right hσ_le1 hd_pos.le
        _ = d := one_mul d
    have h3 : 8 * σ ^ 3 / c₄ ^ 3 ≤ 16 / c₄ ^ 3 * d := by
      have : 8 * σ ^ 3 / c₄ ^ 3 ≤ 8 * d / c₄ ^ 3 :=
        div_le_div_of_nonneg_right (by linarith) (pow_nonneg hc₄.le 3)
      have h8 : 8 * d / c₄ ^ 3 ≤ 16 / c₄ ^ 3 * d := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hc₄.le 3)
      linarith
    have h216 : 216 * (16 / c₄ ^ 3 * d) = (216 * 16 / c₄ ^ 3) * d := by ring
    linarith
  have hterm2_neg_ref : IntegrableOn
      (fun s => Real.exp (-r' s) * (1 + r' s) ^ 3 * (-deriv r (-s))) (Ici 2) volume ∧
      (∫ s in Ici (2 : ℝ), Real.exp (-r' s) * (1 + r' s) ^ 3 * (-deriv r (-s))) ≤
        (16 * 216 * 16 / c₄ ^ 2) * d := by
    have hr'_top : Tendsto r' atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        ((Tendsto.const_mul_atTop (div_pos hc₄ hσ_pos) (tendsto_atTop_add_const_left atTop 1 tendsto_id)))
      filter_upwards [Ici_mem_atTop (2 : ℝ)] with s hs
      have h1 : c₄ / σ * (1 + s) = c₄ * (1 + s) / σ := by ring
      change c₄ / σ * (1 + s) ≤ r' s
      linarith [hr'_far s hs]
    have hderiv : ∀ s ∈ Ici (2 : ℝ),
        HasDerivAt (fun u => Φ (r' u))
          (Real.exp (-r' s) * (1 + r' s) ^ 3 * (-deriv r (-s))) s := fun s _ => by
      have hr'd : HasDerivAt r' (-deriv r (-s)) s := by
        have h := HasDerivAt.comp s (hd1 (-s)) (hasDerivAt_id' s).neg
        have hval : deriv r (-s) * -1 = -deriv r (-s) := by ring
        rw [hval] at h
        exact h
      have h := (hΦ_deriv (r' s)).comp s hr'd
      have heq : (1 + r' s) ^ 3 * Real.exp (-r' s) * -deriv r (-s) =
          Real.exp (-r' s) * (1 + r' s) ^ 3 * -deriv r (-s) := by ring
      rwa [heq] at h
    have hnn : ∀ s ∈ Ioi (2 : ℝ), 0 ≤ Real.exp (-r' s) * (1 + r' s) ^ 3 * (-deriv r (-s)) :=
      fun s hs => mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith [hr0 (-s)]) 3))
        (by linarith [hdr_neg (-s) (by linarith [hs.out] : -s ≤ -2)])
    have hint : IntegrableOn (fun s => Real.exp (-r' s) * (1 + r' s) ^ 3 * (-deriv r (-s)))
        (Ici 2) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_Ioi_deriv_of_nonneg' hderiv hnn (hΦ_tendsto.comp hr'_top)
    have hval : (∫ s in Ici (2 : ℝ), Real.exp (-r' s) * (1 + r' s) ^ 3 * (-deriv r (-s))) =
        -Φ (r' 2) := by
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
      have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn (hΦ_tendsto.comp hr'_top)
      linarith
    refine ⟨hint, ?_⟩
    rw [hval]
    refine hPhi_bd (r' 2) ?_
    simpa [show (1 : ℝ) + 2 = 3 by norm_num, mul_comm] using hr'_far 2 le_rfl
  -- Transfer back from `Ici 2` to `Iic (-2)` via `t ↦ -t`
  have hneg_ref_int : IntegrableOn (fun s => p (-s) * B_neg (-s)) (Ici 2) volume := by
    have heq : (fun s => p (-s) * B_neg (-s)) = fun s =>
        (K_t * densitySup p) * (Real.exp (-r' s) * (1 + r' s) ^ 3 +
          Real.exp (-r' s) * (1 + r' s) ^ 3 * (-deriv r (-s))) := by
      ext s; rw [hp_exp (-s)]; dsimp only [B_neg, r']; ring
    rw [heq]
    exact (hterm1_neg_ref.1.add hterm2_neg_ref.1).const_mul _
  have hneg_ref_bd : (∫ s in Ici (2 : ℝ), p (-s) * B_neg (-s)) ≤
      K_t * (densitySup p * (216 * 16 / c₄ ^ 3 + 16 * 216 * 16 / c₄ ^ 2)) * d := by
    have heq : (fun s => p (-s) * B_neg (-s)) = fun s =>
        (K_t * densitySup p) * (Real.exp (-r' s) * (1 + r' s) ^ 3 +
          Real.exp (-r' s) * (1 + r' s) ^ 3 * (-deriv r (-s))) := by
      ext s; rw [hp_exp (-s)]; dsimp only [B_neg, r']; ring
    rw [heq, integral_const_mul, integral_add hterm1_neg_ref.1 hterm2_neg_ref.1]
    have hKH : 0 ≤ K_t * densitySup p := by positivity
    have hsum : (∫ s in Ici (2 : ℝ), Real.exp (-r' s) * (1 + r' s) ^ 3) +
        (∫ s in Ici (2 : ℝ), Real.exp (-r' s) * (1 + r' s) ^ 3 * (-deriv r (-s))) ≤
        (216 * 16 / c₄ ^ 3 + 16 * 216 * 16 / c₄ ^ 2) * d := by
      linarith [hterm1_neg_ref.2, hterm2_neg_ref.2]
    calc (K_t * densitySup p) * ((∫ s in Ici (2 : ℝ), Real.exp (-r' s) * (1 + r' s) ^ 3) +
          (∫ s in Ici (2 : ℝ), Real.exp (-r' s) * (1 + r' s) ^ 3 * (-deriv r (-s))))
        ≤ (K_t * densitySup p) * ((216 * 16 / c₄ ^ 3 + 16 * 216 * 16 / c₄ ^ 2) * d) :=
          mul_le_mul_of_nonneg_left hsum hKH
      _ = K_t * (densitySup p * (216 * 16 / c₄ ^ 3 + 16 * 216 * 16 / c₄ ^ 2)) * d := by ring
  have hmp_neg : MeasurePreserving (Neg.neg : ℝ → ℝ) (volume.restrict (Ici (2 : ℝ)))
      (volume.restrict (Iic (-2 : ℝ))) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iic (-2 : ℝ) = Ici (2 : ℝ) := by
      ext s; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Iic (-2 : ℝ)) measurableSet_Iic
    rwa [hpre] at hmp
  have hneg_int : IntegrableOn (fun t => p t * B_neg t) (Iic (-2)) volume :=
    (hmp_neg.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mp hneg_ref_int
  have hneg_eq : (∫ t in Iic (-2 : ℝ), p t * B_neg t) =
      ∫ s in Ici (2 : ℝ), p (-s) * B_neg (-s) :=
    (hmp_neg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t => p t * B_neg t)).symm
  exact ⟨hpos_int, hneg_int, hpos_bd, hneg_eq.le.trans hneg_ref_bd⟩

/-! ### Constrained optimal transport `ν_z` on `[-2, 2]` and midpoint halving -/

/-- Integrability passes to measures dominated by a finite scalar multiple. -/
private theorem ss_integrable_of_le_smul {X : Type*} [MeasurableSpace X] {ν μ : Measure X}
    {M : ℝ} {F : X → ℝ} (hle : ν ≤ ENNReal.ofReal M • μ) (hF : Integrable F μ) :
    Integrable F ν :=
  (hF.smul_measure ENNReal.ofReal_ne_top).mono_measure hle

/-- Domination `ν ≤ M • μ` on `Vec n` follows from testing against nonnegative bounded
continuous functions (via closed-set distance cutoffs and compact inner regularity). -/
private theorem ss_le_smul_of_bcf_le {n : ℕ} {ν μ : Measure (Vec n)}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    (htest : ∀ φ : BoundedContinuousFunction (Vec n) ℝ,
      (∀ x, 0 ≤ φ x) → (∫ x, φ x ∂ν) ≤ M * ∫ x, φ x ∂μ) :
    ν ≤ ENNReal.ofReal M • μ := by
  have hclosed : ∀ K : Set (Vec n), IsClosed K → ν K ≤ ENNReal.ofReal M * μ K := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    let g : ℕ → Vec n → ℝ := fun j x => max 0 (1 - ((j : ℝ) + 1) * Metric.infDist x K)
    have hg_cont : ∀ j, Continuous (g j) := fun j =>
      continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K)))
    have hg_nn : ∀ j x, 0 ≤ g j x := fun j x => le_max_left _ _
    have hg_le1 : ∀ j x, g j x ≤ 1 := fun j x => by
      have hnn : 0 ≤ ((j : ℝ) + 1) * Metric.infDist x K :=
        mul_nonneg (by positivity) (Metric.infDist_nonneg (x := x) (s := K))
      exact max_le zero_le_one (by linarith)
    let φ : ℕ → BoundedContinuousFunction (Vec n) ℝ := fun j =>
      BoundedContinuousFunction.mkOfBound ⟨g j, hg_cont j⟩ 1 fun x y => by
        change |g j x - g j y| ≤ 1
        rw [abs_le]
        constructor <;> linarith [hg_nn j x, hg_le1 j x, hg_nn j y, hg_le1 j y]
    have hpt : ∀ x : Vec n, Tendsto (fun j => (φ j) x) atTop (𝓝 (K.indicator (fun _ => (1 : ℝ)) x)) := by
      intro x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        refine tendsto_const_nhds.congr fun j => ?_
        change 1 = max 0 (1 - ((j : ℝ) + 1) * Metric.infDist x K)
        rw [Metric.infDist_zero_of_mem hx, mul_zero, sub_zero, max_eq_right zero_le_one]
      · rw [Set.indicator_of_notMem hx]
        have hd_pos : 0 < Metric.infDist x K := (hK.notMem_iff_infDist_pos hKne).mp hx
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x K)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun j hj => ?_
        change max 0 (1 - ((j : ℝ) + 1) * Metric.infDist x K) = 0
        have h1 : 1 ≤ ((j : ℝ) + 1) * Metric.infDist x K := by
          have hNj : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
          have hgt : 1 / Metric.infDist x K < (j : ℝ) + 1 := by linarith
          exact ((div_lt_iff₀ hd_pos).mp hgt).le
        exact max_eq_left (by linarith)
    have hlim_ν : Tendsto (fun j => ∫ x, (φ j) x ∂ν) atTop (𝓝 (ν K).toReal) := by
      have h1 := tendsto_integral_of_dominated_convergence (fun _ : Vec n => (1 : ℝ))
        (fun j => (φ j).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ) : Integrable _ ν)
        (fun j => ae_of_all _ fun x => by
          change ‖g j x‖ ≤ 1
          rw [Real.norm_of_nonneg (hg_nn j x)]; exact hg_le1 j x)
        (ae_of_all _ hpt)
      have hval : (∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂ν) = (ν K).toReal := by
        rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real]
      rwa [hval] at h1
    have hlim_μ : Tendsto (fun j => ∫ x, (φ j) x ∂μ) atTop (𝓝 (μ K).toReal) := by
      have h1 := tendsto_integral_of_dominated_convergence (fun _ : Vec n => (1 : ℝ))
        (fun j => (φ j).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ) : Integrable _ μ)
        (fun j => ae_of_all _ fun x => by
          change ‖g j x‖ ≤ 1
          rw [Real.norm_of_nonneg (hg_nn j x)]; exact hg_le1 j x)
        (ae_of_all _ hpt)
      have hval : (∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂μ) = (μ K).toReal := by
        rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real]
      rwa [hval] at h1
    have hle_real : (ν K).toReal ≤ M * (μ K).toReal :=
      le_of_tendsto_of_tendsto hlim_ν (hlim_μ.const_mul M)
        (Eventually.of_forall fun j => htest (φ j) (hg_nn j))
    calc ν K = ENNReal.ofReal (ν K).toReal := (ENNReal.ofReal_toReal (measure_ne_top ν K)).symm
      _ ≤ ENNReal.ofReal (M * (μ K).toReal) := ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal M * ENNReal.ofReal (μ K).toReal := ENNReal.ofReal_mul hM
      _ = ENNReal.ofReal M * μ K := by rw [ENNReal.ofReal_toReal (measure_ne_top μ K)]
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.smul_apply, smul_eq_mul, hA.measure_eq_iSup_isCompact ν]
  refine iSup₂_le fun K hKA => iSup_le fun hKc => ?_
  calc ν K ≤ ENNReal.ofReal M * μ K := hclosed K hKc.isClosed
    _ ≤ ENNReal.ofReal M * μ A := by gcongr

/-- Weak, second-moment, and `W_2` continuity of `z ↦ ss_rhoMeas V p v z` on compact intervals. -/
private theorem ss_rho_tendsto_w2
    (hW2Conv : VillaniW2Convergence)
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    {p : ℝ → ℝ} (v : Vec n)
    (e0 : ∀ z, p z = ∫ x : Vec n, Real.exp (-V (Jn z x)))
    (hp_pos : ∀ z, 0 < p z) (hp_cont : Continuous p)
    {R : ℝ} {z_seq : ℕ → ℝ} {z : ℝ}
    (hbd : ∀ m, z_seq m ∈ Icc (-R) R) (hz : Tendsto z_seq atTop (𝓝 z)) :
    (∀ φ : BoundedContinuousFunction (Vec n) ℝ,
      Tendsto (fun m => ∫ x, φ x ∂(ss_rhoMeas V p v (z_seq m))) atTop
        (𝓝 (∫ x, φ x ∂(ss_rhoMeas V p v z)))) ∧
    Tendsto (fun m => ∫ x, eucSqNorm x ∂(ss_rhoMeas V p v (z_seq m))) atTop
      (𝓝 (∫ x, eucSqNorm x ∂(ss_rhoMeas V p v z))) ∧
    Tendsto (fun m => w2Sq (ss_rhoMeas V p v (z_seq m)) (ss_rhoMeas V p v z)) atTop (𝓝 0) := by
  have hR_nn : -R ≤ R := le_trans (hbd 0).1 (hbd 0).2
  have hz_mem : z ∈ Icc (-R) R := isClosed_Icc.mem_of_tendsto hz (Eventually.of_forall hbd)
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hR_nn) hp_cont.continuousOn
  have hpmin_pos : 0 < p z₀ := hp_pos z₀
  obtain ⟨B, a, hB, ha, hd⟩ := slice_dom hV
  have hβ : 0 < β := lt_of_lt_of_le hV.alpha_pos hV.alpha_le_beta
  -- Uniform Gaussian bound for `ss_rho V p v w y` on `w ∈ [-R, R]`
  let C_g : ℝ := (B / p z₀) * Real.exp (a * R ^ 2 * eucSqNorm v)
  have hCg_pos : 0 < C_g := by positivity
  have hdom : ∀ w ∈ Icc (-R) R, ∀ y : Vec n,
      ss_rho V p v w y ≤ C_g * Real.exp (-(a / 2) * eucSqNorm y) := by
    intro w hw y
    have hpw : p z₀ ≤ p w := hz₀_min hw
    have h1 : Real.exp (-V (Jn w (y + w • v))) ≤ B * Real.exp (-a * eucSqNorm (y + w • v)) :=
      le_trans (le_mul_of_one_le_left (Real.exp_pos _).le
        (by linarith [sq_nonneg (partialDeriv V (Fin.natAdd n 0) (Jn w (y + w • v)))]))
        (hd w (y + w • v))
    have h2 : eucSqNorm y ≤ 2 * eucSqNorm (y + w • v) + 2 * R ^ 2 * eucSqNorm v := by
      have hsub := eucSqNorm_sub_le (y + w • v) (w • v)
      rw [add_sub_cancel_right, eucSqNorm_smul] at hsub
      have hw2 : w ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs w]
        exact sq_le_sq' (by linarith [abs_nonneg w, hw.1, hw.2]) (abs_le.mpr hw)
      nlinarith [eucSqNorm_nonneg v]
    have hexp_le : Real.exp (-a * eucSqNorm (y + w • v)) ≤
        Real.exp (a * R ^ 2 * eucSqNorm v) * Real.exp (-(a / 2) * eucSqNorm y) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc ss_rho V p v w y = Real.exp (-V (Jn w (y + w • v))) / p w := rfl
      _ ≤ (B * Real.exp (-a * eucSqNorm (y + w • v))) / p w :=
          div_le_div_of_nonneg_right h1 (hp_pos w).le
      _ ≤ (B * Real.exp (-a * eucSqNorm (y + w • v))) / p z₀ :=
          div_le_div_of_nonneg_left (mul_nonneg hB.le (Real.exp_pos _).le) hpmin_pos hpw
      _ = (B / p z₀) * Real.exp (-a * eucSqNorm (y + w • v)) := by ring
      _ ≤ (B / p z₀) * (Real.exp (a * R ^ 2 * eucSqNorm v) * Real.exp (-(a / 2) * eucSqNorm y)) :=
          mul_le_mul_of_nonneg_left hexp_le (div_nonneg hB.le hpmin_pos.le)
      _ = C_g * Real.exp (-(a / 2) * eucSqNorm y) := by dsimp only [C_g]; ring
  have hpt_rho : ∀ y : Vec n,
      Tendsto (fun m => ss_rho V p v (z_seq m) y) atTop (𝓝 (ss_rho V p v z y)) := by
    intro y
    have hc : Continuous (fun w : ℝ => ss_rho V p v w y) := by
      unfold ss_rho sliceDensity
      refine (Real.continuous_exp.comp ?_).div hp_cont fun w => (hp_pos w).ne'
      exact (hV.smooth.continuous.comp
        (continuous_Jn.comp (continuous_id.prodMk (continuous_const.add
          (continuous_id.smul continuous_const))))).neg
    exact (hc.continuousAt).tendsto.comp hz
  have hprops : ∀ w, (∀ y, 0 < ss_rho V p v w y) ∧ Integrable (ss_rho V p v w) volume ∧
      IsProbabilityMeasure (ss_rhoMeas V p v w) ∧
      Integrable (fun y => eucSqNorm y) (ss_rhoMeas V p v w) := fun w => by
    obtain ⟨h1, _, h3, _, _, h6, h7, _⟩ := ss_rho_props hV v (e0 w) (hp_pos w)
    exact ⟨h1, h3, h6, h7⟩
  have hweak : ∀ φ : BoundedContinuousFunction (Vec n) ℝ,
      Tendsto (fun m => ∫ x, φ x ∂(ss_rhoMeas V p v (z_seq m))) atTop
        (𝓝 (∫ x, φ x ∂(ss_rhoMeas V p v z))) := by
    intro φ
    have heq_m : ∀ m, (∫ x, φ x ∂(ss_rhoMeas V p v (z_seq m))) =
        ∫ x, φ x * ss_rho V p v (z_seq m) x := fun m =>
      (law_int (fun y => ((hprops _).1 y).le) (hprops _).2.1 φ).2
    have heq_z : (∫ x, φ x ∂(ss_rhoMeas V p v z)) = ∫ x, φ x * ss_rho V p v z x :=
      (law_int (fun y => ((hprops z).1 y).le) (hprops z).2.1 φ).2
    simp_rw [heq_m, heq_z]
    refine tendsto_integral_of_dominated_convergence
      (fun y => (‖φ‖ * C_g) * Real.exp (-(a / 2) * eucSqNorm y))
      (fun m => φ.continuous.aestronglyMeasurable.mul
        ((ss_rho_props hV v (e0 (z_seq m)) (hp_pos (z_seq m))).2.1.aestronglyMeasurable))
      ((gaussV n (by linarith : 0 < a / 2)).const_mul (‖φ‖ * C_g))
      (fun m => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => tendsto_const_nhds.mul (hpt_rho y))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hprops _).1 y).le]
    calc |φ y| * ss_rho V p v (z_seq m) y
        ≤ ‖φ‖ * (C_g * Real.exp (-(a / 2) * eucSqNorm y)) :=
          mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm φ y)
            (hdom (z_seq m) (hbd m) y) ((hprops _).1 y).le (norm_nonneg φ)
      _ = ‖φ‖ * C_g * Real.exp (-(a / 2) * eucSqNorm y) := by ring
  have hsq : Tendsto (fun m => ∫ x, eucSqNorm x ∂(ss_rhoMeas V p v (z_seq m))) atTop
      (𝓝 (∫ x, eucSqNorm x ∂(ss_rhoMeas V p v z))) := by
    have heq_m : ∀ m, (∫ x, eucSqNorm x ∂(ss_rhoMeas V p v (z_seq m))) =
        ∫ x, eucSqNorm x * ss_rho V p v (z_seq m) x := fun m =>
      (law_int (fun y => ((hprops _).1 y).le) (hprops _).2.1 eucSqNorm).2
    have heq_z : (∫ x, eucSqNorm x ∂(ss_rhoMeas V p v z)) = ∫ x, eucSqNorm x * ss_rho V p v z x :=
      (law_int (fun y => ((hprops z).1 y).le) (hprops z).2.1 eucSqNorm).2
    simp_rw [heq_m, heq_z]
    refine tendsto_integral_of_dominated_convergence
      (fun y => C_g * (eucSqNorm y * Real.exp (-(a / 2) * eucSqNorm y)))
      (fun m => continuous_eucSqNorm.aestronglyMeasurable.mul
        ((ss_rho_props hV v (e0 (z_seq m)) (hp_pos (z_seq m))).2.1.aestronglyMeasurable))
      ((gaussV_sq n (by linarith : 0 < a / 2)).const_mul C_g)
      (fun m => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => tendsto_const_nhds.mul (hpt_rho y))
    rw [Real.norm_of_nonneg (mul_nonneg (eucSqNorm_nonneg _) ((hprops _).1 y).le)]
    calc eucSqNorm y * ss_rho V p v (z_seq m) y
        ≤ eucSqNorm y * (C_g * Real.exp (-(a / 2) * eucSqNorm y)) :=
          mul_le_mul_of_nonneg_left (hdom (z_seq m) (hbd m) y) (eucSqNorm_nonneg _)
      _ = C_g * (eucSqNorm y * Real.exp (-(a / 2) * eucSqNorm y)) := by ring
  exact ⟨hweak, hsq, hW2Conv (fun m => ss_rhoMeas V p v (z_seq m)) (ss_rhoMeas V p v z)
    (fun m => ⟨(hprops _).2.2.1, (hprops _).2.2.2⟩) (hprops z).2.2.1 (hprops z).2.2.2 hweak hsq⟩

/-- Existence and uniqueness of the constrained `W_2` minimizer over `{ν ≤ M μ₀}` for a
source with density `g`. -/
private theorem ss_constrained_min_exists_unique
    (hW2Conv : VillaniW2Convergence)
    (hVillani : VillaniSectionInputs)
    {n : ℕ} {g : Vec n → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g volume)
    (hgm : (∫ x, g x) = 1) (hgsq : Integrable (fun x => eucSqNorm x * g x) volume)
    {μ₀ : Measure (Vec n)} (hμ₀_prob : IsProbabilityMeasure μ₀)
    (hμ₀_sq : Integrable (fun x => eucSqNorm x) μ₀)
    {M : ℝ} (hM : 1 ≤ M) :
    let ρ := lawOfDensity g
    ∃! ν : Measure (Vec n),
      (IsProbabilityMeasure ν ∧ ν ≤ ENNReal.ofReal M • μ₀) ∧
      ∀ η : Measure (Vec n), IsProbabilityMeasure η → η ≤ ENNReal.ofReal M • μ₀ →
        w2Sq ρ ν ≤ w2Sq ρ η := by
  intro ρ
  have hρ_prob : IsProbabilityMeasure ρ := isProbabilityMeasure_lawOfDensity hg0 hgi hgm
  have hρ_sq : Integrable (fun x => eucSqNorm x) ρ := (law_int hg0 hgi eucSqNorm).1.2 hgsq
  let S : Set ℝ := {c : ℝ | ∃ ν : Measure (Vec n),
    IsProbabilityMeasure ν ∧ ν ≤ ENNReal.ofReal M • μ₀ ∧ c = w2Sq ρ ν}
  have hμ₀_feas : μ₀ ≤ ENNReal.ofReal M • μ₀ := by
    refine Measure.le_iff.2 fun s _ => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hM
    calc μ₀ s = 1 * μ₀ s := (one_mul _).symm
      _ ≤ ENNReal.ofReal M * μ₀ s := by gcongr
  have hS_ne : S.Nonempty := ⟨w2Sq ρ μ₀, μ₀, hμ₀_prob, hμ₀_feas, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨ν, _, _, rfl⟩; exact w2Sq_nonneg _ _⟩
  set D := sInf S
  have hD_nn : 0 ≤ D := Real.sInf_nonneg fun _ ⟨_, _, _, hc⟩ => hc ▸ w2Sq_nonneg _ _
  -- Existence via Prokhorov + `hW2Conv`
  have hseq : ∀ m : ℕ, ∃ ν : Measure (Vec n),
      IsProbabilityMeasure ν ∧ ν ≤ ENNReal.ofReal M • μ₀ ∧
      w2Sq ρ ν < D + 1 / ((m : ℝ) + 1) := fun m => by
    have hlt : sInf S < D + 1 / ((m : ℝ) + 1) := by
      change D < D + 1 / ((m : ℝ) + 1); linarith [div_pos one_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    obtain ⟨c, ⟨ν, hνp, hνle, rfl⟩, hc⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨ν, hνp, hνle, hc⟩
  choose ν_seq hν_prob hν_le hν_cost using hseq
  obtain ⟨ν_opt, sub, hsub_mono, hνopt_prob, hνopt_le, hνopt_weak, hνopt_sq⟩ :=
    hVillani.prokhorov_dominated_compact μ₀ M ν_seq hμ₀_prob hμ₀_sq hM
      (fun m => ⟨hν_prob m, hν_le m⟩)
  have hνopt_sq_int : Integrable (fun x => eucSqNorm x) ν_opt :=
    ss_integrable_of_le_smul hνopt_le hμ₀_sq
  have hw2_lim : Tendsto (fun m => w2Sq (ν_seq (sub m)) ν_opt) atTop (𝓝 0) :=
    hW2Conv (fun m => ν_seq (sub m)) ν_opt
      (fun m => ⟨hν_prob (sub m), ss_integrable_of_le_smul (hν_le (sub m)) hμ₀_sq⟩)
      hνopt_prob hνopt_sq_int hνopt_weak hνopt_sq
  have hνopt_min : w2Sq ρ ν_opt ≤ D := by
    have hsqrt_le : Real.sqrt (w2Sq ρ ν_opt) ≤ Real.sqrt D := by
      have hlim_rhs : Tendsto (fun m => Real.sqrt (D + 1 / ((sub m : ℝ) + 1)) +
          Real.sqrt (w2Sq (ν_seq (sub m)) ν_opt)) atTop (𝓝 (Real.sqrt D + 0)) := by
        have h1 : Tendsto (fun m : ℕ => 1 / ((sub m : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat).comp hsub_mono.tendsto_atTop
        have h2 : Tendsto (fun m : ℕ => Real.sqrt (D + 1 / ((sub m : ℝ) + 1))) atTop (𝓝 (Real.sqrt D)) := by
          simpa [Function.comp_def] using
            (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.add h1))
        have h3 : Tendsto (fun m : ℕ => Real.sqrt (w2Sq (ν_seq (sub m)) ν_opt)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hw2_lim
        exact h2.add h3
      rw [add_zero] at hlim_rhs
      refine ge_of_tendsto hlim_rhs (Eventually.of_forall fun m => ?_)
      haveI := hν_prob (sub m)
      have htri := w2_triangle ρ (ν_seq (sub m)) ν_opt hρ_sq
        (ss_integrable_of_le_smul (hν_le (sub m)) hμ₀_sq) hνopt_sq_int
      have h1 : Real.sqrt (w2Sq ρ (ν_seq (sub m))) ≤ Real.sqrt (D + 1 / ((sub m : ℝ) + 1)) :=
        Real.sqrt_le_sqrt (hν_cost (sub m)).le
      linarith
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (w2Sq ρ ν_opt), Real.sqrt_nonneg D]) hsqrt_le
    rwa [Real.sq_sqrt (w2Sq_nonneg _ _), Real.sq_sqrt hD_nn] at hsq
  have hνopt_opt : ∀ η : Measure (Vec n), IsProbabilityMeasure η →
      η ≤ ENNReal.ofReal M • μ₀ → w2Sq ρ ν_opt ≤ w2Sq ρ η := fun η hηp hηle =>
    hνopt_min.trans (csInf_le hS_bdd ⟨η, hηp, hηle, rfl⟩)
  -- Uniqueness via Brenier map on midpoint mixture
  refine ⟨ν_opt, ⟨⟨hνopt_prob, hνopt_le⟩, hνopt_opt⟩, ?_⟩
  rintro ν₂ ⟨⟨hν₂_prob, hν₂_le⟩, hν₂_opt⟩
  have hν₂_sq_int : Integrable (fun x => eucSqNorm x) ν₂ :=
    ss_integrable_of_le_smul hν₂_le hμ₀_sq
  have hcost_eq : w2Sq ρ ν₂ = w2Sq ρ ν_opt :=
    le_antisymm (hν₂_opt ν_opt hνopt_prob hνopt_le) (hνopt_opt ν₂ hν₂_prob hν₂_le)
  obtain ⟨T₁, hT₁_meas, hT₁_map, hT₁_int, hT₁_cost, _⟩ :=
    hVillani.brenier_map g ν_opt hg0 hgi hgm hgsq hνopt_prob hνopt_sq_int
  obtain ⟨T₂, hT₂_meas, hT₂_map, hT₂_int, hT₂_cost, _⟩ :=
    hVillani.brenier_map g ν₂ hg0 hgi hgm hgsq hν₂_prob hν₂_sq_int
  let half : ℝ≥0∞ := ENNReal.ofReal (1 / 2 : ℝ)
  have hhalf_add : half + half = 1 := by
    dsimp only [half]; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hhalf_ne_top : half ≠ ⊤ := ENNReal.ofReal_ne_top
  let ν_mid : Measure (Vec n) := half • ν_opt + half • ν₂
  have hνmid_prob : IsProbabilityMeasure ν_mid := by
    constructor
    simp only [ν_mid, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
      hhalf_add]
  have hνmid_le : ν_mid ≤ ENNReal.ofReal M • μ₀ := by
    refine Measure.le_iff.2 fun s _ => ?_
    simp only [ν_mid, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have h1 := Measure.le_iff'.mp hνopt_le s
    have h2 := Measure.le_iff'.mp hν₂_le s
    simp only [Measure.smul_apply, smul_eq_mul] at h1 h2
    calc half * ν_opt s + half * ν₂ s
        ≤ half * (ENNReal.ofReal M * μ₀ s) + half * (ENNReal.ofReal M * μ₀ s) := by gcongr
      _ = (half + half) * (ENNReal.ofReal M * μ₀ s) := by ring
      _ = ENNReal.ofReal M * μ₀ s := by rw [hhalf_add, one_mul]
  have hνmid_sq : Integrable (fun x => eucSqNorm x) ν_mid :=
    ss_integrable_of_le_smul hνmid_le hμ₀_sq
  let π₁ : Measure (Vec n × Vec n) := ρ.map (fun x => (x, T₁ x))
  let π₂ : Measure (Vec n × Vec n) := ρ.map (fun x => (x, T₂ x))
  let π_mid : Measure (Vec n × Vec n) := half • π₁ + half • π₂
  have hm1 : Measurable (fun x : Vec n => (x, T₁ x)) := measurable_id.prodMk hT₁_meas
  have hm2 : Measurable (fun x : Vec n => (x, T₂ x)) := measurable_id.prodMk hT₂_meas
  have hπ₁_prob : IsProbabilityMeasure π₁ := isProbabilityMeasure_map_of_measurable ρ hm1
  have hπ₂_prob : IsProbabilityMeasure π₂ := isProbabilityMeasure_map_of_measurable ρ hm2
  have hπmid_prob : IsProbabilityMeasure π_mid := by
    constructor
    simp only [π_mid, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
      hhalf_add]
  have hπmid_fst : π_mid.map Prod.fst = ρ := by
    have hf1 : π₁.map Prod.fst = ρ := by
      rw [Measure.map_map measurable_fst hm1]; exact Measure.map_id
    have hf2 : π₂.map Prod.fst = ρ := by
      rw [Measure.map_map measurable_fst hm2]; exact Measure.map_id
    ext s hs
    rw [Measure.map_apply measurable_fst hs]
    dsimp only [π_mid]
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      ← Measure.map_apply measurable_fst hs, ← Measure.map_apply measurable_fst hs, hf1, hf2,
      ← add_mul, hhalf_add, one_mul]
  have hπmid_snd : π_mid.map Prod.snd = ν_mid := by
    have hs1 : π₁.map Prod.snd = ν_opt := by
      rw [Measure.map_map measurable_snd hm1]; exact hT₁_map
    have hs2 : π₂.map Prod.snd = ν₂ := by
      rw [Measure.map_map measurable_snd hm2]; exact hT₂_map
    ext s hs
    rw [Measure.map_apply measurable_snd hs]
    dsimp only [π_mid, ν_mid]
    rw [Measure.add_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← Measure.map_apply measurable_snd hs, ← Measure.map_apply measurable_snd hs, hs1, hs2]
  have hπ₁_int : Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) π₁ :=
    (integrable_map_measure measurable_cost.aestronglyMeasurable hm1.aemeasurable).2
      ((law_int hg0 hgi (fun x => eucSqNorm (x - T₁ x))).1.2 hT₁_int)
  have hπ₂_int : Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) π₂ :=
    (integrable_map_measure measurable_cost.aestronglyMeasurable hm2.aemeasurable).2
      ((law_int hg0 hgi (fun x => eucSqNorm (x - T₂ x))).1.2 hT₂_int)
  have hπmid_int : Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) π_mid :=
    (hπ₁_int.smul_measure hhalf_ne_top).add_measure (hπ₂_int.smul_measure hhalf_ne_top)
  have hπ₁_cost : (∫ z, eucSqNorm (z.1 - z.2) ∂π₁) = w2Sq ρ ν_opt := by
    rw [integral_map hm1.aemeasurable measurable_cost.aestronglyMeasurable,
      (law_int hg0 hgi (fun x => eucSqNorm (x - T₁ x))).2, hT₁_cost]
  have hπ₂_cost : (∫ z, eucSqNorm (z.1 - z.2) ∂π₂) = w2Sq ρ ν_opt := by
    rw [integral_map hm2.aemeasurable measurable_cost.aestronglyMeasurable,
      (law_int hg0 hgi (fun x => eucSqNorm (x - T₂ x))).2, hT₂_cost, hcost_eq]
  have hπmid_cost : (∫ z, eucSqNorm (z.1 - z.2) ∂π_mid) = w2Sq ρ ν_opt := by
    rw [integral_add_measure (hπ₁_int.smul_measure hhalf_ne_top) (hπ₂_int.smul_measure hhalf_ne_top),
      integral_smul_measure, integral_smul_measure, hπ₁_cost, hπ₂_cost]
    simp only [half, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
    ring
  have hw2_mid_eq : w2Sq ρ ν_mid = w2Sq ρ ν_opt := by
    refine le_antisymm ?_ (hνopt_opt ν_mid hνmid_prob hνmid_le)
    rw [← hπmid_cost]
    exact w2SqWith_le_of_coupling (fun _ _ => eucSqNorm_nonneg _) π_mid hπmid_fst hπmid_snd hπmid_int
  obtain ⟨T, hT_meas, _, hT_int, _, hT_uniq⟩ :=
    hVillani.brenier_map g ν_mid hg0 hgi hgm hgsq hνmid_prob hνmid_sq
  have hπmid_eq : π_mid = ρ.map (fun x => (x, T x)) :=
    hT_uniq π_mid hπmid_prob hπmid_fst hπmid_snd hπmid_int (hπmid_cost.trans hw2_mid_eq.symm)
  -- Compute `∫ eucSqNorm (z.2 - T z.1) ∂π_mid = 0` to get `T₁ = T = T₂` `ρ`-a.e.
  let F : Vec n × Vec n → ℝ := fun z => eucSqNorm (z.2 - T z.1)
  have hF_meas : Measurable F :=
    measurable_eucSqNorm.comp (measurable_snd.sub (hT_meas.comp measurable_fst))
  have hF_int_π₁ : Integrable F π₁ := by
    refine (integrable_map_measure hF_meas.aestronglyMeasurable hm1.aemeasurable).2 ?_
    have h1 : Integrable (fun x => eucSqNorm (x - T₁ x)) ρ :=
      (law_int hg0 hgi _).1.2 hT₁_int
    have h2 : Integrable (fun x => eucSqNorm (x - T x)) ρ :=
      (law_int hg0 hgi _).1.2 hT_int
    refine ((h1.const_mul 2).add (h2.const_mul 2)).mono'
      (hF_meas.comp hm1).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖eucSqNorm (T₁ x - T x)‖ ≤ 2 * eucSqNorm (x - T₁ x) + 2 * eucSqNorm (x - T x)
    rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
    have heq : T₁ x - T x = (x - T x) - (x - T₁ x) := by abel
    rw [heq]
    linarith [eucSqNorm_sub_le (x - T x) (x - T₁ x)]
  have hF_int_π₂ : Integrable F π₂ := by
    refine (integrable_map_measure hF_meas.aestronglyMeasurable hm2.aemeasurable).2 ?_
    have h1 : Integrable (fun x => eucSqNorm (x - T₂ x)) ρ :=
      (law_int hg0 hgi _).1.2 hT₂_int
    have h2 : Integrable (fun x => eucSqNorm (x - T x)) ρ :=
      (law_int hg0 hgi _).1.2 hT_int
    refine ((h1.const_mul 2).add (h2.const_mul 2)).mono'
      (hF_meas.comp hm2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖eucSqNorm (T₂ x - T x)‖ ≤ 2 * eucSqNorm (x - T₂ x) + 2 * eucSqNorm (x - T x)
    rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
    have heq : T₂ x - T x = (x - T x) - (x - T₂ x) := by abel
    rw [heq]
    linarith [eucSqNorm_sub_le (x - T x) (x - T₂ x)]
  have hF_zero : (∫ z, F z ∂π_mid) = 0 := by
    have hT_pair : Measurable (fun x : Vec n => (x, T x)) := measurable_id.prodMk hT_meas
    rw [hπmid_eq, integral_map hT_pair.aemeasurable hF_meas.aestronglyMeasurable]
    simp [F, eucSqNorm]
  rw [integral_add_measure (hF_int_π₁.smul_measure hhalf_ne_top)
      (hF_int_π₂.smul_measure hhalf_ne_top),
    integral_smul_measure, integral_smul_measure] at hF_zero
  simp only [half, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul] at hF_zero
  have h1_nn : 0 ≤ ∫ z, F z ∂π₁ := integral_nonneg fun _ => eucSqNorm_nonneg _
  have h2_nn : 0 ≤ ∫ z, F z ∂π₂ := integral_nonneg fun _ => eucSqNorm_nonneg _
  have h1_zero : (∫ x, eucSqNorm (T₁ x - T x) ∂ρ) = 0 := by
    have := integral_map (μ := ρ) hm1.aemeasurable hF_meas.aestronglyMeasurable
    change (∫ z, F z ∂π₁) = ∫ x, eucSqNorm (T₁ x - T x) ∂ρ at this
    linarith
  have h2_zero : (∫ x, eucSqNorm (T₂ x - T x) ∂ρ) = 0 := by
    have := integral_map (μ := ρ) hm2.aemeasurable hF_meas.aestronglyMeasurable
    change (∫ z, F z ∂π₂) = ∫ x, eucSqNorm (T₂ x - T x) ∂ρ at this
    linarith
  have hae1 : ∀ᵐ x ∂ρ, T₁ x = T x := by
    have hi1 : Integrable (fun x => eucSqNorm (T₁ x - T x)) ρ :=
      (integrable_map_measure hF_meas.aestronglyMeasurable hm1.aemeasurable).1 hF_int_π₁
    have h0 := (integral_eq_zero_iff_of_nonneg (fun x => eucSqNorm_nonneg _) hi1).mp h1_zero
    refine h0.mono fun x hx => ?_
    change eucSqNorm (T₁ x - T x) = 0 at hx
    funext i
    have hsq0 : (T₁ x i - T x i) ^ 2 = 0 := by
      have hle : (T₁ x i - T x i) ^ 2 ≤ eucSqNorm (T₁ x - T x) :=
        Finset.single_le_sum (f := fun j => (T₁ x j - T x j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith [sq_nonneg (T₁ x i - T x i)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hae2 : ∀ᵐ x ∂ρ, T₂ x = T x := by
    have hi2 : Integrable (fun x => eucSqNorm (T₂ x - T x)) ρ :=
      (integrable_map_measure hF_meas.aestronglyMeasurable hm2.aemeasurable).1 hF_int_π₂
    have h0 := (integral_eq_zero_iff_of_nonneg (fun x => eucSqNorm_nonneg _) hi2).mp h2_zero
    refine h0.mono fun x hx => ?_
    change eucSqNorm (T₂ x - T x) = 0 at hx
    funext i
    have hsq0 : (T₂ x i - T x i) ^ 2 = 0 := by
      have hle : (T₂ x i - T x i) ^ 2 ≤ eucSqNorm (T₂ x - T x) :=
        Finset.single_le_sum (f := fun j => (T₂ x j - T x j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith [sq_nonneg (T₂ x i - T x i)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hae12 : T₂ =ᵐ[ρ] T₁ := by
    filter_upwards [hae2, hae1] with x h2 h1
    exact h2.trans h1.symm
  rw [← hT₂_map, ← hT₁_map]
  exact Measure.map_congr hae12

/-- Continuous curve of constrained minimizers `ν_z` on `[-2, 2]` together with its jointly
measurable Radon–Nikodym density `f z x = dν_z / dμ₀(x) ∈ [0, M z]`. -/
private theorem ss_constrained_min_curve
    (hW2Conv : VillaniW2Convergence)
    (hVillani : VillaniSectionInputs)
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    (v : Vec n) :
    let μ₀ := lawOfDensity (sliceDensity V p 0)
    let M : ℝ → ℝ := fun z => densitySup p ^ 2 / (p 0 * p z)
    ∃ (ν : ℝ → Measure (Vec n)) (f : ℝ → Vec n → ℝ),
      (∀ z ∈ Icc (-2 : ℝ) 2,
        IsProbabilityMeasure (ν z) ∧
        ν z ≤ ENNReal.ofReal (M z) • μ₀ ∧
        ∀ η : Measure (Vec n), IsProbabilityMeasure η → η ≤ ENNReal.ofReal (M z) • μ₀ →
          w2Sq (ss_rhoMeas V p v z) (ν z) ≤ w2Sq (ss_rhoMeas V p v z) η) ∧
      (∀ z ∈ Icc (-2 : ℝ) 2, ∀ φ : BoundedContinuousFunction (Vec n) ℝ,
        ContinuousWithinAt (fun w => ∫ x, φ x ∂(ν w)) (Icc (-2 : ℝ) 2) z) ∧
      (∀ z ∈ Icc (-2 : ℝ) 2,
        ContinuousWithinAt (fun w => ∫ x, eucSqNorm x ∂(ν w)) (Icc (-2 : ℝ) 2) z) ∧
      Measurable (Function.uncurry f) ∧
      ∀ z ∈ Icc (-2 : ℝ) 2,
        (∀ x, 0 ≤ f z x ∧ f z x ≤ M z) ∧
        ν z = μ₀.withDensity (fun x => ENNReal.ofReal (f z x)) := by
  intro μ₀ M
  obtain ⟨e0, hp_pos, p1, _, h1, _, _⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p :=
    hp_eq ▸ (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  obtain ⟨hH0, hH_le, -⟩ := scalar_deficit_identity hp_slc
  have hp_cont : Continuous p := continuous_iff_continuousAt.2 fun z => (h1 z).continuousAt
  obtain ⟨_, _, _, _, _, hμ₀_prob, hμ₀_sq⟩ := ss_slice_props hV (e0 0) (hp_pos 0)
  have hM_ge1 : ∀ z, 1 ≤ M z := fun z => by
    dsimp only [M]
    rw [one_le_div (mul_pos (hp_pos 0) (hp_pos z))]
    nlinarith [hH_le 0, hH_le z, hp_pos 0, hp_pos z]
  have hM_cont : Continuous M :=
    continuous_const.div (continuous_const.mul hp_cont) fun z => (mul_pos (hp_pos 0) (hp_pos z)).ne'
  have hex : ∀ z : ℝ, ∃! ν_z : Measure (Vec n),
      (IsProbabilityMeasure ν_z ∧ ν_z ≤ ENNReal.ofReal (M z) • μ₀) ∧
      ∀ η : Measure (Vec n), IsProbabilityMeasure η → η ≤ ENNReal.ofReal (M z) • μ₀ →
        w2Sq (ss_rhoMeas V p v z) ν_z ≤ w2Sq (ss_rhoMeas V p v z) η := fun z => by
    obtain ⟨h1, _, h3, h4, h5, _, _, _⟩ := ss_rho_props hV v (e0 z) (hp_pos z)
    exact ss_constrained_min_exists_unique hW2Conv hVillani (fun y => (h1 y).le) h3 h4 h5
      hμ₀_prob hμ₀_sq (hM_ge1 z)
  let ν : ℝ → Measure (Vec n) := fun z => (hex z).choose
  have hν_spec : ∀ z, (IsProbabilityMeasure (ν z) ∧ ν z ≤ ENNReal.ofReal (M z) • μ₀) ∧
      ∀ η : Measure (Vec n), IsProbabilityMeasure η → η ≤ ENNReal.ofReal (M z) • μ₀ →
        w2Sq (ss_rhoMeas V p v z) (ν z) ≤ w2Sq (ss_rhoMeas V p v z) η :=
    fun z => (hex z).choose_spec.1
  have hν_uniq : ∀ z η, (IsProbabilityMeasure η ∧ η ≤ ENNReal.ofReal (M z) • μ₀) →
      (∀ η', IsProbabilityMeasure η' → η' ≤ ENNReal.ofReal (M z) • μ₀ →
        w2Sq (ss_rhoMeas V p v z) η ≤ w2Sq (ss_rhoMeas V p v z) η') → η = ν z :=
    fun z η h1 h2 => (hex z).choose_spec.2 η ⟨h1, h2⟩
  -- Compact upper bound `M_max` on `[-2, 2]`
  obtain ⟨z_max, hz_max_mem, hz_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-2 : ℝ) ≤ 2)) hM_cont.continuousOn
  set M_max := M z_max
  have hMmax_ge1 : 1 ≤ M_max := hM_ge1 z_max
  -- Core sequential convergence: for any `z_seq ⊆ [-2, 2]` converging to `z ∈ [-2, 2]`,
  -- any subsequence has a further subsequence converging weakly & in 2nd moment to `ν z`
  have hsubseq : ∀ {z : ℝ} (_ : z ∈ Icc (-2 : ℝ) 2) (z_seq : ℕ → ℝ),
      (∀ m, z_seq m ∈ Icc (-2 : ℝ) 2) → Tendsto z_seq atTop (𝓝 z) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        (∀ φ : BoundedContinuousFunction (Vec n) ℝ,
          Tendsto (fun m => ∫ x, φ x ∂(ν (z_seq (sub m)))) atTop (𝓝 (∫ x, φ x ∂(ν z)))) ∧
        Tendsto (fun m => ∫ x, eucSqNorm x ∂(ν (z_seq (sub m)))) atTop
          (𝓝 (∫ x, eucSqNorm x ∂(ν z))) := by
    intro z hz z_seq hz_mem hz_lim
    have hle_max : ∀ m, ν (z_seq m) ≤ ENNReal.ofReal M_max • μ₀ := fun m => by
      refine (hν_spec (z_seq m)).1.2.trans (Measure.le_iff.2 fun s _ => ?_)
      simp only [Measure.smul_apply, smul_eq_mul]
      have hle : ENNReal.ofReal (M (z_seq m)) ≤ ENNReal.ofReal M_max :=
        ENNReal.ofReal_le_ofReal (hz_max (hz_mem m))
      gcongr
    obtain ⟨ν_lim, sub, hsub_mono, hνlim_prob, hνlim_le_max, hνlim_weak, hνlim_sq⟩ :=
      hVillani.prokhorov_dominated_compact μ₀ M_max (fun m => ν (z_seq m))
        hμ₀_prob hμ₀_sq hMmax_ge1 (fun m => ⟨(hν_spec (z_seq m)).1.1, hle_max m⟩)
    -- Show `ν_lim ≤ M z • μ₀` via `ss_le_smul_of_bcf_le`
    have hνlim_le : ν_lim ≤ ENNReal.ofReal (M z) • μ₀ := by
      refine ss_le_smul_of_bcf_le (by linarith [hM_ge1 z]) fun φ hφ_nn => ?_
      have hM_lim : Tendsto (fun m => M (z_seq (sub m))) atTop (𝓝 (M z)) :=
        (hM_cont.continuousAt.tendsto.comp hz_lim).comp hsub_mono.tendsto_atTop
      have hle_m : ∀ m, (∫ x, φ x ∂(ν (z_seq (sub m)))) ≤ M (z_seq (sub m)) * ∫ x, φ x ∂μ₀ := by
        intro m
        have h1 := (hν_spec (z_seq (sub m))).1.2
        have hφ_int_μ₀ : Integrable φ μ₀ := φ.integrable μ₀
        have hφ_int_ν : Integrable φ (ν (z_seq (sub m))) := ss_integrable_of_le_smul h1 hφ_int_μ₀
        have hl1 : (∫⁻ x, ENNReal.ofReal (φ x) ∂(ν (z_seq (sub m)))) ≤
            ∫⁻ x, ENNReal.ofReal (φ x) ∂(ENNReal.ofReal (M (z_seq (sub m))) • μ₀) :=
          lintegral_mono' h1 le_rfl
        rw [lintegral_smul_measure, smul_eq_mul,
          ← ofReal_integral_eq_lintegral_ofReal hφ_int_ν (ae_of_all _ hφ_nn),
          ← ofReal_integral_eq_lintegral_ofReal hφ_int_μ₀ (ae_of_all _ hφ_nn),
          ← ENNReal.ofReal_mul (by linarith [hM_ge1 (z_seq (sub m))])] at hl1
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith [hM_ge1 (z_seq (sub m))])
          (integral_nonneg hφ_nn))).mp hl1
      exact le_of_tendsto_of_tendsto (hνlim_weak φ) (hM_lim.mul_const _)
        (Eventually.of_forall hle_m)
    -- Show `w2Sq (ρ z) ν_lim ≤ w2Sq (ρ z) (ν z)` using competitor mixture `η_m`
    have hνlim_sq_int : Integrable (fun x => eucSqNorm x) ν_lim :=
      ss_integrable_of_le_smul hνlim_le hμ₀_sq
    have hνz_sq_int : Integrable (fun x => eucSqNorm x) (ν z) :=
      ss_integrable_of_le_smul (hν_spec z).1.2 hμ₀_sq
    have hw2_ν : Tendsto (fun m => w2Sq (ν (z_seq (sub m))) ν_lim) atTop (𝓝 0) :=
      hW2Conv (fun m => ν (z_seq (sub m))) ν_lim
        (fun m => ⟨(hν_spec _).1.1, ss_integrable_of_le_smul (hle_max (sub m)) hμ₀_sq⟩)
        hνlim_prob hνlim_sq_int hνlim_weak hνlim_sq
    have hw2_ρ : Tendsto (fun m => w2Sq (ss_rhoMeas V p v (z_seq (sub m))) (ss_rhoMeas V p v z))
        atTop (𝓝 0) :=
      (ss_rho_tendsto_w2 hW2Conv hV v e0 hp_pos hp_cont
        (fun m => hz_mem (sub m)) (hz_lim.comp hsub_mono.tendsto_atTop)).2.2
    -- Construct feasible competitors `η_m ≤ M (z_seq (sub m)) • μ₀` converging to `ν z` in `W_2`
    have hcomp : ∃ η : ℕ → Measure (Vec n),
        (∀ m, IsProbabilityMeasure (η m) ∧ η m ≤ ENNReal.ofReal (M (z_seq (sub m))) • μ₀) ∧
        Tendsto (fun m => w2Sq (η m) (ν z)) atTop (𝓝 0) := by
      by_cases hMz1 : M z = 1
      · have hνz_eq : ν z = μ₀ := by
          have hle1 : ν z ≤ μ₀ := by
            have := (hν_spec z).1.2; rwa [hMz1, ENNReal.ofReal_one, one_smul] at this
          haveI := (hν_spec z).1.1
          ext s hs
          have h1 := Measure.le_iff'.mp hle1 s
          have h2 := Measure.le_iff'.mp hle1 sᶜ
          have hu1 : ν z s + ν z sᶜ = 1 := by
            rw [← measure_union disjoint_compl_right hs.compl, union_compl_self, measure_univ]
          have hu2 : μ₀ s + μ₀ sᶜ = 1 := by
            rw [← measure_union disjoint_compl_right hs.compl, union_compl_self, measure_univ]
          have hne : ν z sᶜ ≠ ⊤ := measure_ne_top _ _
          have hne2 : μ₀ sᶜ ≠ ⊤ := measure_ne_top _ _
          have hle_back : μ₀ s ≤ ν z s := by
            have h1r : (ν z s).toReal ≤ (μ₀ s).toReal := ENNReal.toReal_mono (measure_ne_top _ _) h1
            have h2r : (ν z sᶜ).toReal ≤ (μ₀ sᶜ).toReal := ENNReal.toReal_mono hne2 h2
            have hu1r : (ν z s).toReal + (ν z sᶜ).toReal = 1 := by
              rw [← ENNReal.toReal_add (measure_ne_top _ _) hne, hu1, ENNReal.toReal_one]
            have hu2r : (μ₀ s).toReal + (μ₀ sᶜ).toReal = 1 := by
              rw [← ENNReal.toReal_add (measure_ne_top _ _) hne2, hu2, ENNReal.toReal_one]
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ s),
              ← ENNReal.ofReal_toReal (measure_ne_top (ν z) s)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          exact le_antisymm h1 hle_back
        refine ⟨fun _ => μ₀, fun m => ⟨hμ₀_prob, ?_⟩, ?_⟩
        · refine Measure.le_iff.2 fun s _ => ?_
          rw [Measure.smul_apply, smul_eq_mul]
          have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (M (z_seq (sub m))) := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hM_ge1 _)
          calc μ₀ s = 1 * μ₀ s := (one_mul _).symm
            _ ≤ ENNReal.ofReal (M (z_seq (sub m))) * μ₀ s := by gcongr
        · simp only [hνz_eq, w2Sq_self, tendsto_const_nhds]
      · have hMz_gt1 : 1 < M z := lt_of_le_of_ne (hM_ge1 z) (Ne.symm hMz1)
        let θ : ℕ → ℝ := fun m => min 1 ((M (z_seq (sub m)) - 1) / (M z - 1))
        have hθ_nn : ∀ m, 0 ≤ θ m := fun m =>
          le_min zero_le_one (div_nonneg (sub_nonneg.mpr (hM_ge1 _)) (by linarith))
        have hθ_le1 : ∀ m, θ m ≤ 1 := fun m => min_le_left _ _
        have hθ_lim : Tendsto θ atTop (𝓝 1) := by
          have hM_lim : Tendsto (fun m => M (z_seq (sub m))) atTop (𝓝 (M z)) :=
            (hM_cont.continuousAt.tendsto.comp hz_lim).comp hsub_mono.tendsto_atTop
          have hdiv : Tendsto (fun m => (M (z_seq (sub m)) - 1) / (M z - 1)) atTop (𝓝 1) := by
            simpa [div_self (sub_ne_zero.mpr hMz_gt1.ne')] using
              (hM_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const (M z - 1)
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).min hdiv
        let η : ℕ → Measure (Vec n) := fun m =>
          ENNReal.ofReal (θ m) • ν z + ENNReal.ofReal (1 - θ m) • μ₀
        have hη_prob : ∀ m, IsProbabilityMeasure (η m) := fun m => by
          haveI := (hν_spec z).1.1
          constructor
          simp only [η, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
          rw [← ENNReal.ofReal_add (hθ_nn m) (sub_nonneg.mpr (hθ_le1 m)), add_sub_cancel,
            ENNReal.ofReal_one]
        have hη_le : ∀ m, η m ≤ ENNReal.ofReal (M (z_seq (sub m))) • μ₀ := fun m => by
          refine Measure.le_iff.2 fun s _ => ?_
          simp only [η, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
          have h1 := Measure.le_iff'.mp (hν_spec z).1.2 s
          simp only [Measure.smul_apply, smul_eq_mul] at h1
          have hcoef : θ m * M z + (1 - θ m) ≤ M (z_seq (sub m)) := by
            have hle' : θ m ≤ (M (z_seq (sub m)) - 1) / (M z - 1) := min_le_right _ _
            have hmul := (le_div_iff₀ (by linarith : 0 < M z - 1)).mp hle'
            linarith
          calc ENNReal.ofReal (θ m) * ν z s + ENNReal.ofReal (1 - θ m) * μ₀ s
              ≤ ENNReal.ofReal (θ m) * (ENNReal.ofReal (M z) * μ₀ s) +
                  ENNReal.ofReal (1 - θ m) * μ₀ s := by gcongr
            _ = (ENNReal.ofReal (θ m) * ENNReal.ofReal (M z) + ENNReal.ofReal (1 - θ m)) * μ₀ s := by
                ring
            _ = ENNReal.ofReal (θ m * M z + (1 - θ m)) * μ₀ s := by
                rw [← ENNReal.ofReal_mul (hθ_nn m),
                  ← ENNReal.ofReal_add (mul_nonneg (hθ_nn m) (by linarith)) (sub_nonneg.mpr (hθ_le1 m))]
            _ ≤ ENNReal.ofReal (M (z_seq (sub m))) * μ₀ s := by gcongr
        have hη_w2 : Tendsto (fun m => w2Sq (η m) (ν z)) atTop (𝓝 0) := by
          refine hW2Conv η (ν z)
            (fun m => ⟨hη_prob m, ss_integrable_of_le_smul (hη_le m) hμ₀_sq⟩)
            (hν_spec z).1.1 hνz_sq_int ?_ ?_
          · intro φ
            have := (hν_spec z).1.1
            have heq : ∀ m, (∫ x, φ x ∂(η m)) = θ m * (∫ x, φ x ∂(ν z)) +
                (1 - θ m) * (∫ x, φ x ∂μ₀) := fun m => by
              rw [integral_add_measure ((φ.integrable (ν z)).smul_measure ENNReal.ofReal_ne_top)
                  ((φ.integrable μ₀).smul_measure ENNReal.ofReal_ne_top),
                integral_smul_measure, integral_smul_measure,
                ENNReal.toReal_ofReal (hθ_nn m), ENNReal.toReal_ofReal (sub_nonneg.mpr (hθ_le1 m)),
                smul_eq_mul, smul_eq_mul]
            simp_rw [heq]
            simpa using (hθ_lim.mul_const (∫ x, φ x ∂(ν z))).add
              (((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_lim).mul_const (∫ x, φ x ∂μ₀))
          · have heq : ∀ m, (∫ x, eucSqNorm x ∂(η m)) = θ m * (∫ x, eucSqNorm x ∂(ν z)) +
                (1 - θ m) * (∫ x, eucSqNorm x ∂μ₀) := fun m => by
              rw [integral_add_measure (hνz_sq_int.smul_measure ENNReal.ofReal_ne_top)
                  (hμ₀_sq.smul_measure ENNReal.ofReal_ne_top),
                integral_smul_measure, integral_smul_measure,
                ENNReal.toReal_ofReal (hθ_nn m), ENNReal.toReal_ofReal (sub_nonneg.mpr (hθ_le1 m)),
                smul_eq_mul, smul_eq_mul]
            simp_rw [heq]
            simpa using (hθ_lim.mul_const (∫ x, eucSqNorm x ∂(ν z))).add
              (((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_lim).mul_const (∫ x, eucSqNorm x ∂μ₀))
        exact ⟨η, fun m => ⟨hη_prob m, hη_le m⟩, hη_w2⟩
    obtain ⟨η, hη_feas, hη_w2⟩ := hcomp
    have hνlim_opt : w2Sq (ss_rhoMeas V p v z) ν_lim ≤ w2Sq (ss_rhoMeas V p v z) (ν z) := by
      have hsqrt_le : Real.sqrt (w2Sq (ss_rhoMeas V p v z) ν_lim) ≤
          Real.sqrt (w2Sq (ss_rhoMeas V p v z) (ν z)) := by
        have hlim : Tendsto (fun m =>
            2 * Real.sqrt (w2Sq (ss_rhoMeas V p v (z_seq (sub m))) (ss_rhoMeas V p v z)) +
            Real.sqrt (w2Sq (ss_rhoMeas V p v z) (ν z)) +
            Real.sqrt (w2Sq (η m) (ν z)) +
            Real.sqrt (w2Sq (ν (z_seq (sub m))) ν_lim)) atTop
            (𝓝 (Real.sqrt (w2Sq (ss_rhoMeas V p v z) (ν z)))) := by
          have l1 : Tendsto (fun m => Real.sqrt (w2Sq (ss_rhoMeas V p v (z_seq (sub m)))
              (ss_rhoMeas V p v z))) atTop (𝓝 0) := by
            simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hw2_ρ
          have l2 : Tendsto (fun m => Real.sqrt (w2Sq (η m) (ν z))) atTop (𝓝 0) := by
            simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hη_w2
          have l3 : Tendsto (fun m => Real.sqrt (w2Sq (ν (z_seq (sub m))) ν_lim)) atTop (𝓝 0) := by
            simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hw2_ν
          simpa using (((l1.const_mul 2).add tendsto_const_nhds).add l2).add l3
        refine ge_of_tendsto hlim (Eventually.of_forall fun m => ?_)
        have hρz_pr := ss_rho_props hV v (e0 z) (hp_pos z)
        have hρm_pr := ss_rho_props hV v (e0 (z_seq (sub m))) (hp_pos (z_seq (sub m)))
        haveI := hρz_pr.2.2.2.2.2.1
        haveI := hρm_pr.2.2.2.2.2.1
        haveI := (hν_spec (z_seq (sub m))).1.1
        haveI := (hν_spec z).1.1
        haveI := (hη_feas m).1
        have h1 := w2_triangle (ss_rhoMeas V p v z) (ss_rhoMeas V p v (z_seq (sub m))) ν_lim
          hρz_pr.2.2.2.2.2.2.1 hρm_pr.2.2.2.2.2.2.1 hνlim_sq_int
        have h2 := w2_triangle (ss_rhoMeas V p v (z_seq (sub m))) (ν (z_seq (sub m))) ν_lim
          hρm_pr.2.2.2.2.2.2.1 (ss_integrable_of_le_smul (hle_max (sub m)) hμ₀_sq) hνlim_sq_int
        have h3 : Real.sqrt (w2Sq (ss_rhoMeas V p v (z_seq (sub m))) (ν (z_seq (sub m)))) ≤
            Real.sqrt (w2Sq (ss_rhoMeas V p v (z_seq (sub m))) (η m)) :=
          Real.sqrt_le_sqrt ((hν_spec (z_seq (sub m))).2 (η m) (hη_feas m).1 (hη_feas m).2)
        have h4 := w2_triangle (ss_rhoMeas V p v (z_seq (sub m))) (ss_rhoMeas V p v z) (η m)
          hρm_pr.2.2.2.2.2.2.1 hρz_pr.2.2.2.2.2.2.1
          (ss_integrable_of_le_smul (hη_feas m).2 hμ₀_sq)
        have h5 := w2_triangle (ss_rhoMeas V p v z) (ν z) (η m)
          hρz_pr.2.2.2.2.2.2.1 hνz_sq_int (ss_integrable_of_le_smul (hη_feas m).2 hμ₀_sq)
        rw [w2_symm (ss_rhoMeas V p v z) (ss_rhoMeas V p v (z_seq (sub m)))] at h1
        rw [w2_symm (ν z) (η m)] at h5
        linarith
      have hnn1 : 0 ≤ Real.sqrt (w2Sq (ss_rhoMeas V p v z) ν_lim) := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ Real.sqrt (w2Sq (ss_rhoMeas V p v z) (ν z)) := Real.sqrt_nonneg _
      have hsq := sq_le_sq' (by linarith) hsqrt_le
      rwa [Real.sq_sqrt (w2Sq_nonneg _ _), Real.sq_sqrt (w2Sq_nonneg _ _)] at hsq
    have hνlim_eq : ν_lim = ν z :=
      hν_uniq z ν_lim ⟨hνlim_prob, hνlim_le⟩ fun η' hη'p hη'le =>
        hνlim_opt.trans ((hν_spec z).2 η' hη'p hη'le)
    rw [hνlim_eq] at hνlim_weak hνlim_sq
    exact ⟨sub, hsub_mono, hνlim_weak, hνlim_sq⟩
  -- Deduce `ContinuousWithinAt` from `hsubseq` by contradiction
  have hcont_of_subseq : ∀ {F : ℝ → ℝ} {z : ℝ}, z ∈ Icc (-2 : ℝ) 2 →
      (∀ z_seq : ℕ → ℝ, (∀ m, z_seq m ∈ Icc (-2 : ℝ) 2) → Tendsto z_seq atTop (𝓝 z) →
        ∃ sub : ℕ → ℕ, StrictMono sub ∧ Tendsto (fun m => F (z_seq (sub m))) atTop (𝓝 (F z))) →
      ContinuousWithinAt F (Icc (-2 : ℝ) 2) z := by
    intro F z hz hsub
    rw [Metric.continuousWithinAt_iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    have hex_seq : ∀ m : ℕ, ∃ w ∈ Icc (-2 : ℝ) 2,
        dist w z < 1 / ((m : ℝ) + 1) ∧ ε ≤ dist (F w) (F z) :=
      fun m => hbad (1 / ((m : ℝ) + 1)) (by positivity)
    choose z_seq hz_mem hz_dist hz_far using hex_seq
    have hz_lim : Tendsto z_seq atTop (𝓝 z) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun m => (hz_dist m).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨sub, _, hF_lim⟩ := hsub z_seq hz_mem hz_lim
    have hev := (Metric.tendsto_atTop.mp hF_lim ε hε)
    obtain ⟨N, hN⟩ := hev
    linarith [hN N le_rfl, hz_far (sub N)]
  have hweak_cont : ∀ z ∈ Icc (-2 : ℝ) 2, ∀ φ : BoundedContinuousFunction (Vec n) ℝ,
      ContinuousWithinAt (fun w => ∫ x, φ x ∂(ν w)) (Icc (-2 : ℝ) 2) z := fun z hz φ =>
    hcont_of_subseq hz fun z_seq hz_mem hz_lim => by
      obtain ⟨sub, hm, hw, _⟩ := hsubseq hz z_seq hz_mem hz_lim
      exact ⟨sub, hm, hw φ⟩
  have hsq_cont : ∀ z ∈ Icc (-2 : ℝ) 2,
      ContinuousWithinAt (fun w => ∫ x, eucSqNorm x ∂(ν w)) (Icc (-2 : ℝ) 2) z := fun z hz =>
    hcont_of_subseq hz fun z_seq hz_mem hz_lim => by
      obtain ⟨sub, hm, _, hs⟩ := hsubseq hz z_seq hz_mem hz_lim
      exact ⟨sub, hm, hs⟩
  obtain ⟨f, hf_meas, hf_spec⟩ := hVillani.dominated_density_disint μ₀ ν M hμ₀_prob
    (fun z _ => (hν_spec z).1) hweak_cont
  exact ⟨ν, f, fun z _ => ⟨(hν_spec z).1.1, (hν_spec z).1.2, (hν_spec z).2⟩,
    hweak_cont, hsq_cont, hf_meas, hf_spec⟩

/-- Midpoint halving inequality for the constrained minimizer on `[-2, 2]`:
`W_2²(ρ_z, ν_z) ≤ 4 M_z W_2²(ρ_{z/2}, μ₀)`. -/
private theorem ss_midpoint_halving
    (hVillani : VillaniSectionInputs)
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    (v : Vec n) {z : ℝ} {ν_z : Measure (Vec n)} {f_z : Vec n → ℝ}
    (hν_prob : IsProbabilityMeasure ν_z)
    (hν_min : ∀ η : Measure (Vec n), IsProbabilityMeasure η →
      η ≤ ENNReal.ofReal (densitySup p ^ 2 / (p 0 * p z)) • lawOfDensity (sliceDensity V p 0) →
      w2Sq (ss_rhoMeas V p v z) ν_z ≤ w2Sq (ss_rhoMeas V p v z) η)
    (hfz_meas : Measurable f_z)
    (hfz_bd : ∀ x, 0 ≤ f_z x ∧ f_z x ≤ densitySup p ^ 2 / (p 0 * p z))
    (hν_eq : ν_z = (lawOfDensity (sliceDensity V p 0)).withDensity
      (fun x => ENNReal.ofReal (f_z x))) :
    w2Sq (ss_rhoMeas V p v z) ν_z ≤
      4 * (densitySup p ^ 2 / (p 0 * p z)) *
        w2Sq (ss_rhoMeas V p v (z / 2)) (lawOfDensity (sliceDensity V p 0)) := by
  obtain ⟨e0, hp_pos, -⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p :=
    hp_eq ▸ (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  obtain ⟨hH0, hH_le, -⟩ := scalar_deficit_identity hp_slc
  set μ₀ := lawOfDensity (sliceDensity V p 0)
  set Mz : ℝ := densitySup p ^ 2 / (p 0 * p z)
  have hMz_pos : 0 < Mz := div_pos (sq_pos_of_pos hH0) (mul_pos (hp_pos 0) (hp_pos z))
  obtain ⟨h0_pos, h0_cont, h0_int, h0_mass, h0_sq, hμ₀_prob, hμ₀_sq⟩ :=
    ss_slice_props hV (e0 0) (hp_pos 0)
  obtain ⟨hz_pos, _, hz_int, hz_mass, hz_sq, hρz_prob, hρz_sq, _⟩ :=
    ss_rho_props hV v (e0 z) (hp_pos z)
  obtain ⟨hzh_pos, hzh_cont, hzh_int, hzh_mass, hzh_sq, hρzh_prob, hρzh_sq, _⟩ :=
    ss_rho_props hV v (e0 (z / 2)) (hp_pos (z / 2))
  -- Write `ν_z = lawOfDensity g₁` where `g₁ x = f_z x * sliceDensity V p 0 x`
  let g₁ : Vec n → ℝ := fun x => f_z x * sliceDensity V p 0 x
  have hg₁_nn : ∀ x, 0 ≤ g₁ x := fun x => mul_nonneg (hfz_bd x).1 (h0_pos x).le
  have hg₁_le : ∀ x, g₁ x ≤ Mz * sliceDensity V p 0 x := fun x =>
    mul_le_mul_of_nonneg_right (hfz_bd x).2 (h0_pos x).le
  have hg₁_int : Integrable g₁ volume :=
    (h0_int.const_mul Mz).mono' (hfz_meas.aestronglyMeasurable.mul h0_cont.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg₁_nn x)]; exact hg₁_le x)
  have hν_law : ν_z = lawOfDensity g₁ := by
    rw [hν_eq]
    unfold μ₀ lawOfDensity
    rw [← withDensity_mul volume (h0_cont.measurable.ennreal_ofReal) (hfz_meas.ennreal_ofReal)]
    refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
    change ENNReal.ofReal (sliceDensity V p 0 x) * ENNReal.ofReal (f_z x) = ENNReal.ofReal (g₁ x)
    dsimp only [g₁]
    rw [mul_comm (f_z x), ENNReal.ofReal_mul (h0_pos x).le]
  have hg₁_mass : (∫ x, g₁ x) = 1 := by
    have h1 : ν_z univ = 1 := measure_univ
    rw [hν_law, lawOfDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg₁_int (ae_of_all _ hg₁_nn),
      ← ENNReal.ofReal_one] at h1
    have hnn : 0 ≤ ∫ x, g₁ x := integral_nonneg hg₁_nn
    exact (ENNReal.ofReal_eq_ofReal_iff hnn zero_le_one).mp h1
  have hg₁_sq : Integrable (fun x => eucSqNorm x * g₁ x) volume :=
    (h0_sq.const_mul Mz).mono'
      (continuous_eucSqNorm.aestronglyMeasurable.mul
        (hfz_meas.aestronglyMeasurable.mul h0_cont.aestronglyMeasurable))
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (eucSqNorm_nonneg _) (hg₁_nn x))]
        calc eucSqNorm x * g₁ x ≤ eucSqNorm x * (Mz * sliceDensity V p 0 x) :=
              mul_le_mul_of_nonneg_left (hg₁_le x) (eucSqNorm_nonneg _)
          _ = Mz * (eucSqNorm x * sliceDensity V p 0 x) := by ring)
  -- Apply `mccann_interp` at `s = 1/2` to `(ss_rho V p v z, g₁)`
  obtain ⟨π, f_mid, hπ_prob, hπ1, hπ2, hπ_int, hπ_cost, hfmid_nn, hfmid_int, hfmid_mass,
      hfmid_map, hfmid_ae⟩ :=
    hVillani.mccann_interp (ss_rho V p v z) g₁ (1 / 2) (by norm_num) (by norm_num)
      (fun y => (hz_pos y).le) hz_int hz_mass hz_sq hg₁_nn hg₁_int hg₁_mass hg₁_sq
  rw [← hν_law] at hπ2 hπ_cost
  -- Pointwise domination of `f_mid` by `Mz * ss_rho V p v (z / 2)`
  let Φ : Vec n × Vec n → Vec n := fun q => (1 - (1 / 2 : ℝ)) • q.1 + (1 / 2 : ℝ) • q.2
  have hΦ_meas : Measurable Φ :=
    ((continuous_fst.const_smul (1 - (1 / 2 : ℝ))).add
      (continuous_snd.const_smul (1 / 2 : ℝ))).measurable
  have hpt : ∀ q : Vec n × Vec n,
      ss_rho V p v z q.1 ^ (1 - (1 / 2 : ℝ)) * g₁ q.2 ^ (1 / 2 : ℝ) ≤
        Mz * ss_rho V p v (z / 2) (Φ q) := by
    intro q
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12]
    have hg1_pow : g₁ q.2 ^ (1 / 2 : ℝ) ≤ (Mz * sliceDensity V p 0 q.2) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (hg₁_nn q.2) (hg₁_le q.2) (by norm_num)
    have hlc := hf.logConcave (Jn z (q.1 + z • v)) (Jn 0 q.2) (1 / 2) (by norm_num) (by norm_num)
    have hcombo : (1 - (1 / 2 : ℝ)) • Jn z (q.1 + z • v) + (1 / 2 : ℝ) • Jn 0 q.2 =
        Jn (z / 2) (Φ q + (z / 2) • v) := by
      unfold Jn Φ
      rw [joinVec_combo]
      congr 1
      · funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · funext _; ring
    rw [hcombo, h12] at hlc
    have hexp_bound : ss_rho V p v z q.1 ^ (1 / 2 : ℝ) *
        (Mz * sliceDensity V p 0 q.2) ^ (1 / 2 : ℝ) ≤ Mz * ss_rho V p v (z / 2) (Φ q) := by
      unfold ss_rho sliceDensity
      rw [Real.div_rpow (Real.exp_pos _).le (hp_pos z).le,
        Real.mul_rpow hMz_pos.le (div_nonneg (Real.exp_pos _).le (hp_pos 0).le),
        Real.div_rpow (Real.exp_pos _).le (hp_pos 0).le]
      have hcoef : Mz ^ (1 / 2 : ℝ) * (p (z / 2) / (p z ^ (1 / 2 : ℝ) * p 0 ^ (1 / 2 : ℝ))) ≤ Mz := by
        have hM_sq : (Mz ^ (1 / 2 : ℝ) / (p z ^ (1 / 2 : ℝ) * p 0 ^ (1 / 2 : ℝ))) =
            Mz / densitySup p := by
          have hpos_lhs : 0 < Mz ^ (1 / 2 : ℝ) / (p z ^ (1 / 2 : ℝ) * p 0 ^ (1 / 2 : ℝ)) :=
            div_pos (Real.rpow_pos_of_pos hMz_pos _)
              (mul_pos (Real.rpow_pos_of_pos (hp_pos z) _) (Real.rpow_pos_of_pos (hp_pos 0) _))
          have hsq : (Mz ^ (1 / 2 : ℝ) / (p z ^ (1 / 2 : ℝ) * p 0 ^ (1 / 2 : ℝ))) ^ 2 =
              (Mz / densitySup p) ^ 2 := by
            rw [div_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hMz_pos.le,
              ← Real.rpow_natCast, ← Real.rpow_mul (hp_pos z).le,
              ← Real.rpow_natCast, ← Real.rpow_mul (hp_pos 0).le]
            norm_num
            dsimp only [Mz]
            field_simp [hH0.ne', (hp_pos 0).ne', (hp_pos z).ne']
          have h1 := congrArg Real.sqrt hsq
          rwa [Real.sqrt_sq hpos_lhs.le, Real.sqrt_sq (div_nonneg hMz_pos.le hH0.le)] at h1
        calc Mz ^ (1 / 2 : ℝ) * (p (z / 2) / (p z ^ (1 / 2 : ℝ) * p 0 ^ (1 / 2 : ℝ)))
            = p (z / 2) * (Mz ^ (1 / 2 : ℝ) / (p z ^ (1 / 2 : ℝ) * p 0 ^ (1 / 2 : ℝ))) := by ring
          _ = p (z / 2) * (Mz / densitySup p) := by rw [hM_sq]
          _ = (p (z / 2) / densitySup p) * Mz := by ring
          _ ≤ 1 * Mz := mul_le_mul_of_nonneg_right ((div_le_one hH0).mpr (hH_le _)) hMz_pos.le
          _ = Mz := one_mul _
      have hden_pos : 0 < p z ^ (1 / 2 : ℝ) * p 0 ^ (1 / 2 : ℝ) :=
        mul_pos (Real.rpow_pos_of_pos (hp_pos z) _) (Real.rpow_pos_of_pos (hp_pos 0) _)
      have heq1 : Real.exp (-V (Jn z (q.1 + z • v))) ^ (1 / 2 : ℝ) / p z ^ (1 / 2 : ℝ) *
          (Mz ^ (1 / 2 : ℝ) * (Real.exp (-V (Jn 0 q.2)) ^ (1 / 2 : ℝ) / p 0 ^ (1 / 2 : ℝ))) =
          (Mz ^ (1 / 2 : ℝ) / (p z ^ (1 / 2 : ℝ) * p 0 ^ (1 / 2 : ℝ))) *
          (Real.exp (-V (Jn z (q.1 + z • v))) ^ (1 / 2 : ℝ) *
            Real.exp (-V (Jn 0 q.2)) ^ (1 / 2 : ℝ)) := by ring
      change Real.exp (-V (Jn z (q.1 + z • v))) ^ (1 / 2 : ℝ) / p z ^ (1 / 2 : ℝ) *
          (Mz ^ (1 / 2 : ℝ) * (Real.exp (-V (Jn 0 q.2)) ^ (1 / 2 : ℝ) / p 0 ^ (1 / 2 : ℝ))) ≤
          Mz * (Real.exp (-V (Jn (z / 2) (Φ q + (z / 2) • v))) / p (z / 2))
      rw [heq1]
      calc (Mz ^ (1 / 2 : ℝ) / (p z ^ (1 / 2 : ℝ) * p 0 ^ (1 / 2 : ℝ))) *
            (Real.exp (-V (Jn z (q.1 + z • v))) ^ (1 / 2 : ℝ) *
              Real.exp (-V (Jn 0 q.2)) ^ (1 / 2 : ℝ))
          ≤ (Mz ^ (1 / 2 : ℝ) / (p z ^ (1 / 2 : ℝ) * p 0 ^ (1 / 2 : ℝ))) *
              Real.exp (-V (Jn (z / 2) (Φ q + (z / 2) • v))) :=
            mul_le_mul_of_nonneg_left hlc (div_nonneg (Real.rpow_pos_of_pos hMz_pos _).le hden_pos.le)
        _ = (Mz ^ (1 / 2 : ℝ) * (p (z / 2) / (p z ^ (1 / 2 : ℝ) * p 0 ^ (1 / 2 : ℝ)))) *
              (Real.exp (-V (Jn (z / 2) (Φ q + (z / 2) • v))) / p (z / 2)) := by
            field_simp [(hp_pos (z / 2)).ne', hden_pos.ne']
        _ ≤ Mz * (Real.exp (-V (Jn (z / 2) (Φ q + (z / 2) • v))) / p (z / 2)) :=
            mul_le_mul_of_nonneg_right hcoef (div_nonneg (Real.exp_pos _).le (hp_pos (z / 2)).le)
    exact (mul_le_mul_of_nonneg_left hg1_pow
      (Real.rpow_nonneg (hz_pos q.1).le _)).trans hexp_bound
  have hfmid_le_ae : ∀ᵐ m ∂volume, f_mid m ≤ Mz * ss_rho V p v (z / 2) m :=
    ss_ae_density_le_of_map hΦ_meas hfmid_nn hfmid_int hzh_pos hzh_cont.measurable hMz_pos.le
      hfmid_map (hfmid_ae.mono fun q hq => hq.trans (hpt q))
  let ν_mid := lawOfDensity f_mid
  have hνmid_prob : IsProbabilityMeasure ν_mid :=
    isProbabilityMeasure_lawOfDensity hfmid_nn hfmid_int hfmid_mass
  have hνmid_le : ν_mid ≤ ENNReal.ofReal Mz • ss_rhoMeas V p v (z / 2) := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    unfold ν_mid ss_rhoMeas lawOfDensity
    rw [withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (ae_restrict_of_ae (hfmid_le_ae.mono fun m hm => ?_))
    rw [← ENNReal.ofReal_mul hMz_pos.le]
    exact ENNReal.ofReal_le_ofReal hm
  have hνmid_sq : Integrable (fun x => eucSqNorm x) ν_mid :=
    ss_integrable_of_le_smul hνmid_le hρzh_sq
  -- Step 1: `w2Sq ρ_z ν_mid ≤ (1/4) * w2Sq ρ_z ν_z`
  have hw1 : w2Sq (ss_rhoMeas V p v z) ν_mid ≤ (1 / 4) * w2Sq (ss_rhoMeas V p v z) ν_z := by
    let Ψ : Vec n × Vec n → Vec n × Vec n := fun q => (q.1, Φ q)
    have hΨ_meas : Measurable Ψ := measurable_fst.prodMk hΦ_meas
    have hΨ_prob : IsProbabilityMeasure (π.map Ψ) := isProbabilityMeasure_map_of_measurable π hΨ_meas
    have hm1 : (π.map Ψ).map Prod.fst = ss_rhoMeas V p v z := by
      rw [Measure.map_map measurable_fst hΨ_meas]; exact hπ1
    have hm2 : (π.map Ψ).map Prod.snd = ν_mid := by
      rw [Measure.map_map measurable_snd hΨ_meas]; exact hfmid_map
    have hcost_eq : ∀ q : Vec n × Vec n, eucSqNorm (q.1 - Φ q) = (1 / 4) * eucSqNorm (q.1 - q.2) := by
      intro q
      have hsub : q.1 - Φ q = (1 / 2 : ℝ) • (q.1 - q.2) := by
        funext i; simp only [Φ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsub, eucSqNorm_smul]; norm_num
    have hi : Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) (π.map Ψ) := by
      refine (integrable_map_measure measurable_cost.aestronglyMeasurable hΨ_meas.aemeasurable).2 ?_
      exact (hπ_int.const_mul (1 / 4)).congr (ae_of_all _ fun q => (hcost_eq q).symm)
    calc w2Sq (ss_rhoMeas V p v z) ν_mid
        ≤ ∫ w, eucSqNorm (w.1 - w.2) ∂(π.map Ψ) :=
          w2SqWith_le_of_coupling (fun _ _ => eucSqNorm_nonneg _) (π.map Ψ) hm1 hm2 hi
      _ = ∫ q, eucSqNorm (q.1 - Φ q) ∂π :=
          integral_map hΨ_meas.aemeasurable measurable_cost.aestronglyMeasurable
      _ = (1 / 4) * ∫ q, eucSqNorm (q.1 - q.2) ∂π := by
          simp_rw [hcost_eq]; rw [integral_const_mul]
      _ = (1 / 4) * w2Sq (ss_rhoMeas V p v z) ν_z := by rw [hπ_cost]; rfl
  -- Step 2: push `ν_mid` forward by Brenier map `T` from `ρ_{z/2}` to `μ₀`
  obtain ⟨T, hT_meas, hT_map, hT_int, hT_cost, _⟩ :=
    hVillani.brenier_map (ss_rho V p v (z / 2)) μ₀
      (fun y => (hzh_pos y).le) hzh_int hzh_mass hzh_sq hμ₀_prob hμ₀_sq
  let ν_cand := ν_mid.map T
  have hcand_prob : IsProbabilityMeasure ν_cand := isProbabilityMeasure_map_of_measurable ν_mid hT_meas
  have hcand_le : ν_cand ≤ ENNReal.ofReal Mz • μ₀ := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.map_apply hT_meas hs, Measure.smul_apply, smul_eq_mul]
    calc ν_mid (T ⁻¹' s)
        ≤ ENNReal.ofReal Mz * (ss_rhoMeas V p v (z / 2)) (T ⁻¹' s) := by
          simpa only [Measure.smul_apply, smul_eq_mul] using Measure.le_iff'.mp hνmid_le (T ⁻¹' s)
      _ = ENNReal.ofReal Mz * ((lawOfDensity (ss_rho V p v (z / 2))).map T s) := by
          rw [Measure.map_apply hT_meas hs]; rfl
      _ = ENNReal.ofReal Mz * μ₀ s := by rw [hT_map]
  have hcand_sq : Integrable (fun x => eucSqNorm x) ν_cand :=
    ss_integrable_of_le_smul hcand_le hμ₀_sq
  have hw2 : w2Sq ν_mid ν_cand ≤ Mz * w2Sq (ss_rhoMeas V p v (z / 2)) μ₀ := by
    let G : Vec n → Vec n × Vec n := fun x => (x, T x)
    have hG_meas : Measurable G := measurable_id.prodMk hT_meas
    have hG_prob : IsProbabilityMeasure (ν_mid.map G) :=
      isProbabilityMeasure_map_of_measurable ν_mid hG_meas
    have hm1 : (ν_mid.map G).map Prod.fst = ν_mid := by
      rw [Measure.map_map measurable_fst hG_meas]; exact Measure.map_id
    have hm2 : (ν_mid.map G).map Prod.snd = ν_cand := by
      rw [Measure.map_map measurable_snd hG_meas]; rfl
    have hT_int_ρ : Integrable (fun x => eucSqNorm (x - T x)) (ss_rhoMeas V p v (z / 2)) :=
      (law_int (fun y => (hzh_pos y).le) hzh_int (fun x => eucSqNorm (x - T x))).1.2 hT_int
    have hT_int_mid : Integrable (fun x => eucSqNorm (x - T x)) ν_mid :=
      ss_integrable_of_le_smul hνmid_le hT_int_ρ
    have hi : Integrable (fun w : Vec n × Vec n => eucSqNorm (w.1 - w.2)) (ν_mid.map G) :=
      (integrable_map_measure measurable_cost.aestronglyMeasurable hG_meas.aemeasurable).2 hT_int_mid
    have hle_int : (∫ x, eucSqNorm (x - T x) ∂ν_mid) ≤
        Mz * ∫ x, eucSqNorm (x - T x) ∂(ss_rhoMeas V p v (z / 2)) := by
      have hl : (∫⁻ x, ENNReal.ofReal (eucSqNorm (x - T x)) ∂ν_mid) ≤
          ∫⁻ x, ENNReal.ofReal (eucSqNorm (x - T x)) ∂(ENNReal.ofReal Mz • ss_rhoMeas V p v (z / 2)) :=
        lintegral_mono' hνmid_le le_rfl
      rw [lintegral_smul_measure, smul_eq_mul,
        ← ofReal_integral_eq_lintegral_ofReal hT_int_mid (ae_of_all _ fun _ => eucSqNorm_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hT_int_ρ (ae_of_all _ fun _ => eucSqNorm_nonneg _),
        ← ENNReal.ofReal_mul hMz_pos.le] at hl
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hMz_pos.le
        (integral_nonneg fun _ => eucSqNorm_nonneg _))).mp hl
    calc w2Sq ν_mid ν_cand
        ≤ ∫ w, eucSqNorm (w.1 - w.2) ∂(ν_mid.map G) :=
          w2SqWith_le_of_coupling (fun _ _ => eucSqNorm_nonneg _) (ν_mid.map G) hm1 hm2 hi
      _ = ∫ x, eucSqNorm (x - T x) ∂ν_mid :=
          integral_map hG_meas.aemeasurable measurable_cost.aestronglyMeasurable
      _ ≤ Mz * ∫ x, eucSqNorm (x - T x) ∂(ss_rhoMeas V p v (z / 2)) := hle_int
      _ = Mz * w2Sq (ss_rhoMeas V p v (z / 2)) μ₀ := by
          unfold ss_rhoMeas
          rw [(law_int (fun y => (hzh_pos y).le) hzh_int (fun x => eucSqNorm (x - T x))).2, hT_cost]
  -- Step 3: Triangle inequality + halving
  have hmin := hν_min ν_cand hcand_prob hcand_le
  have htri := w2_triangle (ss_rhoMeas V p v z) ν_mid ν_cand hρz_sq hνmid_sq hcand_sq
  have hs1 : Real.sqrt (w2Sq (ss_rhoMeas V p v z) ν_mid) ≤
      (1 / 2) * Real.sqrt (w2Sq (ss_rhoMeas V p v z) ν_z) := by
    calc Real.sqrt (w2Sq (ss_rhoMeas V p v z) ν_mid)
        ≤ Real.sqrt ((1 / 4) * w2Sq (ss_rhoMeas V p v z) ν_z) := Real.sqrt_le_sqrt hw1
      _ = Real.sqrt (1 / 4) * Real.sqrt (w2Sq (ss_rhoMeas V p v z) ν_z) :=
          Real.sqrt_mul (by norm_num) _
      _ = (1 / 2) * Real.sqrt (w2Sq (ss_rhoMeas V p v z) ν_z) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (w2Sq ν_mid ν_cand) ≤
      Real.sqrt (Mz * w2Sq (ss_rhoMeas V p v (z / 2)) μ₀) := Real.sqrt_le_sqrt hw2
  have hhalf : Real.sqrt (w2Sq (ss_rhoMeas V p v z) ν_z) ≤
      2 * Real.sqrt (Mz * w2Sq (ss_rhoMeas V p v (z / 2)) μ₀) := by
    have h0 : Real.sqrt (w2Sq (ss_rhoMeas V p v z) ν_z) ≤
        Real.sqrt (w2Sq (ss_rhoMeas V p v z) ν_cand) := Real.sqrt_le_sqrt hmin
    linarith
  have hnn1 : 0 ≤ Real.sqrt (w2Sq (ss_rhoMeas V p v z) ν_z) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ Real.sqrt (Mz * w2Sq (ss_rhoMeas V p v (z / 2)) μ₀) := Real.sqrt_nonneg _
  have hsq := sq_le_sq' (by linarith) hhalf
  rw [Real.sq_sqrt (w2Sq_nonneg _ _), mul_pow,
    Real.sq_sqrt (mul_nonneg hMz_pos.le (w2Sq_nonneg _ _))] at hsq
  linarith

/-! ### One-dimensional quantile map `S`, `L²` bound `eq:g`, and coupling `Law(Y, Z)` to `λ` -/

/-- For any bounded probability density `q` on `ℝ`, its CDF `F(z) = ∫_{-∞}^z q` pushes
`q dz` to `Uniform([0, 1])`, and `S(z) = √3 (2 F(z) - 1)` pushes `q dz` to `uniformIntervalMeasure`. -/
private theorem ss_cdf_pushforward_unif {q : ℝ → ℝ}
    (hq0 : ∀ z, 0 ≤ q z) (hqi : Integrable q volume) (hqm : (∫ z, q z) = 1)
    (hq_bdd : ∃ B : ℝ, 0 < B ∧ ∀ z, q z ≤ B) :
    let μ_q : Measure ℝ := volume.withDensity (fun z => ENNReal.ofReal (q z))
    let F : ℝ → ℝ := fun z => ∫ t in Iic z, q t
    let S : ℝ → ℝ := fun z => Real.sqrt 3 * (2 * F z - 1)
    IsProbabilityMeasure μ_q ∧
    Monotone F ∧ (∀ z, 0 ≤ F z ∧ F z ≤ 1) ∧ Continuous F ∧
    μ_q.map F = volume.restrict (Icc (0 : ℝ) 1) ∧
    μ_q.map S = uniformIntervalMeasure := by
  intro μ_q F S
  obtain ⟨B, hB_pos, hq_le⟩ := hq_bdd
  have hμ_prob : IsProbabilityMeasure μ_q := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ hq0), hqm, ENNReal.ofReal_one]
  have hF_mono : Monotone F := fun a b hab =>
    setIntegral_mono_set hqi.integrableOn (ae_of_all _ hq0)
      (Eventually.of_forall fun _ h => Iic_subset_Iic.mpr hab h)
  have hF_nn : ∀ z, 0 ≤ F z := fun z => setIntegral_nonneg measurableSet_Iic fun t _ => hq0 t
  have hF_le1 : ∀ z, F z ≤ 1 := fun z =>
    (setIntegral_le_integral hqi (ae_of_all _ hq0)).trans_eq hqm
  have hF_lip : ∀ a b : ℝ, a ≤ b → F b - F a ≤ B * (b - a) := fun a b hab => by
    have hsplit : F b - F a = ∫ t in Ioc a b, q t := by
      dsimp only [F]
      rw [← Iic_union_Ioc_eq_Iic hab,
        setIntegral_union (Set.disjoint_left.mpr fun t (h1 : t ∈ Iic a) (h2 : t ∈ Ioc a b) =>
          not_lt.mpr h1 h2.1) measurableSet_Ioc hqi.integrableOn hqi.integrableOn]
      ring
    rw [hsplit]
    calc ∫ t in Ioc a b, q t
        ≤ ∫ _ in Ioc a b, B :=
          setIntegral_mono_on hqi.integrableOn
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t _ => hq_le t
      _ = B * (b - a) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]; intro x ε hε
    refine ⟨ε / B, by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (hF_mono h))]
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hy
      have := (lt_div_iff₀ hB_pos).mp hy; linarith [hF_lip x y h]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hF_mono h))]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hy
      have := (lt_div_iff₀ hB_pos).mp hy; linarith [hF_lip y x h]
  have hF_top : Tendsto F atTop (𝓝 1) := by
    rw [← hqm]
    have hdom : Tendsto (fun z : ℝ => ∫ t : ℝ, (Iic z).indicator q t) atTop (𝓝 (∫ t : ℝ, q t)) := by
      refine tendsto_integral_filter_of_dominated_convergence q
        (Eventually.of_forall fun z => hqi.aestronglyMeasurable.indicator measurableSet_Iic)
        (Eventually.of_forall fun z => ae_of_all _ fun t => by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => hq0 _) _)]
          exact Set.indicator_le_self' (fun _ _ => hq0 _) t)
        hqi (ae_of_all _ fun t => tendsto_const_nhds.congr' (by
          filter_upwards [Ici_mem_atTop t] with z hz
          exact (Set.indicator_of_mem (show t ∈ Iic z from hz) q).symm))
    exact hdom.congr fun z => integral_indicator measurableSet_Iic
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have hdom : Tendsto (fun z : ℝ => ∫ t : ℝ, (Iic z).indicator q t) atBot (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence q
        (Eventually.of_forall fun z => hqi.aestronglyMeasurable.indicator measurableSet_Iic)
        (Eventually.of_forall fun z => ae_of_all _ fun t => by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => hq0 _) _)]
          exact Set.indicator_le_self' (fun _ _ => hq0 _) t)
        hqi (ae_of_all _ fun t => tendsto_const_nhds.congr' (by
          filter_upwards [Iio_mem_atBot t] with z hz
          exact (Set.indicator_of_notMem (not_le.mpr hz) q).symm))
    simp only [integral_zero] at hdom
    exact hdom.congr fun z => integral_indicator measurableSet_Iic
  have hμ_Iic : ∀ z : ℝ, μ_q (Iic z) = ENNReal.ofReal (F z) := fun z => by
    rw [withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hqi.integrableOn (ae_of_all _ hq0)]
  have hF_push : μ_q.map F = volume.restrict (Icc (0 : ℝ) 1) := by
    have : IsFiniteMeasure (μ_q.map F) :=
      ⟨by rw [Measure.map_apply hF_cont.measurable MeasurableSet.univ, preimage_univ, measure_univ]; exact ENNReal.one_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    refine Measure.ext_of_Iic (μ_q.map F) (volume.restrict (Icc (0 : ℝ) 1)) fun u => ?_
    rw [Measure.map_apply hF_cont.measurable measurableSet_Iic,
      Measure.restrict_apply measurableSet_Iic]
    by_cases hu0 : u < 0
    · have hpre : F ⁻¹' Iic u = ∅ := by
        ext z; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        linarith [hF_nn z]
      have hinter : Iic u ∩ Icc (0 : ℝ) 1 = ∅ := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
        intro h; linarith
      rw [hpre, hinter, measure_empty, measure_empty]
    · push Not at hu0
      by_cases hu1 : 1 ≤ u
      · have hpre : F ⁻¹' Iic u = univ := by
          ext z; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]; linarith [hF_le1 z]
        have hinter : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 1 := inter_eq_right.mpr fun t ht => ht.2.trans hu1
        rw [hpre, hinter, measure_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
      · push Not at hu1
        have hinter : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 u := by
          ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hu1.le⟩⟩
        rw [hinter, Real.volume_Icc, sub_zero]
        by_cases hu_zero : u = 0
        · subst hu_zero; rw [ENNReal.ofReal_zero]
          rcases Set.eq_empty_or_nonempty (F ⁻¹' Iic 0) with hempty | hne
          · rw [hempty, measure_empty]
          · have hbdd : BddAbove (F ⁻¹' Iic 0) := by
              have hlt1 := hF_top.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
              rw [eventually_atTop] at hlt1; rcases hlt1 with ⟨C, hC⟩
              exact ⟨C, fun z hz => le_of_not_gt fun hgt => by linarith [hC z hgt.le, mem_Iic.mp hz]⟩
            let z₀ := sSup (F ⁻¹' Iic 0)
            have hz0_eq : F z₀ = 0 :=
              le_antisymm ((isClosed_Iic.preimage hF_cont).csSup_mem hne hbdd) (hF_nn z₀)
            exact le_antisymm ((measure_mono fun z hz => le_csSup hbdd hz).trans
              (by rw [hμ_Iic z₀, hz0_eq, ENNReal.ofReal_zero])) bot_le
        · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
          have hne : (F ⁻¹' Iic u).Nonempty := by
            have hlt := hF_bot.eventually (Iio_mem_nhds hu_pos)
            rw [eventually_atBot] at hlt; rcases hlt with ⟨A, hA⟩
            exact ⟨A, (hA A le_rfl).le⟩
          have hbdd : BddAbove (F ⁻¹' Iic u) := by
            have hgt := hF_top.eventually (Ioi_mem_nhds hu1)
            rw [eventually_atTop] at hgt; rcases hgt with ⟨C, hC⟩
            exact ⟨C, fun z hz => le_of_not_gt fun hgt' => by linarith [hC z hgt'.le, mem_Iic.mp hz]⟩
          let z₀ := sSup (F ⁻¹' Iic u)
          have hz0_le : F z₀ ≤ u := (isClosed_Iic.preimage hF_cont).csSup_mem hne hbdd
          have hz0_ge : u ≤ F z₀ := by
            by_contra hlt; push Not at hlt
            have hopen := hF_cont.continuousAt.eventually (Iio_mem_nhds hlt)
            rw [Metric.eventually_nhds_iff] at hopen; rcases hopen with ⟨δ, hδ, hδ_lt⟩
            have hmem : z₀ + δ / 2 ∈ F ⁻¹' Iic u := by
              have hd : dist (z₀ + δ / 2) z₀ < δ := by
                rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
              exact (hδ_lt hd).le
            linarith [le_csSup hbdd hmem]
          have hz0_eq : F z₀ = u := le_antisymm hz0_le hz0_ge
          have hset_eq : F ⁻¹' Iic u = Iic z₀ := by
            ext z; exact ⟨fun hz => le_csSup hbdd hz, fun hz => (hF_mono hz).trans hz0_le⟩
          rw [hset_eq, hμ_Iic z₀, hz0_eq]
  -- Push `Uniform([0, 1])` by `u ↦ √3 (2 u - 1)` to get `uniformIntervalMeasure`
  have hS_push : μ_q.map S = uniformIntervalMeasure := by
    let L : ℝ → ℝ := fun u => Real.sqrt 3 * (2 * u - 1)
    have hL_meas : Measurable L := (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).measurable
    have hS_eq : S = L ∘ F := rfl
    rw [hS_eq, ← Measure.map_map hL_meas hF_cont.measurable, hF_push]
    have : IsFiniteMeasure ((volume.restrict (Icc (0 : ℝ) 1)).map L) :=
      ⟨by rw [Measure.map_apply hL_meas MeasurableSet.univ, preimage_univ,
            Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    refine Measure.ext_of_Iic _ _ fun t => ?_
    rw [Measure.map_apply hL_meas measurableSet_Iic, Measure.restrict_apply (hL_meas measurableSet_Iic),
      uniformIntervalMeasure, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal integrable_uniformIntervalDensity.integrableOn
        (ae_of_all _ uniformIntervalDensity_nonneg)]
    set R := Real.sqrt 3
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by norm_num)
    have hpre : L ⁻¹' Iic t = Iic ((t / R + 1) / 2) := by
      ext u; simp only [L, mem_preimage, mem_Iic]
      constructor
      · intro h
        have h1 : 2 * u - 1 ≤ t / R := (le_div_iff₀' hR_pos).mpr h
        linarith
      · intro h
        have h1 : 2 * u - 1 ≤ t / R := by linarith
        exact (le_div_iff₀' hR_pos).mp h1
    rw [hpre]
    by_cases ht1 : t < -R
    · have hinter : Iic ((t / R + 1) / 2) ∩ Icc (0 : ℝ) 1 = ∅ := by
        ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
        have : t / R < -1 := (div_lt_iff₀ hR_pos).mpr (by linarith)
        intro h; linarith
      have hint0 : (∫ x in Iic t, uniformIntervalDensity x) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
        unfold uniformIntervalDensity
        have habs : R < |x| := by
          have : x < -R := lt_of_le_of_lt hx ht1
          rw [abs_of_neg (by linarith [hR_pos])]; linarith
        exact if_neg (not_le.mpr habs)
      rw [hinter, measure_empty, hint0, ENNReal.ofReal_zero]
    · push Not at ht1
      by_cases ht2 : R ≤ t
      · have hinter : Iic ((t / R + 1) / 2) ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
          refine inter_eq_right.mpr fun u hu => ?_
          have : 1 ≤ t / R := (one_le_div hR_pos).mpr ht2
          show u ≤ (t / R + 1) / 2
          linarith [hu.2, this]
        have hint1 : (∫ x in Iic t, uniformIntervalDensity x) = 1 := by
          rw [← integral_uniformIntervalDensity]
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
          have hx' : t < x := not_le.mp hx
          unfold uniformIntervalDensity
          have habs : R < |x| := by
            rw [abs_of_pos (by linarith [hR_pos, hx', ht2])]; linarith [hx', ht2]
          exact if_neg (not_le.mpr habs)
        rw [hinter, Real.volume_Icc, sub_zero, hint1, ENNReal.ofReal_one]
      · push Not at ht2
        have hlo : 0 ≤ (t / R + 1) / 2 := by
          have : -1 ≤ t / R := (le_div_iff₀ hR_pos).mpr (by linarith)
          linarith
        have hhi : (t / R + 1) / 2 ≤ 1 := by
          have : t / R ≤ 1 := (div_le_one hR_pos).mpr ht2.le
          linarith
        have hinter : Iic ((t / R + 1) / 2) ∩ Icc (0 : ℝ) 1 = Icc 0 ((t / R + 1) / 2) := by
          ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hhi⟩⟩
        have hint_val : (∫ x in Iic t, uniformIntervalDensity x) = (t / R + 1) / 2 := by
          have hdisj : Disjoint (Iio (-R)) (Icc (-R) t) :=
            Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h2.1 h1
          have hunion : Iio (-R) ∪ Icc (-R) t = Iic t := by
            ext x; simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]
            constructor
            · rintro (h | ⟨_, h⟩); linarith; exact h
            · intro h; by_cases h' : x < -R; exact Or.inl h'; exact Or.inr ⟨not_lt.mp h', h⟩
          have hzero : (∫ x in Iio (-R), uniformIntervalDensity x) = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
            unfold uniformIntervalDensity
            have hx' : x < -R := hx
            have habs : R < |x| := by rw [abs_of_neg (by linarith [hR_pos])]; linarith
            exact if_neg (not_le.mpr habs)
          have heq : (∫ x in Iic t, uniformIntervalDensity x) =
              ∫ x in Icc (-R) t, uniformIntervalDensity x := by
            rw [← hunion, setIntegral_union hdisj measurableSet_Icc
              integrable_uniformIntervalDensity.integrableOn
              integrable_uniformIntervalDensity.integrableOn, hzero, zero_add]
          rw [heq]
          have hconst : (∫ x in Icc (-R) t, uniformIntervalDensity x) =
              ∫ _ in Icc (-R) t, (1 / (2 * R)) := by
            refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
            unfold uniformIntervalDensity
            have habs : |x| ≤ R := abs_le.mpr ⟨hx.1, hx.2.trans ht2.le⟩
            exact if_pos habs
          rw [hconst, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
          field_simp [hR_pos.ne']; ring
        rw [hinter, Real.volume_Icc, sub_zero, hint_val]
  exact ⟨hμ_prob, hF_mono, fun z => ⟨hF_nn z, hF_le1 z⟩, hF_cont, hF_push, hS_push⟩

/-- Quantile transport squared cost for the explicit 1D map `S(z) = √3 (2 F(z) - 1)`:
`∫ (z - S z)² p z dz ≤ 4 scalarDeficit p`. -/
private theorem ss_quantile_cost_bound {p : ℝ → ℝ} (hp : ScalarLogConcave p) :
    let F : ℝ → ℝ := fun z => ∫ t in Iic z, p t
    let S : ℝ → ℝ := fun z => Real.sqrt 3 * (2 * F z - 1)
    Integrable (fun z => (z - S z) ^ 2 * p z) volume ∧
    (∫ z, (z - S z) ^ 2 * p z) ≤ 4 * scalarDeficit p := by
  intro F S
  obtain ⟨hH_pos, hH_le, ha_le, _, hdef_nn, _⟩ := scalar_deficit_identity hp
  set H := densitySup p
  set a := 1 / (2 * H)
  have ha_pos : 0 < a := by positivity
  have h2aH : 2 * a * H = 1 := by dsimp only [a]; field_simp [hH_pos.ne']
  let μ : Measure ℝ := volume.withDensity (fun z => ENNReal.ofReal (p z))
  let V : ℝ → ℝ := fun z => a * (2 * F z - 1)
  obtain ⟨hμ_prob, hF_mono, hF_bd, hF_cont, hF_push, _⟩ :=
    ss_cdf_pushforward_unif hp.nonneg hp.integrable hp.mass ⟨H, hH_pos, hH_le⟩
  have hV_cont : Continuous V := continuous_const.mul ((continuous_const.mul hF_cont).sub continuous_const)
  have hS_cont : Continuous S := continuous_const.mul ((continuous_const.mul hF_cont).sub continuous_const)
  have hV_mono : Monotone V := fun x y hxy => by dsimp only [V]; nlinarith [hF_mono hxy]
  have hSubV_mono : Monotone (fun z => z - V z) := fun x y hxy => by
    have hFy : F y - F x ≤ H * (y - x) := by
      have hs : F y - F x = ∫ t in Ioc x y, p t := by
        dsimp only [F]
        rw [← Iic_union_Ioc_eq_Iic hxy,
          setIntegral_union (Set.disjoint_left.mpr fun t (h1 : t ∈ Iic x) (h2 : t ∈ Ioc x y) =>
            not_lt.mpr h1 h2.1) measurableSet_Ioc hp.integrable.integrableOn hp.integrable.integrableOn]
        ring
      rw [hs]
      calc ∫ t in Ioc x y, p t ≤ ∫ _ in Ioc x y, H :=
            setIntegral_mono_on hp.integrable.integrableOn
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t _ => hH_le t
        _ = H * (y - x) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), mul_comm]
    have : V y - V x = 2 * a * (F y - F x) := by dsimp only [V]; ring
    nlinarith
  have hV_mean : (∫ z, V z ∂μ) = 0 := by
    change (∫ z, a * (2 * F z - 1) ∂μ) = 0
    rw [← integral_map (f := fun u : ℝ => a * (2 * u - 1)) hF_cont.measurable.aemeasurable
      (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).aestronglyMeasurable,
      hF_push, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => a * (u ^ 2 - u)) (a * (2 * u - 1)) u :=
      fun u _ => by convert ((hasDerivAt_pow 2 u).sub (hasDerivAt_id' u)).const_mul a using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).intervalIntegrable _ _)]
    norm_num
  have hV_sq : (∫ z, (V z) ^ 2 ∂μ) = a ^ 2 / 3 := by
    change (∫ z, (a * (2 * F z - 1)) ^ 2 ∂μ) = a ^ 2 / 3
    rw [← integral_map (f := fun u : ℝ => (a * (2 * u - 1)) ^ 2) hF_cont.measurable.aemeasurable
      ((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).pow 2).aestronglyMeasurable,
      hF_push, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => a ^ 2 * (2 * u - 1) ^ 3 / 6) ((a * (2 * u - 1)) ^ 2) u := fun u _ => by
      have h1 : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 u := by
        simpa using ((hasDerivAt_id' u).const_mul 2).sub_const 1
      convert ((h1.pow 3).const_mul (a ^ 2)).div_const 6 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).pow 2).intervalIntegrable _ _)]
    ring
  have hmeas_p : AEMeasurable (fun z => ENNReal.ofReal (p z)) volume :=
    hp.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hz2_vol : Integrable (fun z : ℝ => z ^ 2 * p z) volume := by
    by_contra hni
    have := integral_undef hni
    linarith [hp.var_one]
  have hz1_vol : Integrable (fun z : ℝ => z * p z) volume := by
    refine (hz2_vol.add hp.integrable).mono'
      (continuous_id.aestronglyMeasurable.mul hp.integrable.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg z)]
    have hle : |z| ≤ z ^ 2 + 1 := by nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
    calc |z| * p z ≤ (z ^ 2 + 1) * p z := mul_le_mul_of_nonneg_right hle (hp.nonneg z)
      _ = z ^ 2 * p z + p z := by ring
  have hμ_int : ∀ (G : ℝ → ℝ),
      (Integrable G μ ↔ Integrable (fun z => G z * p z) volume) ∧
      (∫ z, G z ∂μ) = ∫ z, G z * p z := fun G => by
    have e : ∀ z, (ENNReal.ofReal (p z)).toReal • G z = G z * p z := fun z => by
      rw [ENNReal.toReal_ofReal (hp.nonneg z), smul_eq_mul, mul_comm]
    constructor
    · rw [integrable_withDensity_iff_integrable_smul₀' hmeas_p (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [e]
    · rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas_p (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [e]
  have hz_int_μ : Integrable (fun z : ℝ => z) μ := (hμ_int id).1.2 hz1_vol
  have hz2_int_μ : Integrable (fun z : ℝ => z ^ 2) μ := (hμ_int (fun z => z ^ 2)).1.2 hz2_vol
  have hz2_mean_μ : (∫ z : ℝ, z ^ 2 ∂μ) = 1 := ((hμ_int (fun z => z ^ 2)).2).trans hp.var_one
  have hV_bd : ∀ z, |V z| ≤ a := fun z => by
    dsimp only [V]; rw [abs_mul, abs_of_pos ha_pos]
    have : |2 * F z - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hF_bd z).1], by linarith [(hF_bd z).2]⟩
    nlinarith
  have hS_bd : ∀ z, |S z| ≤ Real.sqrt 3 := fun z => by
    dsimp only [S]; rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    have : |2 * F z - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hF_bd z).1], by linarith [(hF_bd z).2]⟩
    nlinarith [Real.sqrt_nonneg 3]
  have hV_int_μ : Integrable V μ :=
    (integrable_const a).mono' hV_cont.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hV_bd z)
  have hV2_int_μ : Integrable (fun z => (V z) ^ 2) μ :=
    (integrable_const (a ^ 2)).mono' (hV_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (V z)]
      exact sq_le_sq' (by linarith [abs_nonneg (V z), hV_bd z]) (hV_bd z))
  have hVz_int_μ : Integrable (fun z => V z * z) μ :=
    (hz_int_μ.abs.const_mul a).mono' (hV_cont.mul continuous_id).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hV_bd z) (abs_nonneg z))
  have hS2_int_μ : Integrable (fun z => (S z) ^ 2) μ :=
    (integrable_const (3 : ℝ)).mono' (hS_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (S z)]
      have := sq_le_sq' (by linarith [abs_nonneg (S z), hS_bd z]) (hS_bd z)
      rwa [Real.sq_sqrt (by norm_num)] at this)
  have hzS_int_μ : Integrable (fun z => (z - S z) ^ 2) μ := by
    refine ((hz2_int_μ.const_mul 2).add (hS2_int_μ.const_mul 2)).mono'
      ((continuous_id.sub hS_cont).pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (z - S z) ^ 2 ≤ 2 * z ^ 2 + 2 * (S z) ^ 2
    nlinarith [sq_nonneg (z + S z)]
  have hcheb : 0 ≤ ∫ z, V z * (z - V z) ∂μ := by
    let g₁ : ℝ → ℝ := V
    let g₂ : ℝ → ℝ := fun z => z - V z
    have hnn_int : 0 ≤ ∫ q : ℝ × ℝ, (g₁ q.1 - g₁ q.2) * (g₂ q.1 - g₂ q.2) ∂(μ.prod μ) :=
      integral_nonneg fun q => by
        rcases le_total q.1 q.2 with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hV_mono h)) (sub_nonpos.mpr (hSubV_mono h))
        · exact mul_nonneg (sub_nonneg.mpr (hV_mono h)) (sub_nonneg.mpr (hSubV_mono h))
    have h1 : Integrable (fun q : ℝ × ℝ => g₁ q.1 * g₂ q.1) (μ.prod μ) :=
      ((hVz_int_μ.sub hV2_int_μ).congr (ae_of_all _ fun z =>
        (by dsimp only [g₁, g₂, Pi.sub_apply]; ring : V z * z - V z ^ 2 = g₁ z * g₂ z))).comp_fst μ
    have h2 : Integrable (fun q : ℝ × ℝ => g₁ q.2 * g₂ q.2) (μ.prod μ) :=
      ((hVz_int_μ.sub hV2_int_μ).congr (ae_of_all _ fun z =>
        (by dsimp only [g₁, g₂, Pi.sub_apply]; ring : V z * z - V z ^ 2 = g₁ z * g₂ z))).comp_snd μ
    have h3 : Integrable (fun q : ℝ × ℝ => g₁ q.1 * g₂ q.2) (μ.prod μ) :=
      hV_int_μ.mul_prod (hz_int_μ.sub hV_int_μ)
    have h4 : Integrable (fun q : ℝ × ℝ => g₁ q.2 * g₂ q.1) (μ.prod μ) :=
      ((hz_int_μ.sub hV_int_μ).mul_prod hV_int_μ).congr (ae_of_all _ fun q => mul_comm _ _)
    have hexp : (∫ q : ℝ × ℝ, (g₁ q.1 - g₁ q.2) * (g₂ q.1 - g₂ q.2) ∂(μ.prod μ)) =
        2 * ∫ z, g₁ z * g₂ z ∂μ := by
      have hrew : (fun q : ℝ × ℝ => (g₁ q.1 - g₁ q.2) * (g₂ q.1 - g₂ q.2)) =
          fun q => ((g₁ q.1 * g₂ q.1 - g₁ q.1 * g₂ q.2) - g₁ q.2 * g₂ q.1) + g₁ q.2 * g₂ q.2 := by
        ext q; ring
      have h13 : Integrable (fun q : ℝ × ℝ => g₁ q.1 * g₂ q.1 - g₁ q.1 * g₂ q.2) (μ.prod μ) :=
        h1.sub h3
      have h134 : Integrable (fun q : ℝ × ℝ =>
          (g₁ q.1 * g₂ q.1 - g₁ q.1 * g₂ q.2) - g₁ q.2 * g₂ q.1) (μ.prod μ) := h13.sub h4
      rw [hrew, integral_add h134 h2, integral_sub h13 h4, integral_sub h1 h3]
      have hi1 : (∫ q : ℝ × ℝ, g₁ q.1 * g₂ q.1 ∂(μ.prod μ)) = ∫ z, g₁ z * g₂ z ∂μ := by
        rw [integral_prod _ h1]; simp [integral_const]
      have hi2 : (∫ q : ℝ × ℝ, g₁ q.2 * g₂ q.2 ∂(μ.prod μ)) = ∫ z, g₁ z * g₂ z ∂μ := by
        rw [integral_prod_symm _ h2]; simp [integral_const]
      have hi3 : (∫ q : ℝ × ℝ, g₁ q.1 * g₂ q.2 ∂(μ.prod μ)) = 0 := by
        rw [integral_prod_mul, hV_mean, zero_mul]
      have hi4 : (∫ q : ℝ × ℝ, g₁ q.2 * g₂ q.1 ∂(μ.prod μ)) = 0 := by
        have heq : (∫ q : ℝ × ℝ, g₁ q.2 * g₂ q.1 ∂(μ.prod μ)) =
            ∫ q : ℝ × ℝ, g₂ q.1 * g₁ q.2 ∂(μ.prod μ) :=
          integral_congr_ae (ae_of_all _ fun q => mul_comm _ _)
        rw [heq, integral_prod_mul, hV_mean, mul_zero]
      rw [hi1, hi2, hi3, hi4]; ring
    linarith
  have hdef_eq : scalarDeficit p = 1 - a ^ 2 / 3 := by
    unfold scalarDeficit; dsimp only [a, H]; field_simp [hH_pos.ne']; ring
  have hZV_le : (∫ z, (z - V z) ^ 2 ∂μ) ≤ scalarDeficit p := by
    have hrew : (fun z => (z - V z) ^ 2) = fun z => (z ^ 2 - 2 * (V z * (z - V z))) - (V z) ^ 2 := by
      ext z; ring
    have hVzV : Integrable (fun z => V z * (z - V z)) μ :=
      (hVz_int_μ.sub hV2_int_μ).congr (ae_of_all _ fun z => by dsimp only [Pi.sub_apply]; ring)
    have hsub1 : Integrable (fun z => z ^ 2 - 2 * (V z * (z - V z))) μ :=
      hz2_int_μ.sub (hVzV.const_mul 2)
    rw [hrew, integral_sub hsub1 hV2_int_μ, integral_sub hz2_int_μ (hVzV.const_mul 2),
      integral_const_mul, hz2_mean_μ, hV_sq, hdef_eq]
    linarith
  have hVS_le : (∫ z, (V z - S z) ^ 2 ∂μ) ≤ scalarDeficit p := by
    have hrew : (fun z => (V z - S z) ^ 2) = fun z => ((Real.sqrt 3 - a) / a) ^ 2 * (V z) ^ 2 := by
      ext z; dsimp only [V, S]; field_simp [ha_pos.ne']; ring
    rw [hrew, integral_const_mul, hV_sq]
    have hcalc : ((Real.sqrt 3 - a) / a) ^ 2 * (a ^ 2 / 3) = (Real.sqrt 3 - a) ^ 2 / 3 := by
      field_simp [ha_pos.ne']
    rw [hcalc]
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hdiff : Real.sqrt 3 - a ≤ Real.sqrt 3 * scalarDeficit p := by
      have hprod : (Real.sqrt 3 - a) * (Real.sqrt 3 + a) = 3 * scalarDeficit p := by
        rw [hdef_eq]; nlinarith
      have hle : (Real.sqrt 3 - a) * Real.sqrt 3 ≤ (Real.sqrt 3 - a) * (Real.sqrt 3 + a) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ha_le)
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    have hsq := mul_self_le_mul_self (sub_nonneg.mpr ha_le) hdiff
    have hd_le1 : scalarDeficit p ≤ 1 := by rw [hdef_eq]; nlinarith [sq_nonneg a]
    nlinarith
  have hZV_int : Integrable (fun z => (z - V z) ^ 2) μ := by
    have hrew : (fun z => (z - V z) ^ 2) = fun z => (z ^ 2 - 2 * (V z * (z - V z))) - (V z) ^ 2 := by
      ext z; ring
    have hVzV : Integrable (fun z => V z * (z - V z)) μ :=
      (hVz_int_μ.sub hV2_int_μ).congr (ae_of_all _ fun z => by dsimp only [Pi.sub_apply]; ring)
    rw [hrew]; exact (hz2_int_μ.sub (hVzV.const_mul 2)).sub hV2_int_μ
  have hVS_int : Integrable (fun z => (V z - S z) ^ 2) μ := by
    have hrew : (fun z => (V z - S z) ^ 2) = fun z => ((Real.sqrt 3 - a) / a) ^ 2 * (V z) ^ 2 := by
      ext z; dsimp only [V, S]; field_simp [ha_pos.ne']; ring
    rw [hrew]; exact hV2_int_μ.const_mul _
  refine ⟨(hμ_int (fun z => (z - S z) ^ 2)).1.1 hzS_int_μ, ?_⟩
  rw [← (hμ_int (fun z => (z - S z) ^ 2)).2]
  have hpt : ∀ z, (z - S z) ^ 2 ≤ 2 * (z - V z) ^ 2 + 2 * (V z - S z) ^ 2 := fun z => by
    nlinarith [sq_nonneg ((z - V z) - (V z - S z))]
  calc ∫ z, (z - S z) ^ 2 ∂μ
      ≤ ∫ z, (2 * (z - V z) ^ 2 + 2 * (V z - S z) ^ 2) ∂μ :=
        integral_mono hzS_int_μ ((hZV_int.const_mul 2).add (hVS_int.const_mul 2)) hpt
    _ = 2 * (∫ z, (z - V z) ^ 2 ∂μ) + 2 * (∫ z, (V z - S z) ^ 2 ∂μ) := by
        rw [integral_add (hZV_int.const_mul 2) (hVS_int.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 4 * scalarDeficit p := by linarith

/-- **Section 5, eq. (5.2) (`eq:g`):** Uniform `L²(μ₀)` bound on
`G_J(x) = ∫_J p(z) (f_ext z x - 1) dz` for any measurable set `J ⊆ ℝ`. -/
private theorem ss_G_l2_bound
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    {f : ℝ → Vec n → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_spec : ∀ z ∈ Icc (-2 : ℝ) 2,
      (∀ x, 0 ≤ f z x ∧ f z x ≤ densitySup p ^ 2 / (p 0 * p z)) ∧
      (∫ x, f z x ∂(lawOfDensity (sliceDensity V p 0))) = 1)
    {C₅ : ℝ}
    (htwo : (∫ z : ℝ, ∫ y : ℝ,
      p z * p y * (min (densitySup p ^ 2 / (p 0 * p z)) (densitySup p ^ 2 / (p 0 * p y)) - 1)) ≤
      C₅ * scalarDeficit p)
    (J : Set ℝ) (hJ : MeasurableSet J) :
    let μ₀ := lawOfDensity (sliceDensity V p 0)
    let f_ext : ℝ → Vec n → ℝ := fun z x => if z ∈ Icc (-2 : ℝ) 2 then f z x else 1
    let G : Vec n → ℝ := fun x => ∫ z in J, p z * (f_ext z x - 1)
    (∀ x, G x = ∫ z in (J ∩ Icc (-2 : ℝ) 2), p z * (f z x - 1)) ∧
    Measurable G ∧
    (∀ x, |G x| ≤ 4 * (densitySup p ^ 2 / p 0 + densitySup p)) ∧
    (∫ x, G x ∂μ₀) = 0 ∧
    (∫ x, (G x) ^ 2 ∂μ₀) ≤ C₅ * scalarDeficit p := by
  intro μ₀ f_ext G
  obtain ⟨e0, hp_pos, p1, _, h1, _, _⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p :=
    hp_eq ▸ (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  obtain ⟨hH0, hH_le, -⟩ := scalar_deficit_identity hp_slc
  have hp_cont : Continuous p := continuous_iff_continuousAt.2 fun z => (h1 z).continuousAt
  obtain ⟨_, _, _, _, _, hμ₀_prob, _⟩ := ss_slice_props hV (e0 0) (hp_pos 0)
  set H := densitySup p
  set M : ℝ → ℝ := fun z => H ^ 2 / (p 0 * p z)
  set C_M : ℝ := H ^ 2 / p 0
  have hCM_pos : 0 < C_M := div_pos (sq_pos_of_pos hH0) (hp_pos 0)
  have hM_ge1 : ∀ z, 1 ≤ M z := fun z => by
    dsimp only [M]; rw [one_le_div (mul_pos (hp_pos 0) (hp_pos z))]
    nlinarith [hH_le 0, hH_le z, hp_pos 0, hp_pos z]
  have hpM : ∀ z, p z * M z = C_M := fun z => by
    dsimp only [M, C_M]; field_simp [(hp_pos 0).ne', (hp_pos z).ne']
  set J' : Set ℝ := J ∩ Icc (-2 : ℝ) 2
  have hJ'_meas : MeasurableSet J' := hJ.inter measurableSet_Icc
  have hJ'_fin : volume J' < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hJ'_vol_le : (volume J').toReal ≤ 4 := by
    have h1 : volume J' ≤ volume (Icc (-2 : ℝ) 2) := measure_mono inter_subset_right
    have h2 := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) h1
    rw [Real.volume_Icc] at h2
    have h4 : ENNReal.toReal (ENNReal.ofReal (2 - (-2 : ℝ))) = 4 := by
      rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
    linarith
  -- Step 1: `G x = ∫ z in J', p z * (f z x - 1)`
  have hG_eq : ∀ x, G x = ∫ z in J', p z * (f z x - 1) := fun x => by
    dsimp only [G]
    rw [← integral_indicator hJ, ← integral_indicator hJ'_meas]
    congr 1; ext z
    by_cases hzJ : z ∈ J
    · by_cases hz2 : z ∈ Icc (-2 : ℝ) 2
      · rw [Set.indicator_of_mem hzJ, Set.indicator_of_mem (show z ∈ J' from ⟨hzJ, hz2⟩)]
        dsimp only [f_ext]; rw [if_pos hz2]
      · rw [Set.indicator_of_mem hzJ, Set.indicator_of_notMem (show z ∉ J' from fun h => hz2 h.2)]
        dsimp only [f_ext]; rw [if_neg hz2, sub_self, mul_zero]
    · rw [Set.indicator_of_notMem hzJ, Set.indicator_of_notMem (show z ∉ J' from fun h => hzJ h.1)]
  -- Step 2: Measurability & uniform bound of `G`
  have hG_meas : Measurable G := by
    have heq : G = fun x => ∫ z, (J'.indicator (fun z => p z * (f z x - 1))) z :=
      funext fun x => (hG_eq x).trans (integral_indicator hJ'_meas).symm
    rw [heq]
    have hjoint : Measurable (fun q : Vec n × ℝ => J'.indicator (fun z => p z * (f z q.1 - 1)) q.2) := by
      have hbody : Measurable (fun q : Vec n × ℝ => p q.2 * (f q.2 q.1 - 1)) :=
        (hp_cont.measurable.comp measurable_snd).mul
          ((hf_meas.comp (measurable_snd.prodMk measurable_fst)).sub measurable_const)
      have hset : MeasurableSet {q : Vec n × ℝ | q.2 ∈ J'} := measurable_snd hJ'_meas
      have hind : (fun q : Vec n × ℝ => J'.indicator (fun z => p z * (f z q.1 - 1)) q.2) =
          {q : Vec n × ℝ | q.2 ∈ J'}.indicator (fun q => p q.2 * (f q.2 q.1 - 1)) := by
        ext ⟨x, z⟩; by_cases hz : z ∈ J' <;> simp [hz]
      rw [hind]
      exact hbody.indicator hset
    exact hjoint.stronglyMeasurable.integral_prod_right.measurable
  have hG_bd : ∀ x, |G x| ≤ 4 * (C_M + H) := fun x => by
    rw [hG_eq x]
    have hpt : ∀ z ∈ J', ‖p z * (f z x - 1)‖ ≤ C_M + H := fun z hz => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp_pos z)]
      have hfb := (hf_spec z hz.2).1 x
      have h1 : |f z x - 1| ≤ M z + 1 := by
        rw [abs_le]; constructor <;> linarith [hM_ge1 z]
      calc p z * |f z x - 1| ≤ p z * (M z + 1) := mul_le_mul_of_nonneg_left h1 (hp_pos z).le
        _ = C_M + p z := by rw [mul_add, hpM z, mul_one]
        _ ≤ C_M + H := by linarith [hH_le z]
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) hJ'_fin hpt
    rw [Real.norm_eq_abs, Measure.real] at hnorm
    calc |∫ z in J', p z * (f z x - 1)|
        ≤ (C_M + H) * (volume J').toReal := hnorm
      _ ≤ (C_M + H) * 4 := mul_le_mul_of_nonneg_left hJ'_vol_le (by positivity)
      _ = 4 * (C_M + H) := by ring
  -- Step 3: Joint integrability of `p z * f z x` on `J' × Vec n`
  let νJ : Measure ℝ := volume.restrict J'
  have : IsFiniteMeasure νJ := ⟨by rw [Measure.restrict_apply_univ]; exact hJ'_fin⟩
  have hpf_int : Integrable (fun q : ℝ × Vec n => p q.1 * f q.1 q.2) (νJ.prod μ₀) := by
    refine (integrable_const C_M).mono'
      ((hp_cont.measurable.comp measurable_fst).mul hf_meas).aestronglyMeasurable ?_
    have hae : ∀ᵐ q ∂(νJ.prod μ₀), q.1 ∈ J' := by
      have hprod_eq : νJ.prod μ₀ = (volume.prod μ₀).restrict (J' ×ˢ univ) := by
        dsimp only [νJ]; rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hprod_eq]
      filter_upwards [ae_restrict_mem (hJ'_meas.prod MeasurableSet.univ)] with q hq
      exact hq.1
    filter_upwards [hae] with q hq
    have hfb := (hf_spec q.1 hq.2).1 q.2
    rw [Real.norm_of_nonneg (mul_nonneg (hp_pos q.1).le hfb.1)]
    calc p q.1 * f q.1 q.2 ≤ p q.1 * M q.1 := mul_le_mul_of_nonneg_left hfb.2 (hp_pos q.1).le
      _ = C_M := hpM q.1
  -- Step 4: `∫ G dμ₀ = 0`
  have hG_mean : (∫ x, G x ∂μ₀) = 0 := by
    have hG_sub : ∀ x, G x = (∫ z, p z * f z x ∂νJ) - ∫ z, p z ∂νJ := fun x => by
      rw [hG_eq x]
      have h1 : Integrable (fun z => p z * f z x) νJ := by
        refine (integrable_const C_M).mono'
          (hp_cont.measurable.mul (hf_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hJ'_meas] with z hz
        have hfb := (hf_spec z hz.2).1 x
        rw [Real.norm_of_nonneg (mul_nonneg (hp_pos z).le hfb.1)]
        calc p z * f z x ≤ p z * M z := mul_le_mul_of_nonneg_left hfb.2 (hp_pos z).le
          _ = C_M := hpM z
      have h2 : Integrable p νJ := hp_slc.integrable.integrableOn
      have heq : (fun z => p z * (f z x - 1)) = fun z => p z * f z x - p z := by ext z; ring
      rw [heq]; exact integral_sub h1 h2
    simp_rw [hG_sub]
    have hA_int : Integrable (fun x => ∫ z, p z * f z x ∂νJ) μ₀ := hpf_int.integral_prod_right
    rw [integral_sub hA_int (integrable_const _), integral_const, probReal_univ, one_smul,
      ← integral_prod_symm _ hpf_int, integral_prod _ hpf_int]
    have hinner : ∀ z ∈ J', (∫ x, p z * f z x ∂μ₀) = p z := fun z hz => by
      rw [integral_const_mul, (hf_spec z hz.2).2, mul_one]
    have heq : (∫ z, (∫ x, p z * f z x ∂μ₀) ∂νJ) = ∫ z, p z ∂νJ :=
      setIntegral_congr_fun hJ'_meas hinner
    rw [heq, sub_self]
  -- Step 5: Expand `∫ (G x)² dμ₀` via Fubini and compare to `htwo`
  have hG2_bd : (∫ x, (G x) ^ 2 ∂μ₀) ≤ C₅ * scalarDeficit p := by
    let A : Vec n → ℝ := fun x => ∫ z, p z * f z x ∂νJ
    set c : ℝ := ∫ z, p z ∂νJ
    have hA_int : Integrable A μ₀ := hpf_int.integral_prod_right
    have hA_bd : ∀ x, 0 ≤ A x ∧ A x ≤ 4 * C_M := fun x => by
      constructor
      · refine setIntegral_nonneg hJ'_meas fun z hz =>
          mul_nonneg (hp_pos z).le ((hf_spec z hz.2).1 x).1
      · have hpt : ∀ z ∈ J', ‖p z * f z x‖ ≤ C_M := fun z hz => by
          have hfb := (hf_spec z hz.2).1 x
          rw [Real.norm_of_nonneg (mul_nonneg (hp_pos z).le hfb.1)]
          exact (mul_le_mul_of_nonneg_left hfb.2 (hp_pos z).le).trans_eq (hpM z)
        have hn := norm_setIntegral_le_of_norm_le_const (μ := volume) hJ'_fin hpt
        have hnn : 0 ≤ A x := setIntegral_nonneg hJ'_meas fun z hz =>
          mul_nonneg (hp_pos z).le ((hf_spec z hz.2).1 x).1
        rw [Real.norm_of_nonneg hnn, Measure.real] at hn
        calc A x ≤ C_M * (volume J').toReal := hn
          _ ≤ C_M * 4 := mul_le_mul_of_nonneg_left hJ'_vol_le hCM_pos.le
          _ = 4 * C_M := by ring
    have hA2_int : Integrable (fun x => (A x) ^ 2) μ₀ :=
      (integrable_const ((4 * C_M) ^ 2)).mono' (hA_int.aestronglyMeasurable.pow 2)
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (by linarith [(hA_bd x).1]) (hA_bd x).2)
    have hG_eq_Ac : ∀ x, G x = A x - c := fun x => by
      rw [hG_eq x]
      have h1 : Integrable (fun z => p z * f z x) νJ := by
        refine (integrable_const C_M).mono'
          (hp_cont.measurable.mul (hf_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hJ'_meas] with z hz
        have hfb := (hf_spec z hz.2).1 x
        rw [Real.norm_of_nonneg (mul_nonneg (hp_pos z).le hfb.1)]
        exact (mul_le_mul_of_nonneg_left hfb.2 (hp_pos z).le).trans_eq (hpM z)
      have heq : (fun z => p z * (f z x - 1)) = fun z => p z * f z x - p z := by ext z; ring
      rw [heq]; exact integral_sub h1 hp_slc.integrable.integrableOn
    have hA_mean : (∫ x, A x ∂μ₀) = c := by
      have : (∫ x, (A x - c) ∂μ₀) = 0 := by simp_rw [← hG_eq_Ac]; exact hG_mean
      rw [integral_sub hA_int (integrable_const c), integral_const, probReal_univ, one_smul] at this
      linarith
    have hG2_eq : (∫ x, (G x) ^ 2 ∂μ₀) = (∫ x, (A x) ^ 2 ∂μ₀) - c ^ 2 := by
      have heq : (fun x => (G x) ^ 2) = fun x => ((A x) ^ 2 - 2 * c * A x) + c ^ 2 := by
        ext x; rw [hG_eq_Ac x]; ring
      have hsub : Integrable (fun x => (A x) ^ 2 - 2 * c * A x) μ₀ :=
        hA2_int.sub (hA_int.const_mul (2 * c))
      rw [heq, integral_add hsub (integrable_const _),
        integral_sub hA2_int (hA_int.const_mul (2 * c)), integral_const_mul, integral_const,
        probReal_univ, one_smul, hA_mean]
      ring
    -- Express `∫ (A x)² dμ₀` as `∫ z in J', ∫ y in J', p z * p y * (∫ x, f z x * f y x dμ₀)`
    let K3 : Vec n × (ℝ × ℝ) → ℝ := fun q => (p q.2.1 * f q.2.1 q.1) * (p q.2.2 * f q.2.2 q.1)
    have hK3_meas : Measurable K3 := by
      have hm1 : Measurable (fun q : Vec n × (ℝ × ℝ) => p q.2.1 * f q.2.1 q.1) :=
        (hp_cont.measurable.comp (measurable_fst.comp measurable_snd)).mul
          (hf_meas.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
      have hm2 : Measurable (fun q : Vec n × (ℝ × ℝ) => p q.2.2 * f q.2.2 q.1) :=
        (hp_cont.measurable.comp (measurable_snd.comp measurable_snd)).mul
          (hf_meas.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
      exact hm1.mul hm2
    have hJJ_eq : νJ.prod νJ = (volume.prod volume).restrict (J' ×ˢ J') := by
      dsimp only [νJ]; rw [← Measure.prod_restrict]
    have hK3_int : Integrable K3 (μ₀.prod (νJ.prod νJ)) := by
      refine (integrable_const (C_M ^ 2)).mono' hK3_meas.aestronglyMeasurable ?_
      have hprod_eq : μ₀.prod (νJ.prod νJ) =
          (μ₀.prod (volume.prod volume)).restrict (univ ×ˢ (J' ×ˢ J')) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ, hJJ_eq]
      have hae : ∀ᵐ q ∂(μ₀.prod (νJ.prod νJ)), q.2.1 ∈ J' ∧ q.2.2 ∈ J' := by
        rw [hprod_eq]
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod (hJ'_meas.prod hJ'_meas))] with q hq
        exact hq.2
      filter_upwards [hae] with q ⟨hq1, hq2⟩
      have fb1 := (hf_spec q.2.1 hq1.2).1 q.1
      have fb2 := (hf_spec q.2.2 hq2.2).1 q.1
      have h1 : 0 ≤ p q.2.1 * f q.2.1 q.1 := mul_nonneg (hp_pos _).le fb1.1
      have h2 : 0 ≤ p q.2.2 * f q.2.2 q.1 := mul_nonneg (hp_pos _).le fb2.1
      rw [Real.norm_of_nonneg (mul_nonneg h1 h2)]
      have b1 : p q.2.1 * f q.2.1 q.1 ≤ C_M :=
        (mul_le_mul_of_nonneg_left fb1.2 (hp_pos _).le).trans_eq (hpM _)
      have b2 : p q.2.2 * f q.2.2 q.1 ≤ C_M :=
        (mul_le_mul_of_nonneg_left fb2.2 (hp_pos _).le).trans_eq (hpM _)
      calc (p q.2.1 * f q.2.1 q.1) * (p q.2.2 * f q.2.2 q.1)
          ≤ C_M * C_M := mul_le_mul b1 b2 h2 hCM_pos.le
        _ = C_M ^ 2 := (sq _).symm
    have hA2_fub : (∫ x, (A x) ^ 2 ∂μ₀) =
        ∫ w : ℝ × ℝ, p w.1 * p w.2 * (∫ x, f w.1 x * f w.2 x ∂μ₀) ∂(νJ.prod νJ) := by
      have hsq : ∀ x, (A x) ^ 2 = ∫ w : ℝ × ℝ, K3 (x, w) ∂(νJ.prod νJ) := fun x => by
        dsimp only [A, K3]
        rw [sq, ← integral_prod_mul]
      simp_rw [hsq]
      rw [← integral_prod _ hK3_int, integral_prod_symm _ hK3_int]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      dsimp only
      have heq : (fun x => K3 (x, w)) = fun x => (p w.1 * p w.2) * (f w.1 x * f w.2 x) := by
        ext x; dsimp only [K3]; ring
      rw [heq, integral_const_mul]
    have hc2_eq : c ^ 2 = ∫ w : ℝ × ℝ, p w.1 * p w.2 ∂(νJ.prod νJ) := by
      rw [sq, ← integral_prod_mul]
    have hff_le : ∀ w : ℝ × ℝ, w.1 ∈ J' → w.2 ∈ J' →
        (∫ x, f w.1 x * f w.2 x ∂μ₀) ≤ min (M w.1) (M w.2) := by
      intro w hw1 hw2
      have hf1_int : Integrable (f w.1) μ₀ :=
        (integrable_const (M w.1)).mono'
          (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg ((hf_spec w.1 hw1.2).1 x).1]; exact ((hf_spec w.1 hw1.2).1 x).2)
      have hf2_int : Integrable (f w.2) μ₀ :=
        (integrable_const (M w.2)).mono'
          (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg ((hf_spec w.2 hw2.2).1 x).1]; exact ((hf_spec w.2 hw2.2).1 x).2)
      have hff_int : Integrable (fun x => f w.1 x * f w.2 x) μ₀ :=
        (integrable_const (M w.1 * M w.2)).mono'
          ((hf_meas.comp (measurable_const.prodMk measurable_id)).mul
            (hf_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          (ae_of_all _ fun x => by
            have b1 := (hf_spec w.1 hw1.2).1 x
            have b2 := (hf_spec w.2 hw2.2).1 x
            rw [Real.norm_of_nonneg (mul_nonneg b1.1 b2.1)]
            exact mul_le_mul b1.2 b2.2 b2.1 (by linarith [hM_ge1 w.1]))
      refine le_min ?_ ?_
      · calc ∫ x, f w.1 x * f w.2 x ∂μ₀
            ≤ ∫ x, M w.1 * f w.2 x ∂μ₀ :=
              integral_mono hff_int (hf2_int.const_mul _) fun x =>
                mul_le_mul_of_nonneg_right ((hf_spec w.1 hw1.2).1 x).2 ((hf_spec w.2 hw2.2).1 x).1
          _ = M w.1 := by rw [integral_const_mul, (hf_spec w.2 hw2.2).2, mul_one]
      · calc ∫ x, f w.1 x * f w.2 x ∂μ₀
            ≤ ∫ x, f w.1 x * M w.2 ∂μ₀ :=
              integral_mono hff_int (hf1_int.mul_const _) fun x =>
                mul_le_mul_of_nonneg_left ((hf_spec w.2 hw2.2).1 x).2 ((hf_spec w.1 hw1.2).1 x).1
          _ = M w.2 := by rw [integral_mul_const, (hf_spec w.1 hw1.2).2, one_mul]
    -- Show `p z * p y * (min (M z) (M y) - 1)` is integrable on `ℝ × ℝ` via Gaussian tail of `p`
    have hsqrt_p_int : Integrable (fun z : ℝ => Real.sqrt (p z)) volume := by
      obtain ⟨K, hK⟩ := pot_growth hV
      have hα := hV.alpha_pos
      have hG : Integrable (fun x : Vec n => Real.exp (-(α / 4) * eucSqNorm x)) volume :=
        gaussV n (by positivity)
      set Cg := Real.exp K * ∫ x : Vec n, Real.exp (-(α / 4) * eucSqNorm x)
      have hCg_nn : 0 ≤ Cg := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
      have hp_gauss : ∀ z : ℝ, p z ≤ Cg * Real.exp (-(α / 4) * z ^ 2) := fun z => by
        rw [e0 z]
        have hpt : ∀ x : Vec n, Real.exp (-V (Jn z x)) ≤
            Real.exp K * Real.exp (-(α / 4) * z ^ 2) * Real.exp (-(α / 4) * eucSqNorm x) := fun x => by
          have hg := hK (Jn z x)
          rw [Jn_sq] at hg
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have hi : Integrable (fun x : Vec n => Real.exp (-V (Jn z x))) volume := by
          obtain ⟨_, _, hi, _, _, _, _⟩ := ss_slice_props hV (e0 z) (hp_pos z)
          exact (hi.const_mul (p z)).congr (ae_of_all _ fun x => by
            change p z * (Real.exp (-V (Jn z x)) / p z) = Real.exp (-V (Jn z x))
            exact mul_div_cancel₀ _ (hp_pos z).ne')
        calc ∫ x : Vec n, Real.exp (-V (Jn z x))
            ≤ ∫ x : Vec n, Real.exp K * Real.exp (-(α / 4) * z ^ 2) *
                Real.exp (-(α / 4) * eucSqNorm x) :=
              integral_mono hi (hG.const_mul _) hpt
          _ = Cg * Real.exp (-(α / 4) * z ^ 2) := by
              rw [integral_const_mul]; dsimp only [Cg]; ring
      refine ((integrable_exp_neg_mul_sq (by positivity : 0 < α / 8)).const_mul (Real.sqrt Cg)).mono'
        (Real.continuous_sqrt.comp hp_cont).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (p z)
          ≤ Real.sqrt (Cg * Real.exp (-(α / 4) * z ^ 2)) := Real.sqrt_le_sqrt (hp_gauss z)
        _ = Real.sqrt Cg * Real.sqrt (Real.exp (-(α / 4) * z ^ 2)) := Real.sqrt_mul hCg_nn _
        _ = Real.sqrt Cg * Real.exp (-(α / 8) * z ^ 2) := by
            congr 1
            rw [← Real.exp_half, show -(α / 4) * z ^ 2 / 2 = -(α / 8) * z ^ 2 by ring]
    let W : ℝ × ℝ → ℝ := fun w => p w.1 * p w.2 * (min (M w.1) (M w.2) - 1)
    have hW_nn : ∀ w : ℝ × ℝ, 0 ≤ W w := fun w =>
      mul_nonneg (mul_nonneg (hp_pos w.1).le (hp_pos w.2).le)
        (sub_nonneg.mpr (le_min (hM_ge1 w.1) (hM_ge1 w.2)))
    have hW_int : Integrable W (volume.prod volume) := by
      have hcont : Continuous W :=
        ((hp_cont.comp continuous_fst).mul (hp_cont.comp continuous_snd)).mul
          ((continuous_const.div (continuous_const.mul (hp_cont.comp continuous_fst))
            fun w => (mul_pos (hp_pos 0) (hp_pos w.1)).ne').min
            (continuous_const.div (continuous_const.mul (hp_cont.comp continuous_snd))
              fun w => (mul_pos (hp_pos 0) (hp_pos w.2)).ne') |>.sub continuous_const)
      refine ((hsqrt_p_int.mul_prod hsqrt_p_int).const_mul C_M).mono'
        hcont.aestronglyMeasurable (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (hW_nn w)]
      have hmin_le : p w.1 * p w.2 * min (M w.1) (M w.2) ≤ C_M * (Real.sqrt (p w.1) * Real.sqrt (p w.2)) := by
        have h1 : p w.1 * p w.2 * min (M w.1) (M w.2) = C_M * min (p w.1) (p w.2) := by
          rcases le_total (p w.1) (p w.2) with h | h
          · have hM' : M w.2 ≤ M w.1 := by
              dsimp only [M]; exact div_le_div_of_nonneg_left (sq_nonneg H)
                (mul_pos (hp_pos 0) (hp_pos w.1)) (mul_le_mul_of_nonneg_left h (hp_pos 0).le)
            rw [min_eq_right hM', min_eq_left h]
            dsimp only [M, C_M]; field_simp [(hp_pos 0).ne', (hp_pos w.2).ne']
          · have hM' : M w.1 ≤ M w.2 := by
              dsimp only [M]; exact div_le_div_of_nonneg_left (sq_nonneg H)
                (mul_pos (hp_pos 0) (hp_pos w.2)) (mul_le_mul_of_nonneg_left h (hp_pos 0).le)
            rw [min_eq_left hM', min_eq_right h]
            dsimp only [M, C_M]; field_simp [(hp_pos 0).ne', (hp_pos w.1).ne']
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ hCM_pos.le
        rcases le_total (p w.1) (p w.2) with h | h
        · rw [min_eq_left h]
          calc p w.1 = Real.sqrt (p w.1) * Real.sqrt (p w.1) := (Real.mul_self_sqrt (hp_pos _).le).symm
            _ ≤ Real.sqrt (p w.1) * Real.sqrt (p w.2) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)
        · rw [min_eq_right h]
          calc p w.2 = Real.sqrt (p w.2) * Real.sqrt (p w.2) := (Real.mul_self_sqrt (hp_pos _).le).symm
            _ ≤ Real.sqrt (p w.1) * Real.sqrt (p w.2) :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)
      have hpp_nn : 0 ≤ p w.1 * p w.2 := mul_nonneg (hp_pos w.1).le (hp_pos w.2).le
      dsimp only [W]
      linarith
    have hW_int_J : Integrable W (νJ.prod νJ) := by
      have hle : νJ.prod νJ ≤ volume.prod volume :=
        Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
      exact hW_int.mono_measure hle
    have hL_int : Integrable (fun w : ℝ × ℝ => p w.1 * p w.2 * (∫ x, f w.1 x * f w.2 x ∂μ₀))
        (νJ.prod νJ) := by
      have h1 := hK3_int.integral_prod_right
      refine h1.congr (ae_of_all _ fun w => ?_)
      dsimp only
      have heq : (fun x => K3 (x, w)) = fun x => (p w.1 * p w.2) * (f w.1 x * f w.2 x) := by
        ext x; dsimp only [K3]; ring
      rw [heq, integral_const_mul]
    have hpp_int_J : Integrable (fun w : ℝ × ℝ => p w.1 * p w.2) (νJ.prod νJ) :=
      hp_slc.integrable.integrableOn.mul_prod hp_slc.integrable.integrableOn
    calc ∫ x, (G x) ^ 2 ∂μ₀
        = (∫ w : ℝ × ℝ, p w.1 * p w.2 * (∫ x, f w.1 x * f w.2 x ∂μ₀) ∂(νJ.prod νJ)) -
            ∫ w : ℝ × ℝ, p w.1 * p w.2 ∂(νJ.prod νJ) := by rw [hG2_eq, hA2_fub, hc2_eq]
      _ = ∫ w : ℝ × ℝ, p w.1 * p w.2 * ((∫ x, f w.1 x * f w.2 x ∂μ₀) - 1) ∂(νJ.prod νJ) := by
          rw [← integral_sub hL_int hpp_int_J]
          exact integral_congr_ae (ae_of_all _ fun w => by ring)
      _ ≤ ∫ w : ℝ × ℝ, W w ∂(νJ.prod νJ) := by
          refine integral_mono_ae (hL_int.sub hpp_int_J |>.congr (ae_of_all _ fun w => by
            dsimp only [Pi.sub_apply]; ring)) hW_int_J ?_
          rw [hJJ_eq]
          filter_upwards [ae_restrict_mem (hJ'_meas.prod hJ'_meas)] with w ⟨hw1, hw2⟩
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hff_le w hw1 hw2) 1)
            (mul_nonneg (hp_pos w.1).le (hp_pos w.2).le)
      _ ≤ ∫ w : ℝ × ℝ, W w ∂(volume.prod volume) := by
          rw [hJJ_eq]
          exact setIntegral_le_integral hW_int (ae_of_all _ hW_nn)
      _ = ∫ z : ℝ, ∫ y : ℝ, W (z, y) := integral_prod W hW_int
      _ ≤ C₅ * scalarDeficit p := htwo
  exact ⟨hG_eq, hG_meas, hG_bd, hG_mean, hG2_bd⟩

/-! ### Finite-grid coupling from sheared law `Law(Y, Z)` to `λ` -/

/-- Helper: evaluating a finite sum of measures on a set. -/
private theorem ss_finset_sum_apply {X : Type*} [MeasurableSpace X]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]

/-- Helper: `map` distributes over finite sums of measures. -/
private theorem ss_map_finset_sum {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure X) {f : X → Y} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  ext A hA
  rw [Measure.map_apply hf hA, ss_finset_sum_apply, ss_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_apply hf hA]

/-- Helper: integrability wrt a finite sum of measures. -/
private theorem ss_integrable_finset_sum {X : Type*} [MeasurableSpace X]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure X) {F : X → ℝ}
    (h : ∀ i ∈ s, Integrable F (μ i)) :
    Integrable F (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Helper: Bochner integral distributes over finite sums of measures. -/
private theorem ss_integral_finset_sum {X : Type*} [MeasurableSpace X]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure X) {F : X → ℝ}
    (h : ∀ i ∈ s, Integrable F (μ i)) :
    (∫ x, F x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫ x, F x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (h a (Finset.mem_insert_self a s))
        (ss_integrable_finset_sum s μ fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-- Helper: `Law(Y, Z)` integral formula in `(z, y)` coordinates via `slice_mp`. -/
private theorem ss_sheared_law_integral
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    (v : Vec n) :
    let μ_XZ := lawOfDensity (fun w => Real.exp (-V w))
    let sh : Vec (n + 1) → Vec (n + 1) := fun w =>
      Jn (w (Fin.natAdd n 0)) (splitLeft w - w (Fin.natAdd n 0) • v)
    let μ_YZ := μ_XZ.map sh
    let μ_p : Measure ℝ := volume.withDensity (fun z => ENNReal.ofReal (p z))
    Measurable sh ∧
    IsProbabilityMeasure μ_YZ ∧
    Integrable (fun w => eucSqNorm w) μ_YZ ∧
    ∀ (F : Vec (n + 1) → ℝ), Integrable F μ_YZ →
      (∫ w, F w ∂μ_YZ) = ∫ z : ℝ, (∫ y : Vec n, F (Jn z y) ∂(ss_rhoMeas V p v z)) ∂μ_p := by
  intro μ_XZ sh μ_YZ μ_p
  obtain ⟨e0, hp_pos, -⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p :=
    hp_eq ▸ (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  have hsh_meas : Measurable sh :=
    measurable_Jn.comp ((measurable_pi_apply (Fin.natAdd n 0)).prodMk
      (measurable_splitLeft.sub ((measurable_pi_apply (Fin.natAdd n 0)).smul measurable_const)))
  have hXZ_prob : IsProbabilityMeasure μ_XZ := law_prob hf.toLogConcaveDensity
  have hYZ_prob : IsProbabilityMeasure μ_YZ := isProbabilityMeasure_map_of_measurable μ_XZ hsh_meas
  have hXZ_sq : Integrable (fun w => eucSqNorm w) μ_XZ := integrable_sq_law hf
  have hYZ_sq : Integrable (fun w => eucSqNorm w) μ_YZ := by
    refine (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable
      hsh_meas.aemeasurable).2 ?_
    have hbd : ∀ w : Vec (n + 1), eucSqNorm (sh w) ≤
        (2 + 2 * eucSqNorm v + 1) * eucSqNorm w := fun w => by
      dsimp only [sh]
      rw [Jn_sq]
      have h1 : eucSqNorm (splitLeft w - w (Fin.natAdd n 0) • v) ≤
          2 * eucSqNorm (splitLeft w) + 2 * (w (Fin.natAdd n 0)) ^ 2 * eucSqNorm v := by
        have := eucSqNorm_sub_le (splitLeft w) (w (Fin.natAdd n 0) • v)
        rw [eucSqNorm_smul] at this; linarith
      have h2 : eucSqNorm (splitLeft w) + (w (Fin.natAdd n 0)) ^ 2 = eucSqNorm w := by
        unfold eucSqNorm splitLeft
        exact (Fin.sum_univ_castSucc (fun j => (w j) ^ 2)).symm
      nlinarith [eucSqNorm_nonneg (splitLeft w), sq_nonneg (w (Fin.natAdd n 0)), eucSqNorm_nonneg v]
    refine (hXZ_sq.const_mul (2 + 2 * eucSqNorm v + 1)).mono'
      (measurable_eucSqNorm.comp hsh_meas).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    change ‖eucSqNorm (sh w)‖ ≤ (2 + 2 * eucSqNorm v + 1) * eucSqNorm w
    rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
    exact hbd w
  refine ⟨hsh_meas, hYZ_prob, hYZ_sq, fun F hF => ?_⟩
  have hF_sh : Integrable (fun w => F (sh w)) μ_XZ :=
    (integrable_map_measure hF.aestronglyMeasurable hsh_meas.aemeasurable).1 hF
  rw [integral_map hsh_meas.aemeasurable hF.aestronglyMeasurable,
    (law_int hf.nonneg hf.integrable (fun w => F (sh w))).2]
  have hvol_int : Integrable (fun w => F (sh w) * Real.exp (-V w)) volume :=
    (law_int hf.nonneg hf.integrable (fun w => F (sh w))).1.1 hF_sh
  have hmp := slice_mp n
  have hprod_int : Integrable (fun q : ℝ × Vec n =>
      F (sh (Jn q.1 q.2)) * Real.exp (-V (Jn q.1 q.2))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hmp.integrable_comp_of_integrable hvol_int
  have hslice_eq : (∫ w, F (sh w) * Real.exp (-V w)) =
      ∫ q : ℝ × Vec n, F (sh (Jn q.1 q.2)) * Real.exp (-V (Jn q.1 q.2)) := by
    have hvol_map : AEStronglyMeasurable (fun w => F (sh w) * Real.exp (-V w))
        (volume.map (fun q : ℝ × Vec n => Jn q.1 q.2)) := by
      have : volume.map (fun q : ℝ × Vec n => Jn q.1 q.2) = volume := hmp.map_eq
      rw [this]; exact hvol_int.aestronglyMeasurable
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hvol_map
  rw [hslice_eq, Measure.volume_eq_prod, integral_prod _ hprod_int]
  have hsh_Jn : ∀ (z : ℝ) (x : Vec n), sh (Jn z x) = Jn z (x - z • v) := fun z x => by
    dsimp only [sh]
    rw [Jn_last]
    have hL : splitLeft (Jn z x) = x := by
      funext i; exact Jn_cast z x i
    rw [hL]
  have hinner : ∀ z : ℝ, (∫ x : Vec n, F (sh (Jn z x)) * Real.exp (-V (Jn z x))) =
      p z * ∫ y : Vec n, F (Jn z y) ∂(ss_rhoMeas V p v z) := fun z => by
    simp_rw [hsh_Jn]
    have hshift := integral_add_right_eq_self (μ := (volume : Measure (Vec n)))
      (fun x : Vec n => F (Jn z (x - z • v)) * Real.exp (-V (Jn z x))) (z • v)
    rw [← hshift]
    simp_rw [add_sub_cancel_right]
    obtain ⟨hρ_pos, _, hρ_int, _, _, _, _, _⟩ := ss_rho_props hV v (e0 z) (hp_pos z)
    unfold ss_rhoMeas
    rw [(law_int (fun y => (hρ_pos y).le) hρ_int (fun y => F (Jn z y))).2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change F (Jn z y) * Real.exp (-V (Jn z (y + z • v))) =
      p z * (F (Jn z y) * (Real.exp (-V (Jn z (y + z • v))) / p z))
    field_simp [(hp_pos z).ne']
  simp_rw [hinner]
  have hmeas_p : AEMeasurable (fun z => ENNReal.ofReal (p z)) volume :=
    hp_slc.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  dsimp only [μ_p]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas_p
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hp_pos z).le, smul_eq_mul]

/-- Helper: second moment bound on `ss_rhoMeas V p v w` and integrability of `(1 + r z)²` under `p dz`. -/
private theorem ss_sheared_second_moment_bound
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    (v : Vec n) {C_m : ℝ} (hCm : 0 < C_m)
    (hmom_mean : ∀ z : ℝ,
      Real.sqrt (eucSqNorm (sliceMean V p z)) ≤ C_m * (1 + Real.log (densitySup p / p z)))
    (hmom_cov : ∀ z : ℝ, ∀ u : Vec n, eucSqNorm u = 1 →
      (∫ x, (eucInner u (x - sliceMean V p z)) ^ 2 * sliceDensity V p z x) ≤
        (C_m * (1 + Real.log (densitySup p / p z))) ^ 2) :
    let r : ℝ → ℝ := fun z => Real.log (densitySup p / p z)
    let μ_p : Measure ℝ := volume.withDensity (fun z => ENNReal.ofReal (p z))
    (∀ w : ℝ, (∫ y : Vec n, eucSqNorm y ∂(ss_rhoMeas V p v w)) ≤
      (2 * (n : ℝ) + 4) * C_m ^ 2 * (1 + r w) ^ 2 + 4 * w ^ 2 * eucSqNorm v) ∧
    Integrable (fun z : ℝ => (1 + r z) ^ 2) μ_p := by
  intro r μ_p
  obtain ⟨e0, hp_pos, p1, p2, h1, h2, h3⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p :=
    hp_eq ▸ (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  obtain ⟨hH0, _, -⟩ := scalar_deficit_identity hp_slc
  have hp_cont : Continuous p := continuous_iff_continuousAt.2 fun z => (h1 z).continuousAt
  obtain ⟨_, hr0, _, _, _, hcr, _, _, _, _⟩ := ss_p_r_props hp_slc hp_pos h1 h2 h3
  set H := densitySup p
  constructor
  · intro w
    obtain ⟨hρ_pos, _, hρ_int, _, hρ_sq, _, _, _⟩ := ss_rho_props hV v (e0 w) (hp_pos w)
    obtain ⟨hs_pos, _, hs_int, hs_mass, hs_sq, _, _⟩ := ss_slice_props hV (e0 w) (hp_pos w)
    unfold ss_rhoMeas
    rw [(law_int (fun y => (hρ_pos y).le) hρ_int eucSqNorm).2]
    have hshift : (∫ y : Vec n, eucSqNorm y * ss_rho V p v w y) =
        ∫ x : Vec n, eucSqNorm (x - w • v) * sliceDensity V p w x := by
      have := integral_add_right_eq_self (μ := (volume : Measure (Vec n)))
        (fun x : Vec n => eucSqNorm (x - w • v) * sliceDensity V p w x) (w • v)
      simpa [ss_rho, add_sub_cancel_right] using this
    rw [hshift]
    have hpt : ∀ x : Vec n, eucSqNorm (x - w • v) * sliceDensity V p w x ≤
        2 * eucSqNorm (x - sliceMean V p w) * sliceDensity V p w x +
        4 * eucSqNorm (sliceMean V p w) * sliceDensity V p w x +
        4 * w ^ 2 * eucSqNorm v * sliceDensity V p w x := fun x => by
      have h1 : x - w • v = (x - sliceMean V p w) + (sliceMean V p w - w • v) := by abel
      have h2 := eucSqNorm_add_le (x - sliceMean V p w) (sliceMean V p w - w • v)
      have h3 := eucSqNorm_sub_le (sliceMean V p w) (w • v)
      rw [eucSqNorm_smul] at h3
      have hle : eucSqNorm (x - w • v) ≤ 2 * eucSqNorm (x - sliceMean V p w) +
          4 * eucSqNorm (sliceMean V p w) + 4 * w ^ 2 * eucSqNorm v := by
        rw [h1]; linarith
      nlinarith [hs_pos x]
    have hi1 : Integrable (fun x => eucSqNorm (x - w • v) * sliceDensity V p w x) volume :=
      (hρ_sq.comp_add_right (-(w • v))).congr (ae_of_all _ fun x => by
        change eucSqNorm (x + -(w • v)) * sliceDensity V p w (x + -(w • v) + w • v) = _
        rw [← sub_eq_add_neg, sub_add_cancel])
    have hi_c : Integrable (fun x => eucSqNorm (x - sliceMean V p w) * sliceDensity V p w x) volume :=
      ((hs_sq.const_mul 2).add (hs_int.const_mul (2 * eucSqNorm (sliceMean V p w)))).mono'
        ((continuous_eucSqNorm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
          hs_int.aestronglyMeasurable) (ae_of_all _ fun x => by
            change ‖eucSqNorm (x - sliceMean V p w) * sliceDensity V p w x‖ ≤
              2 * (eucSqNorm x * sliceDensity V p w x) +
              2 * eucSqNorm (sliceMean V p w) * sliceDensity V p w x
            rw [Real.norm_of_nonneg (mul_nonneg (eucSqNorm_nonneg _) (hs_pos x).le)]
            have := eucSqNorm_sub_le x (sliceMean V p w)
            nlinarith [hs_pos x])
    have hA : Integrable (fun x => 2 * eucSqNorm (x - sliceMean V p w) * sliceDensity V p w x) volume :=
      (hi_c.const_mul 2).congr (ae_of_all _ fun x => by dsimp only; ring)
    have hB : Integrable (fun x => 4 * eucSqNorm (sliceMean V p w) * sliceDensity V p w x) volume :=
      hs_int.const_mul (4 * eucSqNorm (sliceMean V p w))
    have hC : Integrable (fun x => 4 * w ^ 2 * eucSqNorm v * sliceDensity V p w x) volume :=
      hs_int.const_mul (4 * w ^ 2 * eucSqNorm v)
    have hAB : Integrable (fun x => 2 * eucSqNorm (x - sliceMean V p w) * sliceDensity V p w x +
        4 * eucSqNorm (sliceMean V p w) * sliceDensity V p w x) volume := hA.add hB
    have hint_le : (∫ x, eucSqNorm (x - w • v) * sliceDensity V p w x) ≤
        2 * (∫ x, eucSqNorm (x - sliceMean V p w) * sliceDensity V p w x) +
        4 * eucSqNorm (sliceMean V p w) + 4 * w ^ 2 * eucSqNorm v := by
      have hABC : Integrable (fun x =>
          2 * eucSqNorm (x - sliceMean V p w) * sliceDensity V p w x +
          4 * eucSqNorm (sliceMean V p w) * sliceDensity V p w x +
          4 * w ^ 2 * eucSqNorm v * sliceDensity V p w x) volume := hAB.add hC
      refine (integral_mono hi1 hABC hpt).trans (le_of_eq ?_)
      rw [integral_add hAB hC, integral_add hA hB]
      have iA : (∫ x, 2 * eucSqNorm (x - sliceMean V p w) * sliceDensity V p w x) =
          2 * ∫ x, eucSqNorm (x - sliceMean V p w) * sliceDensity V p w x := by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x => by ring)
      have iB : (∫ x, 4 * eucSqNorm (sliceMean V p w) * sliceDensity V p w x) =
          4 * eucSqNorm (sliceMean V p w) := by
        rw [integral_const_mul, hs_mass, mul_one]
      have iC : (∫ x, 4 * w ^ 2 * eucSqNorm v * sliceDensity V p w x) =
          4 * w ^ 2 * eucSqNorm v := by
        have : (fun x => 4 * w ^ 2 * eucSqNorm v * sliceDensity V p w x) =
            fun x => (4 * w ^ 2 * eucSqNorm v) * sliceDensity V p w x := by ext x; ring
        rw [this, integral_const_mul, hs_mass, mul_one]
      rw [iA, iB, iC]
    have hcov_sum : (∫ x, eucSqNorm (x - sliceMean V p w) * sliceDensity V p w x) ≤
        (n : ℝ) * (C_m * (1 + r w)) ^ 2 := by
      have hcoord : ∀ i : Fin n,
          Integrable (fun x => ((x - sliceMean V p w) i) ^ 2 * sliceDensity V p w x) volume ∧
          (∫ x, ((x - sliceMean V p w) i) ^ 2 * sliceDensity V p w x) ≤ (C_m * (1 + r w)) ^ 2 := by
        intro i
        have heq : (fun x : Vec n => ((x - sliceMean V p w) i) ^ 2 * sliceDensity V p w x) =
            fun x => (eucInner (stdBasis i) (x - sliceMean V p w)) ^ 2 * sliceDensity V p w x := by
          ext x; congr 2; unfold eucInner stdBasis
          rw [Finset.sum_eq_single i]
          · simp [Pi.single_eq_same]
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        refine ⟨hi_c.mono' ((((continuous_apply i).comp (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable.mul
          hs_int.aestronglyMeasurable) (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hs_pos x).le)]
            exact mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun j => ((x - sliceMean V p w) j) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (hs_pos x).le), ?_⟩
        rw [heq]; exact hmom_cov w (stdBasis i) (basis_sq i)
      have hsum_eq : (fun x => eucSqNorm (x - sliceMean V p w) * sliceDensity V p w x) =
          fun x => ∑ i : Fin n, ((x - sliceMean V p w) i) ^ 2 * sliceDensity V p w x := by
        ext x; unfold eucSqNorm; rw [Finset.sum_mul]
      rw [hsum_eq, integral_finsetSum _ fun i _ => (hcoord i).1]
      calc ∑ i : Fin n, ∫ x, ((x - sliceMean V p w) i) ^ 2 * sliceDensity V p w x
          ≤ ∑ _ : Fin n, (C_m * (1 + r w)) ^ 2 := Finset.sum_le_sum fun i _ => (hcoord i).2
        _ = (n : ℝ) * (C_m * (1 + r w)) ^ 2 := by simp
    have hm_sq : eucSqNorm (sliceMean V p w) ≤ (C_m * (1 + r w)) ^ 2 := by
      have h1 := hmom_mean w
      have h2 : 0 ≤ C_m * (1 + r w) := mul_nonneg hCm.le (by linarith [hr0 w])
      have h3 : 0 ≤ Real.sqrt (eucSqNorm (sliceMean V p w)) := Real.sqrt_nonneg _
      have hsq := sq_le_sq' (by linarith) h1
      rwa [Real.sq_sqrt (eucSqNorm_nonneg _)] at hsq
    have hring : 2 * ((n : ℝ) * (C_m * (1 + r w)) ^ 2) + 4 * (C_m * (1 + r w)) ^ 2 =
        (2 * (n : ℝ) + 4) * C_m ^ 2 * (1 + r w) ^ 2 := by ring
    linarith
  · have hsqrt_p : Integrable (fun z : ℝ => Real.sqrt (p z)) volume := by
      obtain ⟨K, hK⟩ := pot_growth hV
      have hα := hV.alpha_pos
      have hG : Integrable (fun x : Vec n => Real.exp (-(α / 4) * eucSqNorm x)) volume :=
        gaussV n (by positivity)
      set Cg := Real.exp K * ∫ x : Vec n, Real.exp (-(α / 4) * eucSqNorm x)
      have hCg_nn : 0 ≤ Cg := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
      have hp_gauss : ∀ z : ℝ, p z ≤ Cg * Real.exp (-(α / 4) * z ^ 2) := fun z => by
        rw [e0 z]
        have hi : Integrable (fun x : Vec n => Real.exp (-V (Jn z x))) volume := by
          obtain ⟨_, _, hi, _, _, _, _⟩ := ss_slice_props hV (e0 z) (hp_pos z)
          exact (hi.const_mul (p z)).congr (ae_of_all _ fun x => by
            change p z * (Real.exp (-V (Jn z x)) / p z) = Real.exp (-V (Jn z x))
            exact mul_div_cancel₀ _ (hp_pos z).ne')
        calc ∫ x : Vec n, Real.exp (-V (Jn z x))
            ≤ ∫ x : Vec n, Real.exp K * Real.exp (-(α / 4) * z ^ 2) *
                Real.exp (-(α / 4) * eucSqNorm x) :=
              integral_mono hi (hG.const_mul _) fun x => by
                have hg := hK (Jn z x); rw [Jn_sq] at hg
                rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          _ = Cg * Real.exp (-(α / 4) * z ^ 2) := by rw [integral_const_mul]; dsimp only [Cg]; ring
      refine ((integrable_exp_neg_mul_sq (by positivity : 0 < α / 8)).const_mul (Real.sqrt Cg)).mono'
        (Real.continuous_sqrt.comp hp_cont).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (p z)
          ≤ Real.sqrt (Cg * Real.exp (-(α / 4) * z ^ 2)) := Real.sqrt_le_sqrt (hp_gauss z)
        _ = Real.sqrt Cg * Real.sqrt (Real.exp (-(α / 4) * z ^ 2)) := Real.sqrt_mul hCg_nn _
        _ = Real.sqrt Cg * Real.exp (-(α / 8) * z ^ 2) := by
            congr 1; rw [← Real.exp_half, show -(α / 4) * z ^ 2 / 2 = -(α / 8) * z ^ 2 by ring]
    have hmeas_p : AEMeasurable (fun z => ENNReal.ofReal (p z)) volume :=
      hp_slc.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    dsimp only [μ_p]
    rw [integrable_withDensity_iff_integrable_smul₀' hmeas_p
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (hsqrt_p.const_mul (16 * Real.sqrt H)).mono'
      ((hmeas_p.ennreal_toReal).aestronglyMeasurable.smul
        ((continuous_const.add hcr).pow 2).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    change ‖(ENNReal.ofReal (p z)).toReal • (1 + r z) ^ 2‖ ≤ 16 * Real.sqrt H * Real.sqrt (p z)
    rw [ENNReal.toReal_ofReal (hp_pos z).le, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg (hp_pos z).le (sq_nonneg _))]
    have h1 : 1 + r z ≤ 4 * Real.exp (r z / 4) := by linarith [Real.add_one_le_exp (r z / 4)]
    have h2 : (1 + r z) ^ 2 ≤ 16 * Real.exp (r z / 2) := by
      calc (1 + r z) ^ 2 ≤ (4 * Real.exp (r z / 4)) ^ 2 :=
            sq_le_sq' (by linarith [hr0 z, Real.exp_pos (r z / 4)]) h1
        _ = 16 * (Real.exp (r z / 4)) ^ 2 := by ring
        _ = 16 * Real.exp (r z / 2) := by rw [← Real.exp_natCast_mul]; congr 2; ring
    have hp_eq_r : p z = H * Real.exp (-r z) := by
      dsimp only [r, H]
      rw [Real.exp_neg, Real.exp_log (div_pos hH0 (hp_pos z))]
      field_simp [hH0.ne', (hp_pos z).ne']; rfl
    have hsqrt_eq : Real.sqrt H * Real.sqrt (p z) = H * Real.exp (-r z / 2) := by
      rw [hp_eq_r, Real.sqrt_mul hH0.le, ← mul_assoc, Real.mul_self_sqrt hH0.le, ← Real.exp_half]
    have hexp_comb : Real.exp (-r z) * Real.exp (r z / 2) = Real.exp (-r z / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc p z * (1 + r z) ^ 2
        ≤ p z * (16 * Real.exp (r z / 2)) := mul_le_mul_of_nonneg_left h2 (hp_pos z).le
      _ = 16 * (H * (Real.exp (-r z) * Real.exp (r z / 2))) := by rw [hp_eq_r]; ring
      _ = 16 * (H * Real.exp (-r z / 2)) := by rw [hexp_comb]
      _ = 16 * Real.sqrt H * Real.sqrt (p z) := by rw [← hsqrt_eq]; ring

/-- Grid helpers for `ss_joint_grid_cost` and `ss_joint_to_lambda`. -/
private def ss_gridN (m : ℕ) : ℕ := m + 1
private noncomputable def ss_gridH (m : ℕ) : ℝ := 1 / (ss_gridN m : ℝ)
private def ss_gridK (m : ℕ) : Finset ℤ :=
  Finset.Ico (-(2 + (m : ℤ)) * (ss_gridN m : ℤ)) ((2 + (m : ℤ)) * (ss_gridN m : ℤ))
private noncomputable def ss_gridI (m : ℕ) (k : ℤ) : Set ℝ :=
  Ico ((k : ℝ) * ss_gridH m) (((k : ℝ) + 1) * ss_gridH m)
private noncomputable def ss_gridZ (m : ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k then (k : ℝ) * ss_gridH m else ((k : ℝ) + 1) * ss_gridH m
private noncomputable def ss_gridStep (m : ℕ) (z : ℝ) : ℝ :=
  ss_gridZ m ⌊z * (ss_gridN m : ℝ)⌋
private noncomputable def ss_gridR (m : ℕ) : Set ℝ :=
  (Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ)))ᶜ

/-- Direct finite-sum coupling cost `w2Sq (μ_m m) (lam_m m)`. -/
private theorem ss_joint_grid_cost
    (hVillani : VillaniSectionInputs)
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    {p : ℝ → ℝ} (e0 : ∀ z, p z = ∫ x : Vec n, Real.exp (-V (Jn z x)))
    (hp_pos : ∀ z, 0 < p z) (hp_slc : ScalarLogConcave p) (hp_cont : Continuous p)
    (hd_nn : 0 ≤ scalarDeficit p) (v : Vec n) {ν : ℝ → Measure (Vec n)}
    {S : ℝ → ℝ} (hS_cont : Continuous S)
    (hS_cost_int : Integrable (fun z => (z - S z) ^ 2 * p z) volume)
    (hS_cost_bd : (∫ z, (z - S z) ^ 2 * p z) ≤ 4 * scalarDeficit p)
    {C_1a K_t C_tail_int M_max : ℝ} (hC1a : 0 ≤ C_1a)
    (hM_ge1 : ∀ z, 1 ≤ densitySup p ^ 2 / (p 0 * p z))
    (hM_cont : Continuous (fun z => densitySup p ^ 2 / (p 0 * p z)))
    (hz_max : ∀ z ∈ Icc (-2 : ℝ) 2, densitySup p ^ 2 / (p 0 * p z) ≤ M_max)
    (hmid_cost : ∀ z ∈ Icc (-2 : ℝ) 2,
      w2Sq (ss_rhoMeas V p v z) (ν z) ≤
        4 * (densitySup p ^ 2 / (p 0 * p z)) * (C_1a * scalarDeficit p))
    (htail_pos_pt : ∀ t : ℝ, 2 ≤ t →
      w2Sq (ss_rhoMeas V p v t) (lawOfDensity (sliceDensity V p 0)) ≤
        K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
          (1 + deriv (fun z => Real.log (densitySup p / p z)) t))
    (htail_neg_pt : ∀ t : ℝ, t ≤ -2 →
      w2Sq (ss_rhoMeas V p v t) (lawOfDensity (sliceDensity V p 0)) ≤
        K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
          (1 - deriv (fun z => Real.log (densitySup p / p z)) t))
    (hBpos_mono : MonotoneOn
      (fun t => K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
        (1 + deriv (fun z => Real.log (densitySup p / p z)) t)) (Ici 2))
    (hBneg_anti : AntitoneOn
      (fun t => K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
        (1 - deriv (fun z => Real.log (densitySup p / p z)) t)) (Iic (-2)))
    (htail_pos_int : IntegrableOn
      (fun t => p t * (K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
        (1 + deriv (fun z => Real.log (densitySup p / p z)) t))) (Ici 2) volume)
    (htail_neg_int : IntegrableOn
      (fun t => p t * (K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
        (1 - deriv (fun z => Real.log (densitySup p / p z)) t))) (Iic (-2)) volume)
    (htail_pos_bd : (∫ t in Ici (2 : ℝ), p t * (K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
        (1 + deriv (fun z => Real.log (densitySup p / p z)) t))) ≤ C_tail_int * scalarDeficit p)
    (htail_neg_bd : (∫ t in Iic (-2 : ℝ), p t * (K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
        (1 - deriv (fun z => Real.log (densitySup p / p z)) t))) ≤ C_tail_int * scalarDeficit p)
    (m : ℕ)
    (hcell_disj : Set.PairwiseDisjoint (ss_gridK m : Set ℤ) (ss_gridI m))
    (hcell_union : (⋃ k ∈ ss_gridK m, ss_gridI m k) = Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ)))
    (hzstep_eq : ∀ k, ∀ z ∈ ss_gridI m k, ss_gridStep m z = ss_gridZ m k)
    (hzstep_abs : ∀ z, |ss_gridStep m z| ≤ |z|)
    (hμm_prob : IsProbabilityMeasure
      ((∑ k ∈ ss_gridK m, ((ss_rhoMeas V p v (ss_gridZ m k)).prod
          ((volume.withDensity (fun z => ENNReal.ofReal (p z))).restrict (ss_gridI m k))).map
            (fun q : Vec n × ℝ => Jn q.2 q.1)) +
        ((lawOfDensity (sliceDensity V p 0)).prod
          ((volume.withDensity (fun z => ENNReal.ofReal (p z))).restrict (ss_gridR m))).map
            (fun q : Vec n × ℝ => Jn q.2 q.1)))
    (hνcell_prob : ∀ k : ℤ, IsProbabilityMeasure
      (if -2 * (ss_gridN m : ℤ) ≤ k ∧ k < 2 * (ss_gridN m : ℤ) then ν (ss_gridZ m k)
       else lawOfDensity (sliceDensity V p 0)))
    (hνcell_le_max : ∀ k : ℤ,
      (if -2 * (ss_gridN m : ℤ) ≤ k ∧ k < 2 * (ss_gridN m : ℤ) then ν (ss_gridZ m k)
       else lawOfDensity (sliceDensity V p 0)) ≤
      ENNReal.ofReal M_max • lawOfDensity (sliceDensity V p 0)) :
    let μ₀ := lawOfDensity (sliceDensity V p 0)
    let μ_p : Measure ℝ := volume.withDensity (fun z => ENNReal.ofReal (p z))
    let ν_cell : ℤ → Measure (Vec n) := fun k =>
      if -2 * (ss_gridN m : ℤ) ≤ k ∧ k < 2 * (ss_gridN m : ℤ) then ν (ss_gridZ m k) else μ₀
    let μ_m := (∑ k ∈ ss_gridK m, ((ss_rhoMeas V p v (ss_gridZ m k)).prod
        (μ_p.restrict (ss_gridI m k))).map (fun q : Vec n × ℝ => Jn q.2 q.1)) +
      (μ₀.prod (μ_p.restrict (ss_gridR m))).map (fun q : Vec n × ℝ => Jn q.2 q.1)
    let lam_m := (∑ k ∈ ss_gridK m, ((ν_cell k).prod
        (μ_p.restrict (ss_gridI m k))).map (fun q : Vec n × ℝ => Jn (S q.2) q.1)) +
      (μ₀.prod (μ_p.restrict (ss_gridR m))).map (fun q : Vec n × ℝ => Jn (S q.2) q.1)
    w2Sq μ_m lam_m ≤
      (∫ z in Ico (-2 : ℝ) 2, p z * (4 * (densitySup p ^ 2 / (p 0 * p (ss_gridStep m z))) *
        (C_1a * scalarDeficit p))) +
      (2 * C_tail_int + 4) * scalarDeficit p := by
  intro μ₀ μ_p ν_cell μ_m lam_m
  obtain ⟨_, _, _, _, _, hμ₀_prob, hμ₀_sq⟩ := ss_slice_props hV (e0 0) (hp_pos 0)
  have hμp_prob : IsProbabilityMeasure μ_p := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_slc.integrable (ae_of_all _ hp_slc.nonneg),
      hp_slc.mass, ENNReal.ofReal_one]
  set H := densitySup p
  set r : ℝ → ℝ := fun z => Real.log (H / p z)
  set M : ℝ → ℝ := fun z => H ^ 2 / (p 0 * p z)
  let B_pos : ℝ → ℝ := fun t => K_t * (1 + r t) ^ 3 * (1 + deriv r t)
  let B_neg : ℝ → ℝ := fun t => K_t * (1 + r t) ^ 3 * (1 - deriv r t)
  let Φ_id : Vec n × ℝ → Vec (n + 1) := fun q => Jn q.2 q.1
  let Φ_lam : Vec n × ℝ → Vec (n + 1) := fun q => Jn (S q.2) q.1
  have hΦid_meas : Measurable Φ_id := measurable_Jn.comp (measurable_snd.prodMk measurable_fst)
  have hΦlam_meas : Measurable Φ_lam :=
    measurable_Jn.comp ((hS_cont.measurable.comp measurable_snd).prodMk measurable_fst)
  have hN_pos : (0 : ℝ) < (ss_gridN m : ℝ) := by dsimp only [ss_gridN]; positivity
  have hmap_ex : ∀ k : ℤ, ∃ T : Vec n → Vec n, Measurable T ∧
      (ss_rhoMeas V p v (ss_gridZ m k)).map T = ν_cell k ∧
      Integrable (fun y => eucSqNorm (y - T y)) (ss_rhoMeas V p v (ss_gridZ m k)) ∧
      (∫ y, eucSqNorm (y - T y) ∂(ss_rhoMeas V p v (ss_gridZ m k))) =
        w2Sq (ss_rhoMeas V p v (ss_gridZ m k)) (ν_cell k) := fun k => by
    obtain ⟨h1, _, h3, h4, h5, _, _, _⟩ := ss_rho_props hV v (e0 (ss_gridZ m k)) (hp_pos (ss_gridZ m k))
    obtain ⟨T, hTm, hTmap, hTint, hTcost, _⟩ := hVillani.brenier_map (ss_rho V p v (ss_gridZ m k))
      (ν_cell k) (fun y => (h1 y).le) h3 h4 h5 (hνcell_prob k)
      (ss_integrable_of_le_smul (hνcell_le_max k) hμ₀_sq)
    exact ⟨T, hTm, hTmap, (law_int (fun y => (h1 y).le) h3 _).1.2 hTint,
      ((law_int (fun y => (h1 y).le) h3 _).2).trans hTcost⟩
  choose Tk hTk_meas hTk_map hTk_int hTk_cost using hmap_ex
  let Ψk : ℤ → Vec n × ℝ → Vec (n + 1) × Vec (n + 1) := fun k q =>
    (Jn q.2 q.1, Jn (S q.2) (Tk k q.1))
  let ΨR : Vec n × ℝ → Vec (n + 1) × Vec (n + 1) := fun q =>
    (Jn q.2 q.1, Jn (S q.2) q.1)
  have hΨk_meas : ∀ k, Measurable (Ψk k) := fun k =>
    hΦid_meas.prodMk (measurable_Jn.comp ((hS_cont.measurable.comp measurable_snd).prodMk
      ((hTk_meas k).comp measurable_fst)))
  have hΨR_meas : Measurable ΨR := hΦid_meas.prodMk hΦlam_meas
  let piC : Measure (Vec (n + 1) × Vec (n + 1)) :=
    (∑ k ∈ ss_gridK m, ((ss_rhoMeas V p v (ss_gridZ m k)).prod (μ_p.restrict (ss_gridI m k))).map (Ψk k)) +
    (μ₀.prod (μ_p.restrict (ss_gridR m))).map ΨR
  have hpiC_fst : piC.map Prod.fst = μ_m := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA]
    dsimp only [piC, μ_m]
    rw [Measure.add_apply, Measure.add_apply, ss_finset_sum_apply, ss_finset_sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Measure.map_apply (hΨk_meas k) (measurable_fst hA), Measure.map_apply hΦid_meas hA]; rfl
    · rw [Measure.map_apply hΨR_meas (measurable_fst hA), Measure.map_apply hΦid_meas hA]; rfl
  have hpiC_snd : piC.map Prod.snd = lam_m := by
    ext A hA
    rw [Measure.map_apply measurable_snd hA]
    dsimp only [piC, lam_m]
    rw [Measure.add_apply, Measure.add_apply, ss_finset_sum_apply, ss_finset_sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      haveI : IsProbabilityMeasure (ss_rhoMeas V p v (ss_gridZ m k)) :=
        (ss_rho_props hV v (e0 (ss_gridZ m k)) (hp_pos (ss_gridZ m k))).2.2.2.2.2.1
      have hcomp : Prod.snd ∘ Ψk k = Φ_lam ∘ Prod.map (Tk k) id := rfl
      rw [← Measure.map_apply measurable_snd hA, Measure.map_map measurable_snd (hΨk_meas k),
        hcomp, ← Measure.map_map hΦlam_meas ((hTk_meas k).prodMap measurable_id),
        ← Measure.map_prod_map _ _ (hTk_meas k) measurable_id, hTk_map k, Measure.map_id]
    · rw [Measure.map_apply hΨR_meas (measurable_snd hA), Measure.map_apply hΦlam_meas hA]; rfl
  have hpiC_prob : IsProbabilityMeasure piC := by
    constructor
    have h1 : μ_m univ = 1 := measure_univ
    rw [← hpiC_fst, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h1
    exact h1
  have hzS_μp : Integrable (fun z : ℝ => (z - S z) ^ 2) μ_p := by
    have hmeas_p : AEMeasurable (fun z => ENNReal.ofReal (p z)) volume :=
      hp_slc.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    dsimp only [μ_p]
    rw [integrable_withDensity_iff_integrable_smul₀' hmeas_p
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact hS_cost_int.congr (ae_of_all _ fun z => by
      dsimp only; rw [ENNReal.toReal_ofReal (hp_pos z).le, smul_eq_mul, mul_comm])
  have hcost_k_int : ∀ k ∈ ss_gridK m, Integrable (fun w : Vec (n + 1) × Vec (n + 1) =>
      eucSqNorm (w.1 - w.2))
      (((ss_rhoMeas V p v (ss_gridZ m k)).prod (μ_p.restrict (ss_gridI m k))).map (Ψk k)) := fun k _ => by
    haveI : IsProbabilityMeasure (ss_rhoMeas V p v (ss_gridZ m k)) :=
      (ss_rho_props hV v (e0 (ss_gridZ m k)) (hp_pos (ss_gridZ m k))).2.2.2.2.2.1
    refine (integrable_map_measure measurable_cost.aestronglyMeasurable
      (hΨk_meas k).aemeasurable).2 ?_
    have heq : (fun q : Vec n × ℝ => eucSqNorm (Jn q.2 q.1 - Jn (S q.2) (Tk k q.1))) =
        fun q => eucSqNorm (q.1 - Tk k q.1) + (q.2 - S q.2) ^ 2 := by
      ext q
      have hsub : Jn q.2 q.1 - Jn (S q.2) (Tk k q.1) = Jn (q.2 - S q.2) (q.1 - Tk k q.1) := by
        funext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp [Jn_cast]
        · obtain rfl : i = 0 := Subsingleton.elim _ _; simp [Jn_last]
      rw [hsub, Jn_sq]
    change Integrable (fun q : Vec n × ℝ => eucSqNorm (Jn q.2 q.1 - Jn (S q.2) (Tk k q.1))) _
    rw [heq]
    exact ((hTk_int k).comp_fst _).add ((hzS_μp.mono_measure Measure.restrict_le_self).comp_snd _)
  have hcost_R_int : Integrable (fun w : Vec (n + 1) × Vec (n + 1) => eucSqNorm (w.1 - w.2))
      ((μ₀.prod (μ_p.restrict (ss_gridR m))).map ΨR) := by
    refine (integrable_map_measure measurable_cost.aestronglyMeasurable hΨR_meas.aemeasurable).2 ?_
    have heq : (fun q : Vec n × ℝ => eucSqNorm (Jn q.2 q.1 - Jn (S q.2) q.1)) =
        fun q => (q.2 - S q.2) ^ 2 := by
      ext q
      have hsub : Jn q.2 q.1 - Jn (S q.2) q.1 = Jn (q.2 - S q.2) 0 := by
        funext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp [Jn_cast]
        · obtain rfl : i = 0 := Subsingleton.elim _ _; simp [Jn_last]
      rw [hsub, Jn_sq, eucSqNorm_zero, zero_add]
    change Integrable (fun q : Vec n × ℝ => eucSqNorm (Jn q.2 q.1 - Jn (S q.2) q.1)) _
    rw [heq]
    exact (hzS_μp.mono_measure Measure.restrict_le_self).comp_snd _
  have hpiC_int : Integrable (fun w : Vec (n + 1) × Vec (n + 1) => eucSqNorm (w.1 - w.2)) piC :=
    (ss_integrable_finset_sum (ss_gridK m) _ hcost_k_int).add_measure hcost_R_int
  have hle_piC : w2Sq μ_m lam_m ≤ ∫ w, eucSqNorm (w.1 - w.2) ∂piC :=
    w2SqWith_le_of_coupling (fun _ _ => eucSqNorm_nonneg _) piC hpiC_fst hpiC_snd hpiC_int
  have hpiC_val : (∫ w, eucSqNorm (w.1 - w.2) ∂piC) =
      (∑ k ∈ ss_gridK m, (μ_p (ss_gridI m k)).toReal * w2Sq (ss_rhoMeas V p v (ss_gridZ m k)) (ν_cell k)) +
      ∫ z : ℝ, (z - S z) ^ 2 ∂μ_p := by
    rw [integral_add_measure (ss_integrable_finset_sum (ss_gridK m) _ hcost_k_int) hcost_R_int,
      ss_integral_finset_sum (ss_gridK m) _ hcost_k_int]
    have htk : ∀ k ∈ ss_gridK m,
        (∫ w, eucSqNorm (w.1 - w.2) ∂(((ss_rhoMeas V p v (ss_gridZ m k)).prod
          (μ_p.restrict (ss_gridI m k))).map (Ψk k))) =
        (μ_p (ss_gridI m k)).toReal * w2Sq (ss_rhoMeas V p v (ss_gridZ m k)) (ν_cell k) +
        ∫ z in ss_gridI m k, (z - S z) ^ 2 ∂μ_p := fun k _ => by
      haveI : IsProbabilityMeasure (ss_rhoMeas V p v (ss_gridZ m k)) :=
        (ss_rho_props hV v (e0 (ss_gridZ m k)) (hp_pos (ss_gridZ m k))).2.2.2.2.2.1
      rw [integral_map (hΨk_meas k).aemeasurable measurable_cost.aestronglyMeasurable]
      have heq : (fun q : Vec n × ℝ => eucSqNorm (Jn q.2 q.1 - Jn (S q.2) (Tk k q.1))) =
          fun q => eucSqNorm (q.1 - Tk k q.1) + (q.2 - S q.2) ^ 2 := by
        ext q
        have hsub : Jn q.2 q.1 - Jn (S q.2) (Tk k q.1) = Jn (q.2 - S q.2) (q.1 - Tk k q.1) := by
          funext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
          · simp [Jn_cast]
          · obtain rfl : i = 0 := Subsingleton.elim _ _; simp [Jn_last]
        rw [hsub, Jn_sq]
      change (∫ q : Vec n × ℝ, eucSqNorm (Jn q.2 q.1 - Jn (S q.2) (Tk k q.1)) ∂_) = _
      rw [heq, integral_add ((hTk_int k).comp_fst _)
          ((hzS_μp.mono_measure Measure.restrict_le_self).comp_snd _),
        integral_prod _ ((hTk_int k).comp_fst _),
        integral_prod_symm _ ((hzS_μp.mono_measure Measure.restrict_le_self).comp_snd _)]
      simp only [integral_const, Measure.restrict_apply_univ, Measure.real, smul_eq_mul,
        measure_univ, ENNReal.toReal_one, one_mul, integral_const_mul, hTk_cost k]
    have htR : (∫ w, eucSqNorm (w.1 - w.2) ∂((μ₀.prod (μ_p.restrict (ss_gridR m))).map ΨR)) =
        ∫ z in ss_gridR m, (z - S z) ^ 2 ∂μ_p := by
      rw [integral_map hΨR_meas.aemeasurable measurable_cost.aestronglyMeasurable]
      have heq : (fun q : Vec n × ℝ => eucSqNorm (Jn q.2 q.1 - Jn (S q.2) q.1)) =
          fun q => (q.2 - S q.2) ^ 2 := by
        ext q
        have hsub : Jn q.2 q.1 - Jn (S q.2) q.1 = Jn (q.2 - S q.2) 0 := by
          funext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
          · simp [Jn_cast]
          · obtain rfl : i = 0 := Subsingleton.elim _ _; simp [Jn_last]
        rw [hsub, Jn_sq, eucSqNorm_zero, zero_add]
      change (∫ q : Vec n × ℝ, eucSqNorm (Jn q.2 q.1 - Jn (S q.2) q.1) ∂_) = _
      rw [heq, integral_prod_symm _ ((hzS_μp.mono_measure Measure.restrict_le_self).comp_snd _)]
      simp only [integral_const, probReal_univ, one_smul]
    rw [Finset.sum_congr rfl htk, Finset.sum_add_distrib, htR, add_assoc]
    congr 1
    have hI_meas : ∀ k, MeasurableSet (ss_gridI m k) := fun _ => measurableSet_Ico
    rw [← integral_biUnion_finset (ss_gridK m) (fun k _ => hI_meas k) hcell_disj
        (fun _ _ => hzS_μp.integrableOn),
      hcell_union]
    dsimp only [ss_gridR]
    rw [← setIntegral_union disjoint_compl_right measurableSet_Ico.compl hzS_μp.integrableOn
        hzS_μp.integrableOn, union_compl_self, Measure.restrict_univ]
  have hμp_cell_val : ∀ k, (μ_p (ss_gridI m k)).toReal = ∫ z in ss_gridI m k, p z := fun k => by
    dsimp only [μ_p, ss_gridI]
    rw [withDensity_apply _ measurableSet_Ico,
      ← ofReal_integral_eq_lintegral_ofReal hp_slc.integrable.integrableOn (ae_of_all _ hp_slc.nonneg),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun z _ => (hp_pos z).le)]
  let f_cell : ℝ → ℝ := fun z =>
    if z ∈ Ico (-2 : ℝ) 2 then p z * (4 * M (ss_gridStep m z) * (C_1a * scalarDeficit p))
    else if 2 ≤ z then p z * B_pos z else p z * B_neg z
  have hfcell_int_all : Integrable f_cell volume := by
    have h1 : IntegrableOn (fun z => p z * (4 * M (ss_gridStep m z) * (C_1a * scalarDeficit p)))
        (Ico (-2 : ℝ) 2) volume := by
      refine (hp_slc.integrable.const_mul (4 * M_max * (C_1a * scalarDeficit p))).integrableOn.mono' ?_ ?_
      · have hm_step : Measurable (ss_gridStep m) :=
          (measurable_of_countable (ss_gridZ m)).comp (Int.measurable_floor.comp (measurable_id.mul_const _))
        exact (hp_cont.measurable.mul (((hM_cont.measurable.comp hm_step).const_mul 4).mul_const _)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
        have hMle := hz_max _ (abs_le.mp ((hzstep_abs z).trans (abs_le.mpr ⟨hz.1, hz.2.le⟩)))
        rw [Real.norm_of_nonneg (mul_nonneg (hp_pos z).le
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hM_ge1 (ss_gridStep m z)]))
            (mul_nonneg hC1a hd_nn)))]
        have hle' : 4 * M (ss_gridStep m z) * (C_1a * scalarDeficit p) ≤
            4 * M_max * (C_1a * scalarDeficit p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by norm_num))
            (mul_nonneg hC1a hd_nn)
        have := mul_le_mul_of_nonneg_left hle' (hp_pos z).le
        linarith
    have heq : f_cell =
        ((Ico (-2 : ℝ) 2).indicator (fun z => p z * (4 * M (ss_gridStep m z) * (C_1a * scalarDeficit p))) +
        (Ici (2 : ℝ)).indicator (fun z => p z * B_pos z)) +
        (Iio (-2 : ℝ)).indicator (fun z => p z * B_neg z) := by
      ext z; dsimp only [f_cell, Pi.add_apply]
      by_cases h1 : z ∈ Ico (-2 : ℝ) 2
      · have h2 : ¬ 2 ≤ z := not_le.mpr h1.2
        have h3 : ¬ z < -2 := not_lt.mpr h1.1
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, h3]
      · by_cases h2 : 2 ≤ z
        · have h3 : ¬ z < -2 := by linarith
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, h3]
        · have h3 : z < -2 := by by_contra hn; push Not at hn; exact h1 ⟨hn, lt_of_not_ge h2⟩
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, h3]
    rw [heq]
    exact (((integrable_indicator_iff measurableSet_Ico).mpr h1).add
      ((integrable_indicator_iff measurableSet_Ici).mpr htail_pos_int)).add
      ((integrable_indicator_iff measurableSet_Iio).mpr (htail_neg_int.mono_set Iio_subset_Iic_self))
  have hcell_bound : ∀ k ∈ ss_gridK m,
      (μ_p (ss_gridI m k)).toReal * w2Sq (ss_rhoMeas V p v (ss_gridZ m k)) (ν_cell k) ≤
      ∫ z in ss_gridI m k, f_cell z := by
    intro k _
    rw [hμp_cell_val k, ← integral_mul_const]
    have hcell_le : ∀ z ∈ ss_gridI m k,
        p z * w2Sq (ss_rhoMeas V p v (ss_gridZ m k)) (ν_cell k) ≤ f_cell z := by
      intro z hz
      have hzeq := hzstep_eq k z hz
      obtain ⟨hz1, hz2⟩ := hz
      dsimp only [ss_gridH] at hz1 hz2
      rw [mul_one_div, div_le_iff₀ hN_pos] at hz1
      rw [mul_one_div, lt_div_iff₀ hN_pos] at hz2
      by_cases hk_in : -2 * (ss_gridN m : ℤ) ≤ k ∧ k < 2 * (ss_gridN m : ℤ)
      · have hz2' : z ∈ Ico (-2 : ℝ) 2 := by
          have h1' : -2 * (ss_gridN m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_in.1
          have h2' : (k : ℝ) + 1 ≤ 2 * (ss_gridN m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk_in.2
          exact ⟨by nlinarith [hN_pos], by nlinarith [hN_pos]⟩
        have hzc2 : ss_gridZ m k ∈ Icc (-2 : ℝ) 2 := by
          rw [← hzeq]; exact abs_le.mp ((hzstep_abs z).trans (abs_le.mpr ⟨hz2'.1, hz2'.2.le⟩))
        dsimp only [ν_cell, f_cell]; rw [if_pos hk_in, if_pos hz2', hzeq]
        exact mul_le_mul_of_nonneg_left (hmid_cost (ss_gridZ m k) hzc2) (hp_pos z).le
      · have hz_not : z ∉ Ico (-2 : ℝ) 2 := by
          intro h2
          have hk_eq : ⌊z * (ss_gridN m : ℝ)⌋ = k := Int.floor_eq_iff.mpr ⟨hz1, hz2⟩
          have hlo : (((-2 * (ss_gridN m : ℤ) : ℤ) : ℝ)) ≤ z * (ss_gridN m : ℝ) := by push_cast; nlinarith [hN_pos, h2.1]
          have hhi : z * (ss_gridN m : ℝ) < (((2 * (ss_gridN m : ℤ) : ℤ) : ℝ)) := by push_cast; nlinarith [hN_pos, h2.2]
          exact hk_in ⟨by rw [← hk_eq]; exact Int.le_floor.mpr hlo,
            by rw [← hk_eq]; exact Int.floor_lt.mpr hhi⟩
        dsimp only [ν_cell, f_cell]; rw [if_neg hk_in, if_neg hz_not]
        by_cases hk_pos : 2 * (ss_gridN m : ℤ) ≤ k
        · have hk0 : (0 : ℤ) ≤ k := le_trans (by positivity) hk_pos
          have hzc_ge2 : 2 ≤ ss_gridZ m k := by
            dsimp only [ss_gridZ]; rw [if_pos hk0]
            have h1 : 2 * (ss_gridN m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
            dsimp only [ss_gridH]; rw [mul_one_div, le_div_iff₀ hN_pos]; linarith
          have hz_ge : ss_gridZ m k ≤ z := by
            dsimp only [ss_gridZ]; rw [if_pos hk0]
            dsimp only [ss_gridH]; rw [mul_one_div, div_le_iff₀ hN_pos]; exact hz1
          have hz_ge2 : 2 ≤ z := hzc_ge2.trans hz_ge
          rw [if_pos hz_ge2]
          exact mul_le_mul_of_nonneg_left
            ((htail_pos_pt _ hzc_ge2).trans (hBpos_mono hzc_ge2 hz_ge2 hz_ge)) (hp_pos z).le
        · push Not at hk_pos
          have hk_neg : k < -2 * (ss_gridN m : ℤ) := by omega
          have hk_lt0 : ¬ (0 : ℤ) ≤ k := by omega
          have hzc_le : ss_gridZ m k ≤ -2 := by
            dsimp only [ss_gridZ]; rw [if_neg hk_lt0]
            have h1 : (k : ℝ) + 1 ≤ -2 * (ss_gridN m : ℝ) := by
              exact_mod_cast Int.add_one_le_iff.mpr hk_neg
            dsimp only [ss_gridH]; rw [mul_one_div, div_le_iff₀ hN_pos]; linarith
          have hz_le : z ≤ ss_gridZ m k := by
            dsimp only [ss_gridZ]; rw [if_neg hk_lt0]
            dsimp only [ss_gridH]; rw [mul_one_div, le_div_iff₀ hN_pos]; exact hz2.le
          have hz_not2 : ¬ 2 ≤ z := by linarith
          rw [if_neg hz_not2]
          exact mul_le_mul_of_nonneg_left
            ((htail_neg_pt _ hzc_le).trans (hBneg_anti (hz_le.trans hzc_le) hzc_le hz_le))
            (hp_pos z).le
    exact setIntegral_mono_on (hp_slc.integrable.mul_const _).integrableOn hfcell_int_all.integrableOn
      measurableSet_Ico hcell_le
  have hfcell_nn : ∀ z, 0 ≤ f_cell z := fun z => by
    dsimp only [f_cell]; split_ifs with h1 h2
    · exact mul_nonneg (hp_pos z).le (mul_nonneg (mul_nonneg (by norm_num)
        (by linarith [hM_ge1 (ss_gridStep m z)])) (mul_nonneg hC1a hd_nn))
    · exact mul_nonneg (hp_pos z).le ((w2Sq_nonneg _ _).trans (htail_pos_pt z h2))
    · have hz3 : z ≤ -2 := by by_contra hn; push Not at hn; exact h1 ⟨hn.le, lt_of_not_ge h2⟩
      exact mul_nonneg (hp_pos z).le ((w2Sq_nonneg _ _).trans (htail_neg_pt z hz3))
  have hsum_le : (∑ k ∈ ss_gridK m, (μ_p (ss_gridI m k)).toReal *
      w2Sq (ss_rhoMeas V p v (ss_gridZ m k)) (ν_cell k)) ≤ ∫ z : ℝ, f_cell z := by
    calc ∑ k ∈ ss_gridK m, (μ_p (ss_gridI m k)).toReal *
            w2Sq (ss_rhoMeas V p v (ss_gridZ m k)) (ν_cell k)
        ≤ ∑ k ∈ ss_gridK m, ∫ z in ss_gridI m k, f_cell z := Finset.sum_le_sum hcell_bound
      _ = ∫ z in (⋃ k ∈ ss_gridK m, ss_gridI m k), f_cell z :=
          (integral_biUnion_finset (ss_gridK m) (fun _ _ => measurableSet_Ico) hcell_disj
            (fun _ _ => hfcell_int_all.integrableOn)).symm
      _ ≤ ∫ z : ℝ, f_cell z := setIntegral_le_integral hfcell_int_all (ae_of_all _ hfcell_nn)
  have hfcell_eval : (∫ z : ℝ, f_cell z) ≤
      (∫ z in Ico (-2 : ℝ) 2, p z * (4 * M (ss_gridStep m z) * (C_1a * scalarDeficit p))) +
      2 * C_tail_int * scalarDeficit p := by
    have h1 : IntegrableOn (fun z => p z * (4 * M (ss_gridStep m z) * (C_1a * scalarDeficit p)))
        (Ico (-2 : ℝ) 2) volume :=
      hfcell_int_all.integrableOn.congr_fun (fun z hz => by dsimp only [f_cell]; rw [if_pos hz])
        measurableSet_Ico
    have heq : f_cell =
        ((Ico (-2 : ℝ) 2).indicator (fun z => p z * (4 * M (ss_gridStep m z) * (C_1a * scalarDeficit p))) +
        (Ici (2 : ℝ)).indicator (fun z => p z * B_pos z)) +
        (Iio (-2 : ℝ)).indicator (fun z => p z * B_neg z) := by
      ext z; dsimp only [f_cell, Pi.add_apply]
      by_cases h1 : z ∈ Ico (-2 : ℝ) 2
      · have h2 : ¬ 2 ≤ z := not_le.mpr h1.2
        have h3 : ¬ z < -2 := not_lt.mpr h1.1
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, h3]
      · by_cases h2 : 2 ≤ z
        · have h3 : ¬ z < -2 := by linarith
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, h3]
        · have h3 : z < -2 := by by_contra hn; push Not at hn; exact h1 ⟨hn, lt_of_not_ge h2⟩
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, h3]
    have h1' : Integrable (fun z => (Ico (-2 : ℝ) 2).indicator
        (fun z => p z * (4 * M (ss_gridStep m z) * (C_1a * scalarDeficit p))) z) volume :=
      (integrable_indicator_iff measurableSet_Ico).mpr h1
    have h2' : Integrable (fun z => (Ici (2 : ℝ)).indicator (fun z => p z * B_pos z) z) volume :=
      (integrable_indicator_iff measurableSet_Ici).mpr htail_pos_int
    have h3' : Integrable (fun z => (Iio (-2 : ℝ)).indicator (fun z => p z * B_neg z) z) volume :=
      (integrable_indicator_iff measurableSet_Iio).mpr (htail_neg_int.mono_set Iio_subset_Iic_self)
    have h12' : Integrable (fun z =>
        (Ico (-2 : ℝ) 2).indicator (fun z => p z * (4 * M (ss_gridStep m z) * (C_1a * scalarDeficit p))) z +
        (Ici (2 : ℝ)).indicator (fun z => p z * B_pos z) z) volume := h1'.add h2'
    have heq' : (∫ z : ℝ, f_cell z) = ∫ z : ℝ,
        (((Ico (-2 : ℝ) 2).indicator (fun z => p z * (4 * M (ss_gridStep m z) * (C_1a * scalarDeficit p))) z +
        (Ici (2 : ℝ)).indicator (fun z => p z * B_pos z) z) +
        (Iio (-2 : ℝ)).indicator (fun z => p z * B_neg z) z) := by
      rw [heq]; rfl
    have hIio_le : (∫ z in Iio (-2 : ℝ), p z * B_neg z) ≤ ∫ z in Iic (-2 : ℝ), p z * B_neg z :=
      setIntegral_mono_set htail_neg_int
        ((ae_restrict_mem measurableSet_Iic).mono fun z hz =>
          mul_nonneg (hp_pos z).le ((w2Sq_nonneg _ _).trans (htail_neg_pt z hz)))
        (Eventually.of_forall Iio_subset_Iic_self)
    rw [heq', integral_add h12' h3', integral_add h1' h2',
      integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ici,
      integral_indicator measurableSet_Iio]
    linarith [htail_pos_bd, htail_neg_bd, hIio_le]
  have hS_μp_val : (∫ z : ℝ, (z - S z) ^ 2 ∂μ_p) = ∫ z : ℝ, (z - S z) ^ 2 * p z := by
    have hmeas_p : AEMeasurable (fun z => ENNReal.ofReal (p z)) volume :=
      hp_slc.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    dsimp only [μ_p]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas_p
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun z => by
      dsimp only; rw [ENNReal.toReal_ofReal (hp_pos z).le, smul_eq_mul, mul_comm])
  linarith [hle_piC, hpiC_val, hsum_le, hfcell_eval, hS_μp_val, hS_cost_bd]

/-- Finite-grid approximation convergence `w2Sq (lam_m m) lam → 0` via `hW2Conv`. -/
private theorem ss_joint_grid_lam_lim
    (hW2Conv : VillaniW2Convergence)
    {n : ℕ} {μ₀ : Measure (Vec n)} (hμ₀_prob : IsProbabilityMeasure μ₀)
    (hμ₀_sq : Integrable (fun y => eucSqNorm y) μ₀)
    {μ_p : Measure ℝ} (hμp_prob : IsProbabilityMeasure μ_p) (hμp_2 : μ_p {2} = 0)
    {S : ℝ → ℝ} (hS_cont : Continuous S) (hS_sq_le : ∀ z, (S z) ^ 2 ≤ 3)
    {ν : ℝ → Measure (Vec n)} {M : ℝ → ℝ} {M_max : ℝ} (hMmax_ge1 : 1 ≤ M_max)
    (hz_max : ∀ z ∈ Icc (-2 : ℝ) 2, M z ≤ M_max)
    (hν_opt : ∀ z ∈ Icc (-2 : ℝ) 2, IsProbabilityMeasure (ν z) ∧ ν z ≤ ENNReal.ofReal (M z) • μ₀)
    (hν_weak : ∀ z ∈ Icc (-2 : ℝ) 2, ∀ φ : BoundedContinuousFunction (Vec n) ℝ,
      ContinuousWithinAt (fun w => ∫ x, φ x ∂(ν w)) (Icc (-2 : ℝ) 2) z)
    (hν_sq : ∀ z ∈ Icc (-2 : ℝ) 2,
      ContinuousWithinAt (fun w => ∫ x, eucSqNorm x ∂(ν w)) (Icc (-2 : ℝ) 2) z)
    {lam : Measure (Vec (n + 1))} (hlam_prob : IsProbabilityMeasure lam)
    (hlam_sq : Integrable (fun w => eucSqNorm w) lam)
    (hlam_int : ∀ (F : Vec (n + 1) → ℝ), Integrable F lam →
      (∫ w, F w ∂lam) = ∫ z : ℝ, (∫ y : Vec n, F (Jn (S z) y) ∂(if z ∈ Icc (-2 : ℝ) 2 then ν z else μ₀)) ∂μ_p)
    (hcell_disj : ∀ m, Set.PairwiseDisjoint (ss_gridK m : Set ℤ) (ss_gridI m))
    (hcell_union : ∀ m, (⋃ k ∈ ss_gridK m, ss_gridI m k) = Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ)))
    (hzstep_eq : ∀ m k, ∀ z ∈ ss_gridI m k, ss_gridStep m z = ss_gridZ m k)
    (hzstep_dist : ∀ m z, |ss_gridStep m z - z| ≤ ss_gridH m)
    (hzstep_abs : ∀ m z, |ss_gridStep m z| ≤ |z|)
    (hνcell_prob : ∀ m k, IsProbabilityMeasure
      (if -2 * (ss_gridN m : ℤ) ≤ k ∧ k < 2 * (ss_gridN m : ℤ) then ν (ss_gridZ m k) else μ₀))
    (hνcell_le_max : ∀ m k,
      (if -2 * (ss_gridN m : ℤ) ≤ k ∧ k < 2 * (ss_gridN m : ℤ) then ν (ss_gridZ m k) else μ₀) ≤
        ENNReal.ofReal M_max • μ₀)
    (hlamm_prob : ∀ m, IsProbabilityMeasure
      ((∑ k ∈ ss_gridK m, ((if -2 * (ss_gridN m : ℤ) ≤ k ∧ k < 2 * (ss_gridN m : ℤ)
          then ν (ss_gridZ m k) else μ₀).prod (μ_p.restrict (ss_gridI m k))).map
            (fun q : Vec n × ℝ => Jn (S q.2) q.1)) +
        (μ₀.prod (μ_p.restrict (ss_gridR m))).map (fun q : Vec n × ℝ => Jn (S q.2) q.1)))
    (hlamm_sq : ∀ m, Integrable (fun w => eucSqNorm w)
      ((∑ k ∈ ss_gridK m, ((if -2 * (ss_gridN m : ℤ) ≤ k ∧ k < 2 * (ss_gridN m : ℤ)
          then ν (ss_gridZ m k) else μ₀).prod (μ_p.restrict (ss_gridI m k))).map
            (fun q : Vec n × ℝ => Jn (S q.2) q.1)) +
        (μ₀.prod (μ_p.restrict (ss_gridR m))).map (fun q : Vec n × ℝ => Jn (S q.2) q.1))) :
    let ν_cell : ℕ → ℤ → Measure (Vec n) := fun m k =>
      if -2 * (ss_gridN m : ℤ) ≤ k ∧ k < 2 * (ss_gridN m : ℤ) then ν (ss_gridZ m k) else μ₀
    let lam_m : ℕ → Measure (Vec (n + 1)) := fun m =>
      (∑ k ∈ ss_gridK m, ((ν_cell m k).prod (μ_p.restrict (ss_gridI m k))).map
        (fun q : Vec n × ℝ => Jn (S q.2) q.1)) +
      (μ₀.prod (μ_p.restrict (ss_gridR m))).map (fun q : Vec n × ℝ => Jn (S q.2) q.1)
    Tendsto (fun m => w2Sq (lam_m m) lam) atTop (𝓝 0) := by
  intro ν_cell lam_m
  let Φ_lam : Vec n × ℝ → Vec (n + 1) := fun q => Jn (S q.2) q.1
  have hΦlam_meas : Measurable Φ_lam :=
    measurable_Jn.comp ((hS_cont.measurable.comp measurable_snd).prodMk measurable_fst)
  have hN_pos : ∀ m, (0 : ℝ) < (ss_gridN m : ℝ) := fun m => by dsimp only [ss_gridN]; positivity
  let ν_step : ℕ → ℝ → Measure (Vec n) := fun m z =>
    if z ∈ Ico (-2 : ℝ) 2 then ν (ss_gridStep m z) else μ₀
  have hνcell_eq : ∀ m k, k ∈ ss_gridK m → ∀ z ∈ ss_gridI m k, ν_cell m k = ν_step m z := by
    intro m k _ z hz
    have hk_eq : ⌊z * (ss_gridN m : ℝ)⌋ = k := by
      rw [Int.floor_eq_iff]
      obtain ⟨hz1, hz2⟩ := hz
      dsimp only [ss_gridH] at hz1 hz2
      rw [mul_one_div, div_le_iff₀ (hN_pos m)] at hz1
      rw [mul_one_div, lt_div_iff₀ (hN_pos m)] at hz2
      exact ⟨hz1, hz2⟩
    have hiff : (-2 * (ss_gridN m : ℤ) ≤ k ∧ k < 2 * (ss_gridN m : ℤ)) ↔ z ∈ Ico (-2 : ℝ) 2 := by
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : -2 * (ss_gridN m : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
        have h2' : (k : ℝ) + 1 ≤ 2 * (ss_gridN m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h2
        obtain ⟨hz1, hz2⟩ := hz
        dsimp only [ss_gridH] at hz1 hz2
        rw [mul_one_div, div_le_iff₀ (hN_pos m)] at hz1
        rw [mul_one_div, lt_div_iff₀ (hN_pos m)] at hz2
        exact ⟨by nlinarith [hN_pos m], by nlinarith [hN_pos m]⟩
      · rintro ⟨h1, h2⟩
        have hlo : (((-2 * (ss_gridN m : ℤ) : ℤ) : ℝ)) ≤ z * (ss_gridN m : ℝ) := by
          push_cast; nlinarith [hN_pos m]
        have hhi : z * (ss_gridN m : ℝ) < (((2 * (ss_gridN m : ℤ) : ℤ) : ℝ)) := by
          push_cast; nlinarith [hN_pos m]
        rw [← hk_eq]
        exact ⟨Int.le_floor.mpr hlo, Int.floor_lt.mpr hhi⟩
    dsimp only [ν_cell, ν_step]
    rw [hzstep_eq m k z hz]
    by_cases hc : z ∈ Ico (-2 : ℝ) 2
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  have hfin_cell : ∀ m k, IsFiniteMeasure
      (((ν_cell m k).prod (μ_p.restrict (ss_gridI m k))).map Φ_lam) := fun m k => by
    haveI := hνcell_prob m k
    exact ⟨by
      rw [Measure.map_apply hΦlam_meas MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
        Measure.prod_prod, measure_univ, one_mul, Measure.restrict_apply_univ]
      exact measure_lt_top μ_p (ss_gridI m k)⟩
  have hfin_R : ∀ m, IsFiniteMeasure ((μ₀.prod (μ_p.restrict (ss_gridR m))).map Φ_lam) := fun m =>
    ⟨by
      rw [Measure.map_apply hΦlam_meas MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
        Measure.prod_prod, measure_univ, one_mul, Measure.restrict_apply_univ]
      exact measure_lt_top μ_p (ss_gridR m)⟩
  have hlamm_eval : ∀ m (F : Vec (n + 1) → ℝ),
      (∀ k ∈ ss_gridK m, Integrable F (((ν_cell m k).prod (μ_p.restrict (ss_gridI m k))).map Φ_lam)) →
      Integrable F ((μ₀.prod (μ_p.restrict (ss_gridR m))).map Φ_lam) →
      (∫ w, F w ∂(lam_m m)) = ∫ z : ℝ, (∫ y : Vec n, F (Jn (S z) y) ∂(ν_step m z)) ∂μ_p ∧
      AEStronglyMeasurable (fun z : ℝ => ∫ y : Vec n, F (Jn (S z) y) ∂(ν_step m z)) μ_p := by
    intro m F hFk hFR
    have hI_meas : ∀ k, MeasurableSet (ss_gridI m k) := fun _ => measurableSet_Ico
    have hR_meas : MeasurableSet (ss_gridR m) := measurableSet_Ico.compl
    have hpiece_int : ∀ k ∈ ss_gridK m, IntegrableOn
        (fun z => ∫ y : Vec n, F (Jn (S z) y) ∂(ν_step m z)) (ss_gridI m k) μ_p := fun k hk => by
      have := hνcell_prob m k
      have hF_in : Integrable (fun q : Vec n × ℝ => F (Jn (S q.2) q.1))
          ((ν_cell m k).prod (μ_p.restrict (ss_gridI m k))) :=
        (integrable_map_measure (hFk k hk).aestronglyMeasurable hΦlam_meas.aemeasurable).1 (hFk k hk)
      refine hF_in.integral_prod_right.congr ?_
      filter_upwards [ae_restrict_mem (hI_meas k)] with z hz
      rw [hνcell_eq m k hk z hz]
    have hR_int : IntegrableOn (fun z => ∫ y : Vec n, F (Jn (S z) y) ∂(ν_step m z)) (ss_gridR m) μ_p := by
      have hF_in : Integrable (fun q : Vec n × ℝ => F (Jn (S q.2) q.1))
          (μ₀.prod (μ_p.restrict (ss_gridR m))) :=
        (integrable_map_measure hFR.aestronglyMeasurable hΦlam_meas.aemeasurable).1 hFR
      refine hF_in.integral_prod_right.congr ?_
      filter_upwards [ae_restrict_mem hR_meas] with z hz
      have hnot2 : z ∉ Ico (-2 : ℝ) 2 := fun h2 => hz ⟨by linarith [h2.1], by linarith [h2.2]⟩
      dsimp only [ν_step]; rw [if_neg hnot2]
    have hI_int : IntegrableOn (fun z => ∫ y : Vec n, F (Jn (S z) y) ∂(ν_step m z))
        (Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ))) μ_p := by
      rw [← hcell_union m]; exact integrableOn_finset_iUnion.mpr hpiece_int
    have hall_int : Integrable (fun z => ∫ y : Vec n, F (Jn (S z) y) ∂(ν_step m z)) μ_p := by
      rw [← integrableOn_univ, ← union_compl_self (Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ)))]
      exact hI_int.union hR_int
    refine ⟨?_, hall_int.aestronglyMeasurable⟩
    rw [integral_add_measure (ss_integrable_finset_sum (ss_gridK m) _ hFk) hFR,
      ss_integral_finset_sum (ss_gridK m) _ hFk]
    have hterm : ∀ k ∈ ss_gridK m,
        (∫ w, F w ∂(((ν_cell m k).prod (μ_p.restrict (ss_gridI m k))).map Φ_lam)) =
        ∫ z in ss_gridI m k, (∫ y : Vec n, F (Jn (S z) y) ∂(ν_step m z)) ∂μ_p := fun k hk => by
      have := hνcell_prob m k
      have hF_in : Integrable (fun q : Vec n × ℝ => F (Jn (S q.2) q.1))
          ((ν_cell m k).prod (μ_p.restrict (ss_gridI m k))) :=
        (integrable_map_measure (hFk k hk).aestronglyMeasurable hΦlam_meas.aemeasurable).1 (hFk k hk)
      rw [integral_map hΦlam_meas.aemeasurable (hFk k hk).aestronglyMeasurable,
        integral_prod_symm _ hF_in]
      exact setIntegral_congr_fun (hI_meas k) fun z hz => by rw [hνcell_eq m k hk z hz]
    have hRterm : (∫ w, F w ∂((μ₀.prod (μ_p.restrict (ss_gridR m))).map Φ_lam)) =
        ∫ z in ss_gridR m, (∫ y : Vec n, F (Jn (S z) y) ∂(ν_step m z)) ∂μ_p := by
      have hF_in : Integrable (fun q : Vec n × ℝ => F (Jn (S q.2) q.1))
          (μ₀.prod (μ_p.restrict (ss_gridR m))) :=
        (integrable_map_measure hFR.aestronglyMeasurable hΦlam_meas.aemeasurable).1 hFR
      rw [integral_map hΦlam_meas.aemeasurable hFR.aestronglyMeasurable,
        integral_prod_symm _ hF_in]
      refine setIntegral_congr_fun hR_meas fun z hz => ?_
      have hnot2 : z ∉ Ico (-2 : ℝ) 2 := fun h2 => hz ⟨by linarith [h2.1], by linarith [h2.2]⟩
      dsimp only [ν_step]; rw [if_neg hnot2]
    rw [Finset.sum_congr rfl hterm, hRterm,
      ← integral_biUnion_finset (ss_gridK m) (fun k _ => hI_meas k) (hcell_disj m) hpiece_int,
      hcell_union m]
    dsimp only [ss_gridR]
    rw [← setIntegral_union disjoint_compl_right measurableSet_Ico.compl hI_int hR_int,
      union_compl_self, Measure.restrict_univ]
  have hμp_ne2 : ∀ᵐ z ∂μ_p, z ≠ 2 := compl_mem_ae_iff.mpr hμp_2
  have hzstep_lim : ∀ z : ℝ, Tendsto (fun m => ss_gridStep m z) atTop (𝓝 z) := fun z => by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq]
    calc |ss_gridStep m z - z| ≤ ss_gridH m := hzstep_dist m z
      _ = 1 / ((m : ℝ) + 1) := by dsimp only [ss_gridH, ss_gridN]; push_cast; rfl
  have hzstep_in2 : ∀ m z, z ∈ Ico (-2 : ℝ) 2 → ss_gridStep m z ∈ Icc (-2 : ℝ) 2 := fun m z hz =>
    abs_le.mp ((hzstep_abs m z).trans (abs_le.mpr ⟨hz.1, hz.2.le⟩))
  refine hW2Conv lam_m lam (fun m => ⟨hlamm_prob m, hlamm_sq m⟩) hlam_prob hlam_sq ?_ ?_
  · intro φ
    have hφ_ev := fun m => hlamm_eval m φ
      (fun k _ => by haveI := hfin_cell m k; exact φ.integrable _)
      (by haveI := hfin_R m; exact φ.integrable _)
    rw [hlam_int φ (φ.integrable lam)]
    simp_rw [fun m => (hφ_ev m).1]
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ => ‖φ‖)
      (fun m => (hφ_ev m).2) (integrable_const ‖φ‖)
      (fun m => ae_of_all _ fun z => ?_) ?_
    · haveI : IsProbabilityMeasure (ν_step m z) := by
        dsimp only [ν_step]; split_ifs with hz
        · exact (hν_opt (ss_gridStep m z) (hzstep_in2 m z hz)).1
        · exact hμ₀_prob
      calc ‖∫ y : Vec n, φ (Jn (S z) y) ∂(ν_step m z)‖
          ≤ ∫ y : Vec n, ‖φ (Jn (S z) y)‖ ∂(ν_step m z) := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Vec n, ‖φ‖ ∂(ν_step m z) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun y => BoundedContinuousFunction.norm_coe_le_norm φ (Jn (S z) y))
        _ = ‖φ‖ := by rw [integral_const, probReal_univ, one_smul]
    · filter_upwards [hμp_ne2] with z hz2
      by_cases hzin : z ∈ Ico (-2 : ℝ) 2
      · have hzin' : z ∈ Icc (-2 : ℝ) 2 := ⟨hzin.1, hzin.2.le⟩
        let φ_z : BoundedContinuousFunction (Vec n) ℝ :=
          BoundedContinuousFunction.mkOfBound
            ⟨fun y => φ (Jn (S z) y), φ.continuous.comp (continuous_Jn.comp (Continuous.prodMk_right (S z)))⟩
            (2 * ‖φ‖) fun x y => by
              change |φ (Jn (S z) x) - φ (Jn (S z) y)| ≤ 2 * ‖φ‖
              have h1 := BoundedContinuousFunction.norm_coe_le_norm φ (Jn (S z) x)
              have h2 := BoundedContinuousFunction.norm_coe_le_norm φ (Jn (S z) y)
              rw [Real.norm_eq_abs] at h1 h2
              rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2,
                (abs_le.mp h2).1, (abs_le.mp h2).2]
        have hcont := hν_weak z hzin' φ_z
        have htd : Tendsto (fun m => ss_gridStep m z) atTop (𝓝[Icc (-2 : ℝ) 2] z) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hzstep_lim z)
            (Eventually.of_forall fun m => hzstep_in2 m z hzin)
        have hlim := hcont.tendsto.comp htd
        dsimp only [ν_step]
        simp only [if_pos hzin, if_pos hzin']
        exact hlim
      · have hnot2 : z ∉ Icc (-2 : ℝ) 2 := fun h => hzin ⟨h.1, lt_of_le_of_ne h.2 hz2⟩
        dsimp only [ν_step]
        simp only [if_neg hzin, if_neg hnot2]
        exact tendsto_const_nhds
  · have hsq_ev := fun m => hlamm_eval m eucSqNorm (fun k _ => by
        refine (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable
          hΦlam_meas.aemeasurable).2 ?_
        refine (((ss_integrable_of_le_smul (hνcell_le_max m k) hμ₀_sq).comp_fst _).add
          (integrable_const (3 : ℝ))).mono' (measurable_eucSqNorm.comp hΦlam_meas).aestronglyMeasurable
          (ae_of_all _ fun q => by
            change ‖eucSqNorm (Jn (S q.2) q.1)‖ ≤ eucSqNorm q.1 + 3
            rw [Real.norm_of_nonneg (eucSqNorm_nonneg _), Jn_sq]; linarith [hS_sq_le q.2]))
      (by
        refine (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable
          hΦlam_meas.aemeasurable).2 ?_
        refine ((hμ₀_sq.comp_fst _).add (integrable_const (3 : ℝ))).mono'
          (measurable_eucSqNorm.comp hΦlam_meas).aestronglyMeasurable (ae_of_all _ fun q => by
            change ‖eucSqNorm (Jn (S q.2) q.1)‖ ≤ eucSqNorm q.1 + 3
            rw [Real.norm_of_nonneg (eucSqNorm_nonneg _), Jn_sq]; linarith [hS_sq_le q.2]))
    rw [hlam_int eucSqNorm hlam_sq]
    simp_rw [fun m => (hsq_ev m).1]
    set C_sq := M_max * (∫ y : Vec n, eucSqNorm y ∂μ₀) + 3
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ => C_sq)
      (fun m => (hsq_ev m).2) (integrable_const C_sq)
      (fun m => ae_of_all _ fun z => ?_) ?_
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ => eucSqNorm_nonneg _)]
      have hle_max : ν_step m z ≤ ENNReal.ofReal M_max • μ₀ := by
        dsimp only [ν_step]; split_ifs with hz
        · exact (hν_opt (ss_gridStep m z) (hzstep_in2 m z hz)).2.trans (Measure.le_iff.2 fun s _ => by
            simp only [Measure.smul_apply, smul_eq_mul]
            have := ENNReal.ofReal_le_ofReal (hz_max _ (hzstep_in2 m z hz))
            gcongr)
        · refine Measure.le_iff.2 fun s _ => ?_
          rw [Measure.smul_apply, smul_eq_mul]
          have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M_max := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hMmax_ge1
          calc μ₀ s = 1 * μ₀ s := (one_mul _).symm
            _ ≤ ENNReal.ofReal M_max * μ₀ s := by gcongr
      haveI : IsProbabilityMeasure (ν_step m z) := by
        dsimp only [ν_step]; split_ifs with hz
        · exact (hν_opt (ss_gridStep m z) (hzstep_in2 m z hz)).1
        · exact hμ₀_prob
      have hsq_ν := ss_integrable_of_le_smul hle_max hμ₀_sq
      have heq : (fun y : Vec n => eucSqNorm (Jn (S z) y)) = fun y => eucSqNorm y + (S z) ^ 2 := by
        ext y; exact Jn_sq (S z) y
      rw [heq, integral_add hsq_ν (integrable_const ((S z) ^ 2)), integral_const,
        probReal_univ, one_smul]
      have h1 : (∫ y : Vec n, eucSqNorm y ∂(ν_step m z)) ≤ M_max * ∫ y : Vec n, eucSqNorm y ∂μ₀ := by
        have hl : (∫⁻ y, ENNReal.ofReal (eucSqNorm y) ∂(ν_step m z)) ≤
            ∫⁻ y, ENNReal.ofReal (eucSqNorm y) ∂(ENNReal.ofReal M_max • μ₀) :=
          lintegral_mono' hle_max le_rfl
        rw [lintegral_smul_measure, smul_eq_mul,
          ← ofReal_integral_eq_lintegral_ofReal hsq_ν (ae_of_all _ fun _ => eucSqNorm_nonneg _),
          ← ofReal_integral_eq_lintegral_ofReal hμ₀_sq (ae_of_all _ fun _ => eucSqNorm_nonneg _),
          ← ENNReal.ofReal_mul (by linarith [hMmax_ge1])] at hl
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith [hMmax_ge1])
          (integral_nonneg fun _ => eucSqNorm_nonneg _))).mp hl
      dsimp only [C_sq]; linarith [hS_sq_le z]
    · filter_upwards [hμp_ne2] with z hz2
      by_cases hzin : z ∈ Ico (-2 : ℝ) 2
      · have hzin' : z ∈ Icc (-2 : ℝ) 2 := ⟨hzin.1, hzin.2.le⟩
        have htd : Tendsto (fun m => ss_gridStep m z) atTop (𝓝[Icc (-2 : ℝ) 2] z) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hzstep_lim z)
            (Eventually.of_forall fun m => hzstep_in2 m z hzin)
        have hlim := ((hν_sq z hzin').tendsto.comp htd).add (tendsto_const_nhds (x := (S z) ^ 2))
        dsimp only [ν_step]
        simp only [if_pos hzin, if_pos hzin']
        have hrew : ∀ η : Measure (Vec n), IsProbabilityMeasure η →
            Integrable (fun y => eucSqNorm y) η →
            (∫ y : Vec n, eucSqNorm (Jn (S z) y) ∂η) = (∫ y : Vec n, eucSqNorm y ∂η) + (S z) ^ 2 := by
          intro η _ hη
          have heq : (fun y : Vec n => eucSqNorm (Jn (S z) y)) = fun y => eucSqNorm y + (S z) ^ 2 := by
            ext y; exact Jn_sq (S z) y
          rw [heq, integral_add hη (integrable_const ((S z) ^ 2)), integral_const,
            probReal_univ, one_smul]
        rw [hrew (ν z) (hν_opt z hzin').1 (ss_integrable_of_le_smul (hν_opt z hzin').2 hμ₀_sq)]
        refine hlim.congr fun m => (hrew (ν (ss_gridStep m z))
          (hν_opt (ss_gridStep m z) (hzstep_in2 m z hzin)).1
          (ss_integrable_of_le_smul (hν_opt (ss_gridStep m z) (hzstep_in2 m z hzin)).2 hμ₀_sq)).symm
      · have hnot2 : z ∉ Icc (-2 : ℝ) 2 := fun h => hzin ⟨h.1, lt_of_le_of_ne h.2 hz2⟩
        dsimp only [ν_step]
        simp only [if_neg hzin, if_neg hnot2]
        exact tendsto_const_nhds

set_option maxHeartbeats 800000 in
/-- Finite-grid coupling via `hW2Conv` giving `w2Sq Law(Y, Z) λ ≤ C_lam * d`. -/
private theorem ss_joint_to_lambda
    (hW2Conv : VillaniW2Convergence)
    (hVillani : VillaniSectionInputs)
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    (v : Vec n)
    {ν : ℝ → Measure (Vec n)} {f : ℝ → Vec n → ℝ}
    (hν_opt : ∀ z ∈ Icc (-2 : ℝ) 2, IsProbabilityMeasure (ν z) ∧
      ν z ≤ ENNReal.ofReal (densitySup p ^ 2 / (p 0 * p z)) • lawOfDensity (sliceDensity V p 0))
    (hν_weak : ∀ z ∈ Icc (-2 : ℝ) 2, ∀ φ : BoundedContinuousFunction (Vec n) ℝ,
      ContinuousWithinAt (fun w => ∫ x, φ x ∂(ν w)) (Icc (-2 : ℝ) 2) z)
    (hν_sq : ∀ z ∈ Icc (-2 : ℝ) 2,
      ContinuousWithinAt (fun w => ∫ x, eucSqNorm x ∂(ν w)) (Icc (-2 : ℝ) 2) z)
    (hf_meas : Measurable (Function.uncurry f))
    (hf_spec : ∀ z ∈ Icc (-2 : ℝ) 2,
      (∀ x, 0 ≤ f z x ∧ f z x ≤ densitySup p ^ 2 / (p 0 * p z)) ∧
      ν z = (lawOfDensity (sliceDensity V p 0)).withDensity (fun x => ENNReal.ofReal (f z x)))
    {C_1a K_t C_m : ℝ} (hC1a : 0 ≤ C_1a) (hKt : 0 ≤ K_t) (hCm : 0 < C_m)
    (hmid_cost : ∀ z ∈ Icc (-2 : ℝ) 2,
      w2Sq (ss_rhoMeas V p v z) (ν z) ≤
        4 * (densitySup p ^ 2 / (p 0 * p z)) * (C_1a * scalarDeficit p))
    (htail_pos_pt : ∀ t : ℝ, 2 ≤ t →
      w2Sq (ss_rhoMeas V p v t) (lawOfDensity (sliceDensity V p 0)) ≤
        K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
          (1 + deriv (fun z => Real.log (densitySup p / p z)) t))
    (htail_neg_pt : ∀ t : ℝ, t ≤ -2 →
      w2Sq (ss_rhoMeas V p v t) (lawOfDensity (sliceDensity V p 0)) ≤
        K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
          (1 - deriv (fun z => Real.log (densitySup p / p z)) t))
    (hBpos_mono : MonotoneOn
      (fun t => K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
        (1 + deriv (fun z => Real.log (densitySup p / p z)) t)) (Ici 2))
    (hBneg_anti : AntitoneOn
      (fun t => K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
        (1 - deriv (fun z => Real.log (densitySup p / p z)) t)) (Iic (-2)))
    (htail_pos_int : IntegrableOn
      (fun t => p t * (K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
        (1 + deriv (fun z => Real.log (densitySup p / p z)) t))) (Ici 2) volume)
    (htail_neg_int : IntegrableOn
      (fun t => p t * (K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
        (1 - deriv (fun z => Real.log (densitySup p / p z)) t))) (Iic (-2)) volume)
    {C_tail_int : ℝ}
    (htail_pos_bd : (∫ t in Ici (2 : ℝ), p t * (K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
        (1 + deriv (fun z => Real.log (densitySup p / p z)) t))) ≤ C_tail_int * scalarDeficit p)
    (htail_neg_bd : (∫ t in Iic (-2 : ℝ), p t * (K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
        (1 - deriv (fun z => Real.log (densitySup p / p z)) t))) ≤ C_tail_int * scalarDeficit p)
    (hmom_mean : ∀ z : ℝ,
      Real.sqrt (eucSqNorm (sliceMean V p z)) ≤ C_m * (1 + Real.log (densitySup p / p z)))
    (hmom_cov : ∀ z : ℝ, ∀ u : Vec n, eucSqNorm u = 1 →
      (∫ x, (eucInner u (x - sliceMean V p z)) ^ 2 * sliceDensity V p z x) ≤
        (C_m * (1 + Real.log (densitySup p / p z))) ^ 2) :
    let μ₀ := lawOfDensity (sliceDensity V p 0)
    let f_ext : ℝ → Vec n → ℝ := fun z x => if z ∈ Icc (-2 : ℝ) 2 then f z x else 1
    let F_p : ℝ → ℝ := fun z => ∫ t in Iic z, p t
    let S : ℝ → ℝ := fun z => Real.sqrt 3 * (2 * F_p z - 1)
    let Q : Measure (Vec n × ℝ) :=
      (μ₀.prod volume).withDensity (fun q => ENNReal.ofReal (p q.2 * f_ext q.2 q.1))
    let lam : Measure (Vec (n + 1)) := Q.map (fun q => Jn (S q.2) q.1)
    let sh : Vec (n + 1) → Vec (n + 1) := fun w =>
      Jn (w (Fin.natAdd n 0)) (splitLeft w - w (Fin.natAdd n 0) • v)
    let μ_YZ := (lawOfDensity (fun w => Real.exp (-V w))).map sh
    IsProbabilityMeasure Q ∧
    IsProbabilityMeasure lam ∧
    Integrable (fun w => eucSqNorm w) lam ∧
    w2Sq μ_YZ lam ≤
      (16 * (densitySup p ^ 2 / p 0) * C_1a + 2 * C_tail_int + 4) * scalarDeficit p := by
  intro μ₀ f_ext F_p S Q lam sh μ_YZ
  obtain ⟨e0, hp_pos, p1, p2, h1, h2, h3⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p :=
    hp_eq ▸ (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  obtain ⟨hH0, hH_le, _, _, hd_nn, _⟩ := scalar_deficit_identity hp_slc
  have hp_cont : Continuous p := continuous_iff_continuousAt.2 fun z => (h1 z).continuousAt
  obtain ⟨_, hr0, hconv, _, _, hcr, _, _, _, _⟩ := ss_p_r_props hp_slc hp_pos h1 h2 h3
  obtain ⟨_, _, _, _, _, hμ₀_prob, hμ₀_sq⟩ := ss_slice_props hV (e0 0) (hp_pos 0)
  obtain ⟨hsh_meas, hYZ_prob, hYZ_sq, hYZ_int⟩ := ss_sheared_law_integral hV hf hp_eq v
  obtain ⟨hμp_prob, _, hFp_bd, hFp_cont, _, _⟩ :=
    ss_cdf_pushforward_unif hp_slc.nonneg hp_slc.integrable hp_slc.mass ⟨densitySup p, hH0, hH_le⟩
  obtain ⟨hS_cost_int, hS_cost_bd⟩ := ss_quantile_cost_bound hp_slc
  set H := densitySup p
  set r : ℝ → ℝ := fun z => Real.log (H / p z)
  set M : ℝ → ℝ := fun z => H ^ 2 / (p 0 * p z)
  set C_M : ℝ := H ^ 2 / p 0
  let μ_p : Measure ℝ := volume.withDensity (fun z => ENNReal.ofReal (p z))
  let B_pos : ℝ → ℝ := fun t => K_t * (1 + r t) ^ 3 * (1 + deriv r t)
  let B_neg : ℝ → ℝ := fun t => K_t * (1 + r t) ^ 3 * (1 - deriv r t)
  have hS_cont : Continuous S := continuous_const.mul ((continuous_const.mul hFp_cont).sub continuous_const)
  have hS_bd : ∀ z, |S z| ≤ Real.sqrt 3 := fun z => by
    dsimp only [S]; rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    have : |2 * F_p z - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hFp_bd z).1], by linarith [(hFp_bd z).2]⟩
    nlinarith [Real.sqrt_nonneg 3]
  have hS_sq_le : ∀ z, (S z) ^ 2 ≤ 3 := fun z => by
    rw [← sq_abs (S z)]
    have := sq_le_sq' (by linarith [abs_nonneg (S z), hS_bd z]) (hS_bd z)
    rwa [Real.sq_sqrt (by norm_num)] at this
  have hM_ge1 : ∀ z, 1 ≤ M z := fun z => by
    dsimp only [M]; rw [one_le_div (mul_pos (hp_pos 0) (hp_pos z))]
    nlinarith [hH_le 0, hH_le z, hp_pos 0, hp_pos z]
  have hM_cont : Continuous M :=
    continuous_const.div (continuous_const.mul hp_cont) fun z => (mul_pos (hp_pos 0) (hp_pos z)).ne'
  obtain ⟨z_max, _, hz_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-2 : ℝ) ≤ 2)) hM_cont.continuousOn
  set M_max := M z_max
  have hMmax_ge1 : 1 ≤ M_max := hM_ge1 z_max
  -- Joint measurability and slice properties of `f_ext`
  have hfext_meas : Measurable (Function.uncurry f_ext) := by
    have hset : MeasurableSet {q : ℝ × Vec n | q.1 ∈ Icc (-2 : ℝ) 2} :=
      measurable_fst measurableSet_Icc
    exact hf_meas.piecewise hset measurable_const
  have hfext_nn : ∀ z x, 0 ≤ f_ext z x := fun z x => by
    dsimp only [f_ext]; split_ifs with hz; exact ((hf_spec z hz).1 x).1; norm_num
  have hfext_le : ∀ z x, f_ext z x ≤ M_max := fun z x => by
    dsimp only [f_ext]; split_ifs with hz
    · exact ((hf_spec z hz).1 x).2.trans (hz_max hz)
    · exact hMmax_ge1
  let ν_ext : ℝ → Measure (Vec n) := fun z => if z ∈ Icc (-2 : ℝ) 2 then ν z else μ₀
  have hνext_eq : ∀ z, ν_ext z = μ₀.withDensity (fun x => ENNReal.ofReal (f_ext z x)) := fun z => by
    dsimp only [ν_ext, f_ext]; split_ifs with hz
    · exact (hf_spec z hz).2
    · simp [ENNReal.ofReal_one]
  have hνext_prob : ∀ z, IsProbabilityMeasure (ν_ext z) := fun z => by
    dsimp only [ν_ext]; split_ifs with hz; exact (hν_opt z hz).1; exact hμ₀_prob
  have hνext_le_max : ∀ z, ν_ext z ≤ ENNReal.ofReal M_max • μ₀ := fun z => by
    dsimp only [ν_ext]; split_ifs with hz
    · refine (hν_opt z hz).2.trans (Measure.le_iff.2 fun s _ => ?_)
      simp only [Measure.smul_apply, smul_eq_mul]
      have hle : ENNReal.ofReal (M z) ≤ ENNReal.ofReal M_max := ENNReal.ofReal_le_ofReal (hz_max hz)
      gcongr
    · refine Measure.le_iff.2 fun s _ => ?_
      rw [Measure.smul_apply, smul_eq_mul]
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M_max := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hMmax_ge1
      calc μ₀ s = 1 * μ₀ s := (one_mul _).symm
        _ ≤ ENNReal.ofReal M_max * μ₀ s := by gcongr
  have hfext_mass : ∀ z, (∫⁻ x, ENNReal.ofReal (f_ext z x) ∂μ₀) = 1 := fun z => by
    haveI := hνext_prob z
    have h1 : ν_ext z univ = 1 := measure_univ
    rwa [hνext_eq z, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  -- Probability and integral formula for `Q` and `lam`
  have hpf_meas : Measurable (fun q : Vec n × ℝ => ENNReal.ofReal (p q.2 * f_ext q.2 q.1)) :=
    ((hp_cont.measurable.comp measurable_snd).mul
      (hfext_meas.comp (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod_symm _ hpf_meas.aemeasurable]
    have hinner : ∀ z : ℝ, (∫⁻ x : Vec n, ENNReal.ofReal (p z * f_ext z x) ∂μ₀) =
        ENNReal.ofReal (p z) := fun z => by
      simp_rw [ENNReal.ofReal_mul (hp_pos z).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hfext_mass z, mul_one]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hp_slc.integrable (ae_of_all _ hp_slc.nonneg),
      hp_slc.mass, ENNReal.ofReal_one]
  let Φ_lam : Vec n × ℝ → Vec (n + 1) := fun q => Jn (S q.2) q.1
  have hΦlam_meas : Measurable Φ_lam :=
    measurable_Jn.comp ((hS_cont.measurable.comp measurable_snd).prodMk measurable_fst)
  have hlam_prob : IsProbabilityMeasure lam := isProbabilityMeasure_map_of_measurable Q hΦlam_meas
  have hQ_int_sq : Integrable (fun q : Vec n × ℝ => eucSqNorm (Jn (S q.2) q.1)) Q := by
    have hbd : Integrable (fun q : Vec n × ℝ => (eucSqNorm q.1 + 3) * (p q.2 * M_max))
        (μ₀.prod volume) :=
      ((hμ₀_sq.add (integrable_const (3 : ℝ))).mul_prod (hp_slc.integrable.mul_const M_max))
    rw [integrable_withDensity_iff_integrable_smul₀' hpf_meas.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hbd.mono' ((hpf_meas.ennreal_toReal).aestronglyMeasurable.smul
      (measurable_eucSqNorm.comp hΦlam_meas).aestronglyMeasurable) (ae_of_all _ fun q => ?_)
    rw [ENNReal.toReal_ofReal (mul_nonneg (hp_pos q.2).le (hfext_nn q.2 q.1)), smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hp_pos q.2).le (hfext_nn q.2 q.1))
        (eucSqNorm_nonneg _)), Jn_sq]
    have h1 : eucSqNorm q.1 + (S q.2) ^ 2 ≤ eucSqNorm q.1 + 3 := by linarith [hS_sq_le q.2]
    have h2 : p q.2 * f_ext q.2 q.1 ≤ p q.2 * M_max :=
      mul_le_mul_of_nonneg_left (hfext_le q.2 q.1) (hp_pos q.2).le
    rw [mul_comm]
    exact mul_le_mul h1 h2 (mul_nonneg (hp_pos q.2).le (hfext_nn q.2 q.1))
      (by linarith [eucSqNorm_nonneg q.1])
  have hlam_sq : Integrable (fun w => eucSqNorm w) lam :=
    (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable hΦlam_meas.aemeasurable).2 hQ_int_sq
  have hlam_int : ∀ (F : Vec (n + 1) → ℝ), Integrable F lam →
      (∫ w, F w ∂lam) = ∫ z : ℝ, (∫ y : Vec n, F (Jn (S z) y) ∂(ν_ext z)) ∂μ_p := by
    intro F hF
    have hFQ : Integrable (fun q : Vec n × ℝ => F (Jn (S q.2) q.1)) Q :=
      (integrable_map_measure hF.aestronglyMeasurable hΦlam_meas.aemeasurable).1 hF
    rw [integral_map hΦlam_meas.aemeasurable hF.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hpf_meas.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hprod_int : Integrable (fun q : Vec n × ℝ =>
        (ENNReal.ofReal (p q.2 * f_ext q.2 q.1)).toReal • F (Jn (S q.2) q.1)) (μ₀.prod volume) :=
      (integrable_withDensity_iff_integrable_smul₀' hpf_meas.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).1 hFQ
    rw [integral_prod_symm _ hprod_int]
    have hinner : ∀ z : ℝ, (∫ x : Vec n,
        (ENNReal.ofReal (p z * f_ext z x)).toReal • F (Jn (S z) x) ∂μ₀) =
        p z * ∫ x : Vec n, F (Jn (S z) x) ∂(ν_ext z) := fun z => by
      have hm : Measurable (fun x : Vec n => ENNReal.ofReal (f_ext z x)) :=
        (hfext_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      rw [hνext_eq z, integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (mul_nonneg (hp_pos z).le (hfext_nn z x)),
        ENNReal.toReal_ofReal (hfext_nn z x), smul_eq_mul, smul_eq_mul]; ring
    simp_rw [hinner]
    have hmeas_p : AEMeasurable (fun z => ENNReal.ofReal (p z)) volume :=
      hp_slc.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    dsimp only [μ_p]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas_p
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hp_pos z).le, smul_eq_mul]
  -- Now construct the finite-grid approximations `μ_m` and `λ_m`
  let N : ℕ → ℕ := fun m => m + 1
  let h : ℕ → ℝ := fun m => 1 / ((N m : ℝ))
  let K_m : ℕ → Finset ℤ := fun m =>
    Finset.Ico (-(2 + (m : ℤ)) * (N m : ℤ)) ((2 + (m : ℤ)) * (N m : ℤ))
  let I_cell : ℕ → ℤ → Set ℝ := fun m k => Ico ((k : ℝ) * h m) (((k : ℝ) + 1) * h m)
  let z_cell : ℕ → ℤ → ℝ := fun m k => if 0 ≤ k then (k : ℝ) * h m else ((k : ℝ) + 1) * h m
  let R_m : ℕ → Set ℝ := fun m => (Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ)))ᶜ
  let ν_cell : ℕ → ℤ → Measure (Vec n) := fun m k =>
    if -2 * (N m : ℤ) ≤ k ∧ k < 2 * (N m : ℤ) then ν (z_cell m k) else μ₀
  have hN_pos : ∀ m, (0 : ℝ) < (N m : ℝ) := fun m => by dsimp only [N]; positivity
  have hh_pos : ∀ m, 0 < h m := fun m => div_pos one_pos (hN_pos m)
  have hcell_disj : ∀ m, Set.PairwiseDisjoint (K_m m : Set ℤ) (I_cell m) := by
    intro m k₁ _ k₂ _ hne
    refine Set.disjoint_left.2 fun z h1 h2 => ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have : ((k₁ : ℝ) + 1) * h m ≤ (k₂ : ℝ) * h m := mul_le_mul_of_nonneg_right hk (hh_pos m).le
      linarith [h1.2, h2.1]
    · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have : ((k₂ : ℝ) + 1) * h m ≤ (k₁ : ℝ) * h m := mul_le_mul_of_nonneg_right hk (hh_pos m).le
      linarith [h2.2, h1.1]
  have hcell_union : ∀ m, (⋃ k ∈ K_m m, I_cell m k) = Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ)) := by
    intro m
    ext z; simp only [mem_iUnion, Finset.mem_coe, K_m, Finset.mem_Ico, I_cell, mem_Ico]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, hz1, hz2⟩
      have h1 : -((2 + (m : ℝ))) * (N m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have h2 : (k : ℝ) + 1 ≤ (2 + (m : ℝ)) * (N m : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr hk2
      have hm1 : -((2 + (m : ℝ))) ≤ (k : ℝ) * h m := by
        dsimp only [h]; rw [mul_one_div, le_div_iff₀ (hN_pos m)]; linarith
      have hm2 : ((k : ℝ) + 1) * h m ≤ 2 + (m : ℝ) := by
        dsimp only [h]; rw [mul_one_div, div_le_iff₀ (hN_pos m)]; linarith
      exact ⟨hm1.trans hz1, hz2.trans_le hm2⟩
    · rintro ⟨hz1, hz2⟩
      let k : ℤ := ⌊z * (N m : ℝ)⌋
      have hk_le : (k : ℝ) ≤ z * (N m : ℝ) := Int.floor_le _
      have hk_lt : z * (N m : ℝ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      refine ⟨k, ⟨?_, ?_⟩, ?_, ?_⟩
      · refine Int.le_floor.mpr ?_
        push_cast; nlinarith [hN_pos m]
      · have : (k : ℝ) < ((2 + (m : ℤ)) * (N m : ℤ) : ℝ) := by
          push_cast; nlinarith [hN_pos m]
        exact_mod_cast this
      · dsimp only [h]; rw [mul_one_div, div_le_iff₀ (hN_pos m)]; exact hk_le
      · dsimp only [h]; rw [mul_one_div, lt_div_iff₀ (hN_pos m)]; exact hk_lt
  -- Sample point function `z_step m z` matching `z_cell m k` on `I_cell m k`
  let z_step : ℕ → ℝ → ℝ := fun m z =>
    let k : ℤ := ⌊z * (N m : ℝ)⌋
    z_cell m k
  have hzstep_eq : ∀ m k, ∀ z ∈ I_cell m k, z_step m z = z_cell m k := fun m k z hz => by
    have hk : ⌊z * (N m : ℝ)⌋ = k := by
      rw [Int.floor_eq_iff]
      obtain ⟨hz1, hz2⟩ := hz
      dsimp only [h] at hz1 hz2
      rw [mul_one_div, div_le_iff₀ (hN_pos m)] at hz1
      rw [mul_one_div, lt_div_iff₀ (hN_pos m)] at hz2
      exact ⟨hz1, hz2⟩
    dsimp only [z_step]; rw [hk]
  have hzstep_dist : ∀ m z, |z_step m z - z| ≤ h m := fun m z => by
    let k : ℤ := ⌊z * (N m : ℝ)⌋
    have h1 : (k : ℝ) * h m ≤ z := by
      dsimp only [h]; rw [mul_one_div, div_le_iff₀ (hN_pos m)]; exact Int.floor_le _
    have h2 : z < ((k : ℝ) + 1) * h m := by
      dsimp only [h]; rw [mul_one_div, lt_div_iff₀ (hN_pos m)]; exact Int.lt_floor_add_one _
    dsimp only [z_step, z_cell]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hzstep_abs : ∀ m z, |z_step m z| ≤ |z| := fun m z => by
    let k : ℤ := ⌊z * (N m : ℝ)⌋
    have h1 : (k : ℝ) * h m ≤ z := by
      dsimp only [h]; rw [mul_one_div, div_le_iff₀ (hN_pos m)]; exact Int.floor_le _
    have h2 : z < ((k : ℝ) + 1) * h m := by
      dsimp only [h]; rw [mul_one_div, lt_div_iff₀ (hN_pos m)]; exact Int.lt_floor_add_one _
    dsimp only [z_step, z_cell]; split_ifs with hk
    · have hk0 : (0 : ℝ) ≤ (k : ℝ) * h m := mul_nonneg (by exact_mod_cast hk) (hh_pos m).le
      rw [abs_of_nonneg hk0, abs_of_nonneg (hk0.trans h1)]; exact h1
    · push Not at hk
      have hk1 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.add_one_le_iff.mpr hk
      have hk0 : ((k : ℝ) + 1) * h m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk1 (hh_pos m).le
      rw [abs_of_nonpos hk0, abs_of_nonpos (h2.le.trans hk0)]; linarith
  have hzstep_r : ∀ m z, r (z_step m z) ≤ r 0 + r z := fun m z => by
    let k : ℤ := ⌊z * (N m : ℝ)⌋
    have h1 : (k : ℝ) * h m ≤ z := by
      dsimp only [h]; rw [mul_one_div, div_le_iff₀ (hN_pos m)]; exact Int.floor_le _
    have h2 : z < ((k : ℝ) + 1) * h m := by
      dsimp only [h]; rw [mul_one_div, lt_div_iff₀ (hN_pos m)]; exact Int.lt_floor_add_one _
    dsimp only [z_step, z_cell]; split_ifs with hk
    · have hk0 : (0 : ℝ) ≤ (k : ℝ) * h m := mul_nonneg (by exact_mod_cast hk) (hh_pos m).le
      rcases (hk0.trans h1).eq_or_lt with hz0 | hz_pos
      · have : (k : ℝ) * h m = 0 := le_antisymm (h1.trans_eq hz0.symm) hk0
        rw [this]; linarith [hr0 z]
      · set w := (k : ℝ) * h m
        have hcv := hconv.2 (mem_univ 0) (mem_univ z)
          (div_nonneg (sub_nonneg.mpr h1) hz_pos.le) (div_nonneg hk0 hz_pos.le)
          (by field_simp [hz_pos.ne']; ring)
        have hpt : ((z - w) / z) • (0 : ℝ) + (w / z) • z = w := by
          simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hz_pos.ne']
        rw [hpt] at hcv; simp only [smul_eq_mul] at hcv
        have l1 : (z - w) / z ≤ 1 := (div_le_one hz_pos).mpr (by linarith)
        have l2 : w / z ≤ 1 := (div_le_one hz_pos).mpr h1
        nlinarith [hr0 0, hr0 z, div_nonneg (sub_nonneg.mpr h1) hz_pos.le, div_nonneg hk0 hz_pos.le]
    · push Not at hk
      have hk1 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.add_one_le_iff.mpr hk
      have hk0 : ((k : ℝ) + 1) * h m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk1 (hh_pos m).le
      have hz_neg : z < 0 := lt_of_lt_of_le h2 hk0
      set w := ((k : ℝ) + 1) * h m
      have hcv := hconv.2 (mem_univ z) (mem_univ 0)
        (div_nonneg (by linarith : 0 ≤ -w) (by linarith : 0 ≤ -z))
        (div_nonneg (by linarith : 0 ≤ w - z) (by linarith : 0 ≤ -z))
        (by rw [← add_div]; exact div_self (by linarith : (-z) ≠ 0) |> fun h => by convert h using 2; ring)
      have hpt : ((-w) / (-z)) • z + ((w - z) / (-z)) • (0 : ℝ) = w := by
        simp only [smul_eq_mul, mul_zero, add_zero]
        have : (-w) * z = w * (-z) := by ring
        rw [div_mul_eq_mul_div, this, mul_div_cancel_right₀ w (by linarith : (-z) ≠ 0)]
      rw [hpt] at hcv; simp only [smul_eq_mul] at hcv
      have l1 : (-w) / (-z) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have l2 : (w - z) / (-z) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith [hr0 0, hr0 z, div_nonneg (by linarith : 0 ≤ -w) (by linarith : 0 ≤ -z),
        div_nonneg (by linarith : 0 ≤ w - z) (by linarith : 0 ≤ -z)]
  -- Define `μ_m` and `λ_m`
  let Φ_id : Vec n × ℝ → Vec (n + 1) := fun q => Jn q.2 q.1
  have hΦid_meas : Measurable Φ_id := measurable_Jn.comp (measurable_snd.prodMk measurable_fst)
  let μ_m : ℕ → Measure (Vec (n + 1)) := fun m =>
    (∑ k ∈ K_m m, ((ss_rhoMeas V p v (z_cell m k)).prod (μ_p.restrict (I_cell m k))).map Φ_id) +
    (μ₀.prod (μ_p.restrict (R_m m))).map Φ_id
  let lam_m : ℕ → Measure (Vec (n + 1)) := fun m =>
    (∑ k ∈ K_m m, ((ν_cell m k).prod (μ_p.restrict (I_cell m k))).map Φ_lam) +
    (μ₀.prod (μ_p.restrict (R_m m))).map Φ_lam
  have hμp_part : ∀ m, (∑ k ∈ K_m m, μ_p (I_cell m k)) + μ_p (R_m m) = 1 := fun m => by
    have hunion : (∑ k ∈ K_m m, μ_p (I_cell m k)) = μ_p (Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ))) := by
      rw [← hcell_union m]
      exact (measure_biUnion_finset (hcell_disj m) fun _ _ => measurableSet_Ico).symm
    rw [hunion, ← measure_union disjoint_compl_right measurableSet_Ico.compl,
      union_compl_self, measure_univ]
  have hμm_prob : ∀ m, IsProbabilityMeasure (μ_m m) := fun m => by
    constructor
    dsimp only [μ_m]
    rw [Measure.add_apply, ss_finset_sum_apply,
      Measure.map_apply hΦid_meas MeasurableSet.univ, preimage_univ]
    have h1 : ∀ k ∈ K_m m,
        (((ss_rhoMeas V p v (z_cell m k)).prod (μ_p.restrict (I_cell m k))).map Φ_id) univ =
        μ_p (I_cell m k) := by
      intro k _
      have := (ss_rho_props hV v (e0 (z_cell m k)) (hp_pos (z_cell m k))).2.2.2.2.2.1
      rw [Measure.map_apply hΦid_meas MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
        Measure.prod_prod, measure_univ, one_mul, Measure.restrict_apply_univ]
    rw [Finset.sum_congr rfl h1, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      Measure.restrict_apply_univ, hμp_part m]
  have hνcell_prob : ∀ m k, IsProbabilityMeasure (ν_cell m k) := fun m k => by
    dsimp only [ν_cell]; split_ifs with hk
    · refine (hν_opt (z_cell m k) ?_).1
      dsimp only [z_cell]; split_ifs with hk0
      · constructor
        · have : (0 : ℝ) ≤ (k : ℝ) * h m := mul_nonneg (by exact_mod_cast hk0) (hh_pos m).le
          linarith
        · have hk2 : (k : ℝ) ≤ 2 * (N m : ℝ) := by exact_mod_cast hk.2.le
          dsimp only [h]; rw [mul_one_div, div_le_iff₀ (hN_pos m)]; linarith
      · push Not at hk0
        constructor
        · have hk1 : -2 * (N m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          dsimp only [h]; rw [mul_one_div, le_div_iff₀ (hN_pos m)]; linarith [hh_pos m, hN_pos m]
        · have hk2 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.add_one_le_iff.mpr hk0
          have : ((k : ℝ) + 1) * h m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk2 (hh_pos m).le
          linarith
    · exact hμ₀_prob
  have hlamm_prob : ∀ m, IsProbabilityMeasure (lam_m m) := fun m => by
    constructor
    dsimp only [lam_m]
    rw [Measure.add_apply, ss_finset_sum_apply,
      Measure.map_apply hΦlam_meas MeasurableSet.univ, preimage_univ]
    have h1 : ∀ k ∈ K_m m,
        (((ν_cell m k).prod (μ_p.restrict (I_cell m k))).map Φ_lam) univ = μ_p (I_cell m k) := by
      intro k _
      have := hνcell_prob m k
      rw [Measure.map_apply hΦlam_meas MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
        Measure.prod_prod, measure_univ, one_mul, Measure.restrict_apply_univ]
    rw [Finset.sum_congr rfl h1, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      Measure.restrict_apply_univ, hμp_part m]
  -- Integrability of `eucSqNorm` for `μ_m` and `lam_m`
  have hz2_μp : Integrable (fun z : ℝ => z ^ 2) μ_p := by
    have hz2_vol : Integrable (fun z : ℝ => z ^ 2 * p z) volume := by
      by_contra hni; linarith [integral_undef hni, hp_slc.var_one]
    have hmeas_p : AEMeasurable (fun z => ENNReal.ofReal (p z)) volume :=
      hp_slc.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    dsimp only [μ_p]
    rw [integrable_withDensity_iff_integrable_smul₀' hmeas_p
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact hz2_vol.congr (ae_of_all _ fun z => by
      dsimp only; rw [ENNReal.toReal_ofReal (hp_pos z).le, smul_eq_mul, mul_comm])
  have hμm_sq : ∀ m, Integrable (fun w => eucSqNorm w) (μ_m m) := fun m => by
    have hpiece : ∀ (η : Measure (Vec n)) (A : Set ℝ), IsProbabilityMeasure η →
        Integrable (fun y => eucSqNorm y) η →
        Integrable (fun w => eucSqNorm w) ((η.prod (μ_p.restrict A)).map Φ_id) := by
      intro η A _ hη_sq
      refine (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable
        hΦid_meas.aemeasurable).2 ?_
      change Integrable (fun q : Vec n × ℝ => eucSqNorm (Φ_id q)) _
      have heq : (fun q : Vec n × ℝ => eucSqNorm (Φ_id q)) =
          fun q => eucSqNorm q.1 + q.2 ^ 2 := by ext q; exact Jn_sq q.2 q.1
      rw [heq]
      exact (hη_sq.comp_fst _).add ((hz2_μp.mono_measure Measure.restrict_le_self).comp_snd _)
    refine (ss_integrable_finset_sum (K_m m) _ fun k _ => ?_).add_measure
      (hpiece μ₀ (R_m m) hμ₀_prob hμ₀_sq)
    have hpr := ss_rho_props hV v (e0 (z_cell m k)) (hp_pos (z_cell m k))
    exact hpiece _ _ hpr.2.2.2.2.2.1 hpr.2.2.2.2.2.2.1
  have hνcell_le_max : ∀ m k, ν_cell m k ≤ ENNReal.ofReal M_max • μ₀ := fun m k => by
    dsimp only [ν_cell]; split_ifs with hk
    · have hz_in : z_cell m k ∈ Icc (-2 : ℝ) 2 := by
        dsimp only [z_cell]; split_ifs with hk0
        · constructor
          · linarith [mul_nonneg (show (0 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk0) (hh_pos m).le]
          · have hk2 : (k : ℝ) ≤ 2 * (N m : ℝ) := by exact_mod_cast hk.2.le
            dsimp only [h]; rw [mul_one_div, div_le_iff₀ (hN_pos m)]; linarith
        · push Not at hk0
          constructor
          · have hk1 : -2 * (N m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            dsimp only [h]; rw [mul_one_div, le_div_iff₀ (hN_pos m)]; linarith [hN_pos m]
          · have hk2 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.add_one_le_iff.mpr hk0
            linarith [mul_nonpos_of_nonpos_of_nonneg hk2 (hh_pos m).le]
      exact (hν_opt _ hz_in).2.trans (Measure.le_iff.2 fun s _ => by
        simp only [Measure.smul_apply, smul_eq_mul]
        have := ENNReal.ofReal_le_ofReal (hz_max hz_in)
        gcongr)
    · refine Measure.le_iff.2 fun s _ => ?_
      rw [Measure.smul_apply, smul_eq_mul]
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M_max := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hMmax_ge1
      calc μ₀ s = 1 * μ₀ s := (one_mul _).symm
        _ ≤ ENNReal.ofReal M_max * μ₀ s := by gcongr
  have hlamm_sq : ∀ m, Integrable (fun w => eucSqNorm w) (lam_m m) := fun m => by
    have hpiece : ∀ (η : Measure (Vec n)) (A : Set ℝ), IsProbabilityMeasure η →
        Integrable (fun y => eucSqNorm y) η →
        Integrable (fun w => eucSqNorm w) ((η.prod (μ_p.restrict A)).map Φ_lam) := by
      intro η A _ hη_sq
      refine (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable
        hΦlam_meas.aemeasurable).2 ?_
      refine ((hη_sq.comp_fst _).add (integrable_const (3 : ℝ))).mono'
        (measurable_eucSqNorm.comp hΦlam_meas).aestronglyMeasurable (ae_of_all _ fun q => ?_)
      change ‖eucSqNorm (Jn (S q.2) q.1)‖ ≤ eucSqNorm q.1 + 3
      rw [Real.norm_of_nonneg (eucSqNorm_nonneg _), Jn_sq]
      linarith [hS_sq_le q.2]
    refine (ss_integrable_finset_sum (K_m m) _ fun k _ => ?_).add_measure
      (hpiece μ₀ (R_m m) hμ₀_prob hμ₀_sq)
    exact hpiece _ _ (hνcell_prob m k) (ss_integrable_of_le_smul (hνcell_le_max m k) hμ₀_sq)
  -- Key Step A: `w2Sq μ_YZ (μ_m m) → 0` via `hW2Conv`
  have hμm_w2 : Tendsto (fun m => w2Sq (μ_m m) μ_YZ) atTop (𝓝 0) := by
    -- Helper: `∫ F d(μ_m m) = ∫ z, (∫ y, F (Jn z y) ∂ρ_step m z) ∂μ_p`
    let ρ_step : ℕ → ℝ → Measure (Vec n) := fun m z =>
      if z ∈ Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ)) then ss_rhoMeas V p v (z_step m z) else μ₀
    have hμm_eval : ∀ m (F : Vec (n + 1) → ℝ),
        (∀ k ∈ K_m m, Integrable F (((ss_rhoMeas V p v (z_cell m k)).prod (μ_p.restrict (I_cell m k))).map Φ_id)) →
        Integrable F ((μ₀.prod (μ_p.restrict (R_m m))).map Φ_id) →
        (∫ w, F w ∂(μ_m m)) = ∫ z : ℝ, (∫ y : Vec n, F (Jn z y) ∂(ρ_step m z)) ∂μ_p := by
      intro m F hFk hFR
      rw [integral_add_measure (ss_integrable_finset_sum (K_m m) _ hFk) hFR,
        ss_integral_finset_sum (K_m m) _ hFk]
      have hterm : ∀ k ∈ K_m m,
          (∫ w, F w ∂(((ss_rhoMeas V p v (z_cell m k)).prod (μ_p.restrict (I_cell m k))).map Φ_id)) =
          ∫ z in I_cell m k, (∫ y : Vec n, F (Jn z y) ∂(ρ_step m z)) ∂μ_p := fun k hk => by
        have := (ss_rho_props hV v (e0 (z_cell m k)) (hp_pos (z_cell m k))).2.2.2.2.2.1
        have hF_in : Integrable (fun q : Vec n × ℝ => F (Jn q.2 q.1))
            ((ss_rhoMeas V p v (z_cell m k)).prod (μ_p.restrict (I_cell m k))) :=
          (integrable_map_measure (hFk k hk).aestronglyMeasurable hΦid_meas.aemeasurable).1 (hFk k hk)
        rw [integral_map hΦid_meas.aemeasurable (hFk k hk).aestronglyMeasurable,
          integral_prod_symm _ hF_in]
        refine setIntegral_congr_fun measurableSet_Ico fun z hz => ?_
        have hzin : z ∈ Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ)) := by
          rw [← hcell_union m]; exact mem_biUnion hk hz
        dsimp only [ρ_step]; rw [if_pos hzin, hzstep_eq m k z hz]
      have hRterm : (∫ w, F w ∂((μ₀.prod (μ_p.restrict (R_m m))).map Φ_id)) =
          ∫ z in R_m m, (∫ y : Vec n, F (Jn z y) ∂(ρ_step m z)) ∂μ_p := by
        have hF_in : Integrable (fun q : Vec n × ℝ => F (Jn q.2 q.1))
            (μ₀.prod (μ_p.restrict (R_m m))) :=
          (integrable_map_measure hFR.aestronglyMeasurable hΦid_meas.aemeasurable).1 hFR
        rw [integral_map hΦid_meas.aemeasurable hFR.aestronglyMeasurable,
          integral_prod_symm _ hF_in]
        refine setIntegral_congr_fun measurableSet_Ico.compl fun z hz => ?_
        dsimp only [ρ_step]; rw [if_neg hz]
      rw [Finset.sum_congr rfl hterm, hRterm]
      have hpiece_int : ∀ k ∈ K_m m, IntegrableOn
          (fun z => ∫ y : Vec n, F (Jn z y) ∂(ρ_step m z)) (I_cell m k) μ_p := fun k hk => by
        have := (ss_rho_props hV v (e0 (z_cell m k)) (hp_pos (z_cell m k))).2.2.2.2.2.1
        have hF_in : Integrable (fun q : Vec n × ℝ => F (Jn q.2 q.1))
            ((ss_rhoMeas V p v (z_cell m k)).prod (μ_p.restrict (I_cell m k))) :=
          (integrable_map_measure (hFk k hk).aestronglyMeasurable hΦid_meas.aemeasurable).1 (hFk k hk)
        refine hF_in.integral_prod_right.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
        have hzin : z ∈ Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ)) := by
          rw [← hcell_union m]; exact mem_biUnion hk hz
        dsimp only [ρ_step]; rw [if_pos hzin, hzstep_eq m k z hz]
      have hR_int : IntegrableOn (fun z => ∫ y : Vec n, F (Jn z y) ∂(ρ_step m z)) (R_m m) μ_p := by
        have hF_in : Integrable (fun q : Vec n × ℝ => F (Jn q.2 q.1))
            (μ₀.prod (μ_p.restrict (R_m m))) :=
          (integrable_map_measure hFR.aestronglyMeasurable hΦid_meas.aemeasurable).1 hFR
        refine hF_in.integral_prod_right.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ico.compl] with z hz
        dsimp only [ρ_step]; rw [if_neg hz]
      rw [← integral_biUnion_finset (K_m m) (fun _ _ => measurableSet_Ico) (hcell_disj m) hpiece_int,
        hcell_union m]
      have hI_int : IntegrableOn (fun z => ∫ y : Vec n, F (Jn z y) ∂(ρ_step m z))
          (Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ))) μ_p := by
        rw [← hcell_union m]
        exact integrableOn_finset_iUnion.mpr hpiece_int
      rw [← setIntegral_union disjoint_compl_right measurableSet_Ico.compl hI_int hR_int,
        union_compl_self, Measure.restrict_univ]
    -- Second moment bound of `ρ_w` and integrability of `(1 + r z)^2` under `μ_p`
    obtain ⟨hρ_sq_bd, hr2_μp⟩ :=
      ss_sheared_second_moment_bound hV hf hp_eq v hCm hmom_mean hmom_cov
    have hfin_cell : ∀ m k, IsFiniteMeasure
        (((ss_rhoMeas V p v (z_cell m k)).prod (μ_p.restrict (I_cell m k))).map Φ_id) := fun m k => by
      have := (ss_rho_props hV v (e0 (z_cell m k)) (hp_pos (z_cell m k))).2.2.2.2.2.1
      exact ⟨by
        rw [Measure.map_apply hΦid_meas MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
          Measure.prod_prod, measure_univ, one_mul, Measure.restrict_apply_univ]
        exact measure_lt_top μ_p (I_cell m k)⟩
    have hfin_R : ∀ m, IsFiniteMeasure ((μ₀.prod (μ_p.restrict (R_m m))).map Φ_id) := fun m =>
      ⟨by
        rw [Measure.map_apply hΦid_meas MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
          Measure.prod_prod, measure_univ, one_mul, Measure.restrict_apply_univ]
        exact measure_lt_top μ_p (R_m m)⟩
    have hzstep_lim : ∀ z : ℝ, Tendsto (fun m => z_step m z) atTop (𝓝 z) := fun z => by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.dist_eq]
      calc |z_step m z - z| ≤ h m := hzstep_dist m z
        _ = 1 / ((m : ℝ) + 1) := by dsimp only [h, N]; push_cast; rfl
    have hρstep_meas : ∀ m (F : Vec (n + 1) → ℝ),
        (∀ k ∈ K_m m, Integrable F (((ss_rhoMeas V p v (z_cell m k)).prod (μ_p.restrict (I_cell m k))).map Φ_id)) →
        Integrable F ((μ₀.prod (μ_p.restrict (R_m m))).map Φ_id) →
        AEStronglyMeasurable (fun z : ℝ => ∫ y : Vec n, F (Jn z y) ∂(ρ_step m z)) μ_p := by
      intro m F hFk hFR
      have hpiece : ∀ k ∈ K_m m, IntegrableOn
          (fun z => ∫ y : Vec n, F (Jn z y) ∂(ρ_step m z)) (I_cell m k) μ_p := fun k hk => by
        have := (ss_rho_props hV v (e0 (z_cell m k)) (hp_pos (z_cell m k))).2.2.2.2.2.1
        have hF_in : Integrable (fun q : Vec n × ℝ => F (Jn q.2 q.1))
            ((ss_rhoMeas V p v (z_cell m k)).prod (μ_p.restrict (I_cell m k))) :=
          (integrable_map_measure (hFk k hk).aestronglyMeasurable hΦid_meas.aemeasurable).1 (hFk k hk)
        refine hF_in.integral_prod_right.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
        have hzin : z ∈ Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ)) := by
          rw [← hcell_union m]; exact mem_biUnion hk hz
        dsimp only [ρ_step]; rw [if_pos hzin, hzstep_eq m k z hz]
      have hI : IntegrableOn (fun z => ∫ y : Vec n, F (Jn z y) ∂(ρ_step m z))
          (Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ))) μ_p := by
        rw [← hcell_union m]; exact integrableOn_finset_iUnion.mpr hpiece
      have hR : IntegrableOn (fun z => ∫ y : Vec n, F (Jn z y) ∂(ρ_step m z)) (R_m m) μ_p := by
        have hF_in : Integrable (fun q : Vec n × ℝ => F (Jn q.2 q.1))
            (μ₀.prod (μ_p.restrict (R_m m))) :=
          (integrable_map_measure hFR.aestronglyMeasurable hΦid_meas.aemeasurable).1 hFR
        refine hF_in.integral_prod_right.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ico.compl] with z hz
        dsimp only [ρ_step]; rw [if_neg hz]
      have hall : Integrable (fun z => ∫ y : Vec n, F (Jn z y) ∂(ρ_step m z)) μ_p := by
        rw [← integrableOn_univ, ← union_compl_self (Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ)))]
        exact hI.union hR
      exact hall.aestronglyMeasurable
    refine hW2Conv μ_m μ_YZ (fun m => ⟨hμm_prob m, hμm_sq m⟩) hYZ_prob hYZ_sq ?_ ?_
    · intro φ
      have hφ_eval : ∀ m, (∫ w, φ w ∂(μ_m m)) =
          ∫ z : ℝ, (∫ y : Vec n, φ (Jn z y) ∂(ρ_step m z)) ∂μ_p := fun m =>
        hμm_eval m φ (fun k _ => by haveI := hfin_cell m k; exact φ.integrable _)
          (by haveI := hfin_R m; exact φ.integrable _)
      have hφ_lim_rhs : (∫ w, φ w ∂μ_YZ) =
          ∫ z : ℝ, (∫ y : Vec n, φ (Jn z y) ∂(ss_rhoMeas V p v z)) ∂μ_p :=
        hYZ_int φ (φ.integrable μ_YZ)
      rw [hφ_lim_rhs]
      simp_rw [hφ_eval]
      refine tendsto_integral_of_dominated_convergence (fun _ : ℝ => ‖φ‖)
        (fun m => hρstep_meas m φ (fun k _ => by haveI := hfin_cell m k; exact φ.integrable _)
          (by haveI := hfin_R m; exact φ.integrable _))
        (integrable_const ‖φ‖)
        (fun m => ae_of_all _ fun z => ?_)
        (ae_of_all _ fun z => ?_)
      · haveI : IsProbabilityMeasure (ρ_step m z) := by
          dsimp only [ρ_step]; split_ifs
          · exact (ss_rho_props hV v (e0 (z_step m z)) (hp_pos (z_step m z))).2.2.2.2.2.1
          · exact hμ₀_prob
        calc ‖∫ y : Vec n, φ (Jn z y) ∂(ρ_step m z)‖
            ≤ ∫ y : Vec n, ‖φ (Jn z y)‖ ∂(ρ_step m z) := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : Vec n, ‖φ‖ ∂(ρ_step m z) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
                (ae_of_all _ fun y => BoundedContinuousFunction.norm_coe_le_norm φ (Jn z y))
          _ = ‖φ‖ := by rw [integral_const, probReal_univ, one_smul]
      · let φ_z : BoundedContinuousFunction (Vec n) ℝ :=
          BoundedContinuousFunction.mkOfBound
            ⟨fun y => φ (Jn z y), φ.continuous.comp (continuous_Jn.comp (Continuous.prodMk_right z))⟩
            (2 * ‖φ‖) fun x y => by
              change |φ (Jn z x) - φ (Jn z y)| ≤ 2 * ‖φ‖
              have h1 := BoundedContinuousFunction.norm_coe_le_norm φ (Jn z x)
              have h2 := BoundedContinuousFunction.norm_coe_le_norm φ (Jn z y)
              rw [Real.norm_eq_abs] at h1 h2
              rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2,
                (abs_le.mp h2).1, (abs_le.mp h2).2]
        have hlim := (ss_rho_tendsto_w2 hW2Conv hV v e0 hp_pos hp_cont (R := |z| + 1)
          (fun m => abs_le.mp ((hzstep_abs m z).trans (by linarith))) (hzstep_lim z)).1 φ_z
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt |z|
        refine hlim.congr' ?_
        filter_upwards [Ici_mem_atTop M₀] with m hm
        have hzin : z ∈ Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ)) := by
          have hm' : |z| < (m : ℝ) := lt_of_lt_of_le hM₀ (Nat.cast_le.mpr hm)
          exact ⟨by linarith [(abs_le.mp hm'.le).1], by linarith [(abs_le.mp hm'.le).2]⟩
        dsimp only [ρ_step]; rw [if_pos hzin]; rfl
    · have hsq_eval : ∀ m, (∫ w, eucSqNorm w ∂(μ_m m)) =
          ∫ z : ℝ, (∫ y : Vec n, eucSqNorm (Jn z y) ∂(ρ_step m z)) ∂μ_p := fun m => by
        refine hμm_eval m eucSqNorm (fun k _ => ?_) ?_
        · have := (ss_rho_props hV v (e0 (z_cell m k)) (hp_pos (z_cell m k))).2.2.2.2.2.1
          refine (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable
            hΦid_meas.aemeasurable).2 ?_
          change Integrable (fun q : Vec n × ℝ => eucSqNorm (Φ_id q)) _
          have heq : (fun q : Vec n × ℝ => eucSqNorm (Φ_id q)) = fun q => eucSqNorm q.1 + q.2 ^ 2 := by
            ext q; exact Jn_sq q.2 q.1
          rw [heq]
          exact ((ss_rho_props hV v (e0 (z_cell m k)) (hp_pos (z_cell m k))).2.2.2.2.2.2.1.comp_fst _).add
            ((hz2_μp.mono_measure Measure.restrict_le_self).comp_snd _)
        · refine (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable
            hΦid_meas.aemeasurable).2 ?_
          change Integrable (fun q : Vec n × ℝ => eucSqNorm (Φ_id q)) _
          have heq : (fun q : Vec n × ℝ => eucSqNorm (Φ_id q)) = fun q => eucSqNorm q.1 + q.2 ^ 2 := by
            ext q; exact Jn_sq q.2 q.1
          rw [heq]
          exact (hμ₀_sq.comp_fst _).add ((hz2_μp.mono_measure Measure.restrict_le_self).comp_snd _)
      have hsq_lim_rhs : (∫ w, eucSqNorm w ∂μ_YZ) =
          ∫ z : ℝ, (∫ y : Vec n, eucSqNorm (Jn z y) ∂(ss_rhoMeas V p v z)) ∂μ_p :=
        hYZ_int eucSqNorm hYZ_sq
      rw [hsq_lim_rhs]
      simp_rw [hsq_eval]
      set C0 := (2 * (n : ℝ) + 4) * C_m ^ 2
      set I0 := ∫ y : Vec n, eucSqNorm y ∂μ₀
      let bound : ℝ → ℝ := fun z =>
        C0 * (2 * (1 + r 0) ^ 2 + 2 * (1 + r z) ^ 2) + (4 * eucSqNorm v + 1) * z ^ 2 + I0
      have hbd_int : Integrable bound μ_p := by
        have h1 : Integrable (fun z : ℝ => C0 * (2 * (1 + r 0) ^ 2 + 2 * (1 + r z) ^ 2)) μ_p :=
          ((integrable_const (2 * (1 + r 0) ^ 2)).add (hr2_μp.const_mul 2)).const_mul C0
        exact (h1.add (hz2_μp.const_mul (4 * eucSqNorm v + 1))).add (integrable_const I0)
      refine tendsto_integral_of_dominated_convergence bound
        (fun m => hρstep_meas m eucSqNorm (fun k _ => by
          have := (ss_rho_props hV v (e0 (z_cell m k)) (hp_pos (z_cell m k))).2.2.2.2.2.1
          refine (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable
            hΦid_meas.aemeasurable).2 ?_
          change Integrable (fun q : Vec n × ℝ => eucSqNorm (Φ_id q)) _
          have heq : (fun q : Vec n × ℝ => eucSqNorm (Φ_id q)) = fun q => eucSqNorm q.1 + q.2 ^ 2 := by
            ext q; exact Jn_sq q.2 q.1
          rw [heq]
          exact ((ss_rho_props hV v (e0 (z_cell m k)) (hp_pos (z_cell m k))).2.2.2.2.2.2.1.comp_fst _).add
            ((hz2_μp.mono_measure Measure.restrict_le_self).comp_snd _))
          (by
            refine (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable
              hΦid_meas.aemeasurable).2 ?_
            change Integrable (fun q : Vec n × ℝ => eucSqNorm (Φ_id q)) _
            have heq : (fun q : Vec n × ℝ => eucSqNorm (Φ_id q)) = fun q => eucSqNorm q.1 + q.2 ^ 2 := by
              ext q; exact Jn_sq q.2 q.1
            rw [heq]
            exact (hμ₀_sq.comp_fst _).add ((hz2_μp.mono_measure Measure.restrict_le_self).comp_snd _)))
        hbd_int
        (fun m => ae_of_all _ fun z => ?_)
        (ae_of_all _ fun z => ?_)
      · have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => eucSqNorm_nonneg _
        have hC0_nn : 0 ≤ C0 := by positivity
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => eucSqNorm_nonneg _)]
        dsimp only [ρ_step]; split_ifs
        · have hpr := ss_rho_props hV v (e0 (z_step m z)) (hp_pos (z_step m z))
          haveI := hpr.2.2.2.2.2.1
          have heq : (fun y : Vec n => eucSqNorm (Jn z y)) = fun y => eucSqNorm y + z ^ 2 := by
            ext y; exact Jn_sq z y
          rw [heq, integral_add hpr.2.2.2.2.2.2.1 (integrable_const (z ^ 2)), integral_const,
            probReal_univ, one_smul]
          have h1 := hρ_sq_bd (z_step m z)
          have h2 : (1 + r (z_step m z)) ^ 2 ≤ 2 * (1 + r 0) ^ 2 + 2 * (1 + r z) ^ 2 := by
            have hr_le : 1 + r (z_step m z) ≤ (1 + r 0) + (1 + r z) := by linarith [hzstep_r m z]
            have hsq := sq_le_sq' (by linarith [hr0 (z_step m z), hr0 0, hr0 z]) hr_le
            nlinarith [sq_nonneg ((1 + r 0) - (1 + r z))]
          have h3 : (z_step m z) ^ 2 ≤ z ^ 2 := by
            rw [← sq_abs (z_step m z), ← sq_abs z]
            exact sq_le_sq' (by linarith [abs_nonneg (z_step m z), abs_nonneg z]) (hzstep_abs m z)
          dsimp only [bound]
          nlinarith [eucSqNorm_nonneg v]
        · have heq : (fun y : Vec n => eucSqNorm (Jn z y)) = fun y => eucSqNorm y + z ^ 2 := by
            ext y; exact Jn_sq z y
          rw [heq, integral_add hμ₀_sq (integrable_const (z ^ 2)), integral_const,
            probReal_univ, one_smul]
          dsimp only [bound]
          nlinarith [eucSqNorm_nonneg v, sq_nonneg z, sq_nonneg (1 + r 0), sq_nonneg (1 + r z)]
      · have hlim := (ss_rho_tendsto_w2 hW2Conv hV v e0 hp_pos hp_cont (R := |z| + 1)
          (fun m => abs_le.mp ((hzstep_abs m z).trans (by linarith))) (hzstep_lim z)).2.1
        have hlim' := hlim.add (tendsto_const_nhds (x := z ^ 2))
        have hrhs : (∫ y : Vec n, eucSqNorm (Jn z y) ∂(ss_rhoMeas V p v z)) =
            (∫ y : Vec n, eucSqNorm y ∂(ss_rhoMeas V p v z)) + z ^ 2 := by
          have hpr := ss_rho_props hV v (e0 z) (hp_pos z)
          haveI := hpr.2.2.2.2.2.1
          have heq : (fun y : Vec n => eucSqNorm (Jn z y)) = fun y => eucSqNorm y + z ^ 2 := by
            ext y; exact Jn_sq z y
          rw [heq, integral_add hpr.2.2.2.2.2.2.1 (integrable_const (z ^ 2)), integral_const,
            probReal_univ, one_smul]
        rw [hrhs]
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt |z|
        refine hlim'.congr' ?_
        filter_upwards [Ici_mem_atTop M₀] with m hm
        have hzin : z ∈ Ico (-((2 + (m : ℝ)))) (2 + (m : ℝ)) := by
          have hm' : |z| < (m : ℝ) := lt_of_lt_of_le hM₀ (Nat.cast_le.mpr hm)
          exact ⟨by linarith [(abs_le.mp hm'.le).1], by linarith [(abs_le.mp hm'.le).2]⟩
        dsimp only [ρ_step]; rw [if_pos hzin]
        have hpr := ss_rho_props hV v (e0 (z_step m z)) (hp_pos (z_step m z))
        haveI := hpr.2.2.2.2.2.1
        have heq : (fun y : Vec n => eucSqNorm (Jn z y)) = fun y => eucSqNorm y + z ^ 2 := by
          ext y; exact Jn_sq z y
        rw [heq, integral_add hpr.2.2.2.2.2.2.1 (integrable_const (z ^ 2)), integral_const,
          probReal_univ, one_smul]
  -- Key Step B: `w2Sq (lam_m m) lam → 0` via `ss_joint_grid_lam_lim`
  have hlamm_w2 : Tendsto (fun m => w2Sq (lam_m m) lam) atTop (𝓝 0) := by
    have hμp_2 : μ_p {2} = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton 2), Measure.restrict_singleton,
        Real.volume_singleton, zero_smul, lintegral_zero_measure]
    exact ss_joint_grid_lam_lim hW2Conv hμ₀_prob hμ₀_sq hμp_prob hμp_2 hS_cont hS_sq_le
      hMmax_ge1 (fun z hz => hz_max hz) hν_opt hν_weak hν_sq hlam_prob hlam_sq hlam_int
      hcell_disj hcell_union hzstep_eq hzstep_dist hzstep_abs hνcell_prob hνcell_le_max
      hlamm_prob hlamm_sq
  -- Key Step C: Direct finite-sum coupling `w2Sq (μ_m m) (lam_m m)` via `ss_joint_grid_cost`
  have hgrid_cost : ∀ m, w2Sq (μ_m m) (lam_m m) ≤
      (∫ z in Ico (-2 : ℝ) 2, p z * (4 * M (z_step m z) * (C_1a * scalarDeficit p))) +
      (2 * C_tail_int + 4) * scalarDeficit p := fun m =>
    ss_joint_grid_cost hVillani hV e0 hp_pos hp_slc hp_cont hd_nn v hS_cont hS_cost_int hS_cost_bd
      hC1a hM_ge1 hM_cont hz_max hmid_cost htail_pos_pt htail_neg_pt hBpos_mono hBneg_anti
      htail_pos_int htail_neg_int htail_pos_bd htail_neg_bd m (hcell_disj m) (hcell_union m)
      (hzstep_eq m) (hzstep_abs m) (hμm_prob m) (hνcell_prob m) (hνcell_le_max m)
  -- Pass to `m → ∞` using `w2_triangle`
  have hint_lim : Tendsto (fun m =>
      ∫ z in Ico (-2 : ℝ) 2, p z * (4 * M (z_step m z) * (C_1a * scalarDeficit p))) atTop
      (𝓝 (16 * C_M * C_1a * scalarDeficit p)) := by
    have hval : (∫ z in Ico (-2 : ℝ) 2, p z * (4 * M z * (C_1a * scalarDeficit p))) =
        16 * C_M * C_1a * scalarDeficit p := by
      have hconst : ∀ z ∈ Ico (-2 : ℝ) 2,
          p z * (4 * M z * (C_1a * scalarDeficit p)) = 4 * C_M * C_1a * scalarDeficit p := fun z _ => by
        dsimp only [M, C_M]; field_simp [(hp_pos 0).ne', (hp_pos z).ne']
      rw [setIntegral_congr_fun measurableSet_Ico hconst, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - (-2))]
      ring
    rw [← hval]
    have hzstep_lim : ∀ z : ℝ, Tendsto (fun m => z_step m z) atTop (𝓝 z) := fun z => by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.dist_eq]
      calc |z_step m z - z| ≤ h m := hzstep_dist m z
        _ = 1 / ((m : ℝ) + 1) := by dsimp only [h, N]; push_cast; rfl
    refine tendsto_integral_of_dominated_convergence
      (fun z => p z * (4 * M_max * (C_1a * scalarDeficit p)))
      (fun m => by
        have hm_step : Measurable (z_step m) :=
          (measurable_of_countable (z_cell m)).comp (Int.measurable_floor.comp (measurable_id.mul_const _))
        exact (hp_cont.measurable.mul (((hM_cont.measurable.comp hm_step).const_mul 4).mul_const _)).aestronglyMeasurable)
      (hp_slc.integrable.mul_const _).integrableOn
      (fun m => by
        filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
        have hMle := hz_max (abs_le.mp ((hzstep_abs m z).trans (abs_le.mpr ⟨hz.1, hz.2.le⟩)))
        rw [Real.norm_of_nonneg (mul_nonneg (hp_pos z).le
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hM_ge1 (z_step m z)]))
            (mul_nonneg hC1a hd_nn)))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by norm_num))
            (mul_nonneg hC1a hd_nn)) (hp_pos z).le)
      (ae_of_all _ fun z =>
        tendsto_const_nhds.mul (((hM_cont.continuousAt.tendsto.comp (hzstep_lim z)).const_mul 4).mul_const _))
  refine ⟨hQ_prob, hlam_prob, hlam_sq, ?_⟩
  set B_lim := (16 * C_M * C_1a + 2 * C_tail_int + 4) * scalarDeficit p
  have hB_nn : 0 ≤ B_lim := by
    have hCt_nn : 0 ≤ C_tail_int * scalarDeficit p :=
      (setIntegral_nonneg measurableSet_Ici fun t ht =>
        mul_nonneg (hp_pos t).le ((w2Sq_nonneg _ _).trans (htail_pos_pt t ht))).trans htail_pos_bd
    have hCM_nn : 0 ≤ C_M := div_nonneg (sq_nonneg H) (hp_pos 0).le
    dsimp only [B_lim]; nlinarith [mul_nonneg hCM_nn hC1a]
  have hsqrt_le : Real.sqrt (w2Sq μ_YZ lam) ≤ Real.sqrt B_lim := by
    have hlim : Tendsto (fun m =>
        Real.sqrt (w2Sq (μ_m m) μ_YZ) +
        Real.sqrt ((∫ z in Ico (-2 : ℝ) 2, p z * (4 * M (z_step m z) * (C_1a * scalarDeficit p))) +
          (2 * C_tail_int + 4) * scalarDeficit p) +
        Real.sqrt (w2Sq (lam_m m) lam)) atTop (𝓝 (Real.sqrt B_lim)) := by
      have l1 : Tendsto (fun m => Real.sqrt (w2Sq (μ_m m) μ_YZ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hμm_w2
      have l2 : Tendsto (fun m =>
          Real.sqrt ((∫ z in Ico (-2 : ℝ) 2, p z * (4 * M (z_step m z) * (C_1a * scalarDeficit p))) +
            (2 * C_tail_int + 4) * scalarDeficit p)) atTop (𝓝 (Real.sqrt B_lim)) := by
        have hsum : Tendsto (fun m =>
            (∫ z in Ico (-2 : ℝ) 2, p z * (4 * M (z_step m z) * (C_1a * scalarDeficit p))) +
            (2 * C_tail_int + 4) * scalarDeficit p) atTop (𝓝 B_lim) := by
          have := hint_lim.add (tendsto_const_nhds (x := (2 * C_tail_int + 4) * scalarDeficit p))
          convert this using 2; dsimp only [B_lim]; ring
        exact Real.continuous_sqrt.continuousAt.tendsto.comp hsum
      have l3 : Tendsto (fun m => Real.sqrt (w2Sq (lam_m m) lam)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hlamm_w2
      simpa using (l1.add l2).add l3
    refine ge_of_tendsto hlim (Eventually.of_forall fun m => ?_)
    haveI := hμm_prob m
    haveI := hlamm_prob m
    have h1 := w2_triangle μ_YZ (μ_m m) lam hYZ_sq (hμm_sq m) hlam_sq
    have h2 := w2_triangle (μ_m m) (lam_m m) lam (hμm_sq m) (hlamm_sq m) hlam_sq
    have h3 : Real.sqrt (w2Sq (μ_m m) (lam_m m)) ≤
        Real.sqrt ((∫ z in Ico (-2 : ℝ) 2, p z * (4 * M (z_step m z) * (C_1a * scalarDeficit p))) +
          (2 * C_tail_int + 4) * scalarDeficit p) := Real.sqrt_le_sqrt (hgrid_cost m)
    rw [w2_symm μ_YZ (μ_m m)] at h1
    linarith
  have hnn1 : 0 ≤ Real.sqrt (w2Sq μ_YZ lam) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ Real.sqrt B_lim := Real.sqrt_nonneg _
  have hsq := sq_le_sq' (by linarith) hsqrt_le
  rwa [Real.sq_sqrt (w2Sq_nonneg _ _), Real.sq_sqrt hB_nn] at hsq

/-! ### Vertical quantile redistribution and horizontal Poincaré transport -/

/-- Vertical quantile redistribution `w2Sq λ (g μ₀ ⊗ U) ≤ C_vert * d`. -/
private theorem ss_vertical_redistribution
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    {f : ℝ → Vec n → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_spec : ∀ z ∈ Icc (-2 : ℝ) 2,
      (∀ x, 0 ≤ f z x ∧ f z x ≤ densitySup p ^ 2 / (p 0 * p z)) ∧
      (∫ x, f z x ∂(lawOfDensity (sliceDensity V p 0))) = 1)
    {C₅ : ℝ}
    (htwo : (∫ z : ℝ, ∫ y : ℝ,
      p z * p y * (min (densitySup p ^ 2 / (p 0 * p z)) (densitySup p ^ 2 / (p 0 * p y)) - 1)) ≤
      C₅ * scalarDeficit p) :
    let μ₀ := lawOfDensity (sliceDensity V p 0)
    let f_ext : ℝ → Vec n → ℝ := fun z x => if z ∈ Icc (-2 : ℝ) 2 then f z x else 1
    let F_p : ℝ → ℝ := fun z => ∫ t in Iic z, p t
    let S : ℝ → ℝ := fun z => Real.sqrt 3 * (2 * F_p z - 1)
    let Q : Measure (Vec n × ℝ) :=
      (μ₀.prod volume).withDensity (fun q => ENNReal.ofReal (p q.2 * f_ext q.2 q.1))
    let lam : Measure (Vec (n + 1)) := Q.map (fun q => Jn (S q.2) q.1)
    let g : Vec n → ℝ := fun x => ∫ z : ℝ, p z * f_ext z x
    let gμ₀ : Measure (Vec n) := μ₀.withDensity (fun x => ENNReal.ofReal (g x))
    let prod_g : Measure (Vec (n + 1)) :=
      (gμ₀.prod uniformIntervalMeasure).map (fun q => Jn q.2 q.1)
    Measurable g ∧
    (∀ x, 0 ≤ g x ∧ g x ≤ 1 + 4 * (densitySup p ^ 2 / p 0 + densitySup p)) ∧
    (∫ x, g x ∂μ₀) = 1 ∧
    (∫ x, (g x - 1) ^ 2 ∂μ₀) ≤ C₅ * scalarDeficit p ∧
    IsProbabilityMeasure gμ₀ ∧
    Integrable (fun x => eucSqNorm x) gμ₀ ∧
    IsProbabilityMeasure prod_g ∧
    Integrable (fun w => eucSqNorm w) prod_g ∧
    w2Sq lam prod_g ≤
      (24 + 192 * (4 * (densitySup p ^ 2 / p 0) + 1)) * (C₅ * scalarDeficit p) := by
  intro μ₀ f_ext F_p S Q lam g gμ₀ prod_g
  obtain ⟨e0, hp_pos, p1, _, h1, _, _⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p :=
    hp_eq ▸ (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  obtain ⟨hH0, hH_le, _, _, hd_nn, _⟩ := scalar_deficit_identity hp_slc
  have hp_cont : Continuous p := continuous_iff_continuousAt.2 fun z => (h1 z).continuousAt
  obtain ⟨_, _, _, _, _, hμ₀_prob, hμ₀_sq⟩ := ss_slice_props hV (e0 0) (hp_pos 0)
  obtain ⟨_, _, hFp_bd, hFp_cont, _, _⟩ :=
    ss_cdf_pushforward_unif hp_slc.nonneg hp_slc.integrable hp_slc.mass ⟨densitySup p, hH0, hH_le⟩
  set H := densitySup p
  set M : ℝ → ℝ := fun z => H ^ 2 / (p 0 * p z)
  set C_M : ℝ := H ^ 2 / p 0
  have hCM_pos : 0 < C_M := div_pos (sq_pos_of_pos hH0) (hp_pos 0)
  have hpM : ∀ z, p z * M z = C_M := fun z => by
    dsimp only [M, C_M]; field_simp [(hp_pos 0).ne', (hp_pos z).ne']
  have hfext_meas : Measurable (Function.uncurry f_ext) :=
    hf_meas.piecewise (measurable_fst measurableSet_Icc) measurable_const
  have hfext_nn : ∀ z x, 0 ≤ f_ext z x := fun z x => by
    dsimp only [f_ext]; split_ifs with hz; exact ((hf_spec z hz).1 x).1; norm_num
  -- Dominating function `w_dom z = if z ∈ [-2, 2] then C_M else p z`
  let w_dom : ℝ → ℝ := fun z => if z ∈ Icc (-2 : ℝ) 2 then C_M else p z
  have hwdom_nn : ∀ z, 0 ≤ w_dom z := fun z => by
    dsimp only [w_dom]; split_ifs; exact hCM_pos.le; exact (hp_pos z).le
  have hpf_le_wdom : ∀ z x, p z * f_ext z x ≤ w_dom z := fun z x => by
    dsimp only [f_ext, w_dom]; split_ifs with hz
    · exact (mul_le_mul_of_nonneg_left ((hf_spec z hz).1 x).2 (hp_pos z).le).trans_eq (hpM z)
    · rw [mul_one]
  have hwdom_int : Integrable w_dom volume := by
    have h1 : Integrable ((Icc (-2 : ℝ) 2).indicator (fun _ => C_M)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (continuousOn_const.integrableOn_Icc (a := -2) (b := 2))
    have h2 : Integrable ((Icc (-2 : ℝ) 2)ᶜ.indicator p) volume :=
      (integrable_indicator_iff measurableSet_Icc.compl).mpr hp_slc.integrable.integrableOn
    have heq : w_dom = fun z =>
        (Icc (-2 : ℝ) 2).indicator (fun _ => C_M) z + (Icc (-2 : ℝ) 2)ᶜ.indicator p z := by
      ext z; dsimp only [w_dom]
      by_cases hz : z ∈ Icc (-2 : ℝ) 2
      · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz]
      · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz]
    rw [heq]; exact h1.add h2
  have hwdom_mass : (∫ z : ℝ, w_dom z) ≤ 4 * C_M + 1 := by
    have h1 : Integrable (fun z => (Icc (-2 : ℝ) 2).indicator (fun _ => C_M) z) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (continuousOn_const.integrableOn_Icc (a := -2) (b := 2))
    have h2 : Integrable (fun z => (Icc (-2 : ℝ) 2)ᶜ.indicator p z) volume :=
      (integrable_indicator_iff measurableSet_Icc.compl).mpr hp_slc.integrable.integrableOn
    have heq : w_dom = fun z =>
        (Icc (-2 : ℝ) 2).indicator (fun _ => C_M) z + (Icc (-2 : ℝ) 2)ᶜ.indicator p z := by
      ext z; dsimp only [w_dom]
      by_cases hz : z ∈ Icc (-2 : ℝ) 2
      · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz]
      · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz]
    rw [heq, integral_add h1 h2,
      integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc.compl,
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - (-2))]
    have hp_le1 : (∫ z in (Icc (-2 : ℝ) 2)ᶜ, p z) ≤ 1 :=
      (setIntegral_le_integral hp_slc.integrable (ae_of_all _ hp_slc.nonneg)).trans_eq hp_slc.mass
    linarith
  -- Relate `g x` to `1 + G_univ x` via `ss_G_l2_bound`
  have hG_bound := fun (J : Set ℝ) (hJ : MeasurableSet J) =>
    ss_G_l2_bound hV hf hp_eq hf_meas hf_spec htwo J hJ
  have hG_univ := hG_bound univ MeasurableSet.univ
  have hpf_int_z : ∀ x, Integrable (fun z => p z * f_ext z x) volume := fun x =>
    hwdom_int.mono' (hp_cont.measurable.mul (hfext_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (hp_pos z).le (hfext_nn z x))]; exact hpf_le_wdom z x)
  have hg_eq : ∀ x, g x = 1 + ∫ z in (univ : Set ℝ), p z * (f_ext z x - 1) := fun x => by
    rw [Measure.restrict_univ]
    have hsub : (fun z => p z * (f_ext z x - 1)) = fun z => p z * f_ext z x - p z := by ext z; ring
    rw [hsub, integral_sub (hpf_int_z x) hp_slc.integrable, hp_slc.mass]
    dsimp only [g]; ring
  have hg_meas : Measurable g := by
    have : g = fun x => 1 + ∫ z in (univ : Set ℝ), p z * (f_ext z x - 1) := funext hg_eq
    rw [this]; exact measurable_const.add hG_univ.2.1
  have hg_nn : ∀ x, 0 ≤ g x := fun x =>
    integral_nonneg fun z => mul_nonneg (hp_pos z).le (hfext_nn z x)
  have hg_le : ∀ x, g x ≤ 1 + 4 * (C_M + H) := fun x => by
    rw [hg_eq x]; linarith [(abs_le.mp (hG_univ.2.2.1 x)).2]
  have hg_mean : (∫ x, g x ∂μ₀) = 1 := by
    have : g = fun x => 1 + ∫ z in (univ : Set ℝ), p z * (f_ext z x - 1) := funext hg_eq
    rw [this, integral_add (integrable_const (1 : ℝ))
      ((integrable_const (4 * (C_M + H))).mono' hG_univ.2.1.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hG_univ.2.2.1 x)),
      integral_const, probReal_univ, one_smul, hG_univ.2.2.2.1, add_zero]
  have hg_l2 : (∫ x, (g x - 1) ^ 2 ∂μ₀) ≤ C₅ * scalarDeficit p := by
    have heq : (fun x => (g x - 1) ^ 2) = fun x => (∫ z in (univ : Set ℝ), p z * (f_ext z x - 1)) ^ 2 := by
      ext x; rw [hg_eq x]; ring
    rw [heq]; exact hG_univ.2.2.2.2
  have hg_int_μ₀ : Integrable g μ₀ :=
    (integrable_const (1 + 4 * (C_M + H))).mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg_nn x)]; exact hg_le x)
  have hgμ₀_prob : IsProbabilityMeasure gμ₀ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int_μ₀ (ae_of_all _ hg_nn), hg_mean, ENNReal.ofReal_one]
  have hgμ₀_le : gμ₀ ≤ ENNReal.ofReal (1 + 4 * (C_M + H)) • μ₀ := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [withDensity_apply _ hs, Measure.smul_apply, smul_eq_mul]
    simpa only [lintegral_const, Measure.restrict_apply_univ] using
      (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hg_le x) :
        (∫⁻ x in s, ENNReal.ofReal (g x) ∂μ₀) ≤ ∫⁻ _ in s, ENNReal.ofReal (1 + 4 * (C_M + H)) ∂μ₀)
  have hgμ₀_sq : Integrable (fun x => eucSqNorm x) gμ₀ := ss_integrable_of_le_smul hgμ₀_le hμ₀_sq
  let Φ_id : Vec n × ℝ → Vec (n + 1) := fun q => Jn q.2 q.1
  have hΦid_meas : Measurable Φ_id := measurable_Jn.comp (measurable_snd.prodMk measurable_fst)
  have hprodg_prob : IsProbabilityMeasure prod_g :=
    isProbabilityMeasure_map_of_measurable (gμ₀.prod uniformIntervalMeasure) hΦid_meas
  have hprodg_sq : Integrable (fun w => eucSqNorm w) prod_g := by
    refine (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable hΦid_meas.aemeasurable).2 ?_
    change Integrable (fun q : Vec n × ℝ => eucSqNorm (Φ_id q)) _
    have heq : (fun q : Vec n × ℝ => eucSqNorm (Φ_id q)) = fun q => eucSqNorm q.1 + q.2 ^ 2 := by
      ext q; exact Jn_sq q.2 q.1
    rw [heq]
    exact (hgμ₀_sq.comp_fst _).add (integrable_sq_unif.comp_snd _)
  -- Conditional CDF `F_x z` and vertical map `T_vert x z`
  let F_cond : Vec n → ℝ → ℝ := fun x z =>
    if g x = 0 then 0 else (1 / g x) * ∫ t in Iic z, p t * f_ext t x
  let T_vert : Vec n → ℝ → ℝ := fun x z => Real.sqrt 3 * (2 * F_cond x z - 1)
  have hFcond_bd : ∀ x z, 0 ≤ F_cond x z ∧ F_cond x z ≤ 1 := fun x z => by
    dsimp only [F_cond]; split_ifs with hgx
    · exact ⟨le_rfl, zero_le_one⟩
    · have hgx_pos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hgx)
      constructor
      · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Iic fun t _ =>
          mul_nonneg (hp_pos t).le (hfext_nn t x))
      · have hle : (∫ t in Iic z, p t * f_ext t x) ≤ g x :=
          setIntegral_le_integral (hpf_int_z x) (ae_of_all _ fun t => mul_nonneg (hp_pos t).le (hfext_nn t x))
        rw [one_div, inv_mul_le_iff₀ hgx_pos, mul_one]; exact hle
  have hFcond_cont_z : ∀ x, Continuous (F_cond x) := fun x => by
    dsimp only [F_cond]; split_ifs with hgx
    · exact continuous_const
    · have hgx_pos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hgx)
      let q_x : ℝ → ℝ := fun t => (1 / g x) * (p t * f_ext t x)
      have hqx_nn : ∀ t, 0 ≤ q_x t := fun t => mul_nonneg (by positivity) (mul_nonneg (hp_pos t).le (hfext_nn t x))
      have hqx_int : Integrable q_x volume := (hpf_int_z x).const_mul (1 / g x)
      have hqx_mass : (∫ t, q_x t) = 1 := by
        rw [integral_const_mul]; dsimp only [g]; rw [one_div_mul_cancel hgx]
      have hqx_bdd : ∃ B : ℝ, 0 < B ∧ ∀ t, q_x t ≤ B :=
        ⟨(1 / g x) * (C_M + H), by positivity, fun t =>
          mul_le_mul_of_nonneg_left ((hpf_le_wdom t x).trans (by
            dsimp only [w_dom]; split_ifs; linarith [hH0]; linarith [hH_le t, hCM_pos])) (by positivity)⟩
      have hc := (ss_cdf_pushforward_unif hqx_nn hqx_int hqx_mass hqx_bdd).2.2.2.1
      refine hc.congr fun z => ?_
      exact integral_const_mul (μ := volume.restrict (Iic z)) (1 / g x)
        (fun t => p t * f_ext t x)
  have hFcond_meas_x : ∀ z, Measurable (fun x => F_cond x z) := fun z => by
    have hm_int : Measurable (fun x : Vec n => ∫ t in Iic z, p t * f_ext t x) := by
      have heq : (fun x : Vec n => ∫ t in Iic z, p t * f_ext t x) =
          fun x => ∫ t, (Iic z).indicator (fun t => p t * f_ext t x) t :=
        funext fun x => (integral_indicator measurableSet_Iic).symm
      rw [heq]
      have hj : Measurable (fun q : Vec n × ℝ => (Iic z).indicator (fun t => p t * f_ext t q.1) q.2) := by
        have hbody : Measurable (fun q : Vec n × ℝ => p q.2 * f_ext q.2 q.1) :=
          (hp_cont.measurable.comp measurable_snd).mul
            (hfext_meas.comp (measurable_snd.prodMk measurable_fst))
        have hind : (fun q : Vec n × ℝ => (Iic z).indicator (fun t => p t * f_ext t q.1) q.2) =
            {q : Vec n × ℝ | q.2 ∈ Iic z}.indicator (fun q => p q.2 * f_ext q.2 q.1) := by
          ext ⟨x, t⟩
          by_cases ht : t ∈ Iic z
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show (x, t) ∈ _ from ht)]
          · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show (x, t) ∉ _ from ht)]
        rw [hind]
        exact hbody.indicator (measurable_snd measurableSet_Iic)
      exact hj.stronglyMeasurable.integral_prod_right.measurable
    dsimp only [F_cond]
    exact Measurable.ite (hg_meas (measurableSet_singleton 0)) measurable_const
      ((measurable_const.div hg_meas).mul hm_int)
  -- Joint measurability of `F_cond` via dyadic approximation (Carathéodory)
  have hFcond_joint : Measurable (fun q : Vec n × ℝ => F_cond q.1 q.2) := by
    let approx : ℕ → Vec n × ℝ → ℝ := fun k q =>
      F_cond q.1 ((⌊q.2 * ((k : ℝ) + 1)⌋ : ℝ) / ((k : ℝ) + 1))
    have happrox_meas : ∀ k, Measurable (approx k) := fun k => by
      intro s hs
      have hdecomp : approx k ⁻¹' s =
          ⋃ j : ℤ, ({q : Vec n × ℝ | ⌊q.2 * ((k : ℝ) + 1)⌋ = j} ∩
            {q : Vec n × ℝ | F_cond q.1 ((j : ℝ) / ((k : ℝ) + 1)) ∈ s}) := by
        ext ⟨x, z⟩; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq, approx]
        exact ⟨fun h => ⟨⌊z * ((k : ℝ) + 1)⌋, rfl, h⟩, fun ⟨j, hj, h⟩ => by rw [hj]; exact h⟩
      rw [hdecomp]
      refine MeasurableSet.iUnion fun j => ?_
      have h1 : MeasurableSet {q : Vec n × ℝ | ⌊q.2 * ((k : ℝ) + 1)⌋ = j} := by
        have hset : {q : Vec n × ℝ | ⌊q.2 * ((k : ℝ) + 1)⌋ = j} =
            (fun q : Vec n × ℝ => q.2 * ((k : ℝ) + 1)) ⁻¹' Ico (j : ℝ) ((j : ℝ) + 1) := by
          ext ⟨x, z⟩; simp only [mem_setOf_eq, mem_preimage, mem_Ico, Int.floor_eq_iff]
        rw [hset]
        exact (measurable_snd.mul_const _) measurableSet_Ico
      have h2 : MeasurableSet {q : Vec n × ℝ | F_cond q.1 ((j : ℝ) / ((k : ℝ) + 1)) ∈ s} :=
        ((hFcond_meas_x ((j : ℝ) / ((k : ℝ) + 1))).comp measurable_fst) hs
      exact h1.inter h2
    have hpt : ∀ q : Vec n × ℝ, Tendsto (fun k => approx k q) atTop (𝓝 (F_cond q.1 q.2)) := by
      intro q
      have hz_lim : Tendsto (fun k : ℕ => ((⌊q.2 * ((k : ℝ) + 1)⌋ : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 q.2) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Real.dist_eq, abs_le]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h1 : (⌊q.2 * ((k : ℝ) + 1)⌋ : ℝ) ≤ q.2 * ((k : ℝ) + 1) := Int.floor_le _
        have h2 : q.2 * ((k : ℝ) + 1) < (⌊q.2 * ((k : ℝ) + 1)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have hd1 : (⌊q.2 * ((k : ℝ) + 1)⌋ : ℝ) / ((k : ℝ) + 1) ≤ q.2 := (div_le_iff₀ hk_pos).mpr h1
        have hd2 : q.2 - 1 / ((k : ℝ) + 1) ≤ (⌊q.2 * ((k : ℝ) + 1)⌋ : ℝ) / ((k : ℝ) + 1) := by
          have : q.2 - 1 / ((k : ℝ) + 1) = (q.2 * ((k : ℝ) + 1) - 1) / ((k : ℝ) + 1) := by
            field_simp [hk_pos.ne']
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
        constructor <;> linarith [div_pos one_pos hk_pos]
      exact (hFcond_cont_z q.1).continuousAt.tendsto.comp hz_lim
    exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr hpt)
  have hTvert_meas : Measurable (fun q : Vec n × ℝ => T_vert q.1 q.2) :=
    measurable_const.mul ((measurable_const.mul hFcond_joint).sub measurable_const)
  -- Pushforward of `Q` by `(q ↦ (Jn (S q.2) q.1, Jn (T_vert q.1 q.2) q.1))`
  let Ψ : Vec n × ℝ → Vec (n + 1) × Vec (n + 1) := fun q =>
    (Jn (S q.2) q.1, Jn (T_vert q.1 q.2) q.1)
  have hS_cont : Continuous S := continuous_const.mul ((continuous_const.mul hFp_cont).sub continuous_const)
  have hΨ_meas : Measurable Ψ :=
    (measurable_Jn.comp ((hS_cont.measurable.comp measurable_snd).prodMk measurable_fst)).prodMk
      (measurable_Jn.comp (hTvert_meas.prodMk measurable_fst))
  have hpf_meas : Measurable (fun q : Vec n × ℝ => ENNReal.ofReal (p q.2 * f_ext q.2 q.1)) :=
    ((hp_cont.measurable.comp measurable_snd).mul
      (hfext_meas.comp (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod_symm _ hpf_meas.aemeasurable]
    have hinner : ∀ z : ℝ, (∫⁻ x : Vec n, ENNReal.ofReal (p z * f_ext z x) ∂μ₀) =
        ENNReal.ofReal (p z) := fun z => by
      simp_rw [ENNReal.ofReal_mul (hp_pos z).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h1 : (∫⁻ x : Vec n, ENNReal.ofReal (f_ext z x) ∂μ₀) = 1 := by
        dsimp only [f_ext]; split_ifs with hz
        · have hf_int : Integrable (f z) μ₀ :=
            (integrable_const (M z)).mono'
              (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              (ae_of_all _ fun x => by
                rw [Real.norm_of_nonneg ((hf_spec z hz).1 x).1]; exact ((hf_spec z hz).1 x).2)
          rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun x => ((hf_spec z hz).1 x).1),
            (hf_spec z hz).2, ENNReal.ofReal_one]
        · simp [ENNReal.ofReal_one]
      rw [h1, mul_one]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hp_slc.integrable (ae_of_all _ hp_slc.nonneg),
      hp_slc.mass, ENNReal.ofReal_one]
  have hpiC_prob : IsProbabilityMeasure (Q.map Ψ) := isProbabilityMeasure_map_of_measurable Q hΨ_meas
  have hpiC_fst : (Q.map Ψ).map Prod.fst = lam := by
    rw [Measure.map_map measurable_fst hΨ_meas]; rfl
  have hpiC_snd : (Q.map Ψ).map Prod.snd = prod_g := by
    -- Show `Q.map (fun q => (q.1, T_vert q.1 q.2)) = gμ₀.prod uniformIntervalMeasure`
    let Ψ₂ : Vec n × ℝ → Vec n × ℝ := fun q => (q.1, T_vert q.1 q.2)
    have hΨ₂_meas : Measurable Ψ₂ := measurable_fst.prodMk hTvert_meas
    have hpair_eq : Q.map Ψ₂ = gμ₀.prod uniformIntervalMeasure := by
      haveI : IsProbabilityMeasure (Q.map Ψ₂) := isProbabilityMeasure_map_of_measurable Q hΨ₂_meas
      refine Measure.ext_prod fun {A B} hA hB => ?_
      rw [Measure.map_apply hΨ₂_meas (hA.prod hB), Measure.prod_prod]
      dsimp only [Q, gμ₀]
      rw [withDensity_apply _ (hΨ₂_meas (hA.prod hB)), withDensity_apply _ hA,
        ← lintegral_indicator (hΨ₂_meas (hA.prod hB)), lintegral_prod _
          (hpf_meas.indicator (hΨ₂_meas (hA.prod hB))).aemeasurable,
        ← lintegral_mul_const _ (hg_meas.ennreal_ofReal),
        ← lintegral_indicator hA]
      refine lintegral_congr fun x => ?_
      by_cases hxA : x ∈ A
      · rw [Set.indicator_of_mem hxA]
        have hset : ∀ z : ℝ, (Ψ₂ ⁻¹' (A ×ˢ B)).indicator
            (fun q => ENNReal.ofReal (p q.2 * f_ext q.2 q.1)) (x, z) =
            (T_vert x ⁻¹' B).indicator (fun z => ENNReal.ofReal (p z * f_ext z x)) z := fun z => by
          by_cases hzB : T_vert x z ∈ B
          · rw [Set.indicator_of_mem (show (x, z) ∈ Ψ₂ ⁻¹' (A ×ˢ B) from ⟨hxA, hzB⟩),
              Set.indicator_of_mem (show z ∈ T_vert x ⁻¹' B from hzB)]
          · rw [Set.indicator_of_notMem (show (x, z) ∉ Ψ₂ ⁻¹' (A ×ˢ B) from fun h => hzB h.2),
              Set.indicator_of_notMem (show z ∉ T_vert x ⁻¹' B from hzB)]
        simp_rw [hset]
        by_cases hgx : g x = 0
        · rw [hgx, ENNReal.ofReal_zero, zero_mul]
          have h0 : (∫⁻ z, ENNReal.ofReal (p z * f_ext z x)) = 0 := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hpf_int_z x)
              (ae_of_all _ fun z => mul_nonneg (hp_pos z).le (hfext_nn z x))]
            change ENNReal.ofReal (g x) = 0; rw [hgx, ENNReal.ofReal_zero]
          exact le_antisymm ((lintegral_mono fun z => Set.indicator_le_self _ _ z).trans_eq h0) bot_le
        · have hgx_pos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hgx)
          let q_x : ℝ → ℝ := fun z => (1 / g x) * (p z * f_ext z x)
          have hqx_nn : ∀ z, 0 ≤ q_x z := fun z =>
            mul_nonneg (by positivity) (mul_nonneg (hp_pos z).le (hfext_nn z x))
          have hqx_int : Integrable q_x volume := (hpf_int_z x).const_mul (1 / g x)
          have hqx_mass : (∫ z, q_x z) = 1 := by
            rw [integral_const_mul]; dsimp only [g]; rw [one_div_mul_cancel hgx]
          have hqx_bdd : ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ z, q_x z ≤ B₀ :=
            ⟨(1 / g x) * (C_M + H), by positivity, fun z =>
              mul_le_mul_of_nonneg_left ((hpf_le_wdom z x).trans (by
                dsimp only [w_dom]; split_ifs; linarith [hH0]; linarith [hH_le z, hCM_pos])) (by positivity)⟩
          have hpush := (ss_cdf_pushforward_unif hqx_nn hqx_int hqx_mass hqx_bdd).2.2.2.2.2
          have hT_eq : T_vert x = fun z => Real.sqrt 3 * (2 * (∫ t in Iic z, q_x t) - 1) := by
            ext z; dsimp only [T_vert, F_cond, q_x]; rw [if_neg hgx, integral_const_mul]
          have hmeas_Tx : Measurable (T_vert x) :=
            measurable_const.mul ((measurable_const.mul (hFcond_cont_z x).measurable).sub measurable_const)
          have hB_val : (volume.withDensity (fun z => ENNReal.ofReal (q_x z))) (T_vert x ⁻¹' B) =
              uniformIntervalMeasure B := by
            rw [← Measure.map_apply hmeas_Tx hB, hT_eq, hpush]
          rw [withDensity_apply _ (hmeas_Tx hB), ← lintegral_indicator (hmeas_Tx hB)] at hB_val
          have hscale : ∀ z, (T_vert x ⁻¹' B).indicator (fun z => ENNReal.ofReal (p z * f_ext z x)) z =
              ENNReal.ofReal (g x) * (T_vert x ⁻¹' B).indicator (fun z => ENNReal.ofReal (q_x z)) z := fun z => by
            by_cases hz : z ∈ T_vert x ⁻¹' B
            · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ← ENNReal.ofReal_mul hgx_pos.le]
              congr 1; dsimp only [q_x]; field_simp [hgx_pos.ne']
            · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
          simp_rw [hscale]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hB_val]
      · rw [Set.indicator_of_notMem hxA]
        have h0 : ∀ z, (Ψ₂ ⁻¹' (A ×ˢ B)).indicator
            (fun q => ENNReal.ofReal (p q.2 * f_ext q.2 q.1)) (x, z) = 0 := fun z =>
          Set.indicator_of_notMem (fun (h : (x, z) ∈ Ψ₂ ⁻¹' (A ×ˢ B)) => hxA h.1) _
        simp_rw [h0]; simp
    have hcomp : Prod.snd ∘ Ψ = Φ_id ∘ Ψ₂ := rfl
    rw [Measure.map_map measurable_snd hΨ_meas, hcomp, ← Measure.map_map hΦid_meas hΨ₂_meas,
      hpair_eq]
  -- Bound the squared vertical transport cost
  have hcost_eq : ∀ q : Vec n × ℝ, eucSqNorm ((Ψ q).1 - (Ψ q).2) = 12 * (F_p q.2 - F_cond q.1 q.2) ^ 2 := by
    intro q
    have hsub : (Ψ q).1 - (Ψ q).2 = Jn (S q.2 - T_vert q.1 q.2) 0 := by
      funext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [Ψ, Jn_cast]
      · obtain rfl : i = 0 := Subsingleton.elim _ _; simp [Ψ, Jn_last]
    rw [hsub, Jn_sq, eucSqNorm_zero, zero_add]
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hst : S q.2 - T_vert q.1 q.2 = 2 * Real.sqrt 3 * (F_p q.2 - F_cond q.1 q.2) := by
      dsimp only [S, T_vert]; ring
    rw [hst, mul_pow, mul_pow, h3]; ring
  have hcost_bd : ∀ q : Vec n × ℝ, eucSqNorm ((Ψ q).1 - (Ψ q).2) ≤ 12 := fun q => by
    rw [hcost_eq q]
    have h1 : |F_p q.2 - F_cond q.1 q.2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(hFp_bd q.2).1, (hFp_bd q.2).2,
        (hFcond_bd q.1 q.2).1, (hFcond_bd q.1 q.2).2]
    have h2 : (F_p q.2 - F_cond q.1 q.2) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (F_p q.2 - F_cond q.1 q.2)]
    linarith
  have hcost_int_Q : Integrable (fun q : Vec n × ℝ => eucSqNorm ((Ψ q).1 - (Ψ q).2)) Q :=
    (integrable_const (12 : ℝ)).mono' (measurable_cost.comp hΨ_meas).aestronglyMeasurable
      (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]; exact hcost_bd q)
  have hcost_int_piC : Integrable (fun w : Vec (n + 1) × Vec (n + 1) => eucSqNorm (w.1 - w.2)) (Q.map Ψ) :=
    (integrable_map_measure measurable_cost.aestronglyMeasurable hΨ_meas.aemeasurable).2 hcost_int_Q
  have hw2_le : w2Sq lam prod_g ≤ ∫ q, 12 * (F_p q.2 - F_cond q.1 q.2) ^ 2 ∂Q := by
    calc w2Sq lam prod_g
        ≤ ∫ w, eucSqNorm (w.1 - w.2) ∂(Q.map Ψ) :=
          w2SqWith_le_of_coupling (fun _ _ => eucSqNorm_nonneg _) (Q.map Ψ) hpiC_fst hpiC_snd hcost_int_piC
      _ = ∫ q, eucSqNorm ((Ψ q).1 - (Ψ q).2) ∂Q :=
          integral_map hΨ_meas.aemeasurable measurable_cost.aestronglyMeasurable
      _ = ∫ q, 12 * (F_p q.2 - F_cond q.1 q.2) ^ 2 ∂Q :=
          integral_congr_ae (ae_of_all _ hcost_eq)
  -- Pointwise split on `g x < 1/2` vs `1/2 ≤ g x`
  have hcost_val : (∫ q, 12 * (F_p q.2 - F_cond q.1 q.2) ^ 2 ∂Q) ≤
      (24 + 192 * (4 * C_M + 1)) * (C₅ * scalarDeficit p) := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hpf_meas.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    let K_int : Vec n × ℝ → ℝ := fun q =>
      12 * (F_p q.2 - F_cond q.1 q.2) ^ 2 * (p q.2 * f_ext q.2 q.1)
    have hK_eq : (fun q : Vec n × ℝ =>
        (ENNReal.ofReal (p q.2 * f_ext q.2 q.1)).toReal • (12 * (F_p q.2 - F_cond q.1 q.2) ^ 2)) =
        K_int := by
      ext q; rw [ENNReal.toReal_ofReal (mul_nonneg (hp_pos q.2).le (hfext_nn q.2 q.1)), smul_eq_mul, mul_comm]
    have hK_int : Integrable K_int (μ₀.prod volume) := by
      have h1 := (integrable_withDensity_iff_integrable_smul₀' hpf_meas.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).1 (hcost_int_Q.congr (ae_of_all _ hcost_eq))
      rwa [hK_eq] at h1
    rw [hK_eq]
    let A_lo : Set (Vec n) := {x | g x < 1 / 2}
    have hAlo_meas : MeasurableSet A_lo := measurableSet_lt hg_meas measurable_const
    -- Bound on `A_lo`: `∫_{A_lo} ∫_ℝ K_int ≤ 24 * ‖g - 1‖₂²`
    have hpt_lo : ∀ x ∈ A_lo, (∫ z : ℝ, K_int (x, z)) ≤ 24 * (g x - 1) ^ 2 := fun x hx => by
      have h1 : ∀ z : ℝ, K_int (x, z) ≤ 12 * (p z * f_ext z x) := fun z => by
        dsimp only [K_int]
        have hdiff : (F_p z - F_cond x z) ^ 2 ≤ 1 := by
          have habs : |F_p z - F_cond x z| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [(hFp_bd z).1, (hFp_bd z).2,
              (hFcond_bd x z).1, (hFcond_bd x z).2]
          rw [← sq_abs]; nlinarith [abs_nonneg (F_p z - F_cond x z)]
        nlinarith [mul_nonneg (hp_pos z).le (hfext_nn z x)]
      have hi : Integrable (fun z => K_int (x, z)) volume :=
        ((hpf_int_z x).const_mul 12).mono'
          (((continuous_const.mul ((hFp_cont.sub (hFcond_cont_z x)).pow 2)).measurable.mul
            (hp_cont.measurable.mul (hfext_meas.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable)
          (ae_of_all _ fun z => by
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
              (mul_nonneg (hp_pos z).le (hfext_nn z x)))]; exact h1 z)
      have h2 : (∫ z : ℝ, K_int (x, z)) ≤ 12 * g x := by
        calc ∫ z : ℝ, K_int (x, z) ≤ ∫ z : ℝ, 12 * (p z * f_ext z x) :=
              integral_mono hi ((hpf_int_z x).const_mul 12) h1
          _ = 12 * g x := integral_const_mul 12 _
      have hx' : g x < 1 / 2 := hx
      have h3 : g x ≤ 2 * (g x - 1) ^ 2 := by nlinarith [hg_nn x]
      linarith
    -- Bound on `A_loᶜ` (`1/2 ≤ g x`): `K_int (x, z) ≤ 96 * w_dom z * (G_{Iic z}(x)^2 + (g x - 1)^2)`
    have hpt_hi : ∀ x ∉ A_lo, ∀ z : ℝ,
        K_int (x, z) ≤ 96 * w_dom z *
          ((∫ t in Iic z, p t * (f_ext t x - 1)) ^ 2 + (g x - 1) ^ 2) := fun x hx z => by
      have hgx_ge : 1 / 2 ≤ g x := not_lt.mp hx
      have hgx_pos : 0 < g x := by linarith
      have hdiff : g x * (F_cond x z - F_p z) =
          (∫ t in Iic z, p t * (f_ext t x - 1)) - (g x - 1) * F_p z := by
        have hsub : (∫ t in Iic z, p t * (f_ext t x - 1)) =
            (∫ t in Iic z, p t * f_ext t x) - F_p z := by
          have heq : (fun t => p t * (f_ext t x - 1)) = fun t => p t * f_ext t x - p t := by
            ext t; ring
          rw [heq]; exact integral_sub (hpf_int_z x).integrableOn hp_slc.integrable.integrableOn
        dsimp only [F_cond]; rw [if_neg hgx_pos.ne', hsub]
        field_simp [hgx_pos.ne']; ring
      have hsq : (F_p z - F_cond x z) ^ 2 ≤
          8 * ((∫ t in Iic z, p t * (f_ext t x - 1)) ^ 2 + (g x - 1) ^ 2) := by
        have h1 : (g x) ^ 2 * (F_p z - F_cond x z) ^ 2 =
            ((∫ t in Iic z, p t * (f_ext t x - 1)) - (g x - 1) * F_p z) ^ 2 := by
          have : g x * (F_p z - F_cond x z) = -(g x * (F_cond x z - F_p z)) := by ring
          rw [← mul_pow, this, neg_sq, hdiff]
        have h2 : ((∫ t in Iic z, p t * (f_ext t x - 1)) - (g x - 1) * F_p z) ^ 2 ≤
            2 * (∫ t in Iic z, p t * (f_ext t x - 1)) ^ 2 + 2 * ((g x - 1) * F_p z) ^ 2 := by
          nlinarith [sq_nonneg ((∫ t in Iic z, p t * (f_ext t x - 1)) + (g x - 1) * F_p z)]
        have h3 : ((g x - 1) * F_p z) ^ 2 ≤ (g x - 1) ^ 2 := by
          rw [mul_pow]
          have hF2 : (F_p z) ^ 2 ≤ 1 := by nlinarith [(hFp_bd z).1, (hFp_bd z).2]
          nlinarith [sq_nonneg (g x - 1)]
        have h4 : (1 / 4 : ℝ) ≤ (g x) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (F_p z - F_cond x z)]
      dsimp only [K_int]
      have h12 : 12 * (F_p z - F_cond x z) ^ 2 ≤
          96 * ((∫ t in Iic z, p t * (f_ext t x - 1)) ^ 2 + (g x - 1) ^ 2) := by linarith
      calc 12 * (F_p z - F_cond x z) ^ 2 * (p z * f_ext z x)
          ≤ (96 * ((∫ t in Iic z, p t * (f_ext t x - 1)) ^ 2 + (g x - 1) ^ 2)) * w_dom z :=
            mul_le_mul h12 (hpf_le_wdom z x) (mul_nonneg (hp_pos z).le (hfext_nn z x))
              (by positivity)
        _ = 96 * w_dom z * ((∫ t in Iic z, p t * (f_ext t x - 1)) ^ 2 + (g x - 1) ^ 2) := by ring
    -- Integrate both parts and sum
    have hsplit : (∫ q, K_int q ∂(μ₀.prod volume)) =
        (∫ x in A_lo, (∫ z : ℝ, K_int (x, z)) ∂μ₀) +
        (∫ x in A_loᶜ, (∫ z : ℝ, K_int (x, z)) ∂μ₀) := by
      rw [integral_prod _ hK_int, ← integral_add_compl hAlo_meas hK_int.integral_prod_left]
    have hpart_lo : (∫ x in A_lo, (∫ z : ℝ, K_int (x, z)) ∂μ₀) ≤ 24 * (C₅ * scalarDeficit p) := by
      have hg2_int : Integrable (fun x => 24 * (g x - 1) ^ 2) μ₀ :=
        ((integrable_const ((1 + 4 * (C_M + H)) ^ 2)).mono'
          ((hg_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x => by
            dsimp only [Pi.sub_apply]
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have : |g x - 1| ≤ 1 + 4 * (C_M + H) := by
              rw [abs_le]; constructor <;> linarith [hg_nn x, hg_le x, hCM_pos, hH0]
            rw [← sq_abs (g x - 1)]
            exact sq_le_sq' (by linarith [abs_nonneg (g x - 1)]) this)).const_mul 24
      calc ∫ x in A_lo, (∫ z : ℝ, K_int (x, z)) ∂μ₀
          ≤ ∫ x in A_lo, 24 * (g x - 1) ^ 2 ∂μ₀ :=
            setIntegral_mono_on hK_int.integral_prod_left.integrableOn hg2_int.integrableOn
              hAlo_meas hpt_lo
        _ ≤ ∫ x, 24 * (g x - 1) ^ 2 ∂μ₀ :=
            setIntegral_le_integral hg2_int (ae_of_all _ fun x => mul_nonneg (by norm_num) (sq_nonneg _))
        _ = 24 * ∫ x, (g x - 1) ^ 2 ∂μ₀ := integral_const_mul 24 _
        _ ≤ 24 * (C₅ * scalarDeficit p) := mul_le_mul_of_nonneg_left hg_l2 (by norm_num)
    have hpart_hi : (∫ x in A_loᶜ, (∫ z : ℝ, K_int (x, z)) ∂μ₀) ≤
        192 * (4 * C_M + 1) * (C₅ * scalarDeficit p) := by
      -- Write `∫_{A_loᶜ} ∫_ℝ K_int = ∫_ℝ ∫_{A_loᶜ} K_int` via Fubini on `(μ₀.restrict A_loᶜ).prod volume`
      have hK_int_hi : Integrable K_int ((μ₀.restrict A_loᶜ).prod volume) :=
        hK_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
      rw [← integral_prod _ hK_int_hi, integral_prod_symm _ hK_int_hi]
      have hinner_bd : ∀ z : ℝ, (∫ x in A_loᶜ, K_int (x, z) ∂μ₀) ≤
          192 * w_dom z * (C₅ * scalarDeficit p) := fun z => by
        let Gz : Vec n → ℝ := fun x => ∫ t in Iic z, p t * (f_ext t x - 1)
        have hGz := hG_bound (Iic z) measurableSet_Iic
        have hGz2_int : Integrable (fun x => (Gz x) ^ 2) μ₀ :=
          (integrable_const ((4 * (C_M + H)) ^ 2)).mono' (hGz.2.1.pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (Gz x)]
              exact sq_le_sq' (by linarith [abs_nonneg (Gz x), hGz.2.2.1 x]) (hGz.2.2.1 x))
        have hg2_int : Integrable (fun x => (g x - 1) ^ 2) μ₀ :=
          (integrable_const ((1 + 4 * (C_M + H)) ^ 2)).mono'
            ((hg_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun x => by
              change ‖(g x - 1) ^ 2‖ ≤ (1 + 4 * (C_M + H)) ^ 2
              rw [Real.norm_of_nonneg (sq_nonneg (g x - 1))]
              have : |g x - 1| ≤ 1 + 4 * (C_M + H) := by
                rw [abs_le]; constructor <;> linarith [hg_nn x, hg_le x, hCM_pos, hH0]
              rw [← sq_abs (g x - 1)]
              exact sq_le_sq' (by linarith [abs_nonneg (g x - 1)]) this)
        have hsum_int : Integrable (fun x => 96 * w_dom z * ((Gz x) ^ 2 + (g x - 1) ^ 2)) μ₀ :=
          (hGz2_int.add hg2_int).const_mul (96 * w_dom z)
        have hKz_int : Integrable (fun x => K_int (x, z)) (μ₀.restrict A_loᶜ) := by
          refine hsum_int.integrableOn.mono' ?_ ?_
          · have hm1 : Measurable (fun x : Vec n => 12 * (F_p z - F_cond x z) ^ 2) :=
              measurable_const.mul ((measurable_const.sub (hFcond_meas_x z)).pow_const 2)
            have hm2 : Measurable (fun x : Vec n => p z * f_ext z x) :=
              measurable_const.mul (hfext_meas.comp (measurable_const.prodMk measurable_id))
            exact (hm1.mul hm2).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem hAlo_meas.compl] with x hx
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
              (mul_nonneg (hp_pos z).le (hfext_nn z x)))]
            exact hpt_hi x hx z
        calc ∫ x in A_loᶜ, K_int (x, z) ∂μ₀
            ≤ ∫ x in A_loᶜ, 96 * w_dom z * ((Gz x) ^ 2 + (g x - 1) ^ 2) ∂μ₀ :=
              setIntegral_mono_on hKz_int hsum_int.integrableOn hAlo_meas.compl (fun x hx => hpt_hi x hx z)
          _ ≤ ∫ x, 96 * w_dom z * ((Gz x) ^ 2 + (g x - 1) ^ 2) ∂μ₀ :=
              setIntegral_le_integral hsum_int (ae_of_all _ fun x =>
                mul_nonneg (mul_nonneg (by norm_num) (hwdom_nn z)) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          _ = 96 * w_dom z * ((∫ x, (Gz x) ^ 2 ∂μ₀) + ∫ x, (g x - 1) ^ 2 ∂μ₀) := by
              rw [integral_const_mul, integral_add hGz2_int hg2_int]
          _ ≤ 96 * w_dom z * (C₅ * scalarDeficit p + C₅ * scalarDeficit p) :=
              mul_le_mul_of_nonneg_left (add_le_add hGz.2.2.2.2 hg_l2)
                (mul_nonneg (by norm_num) (hwdom_nn z))
          _ = 192 * w_dom z * (C₅ * scalarDeficit p) := by ring
      have hC5d_nn : 0 ≤ C₅ * scalarDeficit p :=
        (integral_nonneg fun _ => sq_nonneg _).trans hg_l2
      calc ∫ z : ℝ, (∫ x in A_loᶜ, K_int (x, z) ∂μ₀)
          ≤ ∫ z : ℝ, 192 * w_dom z * (C₅ * scalarDeficit p) :=
            integral_mono hK_int_hi.integral_prod_right
              ((hwdom_int.const_mul 192).mul_const _) hinner_bd
        _ = 192 * (∫ z : ℝ, w_dom z) * (C₅ * scalarDeficit p) := by
            rw [integral_mul_const, integral_const_mul]
        _ ≤ 192 * (4 * C_M + 1) * (C₅ * scalarDeficit p) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwdom_mass (by norm_num)) hC5d_nn
    linarith
  exact ⟨hg_meas, fun x => ⟨hg_nn x, hg_le x⟩, hg_mean, hg_l2, hgμ₀_prob, hgμ₀_sq,
    hprodg_prob, hprodg_sq, hw2_le.trans hcost_val⟩

/-- Horizontal Poincaré transport `w2Sq (g μ₀ ⊗ U) (μ₀ ⊗ U) ≤ 4 C_SZ M_cov ‖g - 1‖₂²`. -/
private theorem ss_horizontal_poincare
    (hVillani : VillaniSectionInputs)
    {C_SZ : ℝ} (hCSZ : 0 < C_SZ)
    (hPoinc : ∀ (n : ℕ) (_ : 1 ≤ n) (f : Vec n → ℝ), LogConcaveDensity f →
      ∀ (M_cov : ℝ), 0 ≤ M_cov →
        (∀ u : Vec n, eucSqNorm u = 1 →
          (∫ x, (eucInner u x - ∫ y, eucInner u y * f y) ^ 2 * f x) ≤ M_cov) →
        ∀ (b : Vec n → ℝ), ContDiff ℝ ∞ b →
          (∃ B : ℝ, ∀ x, |b x| ≤ B ∧ eucSqNorm (gradVec b x) ≤ B) →
          (∫ x, (b x - ∫ y, b y * f y) ^ 2 * f x) ≤
            C_SZ * M_cov * ∫ x, eucSqNorm (gradVec b x) * f x)
    {n : ℕ} (hn : 1 ≤ n) {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    {M_cov : ℝ} (hMcov : 0 ≤ M_cov)
    (hcov : ∀ u : Vec n, eucSqNorm u = 1 →
      (∫ x, (eucInner u (x - sliceMean V p 0)) ^ 2 * sliceDensity V p 0 x) ≤ M_cov)
    {g : Vec n → ℝ} {G_max : ℝ} (hg_meas : Measurable g) (hGmax : 0 ≤ G_max)
    (hg_bd : ∀ x, 0 ≤ g x ∧ g x ≤ G_max)
    (hg_mean : (∫ x, g x ∂(lawOfDensity (sliceDensity V p 0))) = 1) :
    let μ₀ := lawOfDensity (sliceDensity V p 0)
    let gμ₀ := μ₀.withDensity (fun x => ENNReal.ofReal (g x))
    w2Sq ((gμ₀.prod uniformIntervalMeasure).map (fun q => Jn q.2 q.1))
         ((μ₀.prod uniformIntervalMeasure).map (fun q => Jn q.2 q.1)) ≤
      4 * (C_SZ * M_cov) * ∫ x, (g x - 1) ^ 2 ∂μ₀ := by
  intro μ₀ gμ₀
  obtain ⟨e0, hp_pos, -⟩ := marg_data hV hp_eq
  obtain ⟨h0_pos, h0_cont, h0_int, h0_mass, h0_sq, hμ₀_prob, hμ₀_sq⟩ :=
    ss_slice_props hV (e0 0) (hp_pos 0)
  -- `sliceDensity V p 0` is a `LogConcaveDensity`
  have h0_lc : LogConcaveDensity (sliceDensity V p 0) :=
    ⟨fun x => (h0_pos x).le, h0_int, h0_mass, fun x y t ht0 ht1 => by
      unfold sliceDensity
      rw [Real.div_rpow (Real.exp_pos _).le (hp_pos 0).le,
        Real.div_rpow (Real.exp_pos _).le (hp_pos 0).le, div_mul_div_comm,
        ← Real.rpow_add (hp_pos 0), sub_add_cancel, Real.rpow_one]
      have hlc := hf.logConcave (Jn 0 x) (Jn 0 y) t ht0 ht1
      have hcombo : (1 - t) • Jn 0 x + t • Jn 0 y = Jn 0 ((1 - t) • x + t • y) := by
        unfold Jn; rw [joinVec_combo]; congr 1; funext _; ring
      rw [hcombo] at hlc
      exact div_le_div_of_nonneg_right hlc (hp_pos 0).le⟩
  have h0_cov : ∀ u : Vec n, eucSqNorm u = 1 →
      (∫ x, (eucInner u x - ∫ y, eucInner u y * sliceDensity V p 0 y) ^ 2 *
        sliceDensity V p 0 x) ≤ M_cov := by
    intro u hu
    have hmean_eq : (∫ y, eucInner u y * sliceDensity V p 0 y) = eucInner u (sliceMean V p 0) := by
      have hci : ∀ i : Fin n, Integrable (fun y : Vec n => y i * sliceDensity V p 0 y) volume := fun i => by
        refine (h0_sq.add h0_int).mono'
          ((continuous_apply i).aestronglyMeasurable.mul h0_cont.aestronglyMeasurable)
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0_pos y).le]
        have hsq : (y i) ^ 2 ≤ eucSqNorm y :=
          Finset.single_le_sum (f := fun j => (y j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have habs : |y i| ≤ eucSqNorm y + 1 := by nlinarith [sq_abs (y i), sq_nonneg (|y i| - 1)]
        calc |y i| * sliceDensity V p 0 y ≤ (eucSqNorm y + 1) * sliceDensity V p 0 y :=
              mul_le_mul_of_nonneg_right habs (h0_pos y).le
          _ = eucSqNorm y * sliceDensity V p 0 y + sliceDensity V p 0 y := by ring
      have he : (fun y => eucInner u y * sliceDensity V p 0 y) =
          fun y => ∑ i : Fin n, u i * (y i * sliceDensity V p 0 y) := by
        ext y; simp only [eucInner, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [he, integral_finsetSum _ fun i _ => (hci i).const_mul _]
      simp only [integral_const_mul, eucInner, sliceMean]
    rw [hmean_eq]
    have heq : (fun x => (eucInner u x - eucInner u (sliceMean V p 0)) ^ 2 * sliceDensity V p 0 x) =
        fun x => (eucInner u (x - sliceMean V p 0)) ^ 2 * sliceDensity V p 0 x := by
      ext x; congr 2
      simpa [sub_eq_add_neg] using (eucInner_combo u x (sliceMean V p 0) 1 (-1)).symm
    rw [heq]; exact hcov u hu
  -- First prove `w2Sq μ₀ gμ₀ ≤ 4 * (C_SZ * M_cov) * ∫ (g - 1)² ∂μ₀` via `speed_bound`
  have hg_int_μ₀ : Integrable g μ₀ :=
    (integrable_const G_max).mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg_bd x).1]; exact (hg_bd x).2)
  have hgμ₀_prob : IsProbabilityMeasure gμ₀ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int_μ₀ (ae_of_all _ fun x => (hg_bd x).1),
      hg_mean, ENNReal.ofReal_one]
  have hgμ₀_le : gμ₀ ≤ ENNReal.ofReal G_max • μ₀ := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [withDensity_apply _ hs, Measure.smul_apply, smul_eq_mul]
    simpa only [lintegral_const, Measure.restrict_apply_univ, mul_one] using
      (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hg_bd x).2 :
        (∫⁻ x in s, ENNReal.ofReal (g x) ∂μ₀) ≤ ∫⁻ _ in s, ENNReal.ofReal G_max ∂μ₀)
  have hgμ₀_sq : Integrable (fun x => eucSqNorm x) gμ₀ := ss_integrable_of_le_smul hgμ₀_le hμ₀_sq
  let θ : ℝ → ℝ := fun t => 1 - (1 - t) ^ 2
  let α_m : ℝ → Measure (Vec n) := fun t =>
    μ₀.withDensity (fun x => ENNReal.ofReal ((1 - θ t) + θ t * g x))
  have hθ_bd : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ θ t ∧ θ t ≤ 1 := fun t ⟨ht0, ht1⟩ => by
    dsimp only [θ]; constructor <;> nlinarith
  have hα_nn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ (1 - θ t) + θ t * g x := fun t ht x =>
    add_nonneg (by linarith [(hθ_bd t ht).2]) (mul_nonneg (hθ_bd t ht).1 (hg_bd x).1)
  have hα_le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (1 - θ t) + θ t * g x ≤ 1 + G_max := fun t ht x => by
    have := mul_le_mul_of_nonneg_left (hg_bd x).2 (hθ_bd t ht).1
    nlinarith [(hθ_bd t ht).1, (hθ_bd t ht).2]
  have hα_prob : ∀ t ∈ Icc (0 : ℝ) 1, IsProbabilityMeasure (α_m t) ∧
      Integrable (fun x => eucSqNorm x) (α_m t) := fun t ht => by
    have hint : Integrable (fun x => (1 - θ t) + θ t * g x) μ₀ :=
      (integrable_const (1 - θ t)).add (hg_int_μ₀.const_mul (θ t))
    have hmass : (∫ x, ((1 - θ t) + θ t * g x) ∂μ₀) = 1 := by
      rw [integral_add (integrable_const _) (hg_int_μ₀.const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul, hg_mean]; ring
    have hprob : IsProbabilityMeasure (α_m t) := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (hα_nn t ht)), hmass, ENNReal.ofReal_one]
    have hle : α_m t ≤ ENNReal.ofReal (1 + G_max) • μ₀ := by
      refine Measure.le_iff.2 fun s hs => ?_
      rw [withDensity_apply _ hs, Measure.smul_apply, smul_eq_mul]
      simpa only [lintegral_const, Measure.restrict_apply_univ, mul_one] using
        (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hα_le t ht x) :
          (∫⁻ x in s, ENNReal.ofReal ((1 - θ t) + θ t * g x) ∂μ₀) ≤
            ∫⁻ _ in s, ENNReal.ofReal (1 + G_max) ∂μ₀)
    exact ⟨hprob, ss_integrable_of_le_smul hle hμ₀_sq⟩
  have hα0 : α_m 0 = μ₀ := by
    dsimp only [α_m, θ]; norm_num
  have hα1 : α_m 1 = gμ₀ := by
    dsimp only [α_m, gμ₀, θ]; norm_num
  set v_spd : ℝ := 2 * Real.sqrt (C_SZ * M_cov) * Real.sqrt (∫ x, (g x - 1) ^ 2 ∂μ₀)
  have hv_nn : 0 ≤ v_spd := by positivity
  have hspeed := hVillani.speed_bound α_m (fun _ => v_spd) 0 1 zero_le_one
    continuousOn_const (fun _ _ => hv_nn) hα_prob (fun ψ hψ ⟨B, hB⟩ => by
      have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 0).1
      -- Differentiate `I₁(s) = ∫ ψ(s, x) dμ₀` and `I₂(s) = ∫ ψ(s, x) * g x dμ₀`
      have hψ_deriv_t : ∀ t x, HasDerivAt (fun s => ψ (s, x)) (deriv (fun s => ψ (s, x)) t) t :=
        fun t x => (hψ.differentiable (by simp) |>.comp (differentiable_id.prodMk (differentiable_const x)) |>.differentiableAt).hasDerivAt
      have hI₁_deriv : ∀ t : ℝ, HasDerivAt (fun s => ∫ x, ψ (s, x) ∂μ₀)
          (∫ x, deriv (fun s => ψ (s, x)) t ∂μ₀) t := fun t => by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s x => ψ (s, x))
          (F' := fun s x => deriv (fun u => ψ (u, x)) s) (bound := fun _ => B)
          (s := univ) univ_mem ?_ ?_ ?_ ?_ (integrable_const B) ?_).2
        · exact Eventually.of_forall fun s =>
            (hψ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · exact (integrable_const B).mono'
            (hψ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
            (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hB t x).1)
        · have hdt_cont : Continuous (fun q : ℝ × Vec n => deriv (fun s => ψ (s, q.2)) q.1) := by
            have h1 : ContDiff ℝ ∞ (fderiv ℝ ψ) :=
              (contDiff_infty_iff_fderiv.1 hψ).2
            have heq : (fun q : ℝ × Vec n => deriv (fun s => ψ (s, q.2)) q.1) =
                fun q => fderiv ℝ ψ q ((1 : ℝ), (0 : Vec n)) := by
              ext ⟨s, x⟩
              have hd := ((hψ.differentiable (by simp) (s, x)).hasFDerivAt.comp s
                ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))).hasDerivAt
              simpa [Function.comp_def] using hd.deriv
            rw [heq]
            exact (h1.continuous.clm_apply continuous_const)
          exact (hdt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · exact ae_of_all _ fun x s _ => by rw [Real.norm_eq_abs]; exact (hB s x).2.1
        · exact ae_of_all _ fun x s _ => hψ_deriv_t s x
      have hI₂_deriv : ∀ t : ℝ, HasDerivAt (fun s => ∫ x, ψ (s, x) * g x ∂μ₀)
          (∫ x, deriv (fun s => ψ (s, x)) t * g x ∂μ₀) t := fun t => by
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s x => ψ (s, x) * g x)
          (F' := fun s x => deriv (fun u => ψ (u, x)) s * g x) (bound := fun _ => B * G_max)
          (s := univ) univ_mem ?_ ?_ ?_ ?_ (integrable_const (B * G_max)) ?_).2
        · exact Eventually.of_forall fun s =>
            show AEStronglyMeasurable (fun x => ψ (s, x) * g x) μ₀ from
              (hψ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
                hg_meas.aestronglyMeasurable
        · exact (integrable_const (B * G_max)).mono'
            (show AEStronglyMeasurable (fun x => ψ (t, x) * g x) μ₀ from
              (hψ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
                hg_meas.aestronglyMeasurable)
            (ae_of_all _ fun x => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bd x).1]
              exact mul_le_mul (hB t x).1 (hg_bd x).2 (hg_bd x).1 hB_nn)
        · have hdt_cont : Continuous (fun q : ℝ × Vec n => deriv (fun s => ψ (s, q.2)) q.1) := by
            have h1 : ContDiff ℝ ∞ (fderiv ℝ ψ) := (contDiff_infty_iff_fderiv.1 hψ).2
            have heq : (fun q : ℝ × Vec n => deriv (fun s => ψ (s, q.2)) q.1) =
                fun q => fderiv ℝ ψ q ((1 : ℝ), (0 : Vec n)) := by
              ext ⟨s, x⟩
              have hd := ((hψ.differentiable (by simp) (s, x)).hasFDerivAt.comp s
                ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))).hasDerivAt
              simpa [Function.comp_def] using hd.deriv
            rw [heq]; exact h1.continuous.clm_apply continuous_const
          exact show AEStronglyMeasurable (fun x => deriv (fun u => ψ (u, x)) t * g x) μ₀ from
            (hdt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
              hg_meas.aestronglyMeasurable
        · exact ae_of_all _ fun x s _ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bd x).1]
            exact mul_le_mul (hB s x).2.1 (hg_bd x).2 (hg_bd x).1 hB_nn
        · exact ae_of_all _ fun x s _ => (hψ_deriv_t s x).mul_const (g x)
      -- Express `∫ ψ(s, x) ∂(α_m s) = (1 - θ s) * I₁ s + θ s * I₂ s` for `s ∈ [0, 1]`
      have hα_eval : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (F : Vec n → ℝ), Integrable F μ₀ →
          Integrable (fun x => F x * g x) μ₀ →
          (∫ x, F x ∂(α_m s)) = (1 - θ s) * (∫ x, F x ∂μ₀) + θ s * (∫ x, F x * g x ∂μ₀) := by
        intro s hs F hF hFg
        have hm : Measurable (fun x => ENNReal.ofReal ((1 - θ s) + θ s * g x)) :=
          (measurable_const.add (measurable_const.mul hg_meas)).ennreal_ofReal
        rw [integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        have heq : (fun x => (ENNReal.ofReal ((1 - θ s) + θ s * g x)).toReal • F x) =
            fun x => (1 - θ s) * F x + θ s * (F x * g x) := by
          ext x; rw [ENNReal.toReal_ofReal (hα_nn s hs x), smul_eq_mul]; ring
        rw [heq, integral_add (hF.const_mul _) (hFg.const_mul _), integral_const_mul, integral_const_mul]
      -- Note: on `ℝ`, define `H_fun s := (1 - θ s) * I₁ s + θ s * I₂ s`; agrees with `∫ ψ ∂α_m` on `[0, 1]`
      let H_fun : ℝ → ℝ := fun s =>
        (1 - θ s) * (∫ x, ψ (s, x) ∂μ₀) + θ s * (∫ x, ψ (s, x) * g x ∂μ₀)
      let D_fun : ℝ → ℝ := fun t =>
        ((1 - θ t) * (∫ x, deriv (fun s => ψ (s, x)) t ∂μ₀) +
          θ t * (∫ x, deriv (fun s => ψ (s, x)) t * g x ∂μ₀)) +
        (2 * (1 - t)) * ((∫ x, ψ (t, x) * g x ∂μ₀) - ∫ x, ψ (t, x) ∂μ₀)
      have hθ_deriv : ∀ t : ℝ, HasDerivAt θ (2 * (1 - t)) t := fun t => by
        dsimp only [θ]
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub 1
        convert (h1.pow 2).const_sub 1 using 1; ring
      have hH_deriv : ∀ t : ℝ, HasDerivAt H_fun (D_fun t) t := fun t => by
        have h1 := ((hθ_deriv t).const_sub 1).mul (hI₁_deriv t)
        have h2 := (hθ_deriv t).mul (hI₂_deriv t)
        convert h1.add h2 using 1; dsimp only [D_fun]; ring
      have hD_cont : Continuous D_fun := by
        have hdt_cont : Continuous (fun q : ℝ × Vec n => deriv (fun s => ψ (s, q.2)) q.1) := by
          have h1 : ContDiff ℝ ∞ (fderiv ℝ ψ) := (contDiff_infty_iff_fderiv.1 hψ).2
          have heq : (fun q : ℝ × Vec n => deriv (fun s => ψ (s, q.2)) q.1) =
              fun q => fderiv ℝ ψ q ((1 : ℝ), (0 : Vec n)) := by
            ext ⟨s, x⟩
            have hd := ((hψ.differentiable (by simp) (s, x)).hasFDerivAt.comp s
              ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))).hasDerivAt
            simpa [Function.comp_def] using hd.deriv
          rw [heq]; exact h1.continuous.clm_apply continuous_const
        have hc1 : Continuous (fun t => ∫ x, ψ (t, x) ∂μ₀) :=
          continuous_iff_continuousAt.2 fun t => (hI₁_deriv t).continuousAt
        have hc2 : Continuous (fun t => ∫ x, ψ (t, x) * g x ∂μ₀) :=
          continuous_iff_continuousAt.2 fun t => (hI₂_deriv t).continuousAt
        have hc3 : Continuous (fun t => ∫ x, deriv (fun s => ψ (s, x)) t ∂μ₀) :=
          continuous_of_dominated (fun _ => (hdt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (fun t => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hB t x).2.1)
            (integrable_const B)
            (ae_of_all _ fun x => hdt_cont.comp (continuous_id.prodMk continuous_const))
        have hc4 : Continuous (fun t => ∫ x, deriv (fun s => ψ (s, x)) t * g x ∂μ₀) :=
          continuous_of_dominated
            (fun t => show AEStronglyMeasurable (fun x => deriv (fun s => ψ (s, x)) t * g x) μ₀ from
              (hdt_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
                hg_meas.aestronglyMeasurable)
            (fun t => ae_of_all _ fun x => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bd x).1]
              exact mul_le_mul (hB t x).2.1 (hg_bd x).2 (hg_bd x).1 hB_nn)
            (integrable_const (B * G_max))
            (ae_of_all _ fun x => (hdt_cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
        have hθ_cont : Continuous θ := continuous_const.sub ((continuous_const.sub continuous_id).pow 2)
        dsimp only [D_fun]
        exact (((continuous_const.sub hθ_cont).mul hc3).add (hθ_cont.mul hc4)).add
          ((continuous_const.mul (continuous_const.sub continuous_id)).mul (hc2.sub hc1))
      -- On `Ioo 0 1` (hence a.e. on `Icc 0 1`), `deriv (∫ ψ dα_m) t = D_fun t`
      have hagree : ∀ s ∈ Icc (0 : ℝ) 1, (∫ x, ψ (s, x) ∂(α_m s)) = H_fun s := fun s hs =>
        hα_eval s hs (fun x => ψ (s, x))
          ((integrable_const B).mono' (hψ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
            (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hB s x).1))
          ((integrable_const (B * G_max)).mono'
            ((hψ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hg_meas.aestronglyMeasurable)
            (ae_of_all _ fun x => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bd x).1]
              exact mul_le_mul (hB s x).1 (hg_bd x).2 (hg_bd x).1 hB_nn))
      have hderiv_ae : ∀ t ∈ Ioo (0 : ℝ) 1,
          deriv (fun s => ∫ x, ψ (s, x) ∂(α_m s)) t = D_fun t := fun t ht => by
        have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
        have hev : (fun s => ∫ x, ψ (s, x) ∂(α_m s)) =ᶠ[𝓝 t] H_fun :=
          Filter.eventually_of_mem hnhds hagree
        rw [hev.deriv_eq, (hH_deriv t).deriv]
      have hae_ioo : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
        have hdiff : volume (Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1) = 0 := by
          have : Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := fun t ⟨⟨h1, h2⟩, hnot⟩ => by
            by_cases h0 : t = 0; exact Or.inl h0
            by_cases h1' : t = 1; exact Or.inr h1'
            exact absurd ⟨lt_of_le_of_ne h1 (Ne.symm h0), lt_of_le_of_ne h2 h1'⟩ hnot
          exact measure_mono_null this ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)
        rw [ae_restrict_iff' measurableSet_Icc]
        have h0 : ∀ᵐ t ∂volume, t ∉ Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1 := compl_mem_ae_iff.mpr hdiff
        filter_upwards [h0] with t ht hmem
        by_contra hn; exact ht ⟨hmem, hn⟩
      -- Bound `D_fun t` on `t ∈ Icc 0 1` via Poincaré + Cauchy-Schwarz
      have hD_bd : ∀ t ∈ Icc (0 : ℝ) 1, D_fun t ≤
          (∫ x, deriv (fun s => ψ (s, x)) t ∂(α_m t)) +
          v_spd * Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂(α_m t)) := by
        intro t ht
        have hdt_cont : Continuous (fun x => deriv (fun s => ψ (s, x)) t) := by
          have h1 : ContDiff ℝ ∞ (fderiv ℝ ψ) := (contDiff_infty_iff_fderiv.1 hψ).2
          have heq : (fun x => deriv (fun s => ψ (s, x)) t) =
              fun x => fderiv ℝ ψ (t, x) ((1 : ℝ), (0 : Vec n)) := by
            ext x
            have hd := ((hψ.differentiable (by simp) (t, x)).hasFDerivAt.comp t
              ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).hasDerivAt
            simpa [Function.comp_def] using hd.deriv
          rw [heq]; exact (h1.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
        have h1_eq : (1 - θ t) * (∫ x, deriv (fun s => ψ (s, x)) t ∂μ₀) +
            θ t * (∫ x, deriv (fun s => ψ (s, x)) t * g x ∂μ₀) =
            ∫ x, deriv (fun s => ψ (s, x)) t ∂(α_m t) :=
          (hα_eval t ht _ ((integrable_const B).mono' hdt_cont.aestronglyMeasurable
              (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hB t x).2.1))
            ((integrable_const (B * G_max)).mono'
              (hdt_cont.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable)
              (ae_of_all _ fun x => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bd x).1]
                exact mul_le_mul (hB t x).2.1 (hg_bd x).2 (hg_bd x).1 hB_nn))).symm
        dsimp only [D_fun]; rw [h1_eq]
        -- Bound `(∫ ψ(t, x) * g x dμ₀) - (∫ ψ(t, x) dμ₀)` using `ss_cs_integral` + `hPoinc`
        set mψ := ∫ x, ψ (t, x) ∂μ₀
        have hdiff_eq : (∫ x, ψ (t, x) * g x ∂μ₀) - mψ =
            ∫ x, (ψ (t, x) - mψ) * (g x - 1) ∂μ₀ := by
          have h1 : Integrable (fun x => ψ (t, x)) μ₀ :=
            (integrable_const B).mono' (hψ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
              (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hB t x).1)
          have h2 : Integrable (fun x => ψ (t, x) * g x) μ₀ :=
            (integrable_const (B * G_max)).mono'
              ((hψ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hg_meas.aestronglyMeasurable)
              (ae_of_all _ fun x => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bd x).1]
                exact mul_le_mul (hB t x).1 (hg_bd x).2 (hg_bd x).1 hB_nn)
          have hexp : (fun x => (ψ (t, x) - mψ) * (g x - 1)) =
              fun x => (ψ (t, x) * g x - ψ (t, x)) - (mψ * g x - mψ) := by ext x; ring
          have h21 : Integrable (fun x => ψ (t, x) * g x - ψ (t, x)) μ₀ := h2.sub h1
          have hm1 : Integrable (fun x => mψ * g x - mψ) μ₀ :=
            (hg_int_μ₀.const_mul mψ).sub (integrable_const mψ)
          rw [hexp, integral_sub h21 hm1, integral_sub h2 h1,
            integral_sub (hg_int_μ₀.const_mul mψ) (integrable_const mψ),
            integral_const_mul, integral_const, probReal_univ, one_smul, hg_mean]
          ring
        have hA2 : Integrable (fun x => (ψ (t, x) - mψ) ^ 2) μ₀ :=
          (integrable_const ((2 * B) ^ 2)).mono'
            (((hψ.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const).pow 2).aestronglyMeasurable
            (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
              have hmψ_bd : |mψ| ≤ B := by
                calc |mψ| ≤ ∫ y, |ψ (t, y)| ∂μ₀ := abs_integral_le_integral_abs
                  _ ≤ ∫ _ : Vec n, B ∂μ₀ :=
                      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const B)
                        (ae_of_all _ fun y => (hB t y).1)
                  _ = B := by simp [integral_const]
              have habs : |ψ (t, x) - mψ| ≤ 2 * B := by
                rw [abs_le]; constructor <;> linarith [(abs_le.mp (hB t x).1).1, (abs_le.mp (hB t x).1).2,
                  (abs_le.mp hmψ_bd).1, (abs_le.mp hmψ_bd).2]
              exact sq_le_sq' (by linarith [abs_nonneg (ψ (t, x) - mψ)]) habs)
        have hB2 : Integrable (fun x => (g x - 1) ^ 2) μ₀ :=
          (integrable_const ((G_max + 1) ^ 2)).mono'
            ((hg_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun x => by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
              have habs : |g x - 1| ≤ G_max + 1 := by
                rw [abs_le]; constructor <;> linarith [(hg_bd x).1, (hg_bd x).2]
              exact sq_le_sq' (by linarith [abs_nonneg (g x - 1)]) habs)
        have hAB : Integrable (fun x => (ψ (t, x) - mψ) * (g x - 1)) μ₀ := by
          refine ((hA2.add hB2)).mono'
            ((((hψ.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const).aestronglyMeasurable).mul
              (hg_meas.sub measurable_const).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
          change ‖(ψ (t, x) - mψ) * (g x - 1)‖ ≤ (ψ (t, x) - mψ) ^ 2 + (g x - 1) ^ 2
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [sq_nonneg (|ψ (t, x) - mψ| - |g x - 1|), sq_abs (ψ (t, x) - mψ), sq_abs (g x - 1)]
        have hcs := ss_cs_integral hA2 hB2 hAB
        have hpoinc_t : (∫ x, (ψ (t, x) - mψ) ^ 2 ∂μ₀) ≤
            C_SZ * M_cov * ∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀ := by
          have h1 := hPoinc n hn (sliceDensity V p 0) h0_lc M_cov hMcov h0_cov
            (fun y => ψ (t, y)) (hψ.comp (contDiff_const.prodMk contDiff_id))
            ⟨B, fun y => ⟨(hB t y).1, (hB t y).2.2⟩⟩
          rw [(law_int (fun x => (h0_pos x).le) h0_int (fun x => (ψ (t, x) - mψ) ^ 2)).2,
            (law_int (fun x => (h0_pos x).le) h0_int (fun x => eucSqNorm (gradVec (fun y => ψ (t, y)) x))).2]
          have hmψ_eq : mψ = ∫ y, ψ (t, y) * sliceDensity V p 0 y :=
            (law_int (fun x => (h0_pos x).le) h0_int (fun y => ψ (t, y))).2
          rwa [hmψ_eq]
        have hcs_sqrt : (∫ x, (ψ (t, x) - mψ) * (g x - 1) ∂μ₀) ≤
            Real.sqrt (C_SZ * M_cov) * Real.sqrt (∫ x, (g x - 1) ^ 2 ∂μ₀) *
              Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀) := by
          have hle1 : (∫ x, (ψ (t, x) - mψ) * (g x - 1) ∂μ₀) ^ 2 ≤
              (C_SZ * M_cov * ∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀) *
                (∫ x, (g x - 1) ^ 2 ∂μ₀) :=
            hcs.trans (mul_le_mul_of_nonneg_right hpoinc_t (integral_nonneg fun _ => sq_nonneg _))
          have hsq := Real.le_sqrt_of_sq_le hle1
          rw [Real.sqrt_mul (mul_nonneg (mul_nonneg hCSZ.le hMcov) (integral_nonneg fun _ => eucSqNorm_nonneg _)),
            Real.sqrt_mul (mul_nonneg hCSZ.le hMcov)] at hsq
          have hcomm : Real.sqrt (C_SZ * M_cov) * Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀) *
              Real.sqrt (∫ x, (g x - 1) ^ 2 ∂μ₀) =
              Real.sqrt (C_SZ * M_cov) * Real.sqrt (∫ x, (g x - 1) ^ 2 ∂μ₀) *
                Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀) := by ring
          linarith
        -- Compare `(1 - t)² ∫ |∇ψ|² dμ₀ ≤ ∫ |∇ψ|² d(α_m t)`
        have hgrad_le : (1 - t) * Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀) ≤
            Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂(α_m t)) := by
          have hgrad_cont : Continuous (fun x => eucSqNorm (gradVec (fun y => ψ (t, y)) x)) := by
            have h1 : ContDiff ℝ ∞ (fun y => ψ (t, y)) := hψ.comp (contDiff_const.prodMk contDiff_id)
            have h2 : Continuous (fderiv ℝ (fun y => ψ (t, y))) := (contDiff_infty_iff_fderiv.1 h1).2.continuous
            exact continuous_finsetSum _ fun i _ => ((h2.clm_apply continuous_const).pow 2)
          have hg1 : Integrable (fun x => eucSqNorm (gradVec (fun y => ψ (t, y)) x)) μ₀ :=
            (integrable_const B).mono' hgrad_cont.aestronglyMeasurable
              (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]; exact (hB t x).2.2)
          have hg2 : Integrable (fun x => eucSqNorm (gradVec (fun y => ψ (t, y)) x) * g x) μ₀ :=
            (integrable_const (B * G_max)).mono'
              (hgrad_cont.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable)
              (ae_of_all _ fun x => by
                rw [Real.norm_of_nonneg (mul_nonneg (eucSqNorm_nonneg _) (hg_bd x).1)]
                exact mul_le_mul (hB t x).2.2 (hg_bd x).2 (hg_bd x).1 hB_nn)
          rw [hα_eval t ht _ hg1 hg2]
          have h1mθ : 1 - θ t = (1 - t) ^ 2 := by dsimp only [θ]; ring
          have hnn2 : 0 ≤ θ t * ∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) * g x ∂μ₀ :=
            mul_nonneg (hθ_bd t ht).1 (integral_nonneg fun x => mul_nonneg (eucSqNorm_nonneg _) (hg_bd x).1)
          have hle_sq : (1 - t) ^ 2 * ∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀ ≤
              (1 - θ t) * (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀) +
                θ t * ∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) * g x ∂μ₀ := by
            rw [h1mθ]; linarith
          calc (1 - t) * Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀)
              = Real.sqrt ((1 - t) ^ 2) * Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀) := by
                rw [Real.sqrt_sq (by linarith [ht.2])]
            _ = Real.sqrt ((1 - t) ^ 2 * ∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀) :=
                (Real.sqrt_mul (sq_nonneg _) _).symm
            _ ≤ _ := Real.sqrt_le_sqrt hle_sq
        rw [hdiff_eq]
        have h1mt_nn : 0 ≤ 2 * (1 - t) := by linarith [ht.2]
        have hmul1 : (2 * (1 - t)) * (∫ x, (ψ (t, x) - mψ) * (g x - 1) ∂μ₀) ≤
            v_spd * ((1 - t) * Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀)) := by
          have h1 := mul_le_mul_of_nonneg_left hcs_sqrt h1mt_nn
          have h2 : (2 * (1 - t)) * (Real.sqrt (C_SZ * M_cov) * Real.sqrt (∫ x, (g x - 1) ^ 2 ∂μ₀) *
              Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀)) =
              v_spd * ((1 - t) * Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀)) := by
            dsimp only [v_spd]; ring
          linarith
        have hmul2 : v_spd * ((1 - t) * Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂μ₀)) ≤
            v_spd * Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x) ∂(α_m t)) :=
          mul_le_mul_of_nonneg_left hgrad_le hv_nn
        linarith
      refine ⟨hD_cont.integrableOn_Icc.congr (hae_ioo.mono fun t ht => (hderiv_ae t ht).symm), ?_,
        hae_ioo.mono fun t ht => by rw [hderiv_ae t ht]; exact hD_bd t ⟨ht.1.le, ht.2.le⟩⟩
      rw [hagree 1 ⟨zero_le_one, le_rfl⟩, hagree 0 ⟨le_rfl, zero_le_one⟩,
        ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hH_deriv t)
          (hD_cont.intervalIntegrable 0 1)]
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have h0 : volume ({1} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr h0] with t ht hmem
      exact (hderiv_ae t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩).symm)
  rw [hα0, hα1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hspeed
  have hw2_horiz : w2Sq gμ₀ μ₀ ≤ 4 * (C_SZ * M_cov) * ∫ x, (g x - 1) ^ 2 ∂μ₀ := by
    rw [w2_symm]
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (w2Sq μ₀ gμ₀), hv_nn]) hspeed
    rw [Real.sq_sqrt (w2Sq_nonneg _ _)] at hsq
    have hv2 : v_spd ^ 2 = 4 * (C_SZ * M_cov) * ∫ x, (g x - 1) ^ 2 ∂μ₀ := by
      dsimp only [v_spd]
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hCSZ.le hMcov),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      ring
    linarith
  -- Lift `w2Sq gμ₀ μ₀` to product with `uniformIntervalMeasure`
  refine le_trans ?_ hw2_horiz
  refine le_of_eps (K := 1) one_pos fun ε hε => ?_
  obtain ⟨π, hπ_prob, hπ1, hπ2, hπ_int, hπ_cost⟩ := w2_coupling gμ₀ μ₀ hgμ₀_sq hμ₀_sq hε
  let E : (Vec n × Vec n) × ℝ → Vec (n + 1) × Vec (n + 1) := fun q => (Jn q.2 q.1.1, Jn q.2 q.1.2)
  have hE_meas : Measurable E :=
    (measurable_Jn.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
      (measurable_Jn.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  let Φ_id : Vec n × ℝ → Vec (n + 1) := fun q => Jn q.2 q.1
  have hΦid_meas : Measurable Φ_id := measurable_Jn.comp (measurable_snd.prodMk measurable_fst)
  have hE_prob : IsProbabilityMeasure ((π.prod uniformIntervalMeasure).map E) :=
    isProbabilityMeasure_map_of_measurable _ hE_meas
  have hm1 : ((π.prod uniformIntervalMeasure).map E).map Prod.fst =
      (gμ₀.prod uniformIntervalMeasure).map Φ_id := by
    have hu : gμ₀.prod uniformIntervalMeasure =
        (π.prod uniformIntervalMeasure).map (Prod.map Prod.fst id) := by
      rw [← hπ1, ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id]
    rw [hu, Measure.map_map measurable_fst hE_meas,
      Measure.map_map hΦid_meas (measurable_fst.prodMap measurable_id)]; rfl
  have hm2 : ((π.prod uniformIntervalMeasure).map E).map Prod.snd =
      (μ₀.prod uniformIntervalMeasure).map Φ_id := by
    have hu : μ₀.prod uniformIntervalMeasure =
        (π.prod uniformIntervalMeasure).map (Prod.map Prod.snd id) := by
      rw [← hπ2, ← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id]
    rw [hu, Measure.map_map measurable_snd hE_meas,
      Measure.map_map hΦid_meas (measurable_snd.prodMap measurable_id)]; rfl
  have hcost_eq : ∀ q : (Vec n × Vec n) × ℝ, eucSqNorm ((E q).1 - (E q).2) = eucSqNorm (q.1.1 - q.1.2) := by
    intro q
    have hsub : (E q).1 - (E q).2 = Jn 0 (q.1.1 - q.1.2) := by
      funext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [E, Jn_cast]
      · obtain rfl : i = 0 := Subsingleton.elim _ _; simp [E, Jn_last]
    rw [hsub, Jn_sq]; ring
  have hi : Integrable (fun w : Vec (n + 1) × Vec (n + 1) => eucSqNorm (w.1 - w.2))
      ((π.prod uniformIntervalMeasure).map E) := by
    refine (integrable_map_measure measurable_cost.aestronglyMeasurable hE_meas.aemeasurable).2 ?_
    exact (hπ_int.comp_fst _).congr (ae_of_all _ fun q => (hcost_eq q).symm)
  calc w2Sq ((gμ₀.prod uniformIntervalMeasure).map Φ_id)
            ((μ₀.prod uniformIntervalMeasure).map Φ_id)
      ≤ ∫ w, eucSqNorm (w.1 - w.2) ∂((π.prod uniformIntervalMeasure).map E) :=
        w2SqWith_le_of_coupling (fun _ _ => eucSqNorm_nonneg _) _ hm1 hm2 hi
    _ = ∫ q, eucSqNorm ((E q).1 - (E q).2) ∂(π.prod uniformIntervalMeasure) :=
        integral_map hE_meas.aemeasurable measurable_cost.aestronglyMeasurable
    _ = ∫ q, eucSqNorm (q.1.1 - q.1.2) ∂(π.prod uniformIntervalMeasure) :=
        integral_congr_ae (ae_of_all _ hcost_eq)
    _ = ∫ z, eucSqNorm (z.1 - z.2) ∂π := by rw [integral_prod _ (hπ_int.comp_fst _)]; simp [integral_const]
    _ ≤ w2Sq gμ₀ μ₀ + 1 * ε := by linarith

/-! ### Shear removal (`|v|² ≤ C d`) and final `split_smooth_small` -/

/-- From `W_2²(Law(Y, Z), μ₀ ⊗ U) ≤ C_prod d`, deduce `|v|² ≤ C d`,
remove the shear, and project to `splitTargetLaw`. -/
private theorem ss_shear_removal
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    (v : Vec n) {C_0 C_prod : ℝ} (hC0 : 0 ≤ C_0) (hCprod : 0 ≤ C_prod)
    (hμ₀_2nd : ∀ u : Vec n, eucSqNorm u = 1 →
      (∫ y, (eucInner u y) ^ 2 * sliceDensity V p 0 y) ≤ C_0)
    (hprod :
      let μ₀ := lawOfDensity (sliceDensity V p 0)
      let sh : Vec (n + 1) → Vec (n + 1) := fun w =>
        Jn (w (Fin.natAdd n 0)) (splitLeft w - w (Fin.natAdd n 0) • v)
      let μ_YZ := (lawOfDensity (fun w => Real.exp (-V w))).map sh
      w2Sq μ_YZ ((μ₀.prod uniformIntervalMeasure).map (fun q => Jn q.2 q.1)) ≤
        C_prod * scalarDeficit p) :
    w2Sq (lawOfDensity (fun w => Real.exp (-V w)))
      (splitTargetLaw (n := n) (k := 1) (lawOfDensity (fun w => Real.exp (-V w)))) ≤
      8 * ((1 + Real.sqrt C_0) ^ 2 + 1) * C_prod * scalarDeficit p := by
  obtain ⟨e0, hp_pos, -⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p :=
    hp_eq ▸ (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  have hd_nn : 0 ≤ scalarDeficit p := (scalar_deficit_identity hp_slc).2.2.2.2.1
  obtain ⟨h0_pos, _, h0_int, _, _, hμ₀_prob, hμ₀_sq⟩ := ss_slice_props hV (e0 0) (hp_pos 0)
  obtain ⟨hsh_meas, hYZ_prob, hYZ_sq, _⟩ := ss_sheared_law_integral hV hf hp_eq v
  let μ_XZ := lawOfDensity (fun w => Real.exp (-V w))
  let μ₀ := lawOfDensity (sliceDensity V p 0)
  let sh : Vec (n + 1) → Vec (n + 1) := fun w =>
    Jn (w (Fin.natAdd n 0)) (splitLeft w - w (Fin.natAdd n 0) • v)
  let μ_YZ := μ_XZ.map sh
  let Φ_id : Vec n × ℝ → Vec (n + 1) := fun q => Jn q.2 q.1
  have hΦid_meas : Measurable Φ_id := measurable_Jn.comp (measurable_snd.prodMk measurable_fst)
  let prod₀ : Measure (Vec (n + 1)) := (μ₀.prod uniformIntervalMeasure).map Φ_id
  have hXZ_prob : IsProbabilityMeasure μ_XZ := law_prob hf.toLogConcaveDensity
  have hXZ_sq : Integrable (fun w => eucSqNorm w) μ_XZ := integrable_sq_law hf
  have hprod₀_prob : IsProbabilityMeasure prod₀ :=
    isProbabilityMeasure_map_of_measurable _ hΦid_meas
  have hprod₀_sq : Integrable (fun w => eucSqNorm w) prod₀ := by
    refine (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable hΦid_meas.aemeasurable).2 ?_
    change Integrable (fun q : Vec n × ℝ => eucSqNorm (Φ_id q)) _
    have heq : (fun q : Vec n × ℝ => eucSqNorm (Φ_id q)) = fun q => eucSqNorm q.1 + q.2 ^ 2 := by
      ext q; exact Jn_sq q.2 q.1
    rw [heq]; exact (hμ₀_sq.comp_fst _).add (integrable_sq_unif.comp_snd _)
  -- Step 1: `eucSqNorm v ≤ (1 + √C_0)² * w2Sq μ_YZ prod₀`
  have hv_bound : eucSqNorm v ≤ (1 + Real.sqrt C_0) ^ 2 * w2Sq μ_YZ prod₀ := by
    by_cases hv0 : eucSqNorm v = 0
    · rw [hv0]; exact mul_nonneg (sq_nonneg _) (w2Sq_nonneg _ _)
    have hv_pos : 0 < eucSqNorm v := lt_of_le_of_ne (eucSqNorm_nonneg v) (Ne.symm hv0)
    let u : Vec n := (Real.sqrt (eucSqNorm v))⁻¹ • v
    have hu_norm : eucSqNorm u = 1 := by
      rw [eucSqNorm_smul, inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
    have huv : eucInner u v = Real.sqrt (eucSqNorm v) := by
      rw [show eucInner u v = _ from eucInner_smul_left _ _ _, eucInner_self]
      calc (Real.sqrt (eucSqNorm v))⁻¹ * eucSqNorm v
          = (Real.sqrt (eucSqNorm v))⁻¹ * (Real.sqrt (eucSqNorm v) * Real.sqrt (eucSqNorm v)) := by
            rw [Real.mul_self_sqrt hv_pos.le]
        _ = Real.sqrt (eucSqNorm v) := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hv_pos).ne', one_mul]
    -- Show `Real.sqrt (eucSqNorm v) ≤ (1 + √C_0) * √(w2Sq μ_YZ prod₀ + ε)` for all `ε > 0`
    have hsqrt_le : Real.sqrt (eucSqNorm v) ≤ (1 + Real.sqrt C_0) * Real.sqrt (w2Sq μ_YZ prod₀) := by
      have hsq_eps : ∀ ε : ℝ, 0 < ε →
          Real.sqrt (eucSqNorm v) ≤ (1 + Real.sqrt C_0) * Real.sqrt (w2Sq μ_YZ prod₀ + ε) := by
        intro ε hε
        obtain ⟨π, hπ_prob, hπ1, hπ2, hπ_int, hπ_cost⟩ := w2_coupling μ_YZ prod₀ hYZ_sq hprod₀_sq hε
        -- Cross moment under `μ_YZ`: `∫ ⟨u, Y⟩ Z dμ_YZ = -⟨u, v⟩`
        have hcross_YZ : (∫ w, eucInner u (splitLeft w) * w (Fin.natAdd n 0) ∂μ_YZ) = -eucInner u v := by
          have hmeas : Measurable (fun w : Vec (n + 1) => eucInner u (splitLeft w) * w (Fin.natAdd n 0)) :=
            ((measurable_eucInner u).comp measurable_splitLeft).mul (measurable_pi_apply _)
          rw [integral_map hsh_meas.aemeasurable hmeas.aestronglyMeasurable,
            (law_int hf.nonneg hf.integrable _).2]
          have hrew : (fun w : Vec (n + 1) =>
              eucInner u (splitLeft (sh w)) * (sh w) (Fin.natAdd n 0) * Real.exp (-V w)) =
              fun w => (∑ i : Fin n, u i * (w (Fin.castAdd 1 i) * w (Fin.natAdd n 0) * Real.exp (-V w))) -
                eucInner u v * ((w (Fin.natAdd n 0)) ^ 2 * Real.exp (-V w)) := by
            ext w
            have hL : splitLeft (sh w) = splitLeft w - w (Fin.natAdd n 0) • v := by
              funext i; exact Jn_cast _ _ i
            have hR : (sh w) (Fin.natAdd n 0) = w (Fin.natAdd n 0) := Jn_last _ _
            rw [hL, hR]
            have he : eucInner u (splitLeft w - w (Fin.natAdd n 0) • v) =
                eucInner u (splitLeft w) - w (Fin.natAdd n 0) * eucInner u v := by
              simpa [sub_eq_add_neg, neg_smul, neg_mul] using
                eucInner_combo u (splitLeft w) v 1 (-w (Fin.natAdd n 0))
            rw [he]; unfold eucInner splitLeft
            rw [sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
            congr 1
            · exact Finset.sum_congr rfl fun i _ => by ring
            · ring
          have hcov_int : ∀ i : Fin n,
              Integrable (fun w : Vec (n + 1) => w (Fin.castAdd 1 i) * w (Fin.natAdd n 0) * Real.exp (-V w)) volume := fun i => by
            have h1 := integrable_coord_sq hf (Fin.castAdd 1 i)
            have h2 := integrable_coord_sq hf (Fin.natAdd n 0)
            refine (h1.add h2).mono'
              ((((continuous_apply (Fin.castAdd 1 i)).mul (continuous_apply (Fin.natAdd n 0))).mul
                (Real.continuous_exp.comp hV.smooth.continuous.neg)).aestronglyMeasurable)
              (ae_of_all _ fun w => ?_)
            change ‖w (Fin.castAdd 1 i) * w (Fin.natAdd n 0) * Real.exp (-V w)‖ ≤
              (w (Fin.castAdd 1 i)) ^ 2 * Real.exp (-V w) + (w (Fin.natAdd n 0)) ^ 2 * Real.exp (-V w)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_mul]
            have : |w (Fin.castAdd 1 i)| * |w (Fin.natAdd n 0)| ≤
                (w (Fin.castAdd 1 i)) ^ 2 + (w (Fin.natAdd n 0)) ^ 2 := by
              nlinarith [sq_nonneg (|w (Fin.castAdd 1 i)| - |w (Fin.natAdd n 0)|),
                sq_abs (w (Fin.castAdd 1 i)), sq_abs (w (Fin.natAdd n 0))]
            have hmul := mul_le_mul_of_nonneg_right this (Real.exp_pos (-V w)).le
            linarith
          have hz2_int := integrable_coord_sq hf (Fin.natAdd n 0)
          rw [hrew, integral_sub (integrable_finsetSum _ fun i _ => (hcov_int i).const_mul _)
              (hz2_int.const_mul _),
            integral_finsetSum _ fun i _ => (hcov_int i).const_mul _, integral_const_mul]
          have hsum0 : (∑ i : Fin n, ∫ w, u i * (w (Fin.castAdd 1 i) * w (Fin.natAdd n 0) * Real.exp (-V w))) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [integral_const_mul, hf.cov_eq_id (Fin.castAdd 1 i) (Fin.natAdd n 0),
              if_neg (natAdd_ne_castAdd i (0 : Fin 1)), mul_zero]
          have hz2_1 : (∫ w, (w (Fin.natAdd n 0)) ^ 2 * Real.exp (-V w)) = 1 := by
            have := hf.cov_eq_id (Fin.natAdd n 0) (Fin.natAdd n 0)
            simpa [sq] using this
          rw [hsum0, hz2_1, mul_one, zero_sub]
        -- Cross moment under `prod₀`: `∫ ⟨u, Y₀⟩ U₀ dprod₀ = 0`
        have hcross_prod₀ : (∫ w, eucInner u (splitLeft w) * w (Fin.natAdd n 0) ∂prod₀) = 0 := by
          have hmeas : Measurable (fun w : Vec (n + 1) => eucInner u (splitLeft w) * w (Fin.natAdd n 0)) :=
            ((measurable_eucInner u).comp measurable_splitLeft).mul (measurable_pi_apply _)
          rw [integral_map hΦid_meas.aemeasurable hmeas.aestronglyMeasurable]
          have heq : (fun q : Vec n × ℝ => eucInner u (splitLeft (Φ_id q)) * (Φ_id q) (Fin.natAdd n 0)) =
              fun q => eucInner u q.1 * q.2 := by
            ext q
            have hL : splitLeft (Φ_id q) = q.1 := by funext i; exact Jn_cast _ _ i
            have hR : (Φ_id q) (Fin.natAdd n 0) = q.2 := Jn_last _ _
            rw [hL, hR]
          rw [heq, integral_prod_mul (μ := μ₀) (ν := uniformIntervalMeasure)
            (fun x : Vec n => eucInner u x) (fun t : ℝ => t)]
          have hU0 : (∫ t : ℝ, t ∂uniformIntervalMeasure) = 0 := by
            unfold uniformIntervalMeasure
            rw [integral_withDensity_eq_integral_toReal_smul₀
              (integrable_uniformIntervalDensity.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
              (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
            have hodd : ∀ t : ℝ, (ENNReal.ofReal (uniformIntervalDensity (-t))).toReal • (-t) =
                -((ENNReal.ofReal (uniformIntervalDensity t)).toReal • t) := fun t => by
              unfold uniformIntervalDensity; rw [abs_neg, smul_eq_mul, smul_eq_mul]; ring
            have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
            have h1 := hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
              (fun t : ℝ => (ENNReal.ofReal (uniformIntervalDensity t)).toReal • t)
            have h2 : (∫ t : ℝ, (ENNReal.ofReal (uniformIntervalDensity (-t))).toReal • (-t)) =
                -(∫ t : ℝ, (ENNReal.ofReal (uniformIntervalDensity t)).toReal • t) := by
              simp_rw [hodd]; exact integral_neg _
            linarith
          rw [hU0, mul_zero]
        -- Decompose `-⟨u, v⟩` under `π` and apply Cauchy-Schwarz
        have hsq_fst : Integrable (fun q : Vec (n + 1) × Vec (n + 1) => eucSqNorm q.1) π :=
          (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable
            measurable_fst.aemeasurable).1 (hπ1 ▸ hYZ_sq)
        have hsq_snd : Integrable (fun q : Vec (n + 1) × Vec (n + 1) => eucSqNorm q.2) π :=
          (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable
            measurable_snd.aemeasurable).1 (hπ2 ▸ hprod₀_sq)
        have hu_le : ∀ w : Vec (n + 1), (eucInner u (splitLeft w)) ^ 2 ≤ eucSqNorm w := fun w => by
          have h1 : (eucInner u (splitLeft w)) ^ 2 ≤ eucSqNorm (splitLeft w) := by
            simpa [hu_norm] using eucInner_sq_le u (splitLeft w)
          have h2 : eucSqNorm (splitLeft w) ≤ eucSqNorm w := by
            have : eucSqNorm (splitLeft w) + (w (Fin.natAdd n 0)) ^ 2 = eucSqNorm w := by
              unfold eucSqNorm splitLeft; exact (Fin.sum_univ_castSucc (fun j => (w j) ^ 2)).symm
            linarith [sq_nonneg (w (Fin.natAdd n 0))]
          exact h1.trans h2
        have hz_le : ∀ w : Vec (n + 1), (w (Fin.natAdd n 0)) ^ 2 ≤ eucSqNorm w := fun w =>
          Finset.single_le_sum (f := fun j => (w j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
        have hcross_int_1 : Integrable (fun q : Vec (n + 1) × Vec (n + 1) =>
            eucInner u (splitLeft q.1) * q.1 (Fin.natAdd n 0)) π := by
          refine hsq_fst.mono'
            ((((measurable_eucInner u).comp (measurable_splitLeft.comp measurable_fst)).mul
              ((measurable_pi_apply _).comp measurable_fst)).aestronglyMeasurable)
            (ae_of_all _ fun q => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [sq_nonneg (|eucInner u (splitLeft q.1)| - |q.1 (Fin.natAdd n 0)|),
            sq_abs (eucInner u (splitLeft q.1)), sq_abs (q.1 (Fin.natAdd n 0)),
            hu_le q.1, hz_le q.1]
        have hcross_int_2 : Integrable (fun q : Vec (n + 1) × Vec (n + 1) =>
            eucInner u (splitLeft q.2) * q.2 (Fin.natAdd n 0)) π := by
          refine hsq_snd.mono'
            ((((measurable_eucInner u).comp (measurable_splitLeft.comp measurable_snd)).mul
              ((measurable_pi_apply _).comp measurable_snd)).aestronglyMeasurable)
            (ae_of_all _ fun q => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [sq_nonneg (|eucInner u (splitLeft q.2)| - |q.2 (Fin.natAdd n 0)|),
            sq_abs (eucInner u (splitLeft q.2)), sq_abs (q.2 (Fin.natAdd n 0)),
            hu_le q.2, hz_le q.2]
        have hA1_sq : Integrable (fun q : Vec (n + 1) × Vec (n + 1) =>
            (eucInner u (splitLeft (q.1 - q.2))) ^ 2) π :=
          hπ_int.mono' ((((measurable_eucInner u).comp (measurable_splitLeft.comp
            (measurable_fst.sub measurable_snd))).pow_const 2).aestronglyMeasurable)
            (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hu_le (q.1 - q.2))
        have hB1_sq : Integrable (fun q : Vec (n + 1) × Vec (n + 1) => (q.1 (Fin.natAdd n 0)) ^ 2) π :=
          hsq_fst.mono' ((((measurable_pi_apply _).comp measurable_fst).pow_const 2).aestronglyMeasurable)
            (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz_le q.1)
        have hA2_sq : Integrable (fun q : Vec (n + 1) × Vec (n + 1) => (eucInner u (splitLeft q.2)) ^ 2) π :=
          hsq_snd.mono' ((((measurable_eucInner u).comp (measurable_splitLeft.comp measurable_snd)).pow_const 2).aestronglyMeasurable)
            (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hu_le q.2)
        have hB2_sq : Integrable (fun q : Vec (n + 1) × Vec (n + 1) => ((q.1 - q.2) (Fin.natAdd n 0)) ^ 2) π :=
          hπ_int.mono' ((((measurable_pi_apply _).comp (measurable_fst.sub measurable_snd)).pow_const 2).aestronglyMeasurable)
            (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz_le (q.1 - q.2))
        have hT1_int : Integrable (fun q : Vec (n + 1) × Vec (n + 1) =>
            eucInner u (splitLeft (q.1 - q.2)) * q.1 (Fin.natAdd n 0)) π :=
          (hA1_sq.add hB1_sq).mono'
            ((((measurable_eucInner u).comp (measurable_splitLeft.comp
              (measurable_fst.sub measurable_snd))).mul
              ((measurable_pi_apply _).comp measurable_fst)).aestronglyMeasurable)
            (ae_of_all _ fun q => by
              change ‖eucInner u (splitLeft (q.1 - q.2)) * q.1 (Fin.natAdd n 0)‖ ≤
                (eucInner u (splitLeft (q.1 - q.2))) ^ 2 + (q.1 (Fin.natAdd n 0)) ^ 2
              rw [Real.norm_eq_abs, abs_mul]
              nlinarith [sq_nonneg (|eucInner u (splitLeft (q.1 - q.2))| - |q.1 (Fin.natAdd n 0)|),
                sq_abs (eucInner u (splitLeft (q.1 - q.2))), sq_abs (q.1 (Fin.natAdd n 0))])
        have hT2_int : Integrable (fun q : Vec (n + 1) × Vec (n + 1) =>
            eucInner u (splitLeft q.2) * (q.1 - q.2) (Fin.natAdd n 0)) π :=
          (hA2_sq.add hB2_sq).mono'
            ((((measurable_eucInner u).comp (measurable_splitLeft.comp measurable_snd)).mul
              ((measurable_pi_apply _).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable)
            (ae_of_all _ fun q => by
              change ‖eucInner u (splitLeft q.2) * (q.1 - q.2) (Fin.natAdd n 0)‖ ≤
                (eucInner u (splitLeft q.2)) ^ 2 + ((q.1 - q.2) (Fin.natAdd n 0)) ^ 2
              rw [Real.norm_eq_abs, abs_mul]
              nlinarith [sq_nonneg (|eucInner u (splitLeft q.2)| - |(q.1 - q.2) (Fin.natAdd n 0)|),
                sq_abs (eucInner u (splitLeft q.2)), sq_abs ((q.1 - q.2) (Fin.natAdd n 0))])
        have hdecomp : -eucInner u v =
            (∫ q, eucInner u (splitLeft (q.1 - q.2)) * q.1 (Fin.natAdd n 0) ∂π) +
            ∫ q, eucInner u (splitLeft q.2) * (q.1 - q.2) (Fin.natAdd n 0) ∂π := by
          have hm : Measurable (fun w : Vec (n + 1) => eucInner u (splitLeft w) * w (Fin.natAdd n 0)) :=
            ((measurable_eucInner u).comp measurable_splitLeft).mul (measurable_pi_apply _)
          have h1 : (∫ q, eucInner u (splitLeft q.1) * q.1 (Fin.natAdd n 0) ∂π) = -eucInner u v := by
            rw [← integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable, hπ1, hcross_YZ]
          have h2 : (∫ q, eucInner u (splitLeft q.2) * q.2 (Fin.natAdd n 0) ∂π) = 0 := by
            rw [← integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable, hπ2, hcross_prod₀]
          rw [← integral_add hT1_int hT2_int]
          have heq : (fun q : Vec (n + 1) × Vec (n + 1) =>
              eucInner u (splitLeft (q.1 - q.2)) * q.1 (Fin.natAdd n 0) +
              eucInner u (splitLeft q.2) * (q.1 - q.2) (Fin.natAdd n 0)) =
              fun q => eucInner u (splitLeft q.1) * q.1 (Fin.natAdd n 0) -
                eucInner u (splitLeft q.2) * q.2 (Fin.natAdd n 0) := by
            ext q
            have hL : splitLeft (q.1 - q.2) = splitLeft q.1 - splitLeft q.2 := rfl
            have he : eucInner u (splitLeft (q.1 - q.2)) =
                eucInner u (splitLeft q.1) - eucInner u (splitLeft q.2) := by
              rw [hL]; simpa [sub_eq_add_neg] using eucInner_combo u (splitLeft q.1) (splitLeft q.2) 1 (-1)
            rw [he, Pi.sub_apply]; ring
          rw [heq, integral_sub hcross_int_1 hcross_int_2, h1, h2, sub_zero]
        have hB1_val : (∫ q, (q.1 (Fin.natAdd n 0)) ^ 2 ∂π) = 1 := by
          have hm : Measurable (fun w : Vec (n + 1) => (w (Fin.natAdd n 0)) ^ 2) :=
            (measurable_pi_apply _).pow_const 2
          rw [← integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable, hπ1,
            integral_map hsh_meas.aemeasurable hm.aestronglyMeasurable,
            (law_int hf.nonneg hf.integrable _).2]
          have heq : (fun w : Vec (n + 1) => ((sh w) (Fin.natAdd n 0)) ^ 2 * Real.exp (-V w)) =
              fun w => w (Fin.natAdd n 0) * w (Fin.natAdd n 0) * Real.exp (-V w) := by
            ext w; rw [show (sh w) (Fin.natAdd n 0) = w (Fin.natAdd n 0) from Jn_last _ _, sq]
          rw [heq, hf.cov_eq_id (Fin.natAdd n 0) (Fin.natAdd n 0), if_pos rfl]
        have hA2_val : (∫ q, (eucInner u (splitLeft q.2)) ^ 2 ∂π) ≤ C_0 := by
          have hm : Measurable (fun w : Vec (n + 1) => (eucInner u (splitLeft w)) ^ 2) :=
            ((measurable_eucInner u).comp measurable_splitLeft).pow_const 2
          rw [← integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable, hπ2,
            integral_map hΦid_meas.aemeasurable hm.aestronglyMeasurable]
          have heq : (fun q : Vec n × ℝ => (eucInner u (splitLeft (Φ_id q))) ^ 2) =
              fun q => (eucInner u q.1) ^ 2 := by
            ext q; have hL : splitLeft (Φ_id q) = q.1 := by funext i; exact Jn_cast _ _ i
            rw [hL]
          rw [heq]
          have hi0 : Integrable (fun y : Vec n => (eucInner u y) ^ 2) μ₀ :=
            hμ₀_sq.mono' (((measurable_eucInner u).pow_const 2).aestronglyMeasurable)
              (ae_of_all _ fun y => by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                simpa [hu_norm] using eucInner_sq_le u y)
          rw [integral_prod _ (hi0.comp_fst _)]
          simp only [integral_const, probReal_univ, one_smul]
          rw [(law_int (fun y => (h0_pos y).le) h0_int _).2]
          exact hμ₀_2nd u hu_norm
        have hcs1 := ss_cs_integral hA1_sq hB1_sq hT1_int
        have hcs2 := ss_cs_integral hA2_sq hB2_sq hT2_int
        have hA1_le : (∫ q, (eucInner u (splitLeft (q.1 - q.2))) ^ 2 ∂π) ≤ w2Sq μ_YZ prod₀ + ε :=
          (integral_mono hA1_sq hπ_int fun q => hu_le (q.1 - q.2)).trans hπ_cost.le
        have hB2_le : (∫ q, ((q.1 - q.2) (Fin.natAdd n 0)) ^ 2 ∂π) ≤ w2Sq μ_YZ prod₀ + ε :=
          (integral_mono hB2_sq hπ_int fun q => hz_le (q.1 - q.2)).trans hπ_cost.le
        have h1_abs : |∫ q, eucInner u (splitLeft (q.1 - q.2)) * q.1 (Fin.natAdd n 0) ∂π| ≤
            Real.sqrt (w2Sq μ_YZ prod₀ + ε) := by
          rw [hB1_val, mul_one] at hcs1
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (hcs1.trans hA1_le)
        have h2_abs : |∫ q, eucInner u (splitLeft q.2) * (q.1 - q.2) (Fin.natAdd n 0) ∂π| ≤
            Real.sqrt C_0 * Real.sqrt (w2Sq μ_YZ prod₀ + ε) := by
          have hle : (∫ q, eucInner u (splitLeft q.2) * (q.1 - q.2) (Fin.natAdd n 0) ∂π) ^ 2 ≤
              C_0 * (w2Sq μ_YZ prod₀ + ε) :=
            hcs2.trans (mul_le_mul hA2_val hB2_le (integral_nonneg fun _ => sq_nonneg _) hC0)
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hC0]
          exact Real.sqrt_le_sqrt hle
        have htri : |eucInner u v| ≤
            |∫ q, eucInner u (splitLeft (q.1 - q.2)) * q.1 (Fin.natAdd n 0) ∂π| +
            |∫ q, eucInner u (splitLeft q.2) * (q.1 - q.2) (Fin.natAdd n 0) ∂π| := by
          rw [← abs_neg, hdecomp]; exact abs_add_le _ _
        rw [huv, abs_of_nonneg (Real.sqrt_nonneg _)] at htri
        linarith
      have hlim : Tendsto (fun m : ℕ =>
          (1 + Real.sqrt C_0) * Real.sqrt (w2Sq μ_YZ prod₀ + 1 / ((m : ℝ) + 1))) atTop
          (𝓝 ((1 + Real.sqrt C_0) * Real.sqrt (w2Sq μ_YZ prod₀))) := by
        have h1 : Tendsto (fun m : ℕ => w2Sq μ_YZ prod₀ + 1 / ((m : ℝ) + 1)) atTop
            (𝓝 (w2Sq μ_YZ prod₀)) := by
          have := (tendsto_const_nhds (x := w2Sq μ_YZ prod₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
          simpa only [add_zero] using this
        exact tendsto_const_nhds.mul (by
          simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h1)
      exact ge_of_tendsto hlim (Eventually.of_forall fun m => hsq_eps _ (by positivity))
    have hnn1 : 0 ≤ Real.sqrt (eucSqNorm v) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ (1 + Real.sqrt C_0) * Real.sqrt (w2Sq μ_YZ prod₀) := by positivity
    have hsq := sq_le_sq' (by linarith) hsqrt_le
    rwa [Real.sq_sqrt (eucSqNorm_nonneg _), mul_pow, Real.sq_sqrt (w2Sq_nonneg _ _)] at hsq
  -- Step 2: `w2Sq μ_XZ μ_YZ ≤ eucSqNorm v`
  have hshear_cost : w2Sq μ_XZ μ_YZ ≤ eucSqNorm v := by
    let G : Vec (n + 1) → Vec (n + 1) × Vec (n + 1) := fun w => (w, sh w)
    have hG_meas : Measurable G := measurable_id.prodMk hsh_meas
    have hG_prob : IsProbabilityMeasure (μ_XZ.map G) := isProbabilityMeasure_map_of_measurable μ_XZ hG_meas
    have hm1 : (μ_XZ.map G).map Prod.fst = μ_XZ := by
      rw [Measure.map_map measurable_fst hG_meas]; exact Measure.map_id
    have hm2 : (μ_XZ.map G).map Prod.snd = μ_YZ := by
      rw [Measure.map_map measurable_snd hG_meas]; rfl
    have hdiff_sq : ∀ w : Vec (n + 1), eucSqNorm (w - sh w) = (w (Fin.natAdd n 0)) ^ 2 * eucSqNorm v := by
      intro w
      have hsub : w - sh w = Jn 0 (w (Fin.natAdd n 0) • v) := by
        funext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp [sh, Jn_cast, splitLeft]
        · obtain rfl : i = 0 := Subsingleton.elim _ _; simp [sh, Jn_last]
      rw [hsub, Jn_sq, eucSqNorm_smul]; ring
    have hi_XZ : Integrable (fun w => eucSqNorm (w - sh w)) μ_XZ := by
      rw [(law_int hf.nonneg hf.integrable _).1]
      have heq : (fun w => eucSqNorm (w - sh w) * Real.exp (-V w)) =
          fun w => eucSqNorm v * ((w (Fin.natAdd n 0)) ^ 2 * Real.exp (-V w)) := by
        ext w; rw [hdiff_sq w]; ring
      rw [heq]; exact (integrable_coord_sq hf (Fin.natAdd n 0)).const_mul _
    have hi_map : Integrable (fun z : Vec (n + 1) × Vec (n + 1) => eucSqNorm (z.1 - z.2)) (μ_XZ.map G) :=
      (integrable_map_measure measurable_cost.aestronglyMeasurable hG_meas.aemeasurable).2 hi_XZ
    calc w2Sq μ_XZ μ_YZ
        ≤ ∫ z, eucSqNorm (z.1 - z.2) ∂(μ_XZ.map G) :=
          w2SqWith_le_of_coupling (fun _ _ => eucSqNorm_nonneg _) _ hm1 hm2 hi_map
      _ = ∫ w, eucSqNorm (w - sh w) ∂μ_XZ :=
          integral_map hG_meas.aemeasurable measurable_cost.aestronglyMeasurable
      _ = ∫ w, eucSqNorm v * ((w (Fin.natAdd n 0)) ^ 2 * Real.exp (-V w)) := by
          rw [(law_int hf.nonneg hf.integrable _).2]
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          dsimp only; rw [hdiff_sq w]; ring
      _ = eucSqNorm v := by
          rw [integral_const_mul]
          have h1 := hf.cov_eq_id (Fin.natAdd n 0) (Fin.natAdd n 0)
          simpa [sq] using congrArg (eucSqNorm v * ·) h1
  -- Step 3: `resample prod₀ (Fin.natAdd n 0) = prod₀` and final triangle inequality
  have hres_prod₀ : resample prod₀ (Fin.natAdd n 0) = prod₀ := by
    unfold resample prod₀
    have h1 : ((μ₀.prod uniformIntervalMeasure).map Φ_id).prod uniformIntervalMeasure =
        ((μ₀.prod uniformIntervalMeasure).prod uniformIntervalMeasure).map (Prod.map Φ_id id) := by
      have hm := Measure.map_prod_map (μ₀.prod uniformIntervalMeasure) uniformIntervalMeasure
        hΦid_meas measurable_id
      rw [Measure.map_id] at hm
      exact hm
    rw [h1, Measure.map_map (measurable_upd (Fin.natAdd n 0)) (hΦid_meas.prodMap measurable_id)]
    have hcomp : (fun z : Vec (n + 1) × ℝ => Function.update z.1 (Fin.natAdd n 0) z.2) ∘
        Prod.map Φ_id id = Φ_id ∘ fun w : (Vec n × ℝ) × ℝ => (w.1.1, w.2) := by
      ext ⟨⟨y, t⟩, s⟩ j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [Φ_id, Function.update_of_ne (natAdd_ne_castAdd i (0 : Fin 1)), Jn_cast]
      · obtain rfl : i = 0 := Subsingleton.elim _ _; simp [Φ_id, Jn_last]
    have hproj_meas : Measurable (fun w : (Vec n × ℝ) × ℝ => (w.1.1, w.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    rw [hcomp, ← Measure.map_map hΦid_meas hproj_meas]
    congr 1
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply hproj_meas (hA.prod hB), Measure.prod_prod]
    have hpre : ((fun w : (Vec n × ℝ) × ℝ => (w.1.1, w.2)) ⁻¹' (A ×ˢ B)) = (A ×ˢ univ) ×ˢ B := by
      ext ⟨⟨y, t⟩, s⟩; simp
    rw [hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
  -- Combine via `w2_young` + `w2_resample_le` + `splitTarget_one`
  have hw2_XZ_prod₀ : w2Sq μ_XZ prod₀ ≤ 2 * ((1 + Real.sqrt C_0) ^ 2 + 1) * C_prod * scalarDeficit p := by
    have hy := w2_young μ_XZ μ_YZ prod₀ hXZ_sq hYZ_sq hprod₀_sq one_pos one_pos (one_mul 1)
    have h1 : eucSqNorm v ≤ (1 + Real.sqrt C_0) ^ 2 * (C_prod * scalarDeficit p) :=
      hv_bound.trans (mul_le_mul_of_nonneg_left hprod (sq_nonneg _))
    linarith
  rw [splitTarget_one]
  have hres_prob := resample_prob μ_XZ (Fin.natAdd n 0)
  have hres_sq := resample_sq μ_XZ hXZ_sq (Fin.natAdd n 0)
  have hy2 := w2_young μ_XZ prod₀ (resample μ_XZ (Fin.natAdd n 0)) hXZ_sq hprod₀_sq hres_sq
    one_pos one_pos (one_mul 1)
  have hres_le : w2Sq prod₀ (resample μ_XZ (Fin.natAdd n 0)) ≤ w2Sq μ_XZ prod₀ := by
    calc w2Sq prod₀ (resample μ_XZ (Fin.natAdd n 0))
        = w2Sq (resample μ_XZ (Fin.natAdd n 0)) (resample prod₀ (Fin.natAdd n 0)) := by
          rw [w2_symm, hres_prod₀]
      _ ≤ w2Sq μ_XZ prod₀ := w2_resample_le μ_XZ prod₀ hXZ_sq hprod₀_sq (Fin.natAdd n 0)
  linarith

/-- Helper: second moment of unit linear forms under `μ₀ = sliceDensity V p 0`. -/
private theorem ss_slice0_second_moment
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β) {p : ℝ → ℝ}
    (e0 : p 0 = ∫ x : Vec n, Real.exp (-V (Jn 0 x))) (hp0 : 0 < p 0)
    {C_m : ℝ} (hCm : 0 < C_m) (hr0_nn : 0 ≤ Real.log (densitySup p / p 0))
    (hr0_le : Real.log (densitySup p / p 0) ≤ 1 / 2)
    (hmom0_mean : Real.sqrt (eucSqNorm (sliceMean V p 0)) ≤
      C_m * (1 + Real.log (densitySup p / p 0)))
    (hcov0 : ∀ u : Vec n, eucSqNorm u = 1 →
      (∫ x, (eucInner u (x - sliceMean V p 0)) ^ 2 * sliceDensity V p 0 x) ≤ 9 / 4 * C_m ^ 2) :
    ∀ u : Vec n, eucSqNorm u = 1 →
      (∫ y, (eucInner u y) ^ 2 * sliceDensity V p 0 y) ≤ 9 * C_m ^ 2 := by
  obtain ⟨h0_pos, h0_cont, h0_int, h0_mass, h0_sq, _, _⟩ := ss_slice_props hV e0 hp0
  intro u hu
  have hm0_sq : eucSqNorm (sliceMean V p 0) ≤ (3 / 2 * C_m) ^ 2 := by
    have hle : Real.sqrt (eucSqNorm (sliceMean V p 0)) ≤ 3 / 2 * C_m := by nlinarith
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (eucSqNorm (sliceMean V p 0))]) hle
    rwa [Real.sq_sqrt (eucSqNorm_nonneg _)] at hsq
  have hu_m0 : (eucInner u (sliceMean V p 0)) ^ 2 ≤ 9 / 4 * C_m ^ 2 := by
    have h1 : (eucInner u (sliceMean V p 0)) ^ 2 ≤ eucSqNorm (sliceMean V p 0) := by
      simpa [hu] using eucInner_sq_le u (sliceMean V p 0)
    nlinarith [hm0_sq]
  have hpt : ∀ y : Vec n, (eucInner u y) ^ 2 * sliceDensity V p 0 y ≤
      2 * ((eucInner u (y - sliceMean V p 0)) ^ 2 * sliceDensity V p 0 y) +
      2 * (eucInner u (sliceMean V p 0)) ^ 2 * sliceDensity V p 0 y := fun y => by
    have he : eucInner u y = eucInner u (y - sliceMean V p 0) + eucInner u (sliceMean V p 0) := by
      have := eucInner_combo u (y - sliceMean V p 0) (sliceMean V p 0) 1 1
      simpa [sub_add_cancel] using this
    have hsq : (eucInner u y) ^ 2 ≤
        2 * (eucInner u (y - sliceMean V p 0)) ^ 2 + 2 * (eucInner u (sliceMean V p 0)) ^ 2 := by
      rw [he]; nlinarith [sq_nonneg (eucInner u (y - sliceMean V p 0) - eucInner u (sliceMean V p 0))]
    nlinarith [h0_pos y]
  have hi_lhs : Integrable (fun y => (eucInner u y) ^ 2 * sliceDensity V p 0 y) volume :=
    h0_sq.mono' (((measurable_eucInner u).pow_const 2).aestronglyMeasurable.mul
      h0_cont.aestronglyMeasurable) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (h0_pos y).le)]
        exact mul_le_mul_of_nonneg_right (by simpa [hu] using eucInner_sq_le u y) (h0_pos y).le)
  have hi_c : Integrable (fun y => (eucInner u (y - sliceMean V p 0)) ^ 2 * sliceDensity V p 0 y) volume := by
    refine ((h0_sq.const_mul 2).add (h0_int.const_mul (2 * eucSqNorm (sliceMean V p 0)))).mono'
      ((((measurable_eucInner u).comp (measurable_id.sub_const _)).pow_const 2).aestronglyMeasurable.mul
        h0_cont.aestronglyMeasurable) (ae_of_all _ fun y => by
          change ‖(eucInner u (y - sliceMean V p 0)) ^ 2 * sliceDensity V p 0 y‖ ≤
            2 * (eucSqNorm y * sliceDensity V p 0 y) +
            2 * eucSqNorm (sliceMean V p 0) * sliceDensity V p 0 y
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (h0_pos y).le)]
          have h1 : (eucInner u (y - sliceMean V p 0)) ^ 2 ≤ eucSqNorm (y - sliceMean V p 0) := by
            simpa [hu] using eucInner_sq_le u (y - sliceMean V p 0)
          have h2 := eucSqNorm_sub_le y (sliceMean V p 0)
          nlinarith [h0_pos y])
  have hi_c2 : Integrable (fun y => 2 * ((eucInner u (y - sliceMean V p 0)) ^ 2 * sliceDensity V p 0 y)) volume :=
    hi_c.const_mul 2
  have hi_m2 : Integrable (fun y => 2 * (eucInner u (sliceMean V p 0)) ^ 2 * sliceDensity V p 0 y) volume :=
    h0_int.const_mul (2 * (eucInner u (sliceMean V p 0)) ^ 2)
  calc ∫ y, (eucInner u y) ^ 2 * sliceDensity V p 0 y
      ≤ ∫ y, (2 * ((eucInner u (y - sliceMean V p 0)) ^ 2 * sliceDensity V p 0 y) +
          2 * (eucInner u (sliceMean V p 0)) ^ 2 * sliceDensity V p 0 y) :=
        integral_mono hi_lhs (hi_c2.add hi_m2) hpt
    _ = 2 * (∫ y, (eucInner u (y - sliceMean V p 0)) ^ 2 * sliceDensity V p 0 y) +
          2 * (eucInner u (sliceMean V p 0)) ^ 2 * (∫ y, sliceDensity V p 0 y) := by
        rw [integral_add hi_c2 hi_m2, integral_const_mul, integral_const_mul]
    _ ≤ 2 * (9 / 4 * C_m ^ 2) + 2 * (9 / 4 * C_m ^ 2) * 1 := by
        rw [h0_mass]; linarith [hcov0 u hu, hu_m0]
    _ = 9 * C_m ^ 2 := by ring

/-- Pure algebraic combination of two `w2_young` bounds (keeps `w2Sq` abstract for kernel speed). -/
private theorem ss_young_chain {x y z u w A B C : ℝ}
    (h1 : x ≤ (1 + 1) * y + (1 + 1) * z)
    (h2 : y ≤ (1 + 1) * u + (1 + 1) * w)
    (hu : u ≤ A) (hw : w ≤ B) (hz : z ≤ C) :
    x ≤ 4 * A + 4 * B + 2 * C := by linarith

/-- Fixed-`(n, V, p)` analytic core of `split_smooth_small`, with `p` and universal constants
passed as free variables so the Lean kernel never unfolds them during `whnf`. -/
private theorem ss_split_smooth_small_core
    (hW2Conv : VillaniW2Convergence)
    (hVillani : VillaniSectionInputs)
    {C₂ c₄ C₅ C_v C_m C_SZ : ℝ}
    (hC2 : 0 < C₂) (hc4 : 0 < c₄) (hC5 : 0 < C₅)
    (hCv : 0 < C_v) (hCm : 0 < C_m) (hCSZ : 0 < C_SZ)
    (hPoinc : ∀ (n : ℕ) (_ : 1 ≤ n) (f : Vec n → ℝ), LogConcaveDensity f →
      ∀ (M_cov : ℝ), 0 ≤ M_cov →
        (∀ u : Vec n, eucSqNorm u = 1 →
          (∫ x, (eucInner u x - ∫ y, eucInner u y * f y) ^ 2 * f x) ≤ M_cov) →
        ∀ (b : Vec n → ℝ), ContDiff ℝ ∞ b →
          (∃ B : ℝ, ∀ x, |b x| ≤ B ∧ eucSqNorm (gradVec b x) ≤ B) →
          (∫ x, (b x - ∫ y, b y * f y) ^ 2 * f x) ≤
            C_SZ * M_cov * ∫ x, eucSqNorm (gradVec b x) * f x)
    {n : ℕ} (hn : 1 ≤ n) {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp_eq : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    (hd_half : scalarDeficit p ≤ 1 / 2)
    (hsmall1 : C₂ * scalarDeficit p ≤ 1 / 2)
    (hsmall2 : Real.sqrt (scalarDeficit p) ≤ c₄)
    (hmid : ∀ z ∈ Icc (-1 : ℝ) 1,
      Real.log (densitySup p / p z) + |deriv (fun w => Real.log (densitySup p / p w)) z| ≤
        C₂ * scalarDeficit p)
    (hfar : ∀ z : ℝ, 2 ≤ |z| →
      c₄ * (1 + |z|) / Real.sqrt (scalarDeficit p) ≤ Real.log (densitySup p / p z))
    (htwo : (∫ z : ℝ, ∫ y : ℝ,
      p z * p y * (min (densitySup p ^ 2 / (p 0 * p z)) (densitySup p ^ 2 / (p 0 * p y)) - 1)) ≤
      C₅ * scalarDeficit p)
    (hvel : ∀ (a b : ℝ), a ≤ b →
      Real.sqrt (w2Sq (lawOfDensity (centeredSliceDensity V p a))
        (lawOfDensity (centeredSliceDensity V p b))) ≤
        C_v * ∫ z in a..b, (1 + Real.log (densitySup p / p z)) *
          Real.sqrt (deriv (deriv (fun w => Real.log (densitySup p / p w))) z))
    (hmom : ∀ z : ℝ,
      Real.sqrt (eucSqNorm (sliceMean V p z)) ≤ C_m * (1 + Real.log (densitySup p / p z)) ∧
      ∀ u : Vec n, eucSqNorm u = 1 →
        (∫ x, (eucInner u (x - sliceMean V p z)) ^ 2 * sliceDensity V p z x) ≤
          (C_m * (1 + Real.log (densitySup p / p z))) ^ 2) :
    let C_1a : ℝ := 16 * C_v ^ 2 * C₂ + 36 * C_m ^ 2 * C₂
    let K_t : ℝ := 16 * C_v ^ 2 * (2 / c₄ + 1) + 60 * C_m ^ 2 * (1 + 1 / c₄ ^ 2)
    let C_tail_int : ℝ := K_t * (1 * (216 * 16 / c₄ ^ 3 + 16 * 216 * 16 / c₄ ^ 2))
    let C_lam : ℝ := 16 * 2 * C_1a + 2 * C_tail_int + 4
    let C_vert : ℝ := (24 + 192 * (4 * 2 + 1)) * C₅
    let C_horiz : ℝ := 4 * (C_SZ * (9 / 4 * C_m ^ 2)) * C₅
    let C_prod : ℝ := 4 * C_lam + 4 * C_vert + 2 * C_horiz
    let C_0 : ℝ := 9 * C_m ^ 2
    let C_final : ℝ := 8 * ((1 + Real.sqrt C_0) ^ 2 + 1) * C_prod
    w2Sq (lawOfDensity (fun w => Real.exp (-V w)))
      (splitTargetLaw (n := n) (k := 1) (lawOfDensity (fun w => Real.exp (-V w)))) ≤
      C_final * scalarDeficit p := by
  intro C_1a K_t C_tail_int C_lam C_vert C_horiz C_prod C_0 C_final
  have hC1a_nn : 0 ≤ C_1a := by positivity
  have hKt_nn : 0 ≤ K_t := by positivity
  have hC0_nn : 0 ≤ C_0 := by positivity
  have hCprod_pos : 0 < C_prod := by positivity
  obtain ⟨e0, hp_pos, p1, p2, h1, h2, h3⟩ := marg_data hV hp_eq
  have hp_slc : ScalarLogConcave p :=
    hp_eq ▸ (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  obtain ⟨hH0, hH_le, _, _, hd_nn, _⟩ := scalar_deficit_identity hp_slc
  obtain ⟨_, hr0, _, _, _, _, _, _, _, _⟩ := ss_p_r_props hp_slc hp_pos h1 h2 h3
  have hH_le1 : densitySup p ≤ 1 := by
    have hd_eq : scalarDeficit p = 1 - 1 / (12 * densitySup p ^ 2) := rfl
    have h1 : 1 / 2 ≤ 1 / (12 * densitySup p ^ 2) := by linarith
    have h2 : 12 * densitySup p ^ 2 ≤ 2 := by
      have hpos : 0 < 12 * densitySup p ^ 2 := by positivity
      have := (le_div_iff₀ hpos).mp h1
      linarith
    nlinarith [hH0]
  have hCM_le2 : densitySup p ^ 2 / p 0 ≤ 2 := by
    have hr0_le : Real.log (densitySup p / p 0) ≤ 1 / 2 := by
      have := hmid 0 ⟨by norm_num, by norm_num⟩
      linarith [abs_nonneg (deriv (fun w => Real.log (densitySup p / p w)) 0)]
    have hdiv_le : densitySup p / p 0 ≤ 2 := by
      have hexp := Real.exp_le_exp.mpr hr0_le
      rw [Real.exp_log (div_pos hH0 (hp_pos 0))] at hexp
      exact hexp.trans (by linarith [ss_exp_le_one_add_two (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl])
    calc densitySup p ^ 2 / p 0 = densitySup p * (densitySup p / p 0) := by ring
      _ ≤ 1 * 2 := mul_le_mul hH_le1 hdiv_le (div_nonneg hH0.le (hp_pos 0).le) zero_le_one
      _ = 2 := by norm_num
  let v : Vec n := (1 / 2 : ℝ) • (sliceMean V p 1 - sliceMean V p (-1))
  -- Interior and tail bounds
  have h1_int : ∀ z ∈ Icc (-1 : ℝ) 1,
      w2Sq (ss_rhoMeas V p v z) (lawOfDensity (sliceDensity V p 0)) ≤ C_1a * scalarDeficit p :=
    fun z hz => ss_stage1_interior hVillani hV hf hp_eq hC2 hCv hCm hmid hsmall1 hvel
      (fun w u hu => (hmom w).2 u hu) hz
  have h1_mono := ss_stage1_tail_mono hV hf hp_eq hc4 hmid hfar hsmall1 hsmall2 hKt_nn
  have h1_pos_pt : ∀ t : ℝ, 2 ≤ t → w2Sq (ss_rhoMeas V p v t) (lawOfDensity (sliceDensity V p 0)) ≤
      K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
        (1 + deriv (fun z => Real.log (densitySup p / p z)) t) :=
    fun t ht => ss_stage1_tail_pos_pt hV hf hp_eq hc4 hCv hCm hmid hfar hsmall1 hsmall2 hvel
      (fun w => (hmom w).1) ht
  have h1_neg_pt : ∀ t : ℝ, t ≤ -2 → w2Sq (ss_rhoMeas V p v t) (lawOfDensity (sliceDensity V p 0)) ≤
      K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
        (1 - deriv (fun z => Real.log (densitySup p / p z)) t) :=
    fun t ht => ss_stage1_tail_neg_pt hV hf hp_eq hc4 hCv hCm hmid hfar hsmall1 hsmall2 hvel
      (fun w => (hmom w).1) ht
  have h1_tail_int := ss_stage1_tail_int hV hf hp_eq hc4 hKt_nn hmid hfar hsmall1 hsmall2
  have htail_pos_bd : (∫ t in Ici (2 : ℝ), p t * (K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
      (1 + deriv (fun z => Real.log (densitySup p / p z)) t))) ≤ C_tail_int * scalarDeficit p := by
    refine h1_tail_int.2.2.1.trans (mul_le_mul_of_nonneg_right ?_ hd_nn)
    dsimp only [C_tail_int]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH_le1 (by positivity)) hKt_nn
  have htail_neg_bd : (∫ t in Iic (-2 : ℝ), p t * (K_t * (1 + Real.log (densitySup p / p t)) ^ 3 *
      (1 - deriv (fun z => Real.log (densitySup p / p z)) t))) ≤ C_tail_int * scalarDeficit p := by
    refine h1_tail_int.2.2.2.trans (mul_le_mul_of_nonneg_right ?_ hd_nn)
    dsimp only [C_tail_int]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH_le1 (by positivity)) hKt_nn
  -- Constrained minimizer curve `ν`, jointly measurable density `f`, and midpoint halving
  obtain ⟨ν, f, hν_opt, hν_weak, hν_sq, hf_meas, hf_spec⟩ :=
    ss_constrained_min_curve hW2Conv hVillani hV hf hp_eq v
  have hmid_cost : ∀ z ∈ Icc (-2 : ℝ) 2,
      w2Sq (ss_rhoMeas V p v z) (ν z) ≤
        4 * (densitySup p ^ 2 / (p 0 * p z)) * (C_1a * scalarDeficit p) := fun z hz => by
    have hzh : z / 2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hf_z_meas : Measurable (f z) := hf_meas.comp (measurable_const.prodMk measurable_id)
    have hhalv := ss_midpoint_halving hVillani hV hf hp_eq v (hν_opt z hz).1 (hν_opt z hz).2.2
      hf_z_meas (hf_spec z hz).1 (hf_spec z hz).2
    have hMz_nn : 0 ≤ 4 * (densitySup p ^ 2 / (p 0 * p z)) := by
      have : 0 < p 0 * p z := mul_pos (hp_pos 0) (hp_pos z); positivity
    exact hhalv.trans (mul_le_mul_of_nonneg_left (h1_int (z / 2) hzh) hMz_nn)
  -- Finite-grid coupling: `w2Sq μ_YZ lam ≤ C_lam * d`
  have h3_lam := ss_joint_to_lambda hW2Conv hVillani hV hf hp_eq v
    (fun z hz => ⟨(hν_opt z hz).1, (hν_opt z hz).2.1⟩) hν_weak hν_sq hf_meas hf_spec
    hC1a_nn hKt_nn hCm hmid_cost h1_pos_pt h1_neg_pt h1_mono.2.2.1 h1_mono.2.2.2
    h1_tail_int.1 h1_tail_int.2.1 htail_pos_bd htail_neg_bd (fun w => (hmom w).1)
    (fun w u hu => (hmom w).2 u hu)
  -- Vertical redistribution: `w2Sq lam prod_g ≤ C_vert * d`
  have hf_spec_int : ∀ z ∈ Icc (-2 : ℝ) 2,
      (∀ x, 0 ≤ f z x ∧ f z x ≤ densitySup p ^ 2 / (p 0 * p z)) ∧
      (∫ x, f z x ∂(lawOfDensity (sliceDensity V p 0))) = 1 := fun z hz => by
    refine ⟨(hf_spec z hz).1, ?_⟩
    haveI := (hν_opt z hz).1
    have h1 : ν z univ = 1 := measure_univ
    rw [(hf_spec z hz).2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    have hf_int : Integrable (f z) (lawOfDensity (sliceDensity V p 0)) := by
      haveI := (ss_slice_props hV (e0 0) (hp_pos 0)).2.2.2.2.2.1
      exact (integrable_const (densitySup p ^ 2 / (p 0 * p z))).mono'
        (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg ((hf_spec z hz).1 x).1]; exact ((hf_spec z hz).1 x).2)
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun x => ((hf_spec z hz).1 x).1),
      ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => ((hf_spec z hz).1 x).1) zero_le_one).mp h1
  have h4_vert := ss_vertical_redistribution hV hf hp_eq hf_meas hf_spec_int htwo
  -- Horizontal Poincaré transport: `w2Sq prod_g prod₀ ≤ C_horiz * d`
  have hr0_le : Real.log (densitySup p / p 0) ≤ 1 / 2 := by
    have := hmid 0 ⟨by norm_num, by norm_num⟩
    linarith [abs_nonneg (deriv (fun w => Real.log (densitySup p / p w)) 0)]
  have hcov0 : ∀ u : Vec n, eucSqNorm u = 1 →
      (∫ x, (eucInner u (x - sliceMean V p 0)) ^ 2 * sliceDensity V p 0 x) ≤ 9 / 4 * C_m ^ 2 := fun u hu => by
    have h1 := (hmom 0).2 u hu
    have h2 : (C_m * (1 + Real.log (densitySup p / p 0))) ^ 2 ≤ 9 / 4 * C_m ^ 2 := by
      have : (C_m * (1 + Real.log (densitySup p / p 0))) ^ 2 =
          C_m ^ 2 * (1 + Real.log (densitySup p / p 0)) ^ 2 := by ring
      rw [this]
      have hsq : (1 + Real.log (densitySup p / p 0)) ^ 2 ≤ 9 / 4 := by nlinarith [hr0 0]
      nlinarith [sq_nonneg C_m]
    exact h1.trans h2
  have h4_horiz := ss_horizontal_poincare hVillani hCSZ hPoinc hn hV hf hp_eq
    (by positivity : 0 ≤ 9 / 4 * C_m ^ 2) hcov0 h4_vert.1
    (by have : 0 < densitySup p ^ 2 / p 0 := div_pos (sq_pos_of_pos hH0) (hp_pos 0); positivity)
    h4_vert.2.1 h4_vert.2.2.1
  obtain ⟨_, hYZ_prob, hYZ_sq, _⟩ := ss_sheared_law_integral hV hf hp_eq v
  obtain ⟨_, _, _, _, _, hμ₀_prob, hμ₀_sq⟩ := ss_slice_props hV (e0 0) (hp_pos 0)
  obtain ⟨_, hlam_prob, hlam_sq, h3_lam_raw⟩ := h3_lam
  obtain ⟨hg_meas, hg_bd, hg_mean, hg_l2, _, _, hprodg_prob, hprodg_sq, h4_vert_raw⟩ := h4_vert
  -- Combine coupling bounds into `w2Sq μ_YZ prod₀ ≤ C_prod * d`
  have h3_lam_bd := h3_lam_raw.trans (mul_le_mul_of_nonneg_right (by
    show 16 * (densitySup p ^ 2 / p 0) * C_1a + 2 * C_tail_int + 4 ≤ C_lam
    dsimp only [C_lam]; nlinarith [hCM_le2, hC1a_nn]) hd_nn)
  have h4_vert_bd := h4_vert_raw.trans (by
    show (24 + 192 * (4 * (densitySup p ^ 2 / p 0) + 1)) * (C₅ * scalarDeficit p) ≤ C_vert * scalarDeficit p
    dsimp only [C_vert]
    have h1 : 24 + 192 * (4 * (densitySup p ^ 2 / p 0) + 1) ≤ 24 + 192 * (4 * 2 + 1) := by linarith
    have h2 : 0 ≤ C₅ * scalarDeficit p := mul_nonneg hC5.le hd_nn
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    linarith)
  have h4_horiz_bd := h4_horiz.trans (by
    have h1 := mul_le_mul_of_nonneg_left hg_l2 (by positivity : 0 ≤ 4 * (C_SZ * (9 / 4 * C_m ^ 2)))
    show 4 * (C_SZ * (9 / 4 * C_m ^ 2)) * _ ≤ C_horiz * scalarDeficit p
    dsimp only [C_horiz]; linarith)
  have hΦid_meas : Measurable (fun q : Vec n × ℝ => Jn q.2 q.1) :=
    measurable_Jn.comp (measurable_snd.prodMk measurable_fst)
  have hprod₀_prob : IsProbabilityMeasure
      (((lawOfDensity (sliceDensity V p 0)).prod uniformIntervalMeasure).map (fun q => Jn q.2 q.1)) :=
    isProbabilityMeasure_map_of_measurable _ hΦid_meas
  have hprod₀_sq : Integrable (fun w => eucSqNorm w)
      (((lawOfDensity (sliceDensity V p 0)).prod uniformIntervalMeasure).map (fun q => Jn q.2 q.1)) := by
    refine (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable hΦid_meas.aemeasurable).2 ?_
    change Integrable (fun q : Vec n × ℝ => eucSqNorm (Jn q.2 q.1)) _
    have heq : (fun q : Vec n × ℝ => eucSqNorm (Jn q.2 q.1)) = fun q => eucSqNorm q.1 + q.2 ^ 2 := by
      ext q; exact Jn_sq q.2 q.1
    rw [heq]; exact (hμ₀_sq.comp_fst _).add (integrable_sq_unif.comp_snd _)
  have hprod_bd :
      w2Sq ((lawOfDensity (fun w => Real.exp (-V w))).map
          (fun w => Jn (w (Fin.natAdd n 0)) (splitLeft w - w (Fin.natAdd n 0) • v)))
        (((lawOfDensity (sliceDensity V p 0)).prod uniformIntervalMeasure).map
          (fun q => Jn q.2 q.1)) ≤ C_prod * scalarDeficit p := by
    have y1 := w2_young _ _ _ hYZ_sq hlam_sq hprodg_sq one_pos one_pos (one_mul 1)
    have y2 := w2_young _ _ _ hYZ_sq hprodg_sq hprod₀_sq one_pos one_pos (one_mul 1)
    refine (ss_young_chain y2 y1 h3_lam_bd h4_vert_bd h4_horiz_bd).trans_eq ?_
    dsimp only [C_prod]; ring
  -- Shear removal and final triangle inequality
  have hμ₀_2nd : ∀ u : Vec n, eucSqNorm u = 1 →
      (∫ y, (eucInner u y) ^ 2 * sliceDensity V p 0 y) ≤ C_0 :=
    ss_slice0_second_moment hV (e0 0) (hp_pos 0) hCm (hr0 0) hr0_le (hmom 0).1 hcov0
  exact ss_shear_removal hV hf hp_eq v hC0_nn hCprod_pos.le hμ₀_2nd hprod_bd

/-- Remaining analytic core of (5.3): the smooth estimate for small scalar deficit. -/
private theorem split_smooth_small
    (hSZ : SongZhangThm61)
    (hW2Conv : VillaniW2Convergence)
    (hVillani : VillaniSectionInputs) :
    ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (_ : 1 ≤ n) (V : Vec (n + 1) → ℝ) (α β : ℝ),
        SmoothStrongPotential V α β →
        IsotropicLogConcave (fun w => Real.exp (-V w)) →
        scalarDeficit (marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)) ≤ d₀ →
        w2Sq (lawOfDensity (fun w => Real.exp (-V w)))
          (splitTargetLaw (n := n) (k := 1) (lawOfDensity (fun w => Real.exp (-V w)))) ≤
          C * scalarDeficit (marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)) := by
  obtain ⟨d₀_s, C₁, C₂, C₃, c₄, C₅, hd₀s, hC1, hC2, hC3, hc4, hC5, hscalar⟩ := scalar_smooth_estimates
  obtain ⟨d₀_v, C_v, hd₀v, hCv, hvel_all⟩ := lemma_4_1 hSZ hVillani
  obtain ⟨d₀_m, C_m, hd₀m, hCm, hmom_all⟩ := conditional_moment_bound
  obtain ⟨C_SZ, hCSZ, hPoinc⟩ := whitened_poincare_of_song_zhang hSZ
  let d₀ : ℝ := min (min (min d₀_s d₀_v) (min d₀_m (1 / 2))) (min (1 / (2 * C₂)) (c₄ ^ 2))
  have hd₀_pos : 0 < d₀ := by
    dsimp only [d₀]
    exact lt_min (lt_min (lt_min hd₀s hd₀v) (lt_min hd₀m (by norm_num)))
      (lt_min (by positivity) (sq_pos_of_pos hc4))
  let C_1a : ℝ := 16 * C_v ^ 2 * C₂ + 36 * C_m ^ 2 * C₂
  let K_t : ℝ := 16 * C_v ^ 2 * (2 / c₄ + 1) + 60 * C_m ^ 2 * (1 + 1 / c₄ ^ 2)
  let C_tail_int : ℝ := K_t * (1 * (216 * 16 / c₄ ^ 3 + 16 * 216 * 16 / c₄ ^ 2))
  let C_lam : ℝ := 16 * 2 * C_1a + 2 * C_tail_int + 4
  let C_vert : ℝ := (24 + 192 * (4 * 2 + 1)) * C₅
  let C_horiz : ℝ := 4 * (C_SZ * (9 / 4 * C_m ^ 2)) * C₅
  let C_prod : ℝ := 4 * C_lam + 4 * C_vert + 2 * C_horiz
  let C_0 : ℝ := 9 * C_m ^ 2
  let C_final : ℝ := 8 * ((1 + Real.sqrt C_0) ^ 2 + 1) * C_prod
  have hCfinal_pos : 0 < C_final := by positivity
  refine ⟨d₀, C_final, hd₀_pos, hCfinal_pos, fun n hn V α β hV hf hdp => ?_⟩
  set p := marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)
  have hd_s : scalarDeficit p ≤ d₀_s := hdp.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hd_v : scalarDeficit p ≤ d₀_v := hdp.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hd_m : scalarDeficit p ≤ d₀_m := hdp.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd_half : scalarDeficit p ≤ 1 / 2 := hdp.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall1 : C₂ * scalarDeficit p ≤ 1 / 2 := by
    have h1 : scalarDeficit p ≤ 1 / (2 * C₂) := hdp.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * C₂)).mp h1
    linarith
  have hsmall2 : Real.sqrt (scalarDeficit p) ≤ c₄ := by
    have h1 : scalarDeficit p ≤ c₄ ^ 2 := hdp.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc Real.sqrt (scalarDeficit p) ≤ Real.sqrt (c₄ ^ 2) := Real.sqrt_le_sqrt h1
      _ = c₄ := Real.sqrt_sq hc4.le
  obtain ⟨_, hp_pos, _, _, h1, h2, h3⟩ := marg_data hV (p := p) rfl
  have hp_slc : ScalarLogConcave p := (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  obtain ⟨hp_c2, _, _, _, _, _, _, _, _, _⟩ := ss_p_r_props hp_slc hp_pos h1 h2 h3
  obtain ⟨_, hmid, hfar, htwo⟩ := hscalar p hp_slc hp_c2 hp_pos hd_s
  exact ss_split_smooth_small_core hW2Conv hVillani hC2 hc4 hC5 hCv hCm hCSZ hPoinc hn hV hf
    (p := p) rfl hd_half hsmall1 hsmall2 hmid hfar htwo
    (hvel_all n hn V α β hV hf hd_v) (hmom_all n hn V α β hV hf hd_m)

/-- **Section 5, eq. (5.3) (Single-coordinate smooth splitting):**
For smooth strongly log-concave isotropic `(X, Z)` on `ℝⁿ × ℝ` (`n ≥ 1`),
`W_2²(Law(X, Z), Law(X) ⊗ U) ≤ C d(Z)` via midpoint density ceiling `M_z = H²/(p(0)p(z))`,
vertical quantile redistribution, Poincaré horizontal correction, and shear removal. -/
theorem single_coord_split_smooth
    (hSZ : SongZhangThm61)
    (hW2Conv : VillaniW2Convergence)
    (hVillani : VillaniSectionInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (V : Vec (n + 1) → ℝ) (α β : ℝ),
        SmoothStrongPotential V α β →
        IsotropicLogConcave (fun w => Real.exp (-V w)) →
        let f := fun w => Real.exp (-V w)
        let p := marginalDensity f (Fin.natAdd n 0)
        w2Sq (lawOfDensity f) (splitTargetLaw (n := n) (k := 1) (lawOfDensity f)) ≤
          C * scalarDeficit p := by
  obtain ⟨d₀, C, hd₀, hC, h⟩ := split_smooth_small hSZ hW2Conv hVillani
  refine ⟨C + 4 / d₀, by positivity, fun n hn V α β hV hf => ?_⟩
  intro f p
  have hd : 0 ≤ scalarDeficit p :=
    (scalar_deficit_identity (marginalDensity_scalarLogConcave hf _).1).2.2.2.2.1
  by_cases hs : scalarDeficit p ≤ d₀
  · refine (h n hn V α β hV hf hs).trans (mul_le_mul_of_nonneg_right ?_ hd)
    have : 0 < 4 / d₀ := by positivity
    linarith
  · push Not at hs
    refine (resample_cost_two hf).trans ?_
    have h4 : 4 ≤ 4 / d₀ * scalarDeficit p := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd₀]; nlinarith
    nlinarith [mul_nonneg hC.le hd]

/-- Removal of smoothness for `n ≥ 1`, from `smooth_approx`. -/
private theorem split_general_pos
    (hSZ : SongZhangThm61)
    (hW2Conv : VillaniW2Convergence)
    (hVillani : VillaniSectionInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (_ : 1 ≤ n) (f : Vec (n + 1) → ℝ), IsotropicLogConcave f →
        w2Sq (lawOfDensity f) (splitTargetLaw (n := n) (k := 1) (lawOfDensity f)) ≤
          C * scalarDeficit (marginalDensity f (Fin.natAdd n 0)) := by
  obtain ⟨C, hC, h⟩ := single_coord_split_smooth hSZ hW2Conv hVillani
  refine ⟨4 * C, by positivity, fun n hn f hf => ?_⟩
  refine le_of_eps (K := 6 + 4 * C) (by positivity) fun ε hε => ?_
  obtain ⟨V, α, β, hV, hi, hw, hd⟩ := smooth_approx hW2Conv hf hε
  have pf := law_prob hf.toLogConcaveDensity
  have pg := law_prob hi.toLogConcaveDensity
  have sf := integrable_sq_law hf
  have sg := integrable_sq_law hi
  have h1 : w2Sq (lawOfDensity (fun w => Real.exp (-V w)))
      (splitTargetLaw (n := n) (k := 1) (lawOfDensity (fun w => Real.exp (-V w)))) ≤
        C * scalarDeficit (marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)) :=
    h n hn V α β hV hi
  rw [splitTarget_one] at h1
  rw [splitTarget_one]
  have qf := resample_prob (lawOfDensity f) (Fin.natAdd n 0)
  have qg := resample_prob (lawOfDensity (fun w => Real.exp (-V w))) (Fin.natAdd n 0)
  have tf := resample_sq _ sf (Fin.natAdd n 0)
  have tg := resample_sq _ sg (Fin.natAdd n 0)
  have y1 := w2_young _ _ _ sf sg tf one_pos one_pos (one_mul (1 : ℝ))
  have y2 := w2_young _ _ _ sg tg tf one_pos one_pos (one_mul (1 : ℝ))
  have y3 := w2_resample_le _ _ sg sf (Fin.natAdd n 0)
  rw [w2_symm (lawOfDensity f) (lawOfDensity (fun w => Real.exp (-V w)))] at y1
  have y4 := mul_le_mul_of_nonneg_left hd hC.le
  linarith

/-- **Section 5, single-coordinate general splitting (eq. (5.3) after Gaussian smoothing & whitening):**
Removes smoothness and strong-log-concavity assumptions via Gaussian convolution,
exponential tilting, whitening, and `w2_tendsto`. -/
theorem single_coord_split_general
    (hSZ : SongZhangThm61)
    (hW2Conv : VillaniW2Convergence)
    (hVillani : VillaniSectionInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (f : Vec (n + 1) → ℝ),
        IsotropicLogConcave f →
        let p := marginalDensity f (Fin.natAdd n 0)
        w2Sq (lawOfDensity f) (splitTargetLaw (n := n) (k := 1) (lawOfDensity f)) ≤
          C * scalarDeficit p := by
  obtain ⟨C1, hC1, h1⟩ := split_general_zero
  obtain ⟨C2, hC2, h2⟩ := split_general_pos hSZ hW2Conv hVillani
  refine ⟨C1 + C2, by positivity, fun n f hf => ?_⟩
  have hd : 0 ≤ scalarDeficit (marginalDensity f (Fin.natAdd n 0)) :=
    (scalar_deficit_identity (marginalDensity_scalarLogConcave hf _).1).2.2.2.2.1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (h1 f hf).trans (mul_le_mul_of_nonneg_right (by linarith) hd)
  · exact (h2 n hn f hf).trans (mul_le_mul_of_nonneg_right (by linarith) hd)

/-- **Theorem 1.2 (`th:split`, Section 5):**
Combines `single_coord_split_general` on each selected coordinate, `theorem_1_3_proof`,
and `lemma_3_1` to yield both (1.4) and (1.5). -/
theorem theorem_1_2_proof
    (hBrenier : VillaniBrenier)
    (hSZ : SongZhangThm61)
    (hW2Conv : VillaniW2Convergence)
    (hVillani : VillaniSectionInputs) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n k : ℕ) (hk : 1 ≤ k) (f : Vec (n + k) → ℝ),
        IsotropicLogConcave f →
        w2Sq (lawOfDensity f) (splitTargetLaw (lawOfDensity f)) ≤
          C * ∑ i : Fin k, scalarDeficit (marginalDensity f (Fin.natAdd n i)) ∧
        ((∀ i : Fin k, ∀ t : ℝ,
            marginalDensity f (Fin.natAdd n i) (-t) =
              marginalDensity f (Fin.natAdd n i) t) →
          w2Sq (lawOfDensity f) (splitTargetLaw (lawOfDensity f)) ≤
            C * ∑ i : Fin k, fourthGap f (Fin.natAdd n i)) := by
  obtain ⟨Cg, hCg, hg⟩ := single_coord_split_general hSZ hW2Conv hVillani
  obtain ⟨C3, hC3, h3⟩ := lemma_3_1
  refine ⟨289 * Cg * (1 + C3), by positivity, fun n k hk f hf => ?_⟩
  have := law_prob hf.toLogConcaveDensity
  let μ := lawOfDensity f
  let Φ := blkEquiv n k
  have hd : ∀ i : Fin k, 0 ≤ scalarDeficit (marginalDensity f (Fin.natAdd n i)) := fun i =>
    (scalar_deficit_identity (marginalDensity_scalarLogConcave hf _).1).2.2.2.2.1
  have hone : ∀ i : Fin k, w2SqBlock (μ.map Φ)
      (replaceBlockLaw (μ.map Φ) (fun _ : Fin k => uniformCubeMeasure 1) i) ≤
        Cg * scalarDeficit (marginalDensity f (Fin.natAdd n i)) := by
    intro i
    rw [replace_block]
    refine (le_of_eq (w2SqWith_map_equiv Φ (blk_cost n k) _ _)).trans ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact resample_bound (m := n + m) (hg (n + m)) hf (Fin.natAdd n i)
  have : IsProbabilityMeasure (μ.map Φ) :=
    isProbabilityMeasure_map_of_measurable μ Φ.measurable
  have hP2 : Integrable (fun x => blockSqNorm x) (μ.map Φ) := by
    rw [integrable_map_equiv]
    exact (integrable_sq_law hf).congr (ae_of_all _ fun x => (blkEquiv_sq n k x).symm)
  have hmain := theorem_1_3_proof hBrenier hk (blkDim n k) (μ.map Φ)
    (fun _ : Fin k => uniformCubeMeasure 1) inferInstance hP2
    (fun _ => (inferInstance : IsProbabilityMeasure (uniformCubeMeasure 1)))
    (fun _ => integrable_sq_cube)
  have hW : w2Sq μ (splitTargetLaw μ) ≤
      289 * Cg * ∑ i : Fin k, scalarDeficit (marginalDensity f (Fin.natAdd n i)) := by
    have e1 : w2SqBlock (μ.map Φ) (targetProdLaw (μ.map Φ)
        (fun _ : Fin k => uniformCubeMeasure 1)) = w2Sq μ (splitTargetLaw μ) := by
      rw [← target_block]
      exact w2SqWith_map_equiv Φ (blk_cost n k) _ _
    rw [← e1]
    refine hmain.trans ?_
    have h1 := Finset.sum_le_sum fun (i : Fin k) (_ : i ∈ Finset.univ) => hone i
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 289)
    rw [mul_assoc]
    exact h2
  have hA : 0 < 289 * Cg := by positivity
  constructor
  · refine hW.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => hd i))
    nlinarith
  · intro hev
    have hgap : ∀ i : Fin k, 0 ≤ fourthGap f (Fin.natAdd n i) ∧
        scalarDeficit (marginalDensity f (Fin.natAdd n i)) ≤
          C3 * fourthGap f (Fin.natAdd n i) := by
      intro i
      obtain ⟨a, b⟩ := marginalDensity_scalarLogConcave hf (Fin.natAdd n i)
      have := h3 _ a (hev i)
      rw [b] at this
      exact this
    have hs : ∑ i : Fin k, scalarDeficit (marginalDensity f (Fin.natAdd n i)) ≤
        C3 * ∑ i : Fin k, fourthGap f (Fin.natAdd n i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hgap i).2
    have hs0 : 0 ≤ ∑ i : Fin k, fourthGap f (Fin.natAdd n i) :=
      Finset.sum_nonneg fun i _ => (hgap i).1
    calc w2Sq μ (splitTargetLaw μ) ≤ _ := hW
      _ ≤ 289 * Cg * (C3 * ∑ i : Fin k, fourthGap f (Fin.natAdd n i)) :=
          mul_le_mul_of_nonneg_left hs hA.le
      _ ≤ 289 * Cg * (1 + C3) * ∑ i : Fin k, fourthGap f (Fin.natAdd n i) := by
          have := mul_nonneg hA.le hs0
          linarith

/-! ### Even smooth strongly log-concave a.e. approximation (for `Shortfall.lean`) -/

private theorem gH_eq_integral_kk {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (h : Vec N → ℝ) (y : Vec N) :
    gH δ h y = ∫ x : Vec N, h x * kk N δ y x := by
  unfold gH kk
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

private theorem kk_nonneg {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (y x : Vec N) :
    0 ≤ kk N δ y x :=
  mul_nonneg (gK_pos hδ).le (Real.exp_pos _).le

private theorem kk_le_gK {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (y x : Vec N) :
    kk N δ y x ≤ gK N δ := by
  unfold kk
  refine mul_le_of_le_one_right (gK_pos hδ).le (Real.exp_le_one_iff.2 ?_)
  have h1 : 0 ≤ eucSqNorm (Real.sqrt (1 + δ) • y - x) := eucSqNorm_nonneg _
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h1) (by positivity)

private theorem integrable_mul_kk {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {h : Vec N → ℝ}
    (hh : Integrable h) (y : Vec N) :
    Integrable (fun x : Vec N => h x * kk N δ y x) := by
  have hk_cont : Continuous (fun x : Vec N => kk N δ y x) := by
    unfold kk
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_eucSqNorm.comp (continuous_const.sub continuous_id)).neg.div_const _))
  refine (hh.norm.const_mul (gK N δ)).mono'
    (hh.aestronglyMeasurable.mul hk_cont.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (kk_nonneg hδ y x), mul_comm]
  exact mul_le_mul_of_nonneg_right (kk_le_gK hδ y x) (norm_nonneg _)

private theorem kk_lintegral_y {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Vec N) :
    (∫⁻ y : Vec N, ENNReal.ofReal (kk N δ y x)) = 1 := by
  obtain ⟨v, hv0, hv, -⟩ := sm_var hδ
  have e : ∀ y : Vec N, ENNReal.ofReal (kk N δ y x) =
      ENNReal.ofReal (∏ i, ProbabilityTheory.gaussianPDFReal
        ((Real.sqrt (1 + δ))⁻¹ * x i) v (y i)) := fun y =>
    congrArg ENNReal.ofReal (kk_prod hδ hv y x)
  rw [lintegral_congr e]
  exact gauss_mass _ hv0

private theorem gH_l1_contraction {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {h₁ h₂ : Vec N → ℝ}
    (hh₁ : Integrable h₁) (hh₂ : Integrable h₂)
    (hm : AEStronglyMeasurable (fun y => gH δ h₁ y - gH δ h₂ y) volume) :
    Integrable (fun y => |gH δ h₁ y - gH δ h₂ y|) ∧
      (∫ y, |gH δ h₁ y - gH δ h₂ y|) ≤ ∫ x, |h₁ x - h₂ x| := by
  have hsub : Integrable (fun x => |h₁ x - h₂ x|) := (hh₁.sub hh₂).abs
  have hpt : ∀ y : Vec N, ENNReal.ofReal |gH δ h₁ y - gH δ h₂ y| ≤
      ∫⁻ x : Vec N, ENNReal.ofReal |h₁ x - h₂ x| * ENNReal.ofReal (kk N δ y x) := by
    intro y
    rw [gH_eq_integral_kk hδ h₁ y, gH_eq_integral_kk hδ h₂ y,
      ← integral_sub (integrable_mul_kk hδ hh₁ y) (integrable_mul_kk hδ hh₂ y)]
    have he : (fun x => h₁ x * kk N δ y x - h₂ x * kk N δ y x) =
        fun x => (h₁ x - h₂ x) * kk N δ y x := funext fun x => by ring
    rw [he]
    have hi : Integrable (fun x => |h₁ x - h₂ x| * kk N δ y x) :=
      integrable_mul_kk hδ hsub y
    have hle : |∫ x, (h₁ x - h₂ x) * kk N δ y x| ≤ ∫ x, |h₁ x - h₂ x| * kk N δ y x := by
      refine (norm_integral_le_integral_norm (fun x => (h₁ x - h₂ x) * kk N δ y x)).trans (le_of_eq ?_)
      exact integral_congr_ae (ae_of_all _ fun x => by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kk_nonneg hδ y x)])
    refine (ENNReal.ofReal_le_ofReal hle).trans (le_of_eq ?_)
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (kk_nonneg hδ y x))]
    exact lintegral_congr fun x => ENNReal.ofReal_mul (abs_nonneg _)
  have ha : AEMeasurable (fun x : Vec N => ENNReal.ofReal |h₁ x - h₂ x|) volume :=
    hsub.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hsw : (∫⁻ y : Vec N, ∫⁻ x : Vec N,
        ENNReal.ofReal |h₁ x - h₂ x| * ENNReal.ofReal (kk N δ y x)) =
      ∫⁻ x : Vec N, ENNReal.ofReal |h₁ x - h₂ x| := by
    have h1 : (∫⁻ x : Vec N, ∫⁻ y : Vec N,
          ENNReal.ofReal |h₁ x - h₂ x| * ENNReal.ofReal (kk N δ y x)) =
        ∫⁻ x : Vec N, ENNReal.ofReal |h₁ x - h₂ x| := by
      refine lintegral_congr fun x => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, kk_lintegral_y hδ x, mul_one]
    rw [← h1]
    exact (lintegral_lintegral_swap
      (ha.comp_fst.mul (measurable_kk N δ).aemeasurable)).symm
  have hlint : (∫⁻ y : Vec N, ENNReal.ofReal |gH δ h₁ y - gH δ h₂ y|) ≤
      ∫⁻ x : Vec N, ENNReal.ofReal |h₁ x - h₂ x| :=
    (lintegral_mono hpt).trans hsw.le
  have hfin : (∫⁻ x : Vec N, ENNReal.ofReal |h₁ x - h₂ x|) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsub (ae_of_all _ fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hint : Integrable (fun y => |gH δ h₁ y - gH δ h₂ y|) := by
    refine ⟨continuous_abs.comp_aestronglyMeasurable hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => abs_nonneg _)]
    exact hlint.trans_lt hfin
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => abs_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => abs_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hsub (ae_of_all _ fun _ => abs_nonneg _)]
  exact hlint

private theorem gH_cc_eq_gam {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {φ : Vec N → ℝ}
    (hφc : Continuous φ) (hφk : HasCompactSupport φ) (y : Vec N) :
    gH δ φ y = Real.sqrt (1 + δ) ^ N *
      ∫ u : Vec N, φ (Real.sqrt (1 + δ) • y - Real.sqrt δ • u) ∂(gam N) := by
  have h1 : 0 < 1 + δ := by linarith
  have hs : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.2 h1
  have hr : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hgam_dens : gam N = (volume : Measure (Vec N)).withDensity
      (fun u => ENNReal.ofReal (∏ i : Fin N, ProbabilityTheory.gaussianPDFReal 0 1 (u i))) := by
    simpa [gam] using pi_gauss_density (m := (0 : Vec N)) (v := (1 : NNReal)) one_ne_zero
  have hdens_val : ∀ u : Vec N,
      (∏ i : Fin N, ProbabilityTheory.gaussianPDFReal 0 1 (u i)) =
        (Real.sqrt (2 * Real.pi))⁻¹ ^ N * Real.exp (-eucSqNorm u / 2) := by
    intro u
    have e : ∀ i : Fin N, ProbabilityTheory.gaussianPDFReal 0 1 (u i) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u i) ^ 2 / 2) := fun i => by
      simp [ProbabilityTheory.gaussianPDFReal]
    rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 2; unfold eucSqNorm
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdens_m : Measurable (fun u : Vec N =>
      ENNReal.ofReal (∏ i : Fin N, ProbabilityTheory.gaussianPDFReal 0 1 (u i))) := by
    have hc : Continuous (fun u : Vec N =>
        (Real.sqrt (2 * Real.pi))⁻¹ ^ N * Real.exp (-eucSqNorm u / 2)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_eucSqNorm.neg.div_const _))
    exact (hc.congr fun u => (hdens_val u).symm).measurable.ennreal_ofReal
  rw [hgam_dens, integral_withDensity_eq_integral_toReal_smul₀ hdens_m.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hstep1 : (∫ u : Vec N,
      (ENNReal.ofReal (∏ i : Fin N, ProbabilityTheory.gaussianPDFReal 0 1 (u i))).toReal •
        φ (Real.sqrt (1 + δ) • y - Real.sqrt δ • u)) =
      ∫ u : Vec N, (Real.sqrt (2 * Real.pi))⁻¹ ^ N *
        (φ (Real.sqrt (1 + δ) • y - Real.sqrt δ • u) * Real.exp (-eucSqNorm u / 2)) := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ =>
      ProbabilityTheory.gaussianPDFReal_nonneg _ _ _), smul_eq_mul, hdens_val u]
    ring
  rw [hstep1, integral_const_mul]
  let A : Matrix (Fin N) (Fin N) ℝ := (-Real.sqrt δ) • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hAdet : A.det = (-Real.sqrt δ) ^ N := by
    dsimp only [A]
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hAdet0 : A.det ≠ 0 := by rw [hAdet]; exact pow_ne_zero N (neg_ne_zero.2 hr.ne')
  have hAabs : |A.det| = Real.sqrt δ ^ N := by
    rw [hAdet, abs_pow, abs_neg, abs_of_pos hr]
  have hAmul : ∀ u : Vec N, Real.sqrt (1 + δ) • y + A.mulVec u =
      Real.sqrt (1 + δ) • y - Real.sqrt δ • u := fun u => by
    funext i
    simp only [A, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hcv := (affine_cv A hAdet0 (Real.sqrt (1 + δ) • y)
    (fun x : Vec N => φ x * Real.exp (-eucSqNorm (Real.sqrt (1 + δ) • y - x) / (2 * δ)))).1
  have hcv2 : (∫ u : Vec N, φ (Real.sqrt (1 + δ) • y - Real.sqrt δ • u) *
        Real.exp (-eucSqNorm u / 2)) =
      (Real.sqrt δ ^ N)⁻¹ * ∫ x : Vec N,
        φ x * Real.exp (-eucSqNorm (Real.sqrt (1 + δ) • y - x) / (2 * δ)) := by
    have hmul : Real.sqrt δ ^ N * (∫ u : Vec N, φ (Real.sqrt (1 + δ) • y - Real.sqrt δ • u) *
        Real.exp (-eucSqNorm u / 2)) =
        ∫ x : Vec N, φ x * Real.exp (-eucSqNorm (Real.sqrt (1 + δ) • y - x) / (2 * δ)) := by
      rw [← hAabs, ← integral_const_mul, hcv]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      rw [hAmul u]
      have hsq : -eucSqNorm (Real.sqrt (1 + δ) • y - (Real.sqrt (1 + δ) • y - Real.sqrt δ • u)) /
          (2 * δ) = -eucSqNorm u / 2 := by
        rw [sub_sub_cancel, eucSqNorm_smul, Real.sq_sqrt hδ.le]
        field_simp [hδ.ne']
      rw [hsq]
    rw [← hmul, inv_mul_cancel_left₀ (pow_ne_zero N hr.ne')]
  rw [hcv2]
  unfold gH gK
  have hcoeff : Real.sqrt (1 + δ) ^ N * ((Real.sqrt (2 * Real.pi))⁻¹ ^ N * (Real.sqrt δ ^ N)⁻¹) =
      Real.sqrt ((1 + δ) / (2 * Real.pi * δ)) ^ N := by
    rw [← inv_pow, ← mul_pow, ← mul_pow]
    congr 1
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      div_eq_mul_inv, mul_inv]
  rw [← hcoeff]; ring

private theorem exp_neg_norm_integrable {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Vec N => Real.exp (-a * ‖x‖)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb : 0 < a / (N : ℝ) := div_pos ha hNpos
  have h1 : Integrable (fun t : ℝ => Real.exp (-(a / (N : ℝ)) * |t|)) := by
    have hpos : IntegrableOn (fun t : ℝ => Real.exp (-(a / (N : ℝ)) * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.2 hb) 0
    have hneg : IntegrableOn (fun t : ℝ => Real.exp ((a / (N : ℝ)) * t)) (Iic 0) :=
      integrableOn_exp_mul_Iic hb 0
    have h1' : IntegrableOn (fun t : ℝ => Real.exp (-(a / (N : ℝ)) * |t|)) (Ioi 0) :=
      hpos.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
    have h2' : IntegrableOn (fun t : ℝ => Real.exp (-(a / (N : ℝ)) * |t|)) (Iic 0) :=
      hneg.congr_fun (fun t ht => by rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact h2'.union h1'
  have hprod : Integrable (fun x : Vec N => ∏ i : Fin N, Real.exp (-(a / (N : ℝ)) * |x i|)) :=
    Integrable.fintype_prod (μ := fun _ : Fin N => (volume : Measure ℝ))
      (f := fun (_ : Fin N) (t : ℝ) => Real.exp (-(a / (N : ℝ)) * |t|)) (fun _ => h1)
  refine hprod.mono' (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  apply Real.exp_le_exp.2
  have hsum : ∑ i : Fin N, (-(a / (N : ℝ)) * |x i|) ≥ -a * ‖x‖ := by
    have hle : ∑ i : Fin N, (a / (N : ℝ)) * |x i| ≤ a * ‖x‖ := by
      calc ∑ i : Fin N, (a / (N : ℝ)) * |x i|
          ≤ ∑ _i : Fin N, (a / (N : ℝ)) * ‖x‖ := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) hb.le
        _ = (N : ℝ) * ((a / (N : ℝ)) * ‖x‖) := by simp
        _ = a * ‖x‖ := by field_simp [hNpos.ne']
    have hneg : ∑ i : Fin N, (-(a / (N : ℝ)) * |x i|) = -(∑ i : Fin N, (a / (N : ℝ)) * |x i|) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  linarith

private theorem gam_exp_norm_integrable (N : ℕ) :
    Integrable (fun u : Vec N => Real.exp ‖u‖) (gam N) := by
  have h1 : ∀ i : Fin N, Integrable (fun t : ℝ => Real.exp |t|)
      (ProbabilityTheory.gaussianReal 0 1) := fun _ => by
    have hpos : Integrable (fun t : ℝ => Real.exp t) (ProbabilityTheory.gaussianReal 0 1) := by
      simpa using ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) 1
    have hneg : Integrable (fun t : ℝ => Real.exp (-t)) (ProbabilityTheory.gaussianReal 0 1) := by
      simpa using ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) (-1)
    refine (hpos.add hneg).mono' (Real.continuous_exp.comp continuous_abs).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-t)]
    · rw [abs_of_nonpos ht]; linarith [Real.exp_pos t]
  have hprod : Integrable (fun u : Vec N => ∏ i : Fin N, Real.exp |u i|) (gam N) :=
    Integrable.fintype_prod (μ := fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1)
      (f := fun (_ : Fin N) (t : ℝ) => Real.exp |t|) h1
  refine hprod.mono' (Real.continuous_exp.comp continuous_norm).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum]
  apply Real.exp_le_exp.2
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Pi.norm_def]
  · have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin N => |u i|) hne
    have hnorm : ‖u‖ ≤ |u i₀| := by
      rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      exact fun i => hi₀ i (Finset.mem_univ i)
    exact hnorm.trans (Finset.single_le_sum (f := fun i : Fin N => |u i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i₀))

private theorem gH_cc_l1_tendsto {N : ℕ} (hN : 1 ≤ N) {φ : Vec N → ℝ}
    (hφc : Continuous φ) (hφk : HasCompactSupport φ) :
    Tendsto (fun k : ℕ => ∫ y : Vec N, |gH (1 / ((k : ℝ) + 1)) φ y - φ y|) atTop (𝓝 0) := by
  have hGprob := gam_prob N
  obtain ⟨M, hM⟩ := hφc.bounded_above_of_compact_support hφk
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  obtain ⟨R, hR⟩ := hφk.isCompact.isBounded.subset_closedBall (0 : Vec N)
  let R' := max R 1
  have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hsupp : ∀ z : Vec N, R' < ‖z‖ → φ z = 0 := by
    intro z hz
    by_contra hne
    have hmem : z ∈ tsupport φ := subset_tsupport φ (Function.mem_support.2 hne)
    have hcb : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    linarith [le_max_left R 1]
  have hdk0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdk_le : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpt : ∀ y : Vec N,
      Tendsto (fun k : ℕ => |gH (1 / ((k : ℝ) + 1)) φ y - φ y|) atTop (𝓝 0) := by
    intro y
    have hlim_gH : Tendsto (fun k : ℕ => gH (1 / ((k : ℝ) + 1)) φ y) atTop (𝓝 (φ y)) := by
      have heq : (fun k : ℕ => gH (1 / ((k : ℝ) + 1)) φ y) = fun k : ℕ =>
          Real.sqrt (1 + 1 / ((k : ℝ) + 1)) ^ N *
            ∫ u : Vec N, φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y -
              Real.sqrt (1 / ((k : ℝ) + 1)) • u) ∂(gam N) :=
        funext fun k => gH_cc_eq_gam (dk_pos k) hφc hφk y
      rw [heq]
      have h1 : Tendsto (fun k : ℕ => Real.sqrt (1 + 1 / ((k : ℝ) + 1)) ^ N) atTop (𝓝 1) := by
        have h := (((tendsto_const_nhds (x := (1 : ℝ))).add hdk0).sqrt).pow N
        simpa using h
      have h2 : Tendsto (fun k : ℕ => ∫ u : Vec N,
            φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y -
              Real.sqrt (1 / ((k : ℝ) + 1)) • u) ∂(gam N)) atTop (𝓝 (φ y)) := by
        have h2' : Tendsto (fun k : ℕ => ∫ u : Vec N,
            φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y -
              Real.sqrt (1 / ((k : ℝ) + 1)) • u) ∂(gam N)) atTop (𝓝 (∫ _u : Vec N, φ y ∂(gam N))) :=
          tendsto_integral_of_dominated_convergence (fun _ : Vec N => M)
            (fun k => (show Continuous (fun u : Vec N =>
              φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y - Real.sqrt (1 / ((k : ℝ) + 1)) • u)) by
              fun_prop).aestronglyMeasurable)
            (integrable_const M) (fun k => ae_of_all _ fun u => hM _)
            (ae_of_all _ fun u => by
              have ha : Tendsto (fun k : ℕ => Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y -
                  Real.sqrt (1 / ((k : ℝ) + 1)) • u) atTop (𝓝 y) := by
                have hA := (((tendsto_const_nhds (x := (1 : ℝ))).add hdk0).sqrt).smul_const y
                have hB := (hdk0.sqrt).smul_const u
                simpa using hA.sub hB
              exact (hφc.tendsto y).comp ha)
        haveI := hGprob
        rw [integral_const, probReal_univ, one_smul] at h2'
        exact h2'
      simpa using h1.mul h2
    have hsub := hlim_gH.sub (tendsto_const_nhds (x := φ y))
    simpa using hsub.abs
  let C_gam := ∫ u : Vec N, Real.exp ‖u‖ ∂(gam N)
  have hCgam0 : 0 ≤ C_gam := integral_nonneg fun _ => (Real.exp_pos _).le
  let B := (Real.sqrt 2 ^ N * M * (C_gam * Real.exp R' + 1) + M) * Real.exp (2 * R')
  have hdom : ∀ k : ℕ, ∀ y : Vec N,
      ‖|gH (1 / ((k : ℝ) + 1)) φ y - φ y|‖ ≤ B * Real.exp (-(1 / 2) * ‖y‖) := by
    intro k y
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hdk := dk_pos k
    have hdk1 := hdk_le k
    have hsq2 : Real.sqrt (1 + 1 / ((k : ℝ) + 1)) ^ N ≤ Real.sqrt 2 ^ N :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) N
    have hge1 : 1 ≤ Real.sqrt (1 + 1 / ((k : ℝ) + 1)) := by
      rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
    have hle1 : Real.sqrt (1 / ((k : ℝ) + 1)) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hdk1
    by_cases hy : ‖y‖ ≤ 2 * R'
    · have hgH_le : |gH (1 / ((k : ℝ) + 1)) φ y| ≤ Real.sqrt 2 ^ N * M := by
        rw [gH_cc_eq_gam hdk hφc hφk y, abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) N)]
        refine mul_le_mul hsq2 ?_ (abs_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) N)
        have h1 : |∫ u : Vec N, φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y -
            Real.sqrt (1 / ((k : ℝ) + 1)) • u) ∂(gam N)| ≤ ∫ _u : Vec N, M ∂(gam N) :=
          (norm_integral_le_integral_norm (fun u : Vec N =>
            φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y - Real.sqrt (1 / ((k : ℝ) + 1)) • u))).trans
            (integral_mono
              ((integrable_const M).mono'
                (show Continuous (fun u : Vec N =>
                  ‖φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y - Real.sqrt (1 / ((k : ℝ) + 1)) • u)‖) by
                  fun_prop).aestronglyMeasurable
                (ae_of_all _ fun u => by rw [norm_norm]; exact hM _))
              (integrable_const M) (fun u => hM _))
        simpa [integral_const] using h1
      have hφ_le : |φ y| ≤ M := by simpa [Real.norm_eq_abs] using hM y
      have hexp : 1 ≤ Real.exp (2 * R') * Real.exp (-(1 / 2) * ‖y‖) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have hsum : |gH (1 / ((k : ℝ) + 1)) φ y - φ y| ≤ Real.sqrt 2 ^ N * M + M :=
        (abs_sub _ _).trans (add_le_add hgH_le hφ_le)
      calc |gH (1 / ((k : ℝ) + 1)) φ y - φ y|
          ≤ Real.sqrt 2 ^ N * M + M := hsum
        _ ≤ (Real.sqrt 2 ^ N * M * (C_gam * Real.exp R' + 1) + M) * 1 := by
            nlinarith [mul_nonneg (pow_nonneg (Real.sqrt_nonneg 2) N) hM0,
              mul_nonneg hCgam0 (Real.exp_pos R').le]
        _ ≤ (Real.sqrt 2 ^ N * M * (C_gam * Real.exp R' + 1) + M) *
              (Real.exp (2 * R') * Real.exp (-(1 / 2) * ‖y‖)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = B * Real.exp (-(1 / 2) * ‖y‖) := by simp only [B]; ring
    · push Not at hy
      have hφy : φ y = 0 := hsupp y (by linarith)
      rw [hφy, sub_zero, gH_cc_eq_gam hdk hφc hφk y, abs_mul,
        abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) N)]
      have hpt_u : ∀ u : Vec N,
          ‖φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y -
            Real.sqrt (1 / ((k : ℝ) + 1)) • u)‖ ≤
            M * Real.exp R' * Real.exp (-(1 / 2) * ‖y‖) * Real.exp ‖u‖ := by
        intro u
        by_cases hzu : R' < ‖Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y -
            Real.sqrt (1 / ((k : ℝ) + 1)) • u‖
        · rw [hsupp _ hzu, norm_zero]; positivity
        · push Not at hzu
          have htri : ‖Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y‖ ≤
              ‖Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y - Real.sqrt (1 / ((k : ℝ) + 1)) • u‖ +
                ‖Real.sqrt (1 / ((k : ℝ) + 1)) • u‖ := by
            simpa using norm_add_le
              (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y - Real.sqrt (1 / ((k : ℝ) + 1)) • u)
              (Real.sqrt (1 / ((k : ℝ) + 1)) • u)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.norm_of_nonneg (Real.sqrt_nonneg _)] at htri
          have hu_ge : (1 / 2) * ‖y‖ - R' ≤ ‖u‖ := by
            have h1 : ‖y‖ ≤ Real.sqrt (1 + 1 / ((k : ℝ) + 1)) * ‖y‖ :=
              le_mul_of_one_le_left (norm_nonneg _) hge1
            have h2 : Real.sqrt (1 / ((k : ℝ) + 1)) * ‖u‖ ≤ ‖u‖ :=
              mul_le_of_le_one_left (norm_nonneg _) hle1
            linarith
          have hexp_ge : 1 ≤ Real.exp R' * Real.exp (-(1 / 2) * ‖y‖) * Real.exp ‖u‖ := by
            rw [← Real.exp_add, ← Real.exp_add]
            exact Real.one_le_exp (by linarith)
          calc ‖φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y -
                Real.sqrt (1 / ((k : ℝ) + 1)) • u)‖
              ≤ M * 1 := by rw [mul_one]; exact hM _
            _ ≤ M * (Real.exp R' * Real.exp (-(1 / 2) * ‖y‖) * Real.exp ‖u‖) :=
                mul_le_mul_of_nonneg_left hexp_ge hM0
            _ = _ := by ring
      have hint_u : Integrable (fun u : Vec N =>
          ‖φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y -
            Real.sqrt (1 / ((k : ℝ) + 1)) • u)‖) (gam N) :=
        (integrable_const M).mono'
          (show Continuous (fun u : Vec N =>
            ‖φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y - Real.sqrt (1 / ((k : ℝ) + 1)) • u)‖) by
            fun_prop).aestronglyMeasurable
          (ae_of_all _ fun u => by rw [norm_norm]; exact hM _)
      have h1 : |∫ u : Vec N, φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y -
            Real.sqrt (1 / ((k : ℝ) + 1)) • u) ∂(gam N)| ≤
          M * Real.exp R' * Real.exp (-(1 / 2) * ‖y‖) * C_gam := by
        refine (norm_integral_le_integral_norm (fun u : Vec N =>
          φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y - Real.sqrt (1 / ((k : ℝ) + 1)) • u))).trans ?_
        refine (integral_mono hint_u ((gam_exp_norm_integrable N).const_mul _) hpt_u).trans
          (le_of_eq ?_)
        rw [integral_const_mul]
      have h2 := mul_le_mul hsq2 h1 (abs_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) N)
      have he2R : 1 ≤ Real.exp (2 * R') := Real.one_le_exp (by positivity)
      calc _ ≤ Real.sqrt 2 ^ N * (M * Real.exp R' * Real.exp (-(1 / 2) * ‖y‖) * C_gam) := h2
        _ = (Real.sqrt 2 ^ N * M * (C_gam * Real.exp R')) * Real.exp (-(1 / 2) * ‖y‖) := by ring
        _ ≤ B * Real.exp (-(1 / 2) * ‖y‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hA : 0 ≤ Real.sqrt 2 ^ N * M * (C_gam * Real.exp R' + 1) + M := by positivity
            have hA1 : Real.sqrt 2 ^ N * M * (C_gam * Real.exp R') ≤
                Real.sqrt 2 ^ N * M * (C_gam * Real.exp R' + 1) + M := by
              nlinarith [mul_nonneg (pow_nonneg (Real.sqrt_nonneg 2) N) hM0]
            exact hA1.trans (le_mul_of_one_le_right hA he2R)
  have hm : ∀ k : ℕ, AEStronglyMeasurable (fun y : Vec N => |gH (1 / ((k : ℝ) + 1)) φ y - φ y|) volume := by
    intro k
    have hc : Continuous (gH (1 / ((k : ℝ) + 1)) φ) := by
      have heq : gH (1 / ((k : ℝ) + 1)) φ = fun y =>
          Real.sqrt (1 + 1 / ((k : ℝ) + 1)) ^ N *
            ∫ u : Vec N, φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y -
              Real.sqrt (1 / ((k : ℝ) + 1)) • u) ∂(gam N) :=
        funext fun y => gH_cc_eq_gam (dk_pos k) hφc hφk y
      rw [heq]
      refine continuous_const.mul (MeasureTheory.continuous_of_dominated
        (fun y => (show Continuous (fun u : Vec N =>
          φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y - Real.sqrt (1 / ((k : ℝ) + 1)) • u)) by
          fun_prop).aestronglyMeasurable)
        (fun y => ae_of_all _ fun u => hM _) (integrable_const M) (ae_of_all _ fun u => ?_))
      change Continuous (fun y : Vec N =>
        φ (Real.sqrt (1 + 1 / ((k : ℝ) + 1)) • y - Real.sqrt (1 / ((k : ℝ) + 1)) • u))
      fun_prop
    exact (hc.sub hφc).abs.aestronglyMeasurable
  simpa using tendsto_integral_of_dominated_convergence
    (fun y : Vec N => B * Real.exp (-(1 / 2) * ‖y‖)) hm
    ((exp_neg_norm_integrable hN (by norm_num)).const_mul B)
    (fun k => ae_of_all _ (hdom k)) (ae_of_all _ hpt)

private theorem exists_subseq_ae_of_l1_tendsto {N : ℕ} {p : ℕ → Vec N → ℝ} {f : Vec N → ℝ}
    (hp : ∀ k, AEStronglyMeasurable (p k) volume) (hf : AEStronglyMeasurable f volume)
    (hl1 : Tendsto (fun k => ∫ x : Vec N, |p k x - f x|) atTop (𝓝 0))
    (hint : ∀ k, Integrable (fun x : Vec N => |p k x - f x|)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧
      ∀ᵐ x ∂volume, Tendsto (fun m => p (sub m) x) atTop (𝓝 (f x)) := by
  have hstep : ∀ (m K : ℕ), ∃ k : ℕ, K < k ∧ (∫ x : Vec N, |p k x - f x|) < (1 / 2 : ℝ) ^ m := by
    intro m K
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hl1.eventually (gt_mem_nhds hpos))
    refine ⟨max K N₀ + 1, by omega, hN₀ _ (by omega)⟩
  let next : ℕ → ℕ → ℕ := fun m K => Classical.choose (hstep m K)
  have hnext : ∀ m K, K < next m K ∧ (∫ x : Vec N, |p (next m K) x - f x|) < (1 / 2 : ℝ) ^ m :=
    fun m K => Classical.choose_spec (hstep m K)
  let sub : ℕ → ℕ := Nat.rec (next 0 0) (fun m prev => next (m + 1) prev)
  have hsub_mono : StrictMono sub := strictMono_nat_of_lt_succ fun m => (hnext (m + 1) (sub m)).1
  have hsub_bd : ∀ m, (∫ x : Vec N, |p (sub m) x - f x|) < (1 / 2 : ℝ) ^ m := by
    intro m; cases m with
    | zero => exact (hnext 0 0).2
    | succ m => exact (hnext (m + 1) (sub m)).2
  have hmeas_m : ∀ m : ℕ, AEMeasurable (fun x : Vec N => ENNReal.ofReal |p (sub m) x - f x|) volume :=
    fun m => (continuous_abs.comp_aestronglyMeasurable ((hp (sub m)).sub hf)).aemeasurable.ennreal_ofReal
  have htsum_lt : (∫⁻ x : Vec N, ∑' m : ℕ, ENNReal.ofReal |p (sub m) x - f x|) < ⊤ := by
    rw [lintegral_tsum hmeas_m]
    have hterm : ∀ m : ℕ, (∫⁻ x : Vec N, ENNReal.ofReal |p (sub m) x - f x|) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := fun m => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint (sub m)) (ae_of_all _ fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hsub_bd m).le
    refine (ENNReal.tsum_le_tsum hterm).trans_lt ?_
    have heq : (∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) =
        ∑' m : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ m :=
      tsum_congr fun m => ENNReal.ofReal_pow (by norm_num) m
    rw [heq, ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.2 (tsub_pos_of_lt (by norm_num))
  have hmeas_tsum : AEMeasurable (fun x : Vec N => ∑' m : ℕ, ENNReal.ofReal |p (sub m) x - f x|) volume := by
    have heq : (fun x : Vec N => ∑' m : ℕ, ENNReal.ofReal |p (sub m) x - f x|) =
        fun x => ⨆ K : ℕ, ∑ m ∈ Finset.range K, ENNReal.ofReal |p (sub m) x - f x| :=
      funext fun x => ENNReal.tsum_eq_iSup_nat
    rw [heq]
    refine AEMeasurable.iSup fun K => ?_
    have hsum_eq : (fun x : Vec N => ∑ m ∈ Finset.range K, ENNReal.ofReal |p (sub m) x - f x|) =
        ∑ m ∈ Finset.range K, (fun x : Vec N => ENNReal.ofReal |p (sub m) x - f x|) :=
      funext fun x => (Finset.sum_apply x (Finset.range K)
        (fun m y => ENNReal.ofReal |p (sub m) y - f y|)).symm
    rw [hsum_eq]
    exact Finset.aemeasurable_sum (Finset.range K) fun m _ => hmeas_m m
  have hae_fin : ∀ᵐ x ∂volume, (∑' m : ℕ, ENNReal.ofReal |p (sub m) x - f x|) < ⊤ :=
    ae_lt_top' hmeas_tsum htsum_lt.ne
  refine ⟨sub, hsub_mono, ?_⟩
  filter_upwards [hae_fin] with x hx
  have hsum_r : Summable (fun m : ℕ => |p (sub m) x - f x|) := by
    refine summable_of_sum_le (c := (∑' m : ℕ, ENNReal.ofReal |p (sub m) x - f x|).toReal)
      (fun m => abs_nonneg _) ?_
    intro s
    have h1 : ENNReal.ofReal (∑ m ∈ s, |p (sub m) x - f x|) ≤
        ∑' m : ℕ, ENNReal.ofReal |p (sub m) x - f x| := by
      rw [ENNReal.ofReal_sum_of_nonneg fun m _ => abs_nonneg _]
      exact ENNReal.sum_le_tsum s
    exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).1 h1
  have hzero := hsum_r.tendsto_atTop_zero
  exact tendsto_iff_norm_sub_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using hzero)

/-- Smooth strongly log-concave even isotropic approximation converging a.e. to `f`
(used by `Shortfall.lean` to eliminate `sf_smooth_ae` / `sf_mollification`). -/
theorem even_smooth_ae_approx {n : ℕ} (hn : 1 ≤ n) {f : Vec n → ℝ}
    (hf : EvenIsotropicLogConcave f) :
    ∃ V : ℕ → Vec n → ℝ,
      (∀ m, (∃ α β : ℝ, SmoothStrongPotential (V m) α β) ∧
        EvenIsotropicLogConcave (fun x => Real.exp (-V m x))) ∧
      ∀ᵐ x ∂volume, Tendsto (fun m => Real.exp (-V m x)) atTop (𝓝 (f x)) := by
  have hlc := hf.toLogConcaveDensity
  let e0 : Fin n := ⟨0, hn⟩
  obtain ⟨c1, c2⟩ := logConcave_moments hlc
  have htn_even : ∀ k x, tn f k (-x) = tn f k x := fun k x => by
    simp only [tn, th, hf.even x, eucSqNorm_neg]
  choose m S hm hSf hSpd hW using fun k => whiten_data (tn_density hlc k)
  have hint_neg : ∀ F : Vec n → ℝ, (∫ x : Vec n, F (-x)) = ∫ x : Vec n, F x := fun F => by
    let Nmat : Matrix (Fin n) (Fin n) ℝ := (-1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hNd : Nmat.det = (-1 : ℝ) ^ n := by
      dsimp only [Nmat]; rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hNd0 : Nmat.det ≠ 0 := by rw [hNd]; exact pow_ne_zero n (by norm_num)
    have hNa : |Nmat.det| = 1 := by rw [hNd, abs_pow, abs_neg, abs_one, one_pow]
    have hNm : ∀ x : Vec n, (0 : Vec n) + Nmat.mulVec x = -x := fun x => by
      funext i
      simp only [Nmat, zero_add, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_one_mul]
    have hcv := (affine_cv Nmat hNd0 0 F).1
    rw [hcv]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [hNa, one_mul, hNm x]
  have hm0 : ∀ k, m k = 0 := fun k => by
    funext i
    simp only [Pi.zero_apply]
    have h1 : m k i = ∫ x : Vec n, x i * tn f k x := hm k i
    have h2 : (∫ x : Vec n, (-x) i * tn f k (-x)) = ∫ x : Vec n, x i * tn f k x :=
      hint_neg (fun x => x i * tn f k x)
    have h3 : (∫ x : Vec n, (-x) i * tn f k (-x)) = -(∫ x : Vec n, x i * tn f k x) := by
      rw [← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [Pi.neg_apply, htn_even k x])
    linarith
  choose A hAA hArow hAb using fun k => whiten_root e0 (hSpd k)
  have hdet : ∀ k, (A k).det ≠ 0 := fun k => (hW k (A k) (hAA k)).1
  let g : ℕ → Vec n → ℝ := fun k y => |(A k).det| * tn f k ((A k).mulVec y)
  have hg_eq : ∀ k, g k = fun y => |(A k).det| * tn f k (m k + (A k).mulVec y) := fun k => by
    funext y; simp only [g, hm0 k, zero_add]
  have hg_iso : ∀ k, IsotropicLogConcave (g k) := fun k => by
    rw [hg_eq k]; exact (hW k (A k) (hAA k)).2
  have hg_even : ∀ k y, g k (-y) = g k y := fun k y => by
    simp only [g, Matrix.mulVec_neg, htn_even k]
  let dk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let V0 : ℕ → Vec n → ℝ := fun k => gV (dk k) (g k)
  let p0 : ℕ → Vec n → ℝ := fun k y => Real.exp (-V0 k y)
  have hp0_eq : ∀ k, p0 k = gH (dk k) (g k) := fun k =>
    funext fun y => exp_gV (dk_pos k) (hg_iso k).toLogConcaveDensity y
  have hV0_prop : ∀ k, (∃ α β : ℝ, SmoothStrongPotential (V0 k) α β) ∧
      EvenIsotropicLogConcave (p0 k) := by
    intro k
    obtain ⟨C, hC, hq⟩ := inv_quad (hdet k)
    have hslc : StrongLC (dk k / C) (g k) := by
      rw [hg_eq k]
      exact slc_const (abs_pos.2 (hdet k)) (fun _ => tn_nonneg hlc k _)
        (slc_affine (dk_pos k) hC (tn_nonneg hlc k) (tn_slc hlc k) (A k) (m k) hq)
    have hpot := gauss_potential (div_pos (dk_pos k) hC) (dk_pos k)
      (hg_iso k).toLogConcaveDensity hslc
    have hmass := gH_mass (dk_pos k) (hg_iso k).toLogConcaveDensity
    have hmom := gH_moments (dk_pos k) (hg_iso k)
    have hstr := gH_strongLC (div_pos (dk_pos k) hC) (dk_pos k)
      (hg_iso k).toLogConcaveDensity hslc
    have hev : ∀ y, p0 k (-y) = p0 k y := fun y => by
      rw [hp0_eq k]
      unfold gH
      congr 1
      rw [← hint_neg (fun x : Vec n => g k x *
        Real.exp (-eucSqNorm (Real.sqrt (1 + dk k) • (-y) - x) / (2 * dk k)))]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [hg_even k x]
      have hvec : Real.sqrt (1 + dk k) • (-y) - (-x) = -(Real.sqrt (1 + dk k) • y - x) := by
        simp [smul_neg, sub_eq_add_neg]; abel
      rw [hvec, eucSqNorm_neg]
    have hlogc : ∀ x y : Vec n, ∀ t : ℝ, 0 < t → t < 1 →
        p0 k x ^ (1 - t) * p0 k y ^ t ≤ p0 k ((1 - t) • x + t • y) := by
      intro x y t ht0 ht1
      rw [hp0_eq k]
      have h1 := hstr x y t ht0 ht1
      have hge : 1 ≤ Real.exp (1 / ((k : ℝ) + 1) / C * Real.sqrt (1 + 1 / ((k : ℝ) + 1)) ^ 2 /
          (1 + 1 / ((k : ℝ) + 1) / C * (1 / ((k : ℝ) + 1))) / 2 * (t * (1 - t)) * eucSqNorm (x - y)) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg ht0.le (by linarith))) (eucSqNorm_nonneg _))
      have hnn : 0 ≤ gH (1 / ((k : ℝ) + 1)) (g k) x ^ (1 - t) *
          gH (1 / ((k : ℝ) + 1)) (g k) y ^ t :=
        mul_nonneg (Real.rpow_nonneg (gH_nonneg (dk_pos k) (hg_iso k).toLogConcaveDensity x) _)
          (Real.rpow_nonneg (gH_nonneg (dk_pos k) (hg_iso k).toLogConcaveDensity y) _)
      dsimp only [dk]
      have h2 := mul_le_mul_of_nonneg_left hge hnn
      rw [mul_one] at h2
      exact h2.trans h1
    exact ⟨⟨_, _, hpot⟩,
      ⟨⟨⟨fun y => by rw [hp0_eq k]; exact gH_nonneg (dk_pos k) (hg_iso k).toLogConcaveDensity y,
        by rw [hp0_eq k]; exact hmass.1, by rw [hp0_eq k]; exact hmass.2, hlogc⟩,
        by rw [hp0_eq k]; exact hmom.1, by rw [hp0_eq k]; exact hmom.2⟩, hev⟩⟩
  -- Convergence of `A k → I` and `det (A k) → 1`
  have hSl : ∀ i j, Tendsto (fun k => S k i j) atTop (𝓝 (kd i j)) := fun i j => by
    have h1 := tn_fix hlc (fun x => x i * x j)
      ((measurable_pi_apply i).mul (measurable_pi_apply j)) (c2 i j)
    rw [hf.cov_eq_id i j] at h1
    exact h1.congr fun k => by rw [hSf k i j, hm0 k]; simp
  have hAl := root_tendsto e0 hSl hAb
  have hdet_lim : Tendsto (fun k => (A k).det) atTop (𝓝 1) := by
    have h1 : Tendsto A atTop (𝓝 (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      simpa [Matrix.one_apply, kd] using hAl i j
    simpa [Function.comp_def, Matrix.det_one] using
      (continuous_id.matrix_det.tendsto (1 : Matrix (Fin n) (Fin n) ℝ)).comp h1
  have hinvl : ∀ i j, Tendsto (fun k => (A k)⁻¹ i j) atTop (𝓝 (kd i j)) := fun i j => by
    have h0 : ∀ i j, (1 : Matrix (Fin n) (Fin n) ℝ) i j = kd i j := fun _ _ => Matrix.one_apply
    have hd1 : (1 : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := by rw [Matrix.det_one]; exact one_ne_zero
    have h1 := inv_tendsto (A := A) hd1 (fun i j => by rw [h0]; exact hAl i j) i j
    rwa [inv_one, h0] at h1
  -- `L¹` convergence `∫ |tn f k - f| → 0`
  have htn_l1 : Tendsto (fun k => ∫ x : Vec n, |tn f k x - f x|) atTop (𝓝 0) := by
    have hZlim : Tendsto (fun k => (∫ w, th f k w)⁻¹) atTop (𝓝 1) := by
      simpa using (tn_mass_lim hlc).inv₀ one_ne_zero
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hZlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
    have hlim' : Tendsto (fun k => ∫ x : Vec n, |tn f (k + K₀) x - f x|) atTop (𝓝 0) := by
      have h := tendsto_integral_of_dominated_convergence (fun x => 3 * f x)
        (fun k => ((tn_density hlc (k + K₀)).integrable.sub hf.integrable).abs.aestronglyMeasurable)
        (hf.integrable.const_mul 3)
        (fun k => ae_of_all _ fun x => by
          have h1 : tn f (k + K₀) x ≤ 2 * f x := by
            unfold tn
            exact (mul_le_mul_of_nonneg_left (th_le hlc (k + K₀) x)
              (inv_nonneg.2 (th_pos hlc (k + K₀)).le)).trans
              (mul_le_mul_of_nonneg_right (hK₀ (k + K₀) (by omega)).le (hf.nonneg x))
          have h2 : 0 ≤ tn f (k + K₀) x := tn_nonneg hlc (k + K₀) x
          have h3 : 0 ≤ f x := hf.nonneg x
          have habs : |tn f (k + K₀) x - f x| ≤ 3 * f x := abs_le.2 ⟨by linarith, by linarith⟩
          simpa [Real.norm_of_nonneg (abs_nonneg _)] using habs)
        (ae_of_all _ fun x => by
          have h1 : Tendsto (fun k => tn f (k + K₀) x) atTop (𝓝 (f x)) := by
            have h := (hZlim.mul (th_lim f x)).comp (tendsto_add_atTop_nat K₀)
            simpa [Function.comp_def, tn] using h
          simpa using (h1.sub (tendsto_const_nhds (x := f x))).abs)
      rwa [integral_zero] at h
    exact (tendsto_add_atTop_iff_nat K₀).1 hlim'
  -- `L¹` convergence `∫ |g k - f| → 0`
  have hg_l1 : Tendsto (fun k => ∫ y : Vec n, |g k y - f y|) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨φ, hφk, hφerr, hφc, hφi⟩ :=
      hf.integrable.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 6 by linarith)
    have hφerr' : (∫ x : Vec n, |f x - φ x|) ≤ ε / 6 := by
      simpa [Real.norm_eq_abs] using hφerr
    obtain ⟨Mφ, hMφ⟩ := hφc.bounded_above_of_compact_support hφk
    obtain ⟨Rφ, hRφ⟩ := hφk.isCompact.isBounded.subset_closedBall (0 : Vec n)
    let R1 := max Rφ 1
    have hsupp_φ : ∀ z : Vec n, R1 < ‖z‖ → φ z = 0 := fun z hz => by
      by_contra hne
      have hcb : ‖z‖ ≤ Rφ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          hRφ (subset_tsupport φ (Function.mem_support.2 hne))
      linarith [le_max_left Rφ 1]
    have hAinv_bd : ∀ᶠ k in atTop, ∀ i j : Fin n, |(A k)⁻¹ i j| ≤ 2 := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      have hkd_lt : |kd i j| < 2 := by unfold kd; split_ifs <;> norm_num
      exact (((hinvl i j).abs).eventually (gt_mem_nhds hkd_lt)).mono fun _ h => le_of_lt h
    have hdet_bd : ∀ᶠ k in atTop, |(A k).det| ≤ 2 :=
      ((hdet_lim.abs).eventually (gt_mem_nhds (by norm_num : |(1 : ℝ)| < 2))).mono fun _ h => le_of_lt h
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hAinv_bd.and hdet_bd)
    have hφ_aff : Tendsto (fun k => ∫ y : Vec n, |(|(A k).det| * φ ((A k).mulVec y)) - φ y|) atTop (𝓝 0) := by
      let S_ball : Set (Vec n) := Metric.closedBall (0 : Vec n) (2 * (n : ℝ) * R1 + R1)
      have hS_meas : MeasurableSet S_ball := Metric.isClosed_closedBall.measurableSet
      have hS_fin : volume S_ball < ⊤ := MeasureTheory.measure_closedBall_lt_top
      have hdom_i : Integrable (S_ball.indicator (fun _ : Vec n => 3 * Mφ)) :=
        (integrableOn_const (hs := hS_fin.ne)).integrable_indicator hS_meas
      have hlim' : Tendsto (fun k => ∫ y : Vec n,
          |(|(A (k + K₁)).det| * φ ((A (k + K₁)).mulVec y)) - φ y|) atTop (𝓝 0) := by
        have h := tendsto_integral_of_dominated_convergence
          (S_ball.indicator (fun _ : Vec n => 3 * Mφ))
          (fun k => by
            have hcA : Continuous (fun y : Vec n => (A (k + K₁)).mulVec y) :=
              continuous_pi fun i => by
                change Continuous (fun y : Vec n => ∑ j : Fin n, A (k + K₁) i j * y j)
                fun_prop
            exact (show Continuous (fun y : Vec n =>
              |(|(A (k + K₁)).det| * φ ((A (k + K₁)).mulVec y)) - φ y|) by fun_prop).aestronglyMeasurable)
          hdom_i
          (fun k => ae_of_all _ fun y => by
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            have hk := hK₁ (k + K₁) (by omega)
            by_cases hy : y ∈ S_ball
            · rw [Set.indicator_of_mem hy]
              have h1 : |φ ((A (k + K₁)).mulVec y)| ≤ Mφ := by
                simpa [Real.norm_eq_abs] using hMφ _
              have h2 : |φ y| ≤ Mφ := by simpa [Real.norm_eq_abs] using hMφ _
              have hMφ0 : 0 ≤ Mφ := le_trans (norm_nonneg _) (hMφ 0)
              have h3 : |(|(A (k + K₁)).det| * φ ((A (k + K₁)).mulVec y)) - φ y| ≤
                  |(A (k + K₁)).det| * |φ ((A (k + K₁)).mulVec y)| + |φ y| := by
                calc |(|(A (k + K₁)).det| * φ ((A (k + K₁)).mulVec y)) - φ y|
                    ≤ |(|(A (k + K₁)).det| * φ ((A (k + K₁)).mulVec y))| + |φ y| := abs_sub _ _
                  _ = |(A (k + K₁)).det| * |φ ((A (k + K₁)).mulVec y)| + |φ y| := by rw [abs_mul, abs_abs]
              calc |(|(A (k + K₁)).det| * φ ((A (k + K₁)).mulVec y)) - φ y|
                  ≤ |(A (k + K₁)).det| * |φ ((A (k + K₁)).mulVec y)| + |φ y| := h3
                _ ≤ 2 * Mφ + Mφ := add_le_add (mul_le_mul hk.2 h1 (abs_nonneg _) (by norm_num)) h2
                _ = 3 * Mφ := by ring
            · rw [Set.indicator_of_notMem hy]
              have hy_gt : 2 * (n : ℝ) * R1 + R1 < ‖y‖ := by
                simpa [S_ball, Metric.mem_closedBall, dist_zero_right] using hy
              have hφy0 : φ y = 0 := hsupp_φ y (by
                have hR1 : 0 < R1 := lt_of_lt_of_le one_pos (le_max_right Rφ 1)
                have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                nlinarith)
              have hAy_gt : R1 < ‖(A (k + K₁)).mulVec y‖ := by
                have hy_eq : (A (k + K₁))⁻¹.mulVec ((A (k + K₁)).mulVec y) = y := by
                  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet _)),
                    Matrix.one_mulVec]
                have hle : ‖y‖ ≤ 2 * (n : ℝ) * ‖(A (k + K₁)).mulVec y‖ := by
                  conv_lhs => rw [← hy_eq]
                  rw [pi_norm_le_iff_of_nonneg (by positivity)]
                  intro i
                  change |∑ j : Fin n, (A (k + K₁))⁻¹ i j * (A (k + K₁)).mulVec y j| ≤ _
                  calc |∑ j : Fin n, (A (k + K₁))⁻¹ i j * (A (k + K₁)).mulVec y j|
                      ≤ ∑ j : Fin n, |(A (k + K₁))⁻¹ i j| * |(A (k + K₁)).mulVec y j| :=
                        (Finset.abs_sum_le_sum_abs _ _).trans
                          (Finset.sum_le_sum fun j _ => by rw [abs_mul])
                    _ ≤ ∑ _j : Fin n, 2 * ‖(A (k + K₁)).mulVec y‖ := Finset.sum_le_sum fun j _ =>
                        mul_le_mul (hk.1 i j)
                          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ((A (k + K₁)).mulVec y) j)
                          (abs_nonneg _) (by norm_num)
                    _ = 2 * (n : ℝ) * ‖(A (k + K₁)).mulVec y‖ := by
                        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
                have hR1 : 0 < R1 := lt_of_lt_of_le one_pos (le_max_right Rφ 1)
                have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
                nlinarith
              rw [hφy0, hsupp_φ _ hAy_gt, mul_zero, sub_zero, abs_zero])
          (ae_of_all _ fun y => by
            have hAy : Tendsto (fun k => (A (k + K₁)).mulVec y) atTop (𝓝 y) := by
              refine tendsto_pi_nhds.2 fun i => ?_
              change Tendsto (fun k => ∑ j : Fin n, A (k + K₁) i j * y j) atTop (𝓝 (y i))
              have h1 : Tendsto (fun k => ∑ j : Fin n, A (k + K₁) i j * y j) atTop
                  (𝓝 (∑ j : Fin n, kd i j * y j)) :=
                tendsto_finsetSum _ fun j _ =>
                  ((hAl i j).comp (tendsto_add_atTop_nat K₁)).mul tendsto_const_nhds
              have h2 : (∑ j : Fin n, kd i j * y j) = y i := by
                rw [← kd_sum y i]
                exact Finset.sum_congr rfl fun j _ => by rw [kd_symm i j]; ring
              rwa [h2] at h1
            have h1 := ((hdet_lim.abs).comp (tendsto_add_atTop_nat K₁)).mul ((hφc.tendsto y).comp hAy)
            simpa [Function.comp_def] using (h1.sub (tendsto_const_nhds (x := φ y))).abs)
        rwa [integral_zero] at h
      exact (tendsto_add_atTop_iff_nat K₁).1 hlim'
    filter_upwards [htn_l1.eventually (gt_mem_nhds (show 0 < ε / 6 by linarith)),
      hφ_aff.eventually (gt_mem_nhds (show 0 < ε / 6 by linarith))] with k hk1 hk2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    have htri : ∀ y : Vec n, |g k y - f y| ≤
        |(A k).det| * |tn f k ((A k).mulVec y) - f ((A k).mulVec y)| +
        |(A k).det| * |f ((A k).mulVec y) - φ ((A k).mulVec y)| +
        |(|(A k).det| * φ ((A k).mulVec y)) - φ y| + |φ y - f y| := fun y => by
      have h1 : g k y - f y =
          |(A k).det| * (tn f k ((A k).mulVec y) - f ((A k).mulVec y)) +
          |(A k).det| * (f ((A k).mulVec y) - φ ((A k).mulVec y)) +
          (|(A k).det| * φ ((A k).mulVec y) - φ y) + (φ y - f y) := by
        dsimp only [g]; ring
      rw [h1]
      have a1 := abs_add_le (|(A k).det| * (tn f k ((A k).mulVec y) - f ((A k).mulVec y)) +
        |(A k).det| * (f ((A k).mulVec y) - φ ((A k).mulVec y)) +
        (|(A k).det| * φ ((A k).mulVec y) - φ y)) (φ y - f y)
      have a2 := abs_add_le (|(A k).det| * (tn f k ((A k).mulVec y) - f ((A k).mulVec y)) +
        |(A k).det| * (f ((A k).mulVec y) - φ ((A k).mulVec y)))
        (|(A k).det| * φ ((A k).mulVec y) - φ y)
      have a3 := abs_add_le (|(A k).det| * (tn f k ((A k).mulVec y) - f ((A k).mulVec y)))
        (|(A k).det| * (f ((A k).mulVec y) - φ ((A k).mulVec y)))
      rw [abs_mul, abs_abs, abs_mul, abs_abs] at a3
      linarith
    have hi1 : Integrable (fun y : Vec n => |(A k).det| * |tn f k ((A k).mulVec y) - f ((A k).mulVec y)|) := by
      have hcv := (affine_cv (A k) (hdet k) 0 (fun x => |tn f k x - f x|)).2.1
        ((tn_density hlc k).integrable.sub hf.integrable).abs
      simpa using hcv
    have hi2 : Integrable (fun y : Vec n => |(A k).det| * |f ((A k).mulVec y) - φ ((A k).mulVec y)|) := by
      have hcv := (affine_cv (A k) (hdet k) 0 (fun x => |f x - φ x|)).2.1
        (hf.integrable.sub hφi).abs
      simpa using hcv
    have hi3 : Integrable (fun y : Vec n => |(|(A k).det| * φ ((A k).mulVec y)) - φ y|) := by
      have hcv := (affine_cv (A k) (hdet k) 0 φ).2.1 hφi
      exact ((by simpa using hcv : Integrable (fun y : Vec n => |(A k).det| * φ ((A k).mulVec y))).sub hφi).abs
    have hi4 : Integrable (fun y : Vec n => |φ y - f y|) := (hφi.sub hf.integrable).abs
    have hle := integral_mono ((hg_iso k).integrable.sub hf.integrable).abs
      (((hi1.add hi2).add hi3).add hi4) htri
    have hsum_int : (∫ y : Vec n,
        (|(A k).det| * |tn f k ((A k).mulVec y) - f ((A k).mulVec y)| +
         |(A k).det| * |f ((A k).mulVec y) - φ ((A k).mulVec y)| +
         |(|(A k).det| * φ ((A k).mulVec y)) - φ y| + |φ y - f y|)) =
        (∫ y : Vec n, |(A k).det| * |tn f k ((A k).mulVec y) - f ((A k).mulVec y)|) +
        (∫ y : Vec n, |(A k).det| * |f ((A k).mulVec y) - φ ((A k).mulVec y)|) +
        (∫ y : Vec n, |(|(A k).det| * φ ((A k).mulVec y)) - φ y|) +
        (∫ y : Vec n, |φ y - f y|) := by
      have ha1 := integral_add (hi1.add hi2 |>.add hi3) hi4
      have ha2 := integral_add (hi1.add hi2) hi3
      have ha3 := integral_add hi1 hi2
      dsimp only [Pi.add_apply] at ha1 ha2 ha3
      rw [ha1, ha2, ha3]
    have hle' : (∫ y : Vec n, |g k y - f y|) ≤
        (∫ y : Vec n, |(A k).det| * |tn f k ((A k).mulVec y) - f ((A k).mulVec y)|) +
        (∫ y : Vec n, |(A k).det| * |f ((A k).mulVec y) - φ ((A k).mulVec y)|) +
        (∫ y : Vec n, |(|(A k).det| * φ ((A k).mulVec y)) - φ y|) +
        (∫ y : Vec n, |φ y - f y|) := hle.trans hsum_int.le
    have he1 : (∫ y : Vec n, |(A k).det| * |tn f k ((A k).mulVec y) - f ((A k).mulVec y)|) =
        ∫ x : Vec n, |tn f k x - f x| := by
      simpa using (affine_cv (A k) (hdet k) 0 (fun x => |tn f k x - f x|)).1.symm
    have he2 : (∫ y : Vec n, |(A k).det| * |f ((A k).mulVec y) - φ ((A k).mulVec y)|) =
        ∫ x : Vec n, |f x - φ x| := by
      simpa using (affine_cv (A k) (hdet k) 0 (fun x => |f x - φ x|)).1.symm
    have he4 : (∫ y : Vec n, |φ y - f y|) = ∫ x : Vec n, |f x - φ x| :=
      integral_congr_ae (ae_of_all _ fun y => abs_sub_comm _ _)
    linarith
  -- Combine `hg_l1`, `gH_l1_contraction`, and `gH_cc_l1_tendsto` to get `∫ |p0 k - f| → 0`
  have hp0_l1 : Tendsto (fun k => ∫ y : Vec n, |p0 k y - f y|) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨φ, hφk, hφerr, hφc, hφi⟩ :=
      hf.integrable.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 6 by linarith)
    have hφerr' : (∫ x : Vec n, |f x - φ x|) ≤ ε / 6 := by
      simpa [Real.norm_eq_abs] using hφerr
    filter_upwards [hg_l1.eventually (gt_mem_nhds (show 0 < ε / 6 by linarith)),
      (gH_cc_l1_tendsto hn hφc hφk).eventually (gt_mem_nhds (show 0 < ε / 6 by linarith))] with k hk1 hk2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    have hφ_gH_cont : Continuous (gH (dk k) φ) := by
      have heq : gH (dk k) φ = fun y => Real.sqrt (1 + dk k) ^ n *
          ∫ u : Vec n, φ (Real.sqrt (1 + dk k) • y - Real.sqrt (dk k) • u) ∂(gam n) :=
        funext fun y => gH_cc_eq_gam (dk_pos k) hφc hφk y
      obtain ⟨Mφ, hMφ⟩ := hφc.bounded_above_of_compact_support hφk
      haveI := gam_prob n
      rw [heq]
      refine continuous_const.mul (MeasureTheory.continuous_of_dominated
        (fun y => (show Continuous (fun u : Vec n =>
          φ (Real.sqrt (1 + dk k) • y - Real.sqrt (dk k) • u)) by fun_prop).aestronglyMeasurable)
        (fun y => ae_of_all _ fun u => hMφ _) (integrable_const Mφ) (ae_of_all _ fun u => ?_))
      change Continuous (fun y : Vec n => φ (Real.sqrt (1 + dk k) • y - Real.sqrt (dk k) • u))
      fun_prop
    have hc1 := gH_l1_contraction (dk_pos k) (hg_iso k).integrable hf.integrable
      ((gH_continuous (dk_pos k) (hg_iso k).toLogConcaveDensity).sub
        (gH_continuous (dk_pos k) hlc)).aestronglyMeasurable
    have hc2 := gH_l1_contraction (dk_pos k) hf.integrable hφi
      ((gH_continuous (dk_pos k) hlc).sub hφ_gH_cont).aestronglyMeasurable
    have hi3 : Integrable (fun y : Vec n => |gH (dk k) φ y - φ y|) := by
      have h1 : Integrable (gH (dk k) φ) := by
        have hsub : Integrable (fun y => gH (dk k) f y - gH (dk k) φ y) :=
          hc2.1.mono' ((gH_continuous (dk_pos k) hlc).sub hφ_gH_cont).aestronglyMeasurable
            (ae_of_all _ fun y => by dsimp only [dk]; rw [Real.norm_eq_abs])
        have heq : gH (dk k) φ = fun y => gH (dk k) f y - (gH (dk k) f y - gH (dk k) φ y) :=
          funext fun _ => by ring
        rw [heq]; exact (gH_mass (dk_pos k) hlc).1.sub hsub
      exact (h1.sub hφi).abs
    have hi4 : Integrable (fun y : Vec n => |φ y - f y|) := (hφi.sub hf.integrable).abs
    have htri : ∀ y : Vec n, |p0 k y - f y| ≤
        |gH (dk k) (g k) y - gH (dk k) f y| + |gH (dk k) f y - gH (dk k) φ y| +
        |gH (dk k) φ y - φ y| + |φ y - f y| := fun y => by
      rw [hp0_eq k]
      have h1 : gH (dk k) (g k) y - f y =
          (gH (dk k) (g k) y - gH (dk k) f y) + (gH (dk k) f y - gH (dk k) φ y) +
          (gH (dk k) φ y - φ y) + (φ y - f y) := by ring
      rw [h1]
      linarith [abs_add_le ((gH (dk k) (g k) y - gH (dk k) f y) +
        (gH (dk k) f y - gH (dk k) φ y) + (gH (dk k) φ y - φ y)) (φ y - f y),
        abs_add_le ((gH (dk k) (g k) y - gH (dk k) f y) + (gH (dk k) f y - gH (dk k) φ y))
          (gH (dk k) φ y - φ y),
        abs_add_le (gH (dk k) (g k) y - gH (dk k) f y) (gH (dk k) f y - gH (dk k) φ y)]
    have hle := integral_mono (((hV0_prop k).2.integrable.sub hf.integrable).abs)
      (((hc1.1.add hc2.1).add hi3).add hi4) htri
    have hsum_int : (∫ y : Vec n,
        (|gH (dk k) (g k) y - gH (dk k) f y| + |gH (dk k) f y - gH (dk k) φ y| +
         |gH (dk k) φ y - φ y| + |φ y - f y|)) =
        (∫ y : Vec n, |gH (dk k) (g k) y - gH (dk k) f y|) +
        (∫ y : Vec n, |gH (dk k) f y - gH (dk k) φ y|) +
        (∫ y : Vec n, |gH (dk k) φ y - φ y|) +
        (∫ y : Vec n, |φ y - f y|) := by
      have ha1 := integral_add ((hc1.1.add hc2.1).add hi3) hi4
      have ha2 := integral_add (hc1.1.add hc2.1) hi3
      have ha3 := integral_add hc1.1 hc2.1
      dsimp only [Pi.add_apply, dk] at ha1 ha2 ha3 ⊢
      rw [ha1, ha2, ha3]
    have hle' : (∫ y : Vec n, |p0 k y - f y|) ≤
        (∫ y : Vec n, |gH (dk k) (g k) y - gH (dk k) f y|) +
        (∫ y : Vec n, |gH (dk k) f y - gH (dk k) φ y|) +
        (∫ y : Vec n, |gH (dk k) φ y - φ y|) +
        (∫ y : Vec n, |φ y - f y|) := hle.trans hsum_int.le
    have he4 : (∫ y : Vec n, |φ y - f y|) = ∫ x : Vec n, |f x - φ x| :=
      integral_congr_ae (ae_of_all _ fun y => abs_sub_comm _ _)
    dsimp only [dk] at hle'
    linarith [hc1.2, hc2.2]
  obtain ⟨sub, -, hae⟩ := exists_subseq_ae_of_l1_tendsto
    (fun k => (hV0_prop k).2.integrable.aestronglyMeasurable)
    hf.integrable.aestronglyMeasurable hp0_l1
    (fun k => ((hV0_prop k).2.integrable.sub hf.integrable).abs)
  exact ⟨fun m => V0 (sub m), fun m => hV0_prop (sub m), hae⟩

end EntropyNearCube.Proofs
