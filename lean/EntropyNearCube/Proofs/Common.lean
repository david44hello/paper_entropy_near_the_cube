-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Defs
public import EntropyNearCube.Witnesses

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace EntropyNearCube

/-! ### Basic Euclidean inner product and norm properties on `Vec n` and `BlockSpace d` -/

theorem eucSqNorm_nonneg {n : ℕ} (x : Vec n) : 0 ≤ eucSqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem eucSqNorm_zero {n : ℕ} : eucSqNorm (0 : Vec n) = 0 := by
  simp [eucSqNorm]

theorem eucSqNorm_neg {n : ℕ} (x : Vec n) : eucSqNorm (-x) = eucSqNorm x := by
  simp [eucSqNorm]

theorem eucSqNorm_sub_comm {n : ℕ} (x y : Vec n) :
    eucSqNorm (x - y) = eucSqNorm (y - x) := by
  simp only [eucSqNorm, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem eucSqNorm_smul {n : ℕ} (c : ℝ) (x : Vec n) :
    eucSqNorm (c • x) = c ^ 2 * eucSqNorm x := by
  simp only [eucSqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem eucSqNorm_add_le {n : ℕ} (x y : Vec n) :
    eucSqNorm (x + y) ≤ 2 * (eucSqNorm x + eucSqNorm y) := by
  simp only [eucSqNorm, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (x i - y i)]

theorem eucSqNorm_sub_le {n : ℕ} (x y : Vec n) :
    eucSqNorm (x - y) ≤ 2 * (eucSqNorm x + eucSqNorm y) := by
  have h := eucSqNorm_add_le x (-y)
  rwa [← sub_eq_add_neg, eucSqNorm_neg] at h

theorem eucInner_comm {n : ℕ} (x y : Vec n) : eucInner x y = eucInner y x := by
  simp only [eucInner]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem eucInner_self {n : ℕ} (x : Vec n) : eucInner x x = eucSqNorm x := by
  simp only [eucInner, eucSqNorm]
  exact Finset.sum_congr rfl fun _ _ => (sq _).symm

theorem eucSqNorm_add {n : ℕ} (x y : Vec n) :
    eucSqNorm (x + y) = eucSqNorm x + 2 * eucInner x y + eucSqNorm y := by
  simp only [eucSqNorm, eucInner, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem eucSqNorm_sub {n : ℕ} (x y : Vec n) :
    eucSqNorm (x - y) = eucSqNorm x - 2 * eucInner x y + eucSqNorm y := by
  simp only [eucSqNorm, eucInner, Pi.sub_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem eucInner_sq_le {n : ℕ} (x y : Vec n) :
    (eucInner x y) ^ 2 ≤ eucSqNorm x * eucSqNorm y := by
  simpa only [eucInner, eucSqNorm] using
    Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := x) (g := y)

theorem eucSqNorm_triangle {n : ℕ} (x y z : Vec n) :
    Real.sqrt (eucSqNorm (x - z)) ≤
      Real.sqrt (eucSqNorm (x - y)) + Real.sqrt (eucSqNorm (y - z)) := by
  have h1 : 0 ≤ eucSqNorm (x - y) := eucSqNorm_nonneg _
  have h2 : 0 ≤ eucSqNorm (y - z) := eucSqNorm_nonneg _
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply Real.sqrt_le_sqrt
  have hsub : x - z = (x - y) + (y - z) := by abel
  rw [hsub, eucSqNorm_add]
  have hcs : eucInner (x - y) (y - z) ≤
      Real.sqrt (eucSqNorm (x - y)) * Real.sqrt (eucSqNorm (y - z)) := by
    rw [← Real.sqrt_mul h1]
    exact Real.le_sqrt_of_sq_le (eucInner_sq_le _ _)
  nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]

theorem blockSqNorm_nonneg {k : ℕ} {d : Fin (k + 1) → ℕ} (x : BlockSpace d) :
    0 ≤ blockSqNorm x :=
  Finset.sum_nonneg fun _ _ => eucSqNorm_nonneg _

theorem blockSqNorm_zero {k : ℕ} {d : Fin (k + 1) → ℕ} :
    blockSqNorm (0 : BlockSpace d) = 0 := by
  simp [blockSqNorm, eucSqNorm]

theorem blockSqNorm_neg {k : ℕ} {d : Fin (k + 1) → ℕ} (x : BlockSpace d) :
    blockSqNorm (-x) = blockSqNorm x := by
  simp [blockSqNorm, eucSqNorm_neg]

theorem blockSqNorm_sub_le {k : ℕ} {d : Fin (k + 1) → ℕ} (x y : BlockSpace d) :
    blockSqNorm (x - y) ≤ 2 * (blockSqNorm x + blockSqNorm y) := by
  simp only [blockSqNorm, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => eucSqNorm_sub_le (x j) (y j)

theorem blockInner_comm {k : ℕ} {d : Fin (k + 1) → ℕ} (x y : BlockSpace d) :
    blockInner x y = blockInner y x := by
  simp only [blockInner]
  exact Finset.sum_congr rfl fun _ _ => eucInner_comm _ _

theorem blockInner_self {k : ℕ} {d : Fin (k + 1) → ℕ} (x : BlockSpace d) :
    blockInner x x = blockSqNorm x := by
  simp only [blockInner, blockSqNorm]
  exact Finset.sum_congr rfl fun _ _ => eucInner_self _

theorem blockSqNorm_add {k : ℕ} {d : Fin (k + 1) → ℕ} (x y : BlockSpace d) :
    blockSqNorm (x + y) = blockSqNorm x + 2 * blockInner x y + blockSqNorm y := by
  simp only [blockSqNorm, blockInner, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => eucSqNorm_add (x j) (y j)

theorem blockSqNorm_sub {k : ℕ} {d : Fin (k + 1) → ℕ} (x y : BlockSpace d) :
    blockSqNorm (x - y) = blockSqNorm x - 2 * blockInner x y + blockSqNorm y := by
  simp only [blockSqNorm, blockInner, Pi.sub_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => eucSqNorm_sub (x j) (y j)

theorem continuous_eucSqNorm {n : ℕ} : Continuous (eucSqNorm (n := n)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

theorem measurable_eucSqNorm {n : ℕ} : Measurable (eucSqNorm (n := n)) :=
  continuous_eucSqNorm.measurable

theorem continuous_blockSqNorm {k : ℕ} {d : Fin (k + 1) → ℕ} :
    Continuous (blockSqNorm (k := k) (d := d)) :=
  continuous_finsetSum _ fun j _ => continuous_eucSqNorm.comp (continuous_apply j)

theorem measurable_blockSqNorm {k : ℕ} {d : Fin (k + 1) → ℕ} :
    Measurable (blockSqNorm (k := k) (d := d)) :=
  continuous_blockSqNorm.measurable

/-! ### Basic `w2SqWith`, `w2Sq`, and `w2SqBlock` properties -/

theorem w2SqWith_nonneg {X : Type*} [MeasurableSpace X] {sqDist : X → X → ℝ}
    (hnn : ∀ x y, 0 ≤ sqDist x y) (P Q : Measure X) :
    0 ≤ w2SqWith sqDist P Q := by
  unfold w2SqWith
  apply Real.sInf_nonneg
  rintro c ⟨π, _, _, _, _, rfl⟩
  exact integral_nonneg fun z => hnn z.1 z.2

theorem w2SqWith_le_of_coupling {X : Type*} [MeasurableSpace X] {sqDist : X → X → ℝ}
    (hnn : ∀ x y, 0 ≤ sqDist x y) {P Q : Measure X}
    (π : Measure (X × X)) [IsProbabilityMeasure π]
    (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = Q)
    (hint : Integrable (fun z : X × X => sqDist z.1 z.2) π) :
    w2SqWith sqDist P Q ≤ ∫ z, sqDist z.1 z.2 ∂π := by
  unfold w2SqWith
  refine csInf_le ⟨0, ?_⟩ ⟨π, inferInstance, h1, h2, hint, rfl⟩
  rintro c ⟨μ, _, _, _, _, rfl⟩
  exact integral_nonneg fun z => hnn z.1 z.2

theorem isProbabilityMeasure_map_of_measurable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → Y}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

theorem w2SqWith_symm {X : Type*} [MeasurableSpace X] {sqDist : X → X → ℝ}
    (hsymm : ∀ x y, sqDist x y = sqDist y x)
    (hmeas : Measurable (Function.uncurry sqDist)) (P Q : Measure X) :
    w2SqWith sqDist P Q = w2SqWith sqDist Q P := by
  have hsub : ∀ {A B : Measure X},
      { c : ℝ | ∃ π : Measure (X × X),
          IsProbabilityMeasure π ∧ π.map Prod.fst = A ∧ π.map Prod.snd = B ∧
          Integrable (fun z : X × X => sqDist z.1 z.2) π ∧
          c = ∫ z, sqDist z.1 z.2 ∂π } ⊆
      { c : ℝ | ∃ π : Measure (X × X),
          IsProbabilityMeasure π ∧ π.map Prod.fst = B ∧ π.map Prod.snd = A ∧
          Integrable (fun z : X × X => sqDist z.1 z.2) π ∧
          c = ∫ z, sqDist z.1 z.2 ∂π } := by
    intro A B c ⟨π, hπ, h1, h2, hint, hc⟩
    have : IsProbabilityMeasure π := hπ
    have hswap : Measurable (Prod.swap : X × X → X × X) := measurable_swap
    refine ⟨π.map Prod.swap, isProbabilityMeasure_map_of_measurable π hswap,
      ?_, ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hswap]; exact h2
    · rw [Measure.map_map measurable_snd hswap]; exact h1
    · refine (integrable_map_measure hmeas.aestronglyMeasurable hswap.aemeasurable).mpr ?_
      have heq : Function.uncurry sqDist ∘ Prod.swap =
          fun z : X × X => sqDist z.1 z.2 := funext fun z => hsymm z.2 z.1
      rwa [heq]
    · rw [hc]
      have hmap := integral_map (μ := π) hswap.aemeasurable hmeas.aestronglyMeasurable
      change (∫ z, sqDist z.1 z.2 ∂π) = ∫ z, Function.uncurry sqDist z ∂(π.map Prod.swap)
      rw [hmap]
      exact integral_congr_ae (ae_of_all _ fun z => hsymm z.1 z.2)
  unfold w2SqWith
  exact congrArg sInf (Set.Subset.antisymm hsub hsub)

theorem w2Sq_nonneg {n : ℕ} (P Q : Measure (Vec n)) : 0 ≤ w2Sq P Q :=
  w2SqWith_nonneg (fun x y => eucSqNorm_nonneg (x - y)) P Q

theorem w2SqBlock_nonneg {k : ℕ} {d : Fin (k + 1) → ℕ} (P Q : Measure (BlockSpace d)) :
    0 ≤ w2SqBlock P Q :=
  w2SqWith_nonneg (fun x y => blockSqNorm_nonneg (x - y)) P Q

theorem w2Sq_self {n : ℕ} (P : Measure (Vec n)) [IsProbabilityMeasure P] :
    w2Sq P P = 0 := by
  apply le_antisymm _ (w2Sq_nonneg P P)
  let π : Measure (Vec n × Vec n) := P.map (fun x => (x, x))
  have hmeas : Measurable (fun x : Vec n => (x, x)) := measurable_id.prodMk measurable_id
  have : IsProbabilityMeasure π := isProbabilityMeasure_map_of_measurable P hmeas
  have h1 : π.map Prod.fst = P := by
    rw [Measure.map_map measurable_fst hmeas]; exact Measure.map_id
  have h2 : π.map Prod.snd = P := by
    rw [Measure.map_map measurable_snd hmeas]; exact Measure.map_id
  have hcost_meas : Measurable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) :=
    measurable_eucSqNorm.comp (measurable_fst.sub measurable_snd)
  have hint : Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) π := by
    refine (integrable_map_measure hcost_meas.aestronglyMeasurable hmeas.aemeasurable).mpr ?_
    simp [Function.comp_def, eucSqNorm]
  calc w2Sq P P
      ≤ ∫ z, eucSqNorm (z.1 - z.2) ∂π :=
        w2SqWith_le_of_coupling (fun x y => eucSqNorm_nonneg _) π h1 h2 hint
    _ = ∫ x, eucSqNorm (x - x) ∂P :=
        integral_map hmeas.aemeasurable hcost_meas.aestronglyMeasurable
    _ = 0 := by simp [eucSqNorm]

/-- Independent coupling upper bound for `w2Sq` between centered finite-second-moment laws:
if `P, Q` have mean 0 and finite second moments, `W_2²(P, Q) ≤ E_P|X|² + E_Q|Y|²`. -/
theorem w2Sq_le_prod_centered {n : ℕ} (P Q : Measure (Vec n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP2 : Integrable (fun x => eucSqNorm x) P)
    (hQ2 : Integrable (fun y => eucSqNorm y) Q)
    (hP0 : ∀ i, (∫ x, x i ∂P) = 0)
    (hQ0 : ∀ i, (∫ y, y i ∂Q) = 0) :
    w2Sq P Q ≤ (∫ x, eucSqNorm x ∂P) + (∫ y, eucSqNorm y ∂Q) := by
  let π := P.prod Q
  have h1 : π.map Prod.fst = P := by simp [π, Measure.map_fst_prod]
  have h2 : π.map Prod.snd = Q := by simp [π, Measure.map_snd_prod]
  have hP2' : Integrable (fun z : Vec n × Vec n => eucSqNorm z.1) π := hP2.comp_fst Q
  have hQ2' : Integrable (fun z : Vec n × Vec n => eucSqNorm z.2) π := hQ2.comp_snd P
  have hint : Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) π := by
    refine Integrable.mono' ((hP2'.add hQ2').const_mul 2) ?_ (ae_of_all _ fun z => ?_)
    · exact (measurable_eucSqNorm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
      exact eucSqNorm_sub_le z.1 z.2
  have hcoordP : ∀ i, Integrable (fun x : Vec n => x i) P := fun i => by
    refine Integrable.mono' (hP2.add (integrable_const (1 : ℝ)))
      (continuous_apply i).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hsq : (x i) ^ 2 ≤ eucSqNorm x :=
      Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    change ‖x i‖ ≤ eucSqNorm x + 1
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (x i), sq_nonneg (|x i| - 1)]
  have hcoordQ : ∀ i, Integrable (fun y : Vec n => y i) Q := fun i => by
    refine Integrable.mono' (hQ2.add (integrable_const (1 : ℝ)))
      (continuous_apply i).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have hsq : (y i) ^ 2 ≤ eucSqNorm y :=
      Finset.single_le_sum (f := fun j => (y j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    change ‖y i‖ ≤ eucSqNorm y + 1
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (y i), sq_nonneg (|y i| - 1)]
  have hcross : Integrable (fun z : Vec n × Vec n => eucInner z.1 z.2) π := by
    unfold eucInner
    exact integrable_finsetSum Finset.univ fun i _ =>
      (hcoordP i).mul_prod (hcoordQ i)
  have hcross_zero : (∫ z, eucInner z.1 z.2 ∂π) = 0 := by
    unfold eucInner
    have hsum : ∀ s : Finset (Fin n),
        (∫ z, ∑ i ∈ s, z.1 i * z.2 i ∂π) = ∑ i ∈ s, ∫ z, z.1 i * z.2 i ∂π := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hi1 : Integrable (fun z : Vec n × Vec n => z.1 a * z.2 a) π :=
          (hcoordP a).mul_prod (hcoordQ a)
        have hi2 : Integrable (fun z : Vec n × Vec n => ∑ i ∈ s, z.1 i * z.2 i) π :=
          integrable_finsetSum s fun i _ => (hcoordP i).mul_prod (hcoordQ i)
        simp_rw [Finset.sum_insert ha]
        rw [integral_add hi1 hi2, ih]
    rw [hsum Finset.univ]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hmul := integral_prod_mul (μ := P) (ν := Q) (fun x : Vec n => x i) (fun y : Vec n => y i)
    rw [show (∫ z, z.1 i * z.2 i ∂π) = ∫ z, (fun x : Vec n => x i) z.1 * (fun y : Vec n => y i) z.2 ∂(P.prod Q) from rfl,
      hmul, hP0 i, hQ0 i, mul_zero]
  calc w2Sq P Q
      ≤ ∫ z, eucSqNorm (z.1 - z.2) ∂π :=
        w2SqWith_le_of_coupling (fun x y => eucSqNorm_nonneg _) π h1 h2 hint
    _ = ∫ z, ((eucSqNorm z.1 - 2 * eucInner z.1 z.2) + eucSqNorm z.2) ∂π := by
        simp_rw [eucSqNorm_sub]
    _ = (∫ z, (eucSqNorm z.1 - 2 * eucInner z.1 z.2) ∂π) + (∫ z, eucSqNorm z.2 ∂π) :=
        integral_add (hP2'.sub (hcross.const_mul 2)) hQ2'
    _ = (∫ z, eucSqNorm z.1 ∂π) - 2 * (∫ z, eucInner z.1 z.2 ∂π) + (∫ z, eucSqNorm z.2 ∂π) := by
        rw [integral_sub hP2' (hcross.const_mul 2), integral_const_mul]
    _ = (∫ x, eucSqNorm x ∂P) + (∫ y, eucSqNorm y ∂Q) := by
        rw [hcross_zero, mul_zero, sub_zero, integral_prod _ hP2', integral_prod _ hQ2']
        simp [integral_const]

/-- Probability measure instance for `lawOfDensity f`. -/
theorem isProbabilityMeasure_lawOfDensity {n : ℕ} {f : Vec n → ℝ}
    (hnn : ∀ x, 0 ≤ f x) (hint : Integrable f volume) (hmass : (∫ x, f x) = 1) :
    IsProbabilityMeasure (lawOfDensity f) := by
  constructor
  rw [lawOfDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), hmass, ENNReal.ofReal_one]

/-- Probability measure instance for `uniformIntervalMeasure`. -/
instance : IsProbabilityMeasure uniformIntervalMeasure := by
  constructor
  rw [uniformIntervalMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_uniformIntervalDensity
    (ae_of_all _ uniformIntervalDensity_nonneg), integral_uniformIntervalDensity, ENNReal.ofReal_one]

/-- Probability measure instance for `uniformCubeMeasure n`. -/
instance (n : ℕ) : IsProbabilityMeasure (uniformCubeMeasure n) := by
  unfold uniformCubeMeasure
  infer_instance

end EntropyNearCube
