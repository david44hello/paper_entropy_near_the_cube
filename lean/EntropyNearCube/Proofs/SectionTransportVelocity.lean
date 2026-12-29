-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Defs
public import EntropyNearCube.Inputs
public import EntropyNearCube.Proofs.Common
public import EntropyNearCube.Proofs.ScalarMarginal
public import EntropyNearCube.Proofs.ProdReplacement
public import EntropyNearCube.External.Brunn.PDEFoundation.FunctionalInequalities.PrekopaLeindler.Induction

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff BigOperators

namespace EntropyNearCube.Proofs

/-- Slice `exp(-V(x, z)) / p(z)`, a conditional density when `p(z)` is the positive integral of the numerator. -/
def sliceDensity {n : ℕ} (V : Vec (n + 1) → ℝ) (p : ℝ → ℝ) (z : ℝ) (x : Vec n) : ℝ :=
  Real.exp (-V (joinVec x (fun _ : Fin 1 => z))) / p z

/-- First integral of the slice, its mean when normalized with finite first moment. -/
def sliceMean {n : ℕ} (V : Vec (n + 1) → ℝ) (p : ℝ → ℝ) (z : ℝ) : Vec n :=
  fun i => ∫ x : Vec n, x i * sliceDensity V p z x

/-- Translate the slice by its first integral. This centers a normalized slice with finite first moment. -/
def centeredSliceDensity {n : ℕ} (V : Vec (n + 1) → ℝ) (p : ℝ → ℝ) (z : ℝ) (x : Vec n) : ℝ :=
  sliceDensity V p z (x + sliceMean V p z)

/-! ### Transport costs under measurable isometries, and coordinate resampling -/

private theorem coupling_push {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) {cX : X → X → ℝ} {cY : Y → Y → ℝ}
    (hc : ∀ x y, cY (e x) (e y) = cX x y) (P Q : Measure X) (π : Measure (X × X))
    (hπ : IsProbabilityMeasure π) (h1 : π.map Prod.fst = P) (h2 : π.map Prod.snd = Q)
    (hi : Integrable (fun z : X × X => cX z.1 z.2) π) :
    ∃ π' : Measure (Y × Y), IsProbabilityMeasure π' ∧ π'.map Prod.fst = P.map e ∧
      π'.map Prod.snd = Q.map e ∧ Integrable (fun z : Y × Y => cY z.1 z.2) π' ∧
      (∫ z, cX z.1 z.2 ∂π) = ∫ z, cY z.1 z.2 ∂π' := by
  let E : X × X ≃ᵐ Y × Y := e.prodCongr e
  refine ⟨π.map E, isProbabilityMeasure_map_of_measurable π E.measurable, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst E.measurable, ← h1,
      Measure.map_map e.measurable measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd E.measurable, ← h2,
      Measure.map_map e.measurable measurable_snd]
    rfl
  · rw [integrable_map_equiv]
    refine hi.congr (ae_of_all _ fun z => ?_)
    exact (hc z.1 z.2).symm
  · rw [integral_map_equiv]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    exact (hc z.1 z.2).symm

theorem w2SqWith_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) {cX : X → X → ℝ} {cY : Y → Y → ℝ}
    (hc : ∀ x y, cY (e x) (e y) = cX x y) (P Q : Measure X) :
    w2SqWith cY (P.map e) (Q.map e) = w2SqWith cX P Q := by
  unfold w2SqWith
  congr 1
  ext c
  constructor
  · rintro ⟨π, hπ, h1, h2, hi, rfl⟩
    obtain ⟨π', a, b, c, d, h⟩ := coupling_push e.symm (cX := cY) (cY := cX)
      (fun x y => by rw [← hc]; simp) _ _ π hπ h1 h2 hi
    refine ⟨π', a, ?_, ?_, d, h⟩
    · rw [b, Measure.map_map e.symm.measurable e.measurable]; simp
    · rw [c, Measure.map_map e.symm.measurable e.measurable]; simp
  · rintro ⟨π, hπ, h1, h2, hi, rfl⟩
    exact coupling_push e hc _ _ π hπ h1 h2 hi

/-- Replace coordinate `ι` by an independent uniform draw. -/
def resample {N : ℕ} (μ : Measure (Vec N)) (ι : Fin N) : Measure (Vec N) :=
  (μ.prod uniformIntervalMeasure).map (fun z => Function.update z.1 ι z.2)

theorem measurable_upd {N : ℕ} (ι : Fin N) :
    Measurable (fun z : Vec N × ℝ => Function.update z.1 ι z.2) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j = ι
  · subst h; simpa using measurable_snd
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_fst

private theorem uniformCube_one :
    uniformCubeMeasure 1 = uniformIntervalMeasure.map (fun t (_ : Fin 1) => t) := by
  have h := (measurePreserving_funUnique uniformIntervalMeasure (Fin 1)).symm.map_eq
  exact h.symm

private theorem measurable_constFin : Measurable (fun (t : ℝ) (_ : Fin 1) => t) :=
  measurable_pi_iff.2 fun _ => measurable_id

theorem measurable_splitLeft {n k : ℕ} :
    Measurable (splitLeft : Vec (n + k) → Vec n) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

private theorem measurable_joinVec {n k : ℕ} :
    Measurable (fun z : Vec n × Vec k => joinVec z.1 z.2) := by
  refine measurable_pi_iff.2 fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have : Measurable fun z : Vec n × Vec k => z.1 i :=
      (measurable_pi_apply i).comp measurable_fst
    simpa [joinVec] using this
  · have : Measurable fun z : Vec n × Vec k => z.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    simpa [joinVec] using this

theorem natAdd_ne_castAdd {n k : ℕ} (i : Fin n) (j : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd n j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem splitTarget_one {m : ℕ} (μ : Measure (Vec (m + 1))) [IsProbabilityMeasure μ] :
    splitTargetLaw (n := m) (k := 1) μ = resample μ (Fin.natAdd m 0) := by
  unfold splitTargetLaw resample
  rw [uniformCube_one, Measure.map_prod_map _ _ measurable_splitLeft measurable_constFin,
    Measure.map_map measurable_joinVec (measurable_splitLeft.prodMap measurable_constFin)]
  congr 1
  funext z j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [joinVec, splitLeft, Function.update_of_ne (natAdd_ne_castAdd i (0 : Fin 1))]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [joinVec]

private theorem resample_map {N : ℕ} {Y : Type*} [MeasurableSpace Y] (μ : Measure (Vec N))
    [IsProbabilityMeasure μ] (ι : Fin N) {T : Vec N → Y} (hT : Measurable T) :
    (resample μ ι).map T =
      (μ.prod uniformIntervalMeasure).map (fun z => T (Function.update z.1 ι z.2)) := by
  unfold resample
  rw [Measure.map_map hT (measurable_upd ι)]
  rfl

/-! ### Block coordinates -/

abbrev blkDim (n k : ℕ) : Fin (k + 1) → ℕ := Fin.cons n (fun _ => 1)

def toBlk (n k : ℕ) (x : Vec (n + k)) : BlockSpace (blkDim n k) :=
  fun j => Fin.cases (motive := fun j => Vec (blkDim n k j)) (splitLeft x)
    (fun i => (fun _ : Fin 1 => x (Fin.natAdd n i))) j

def coord1 (v : Vec 1) : ℝ := v 0

def ofBlk (n k : ℕ) (b : BlockSpace (blkDim n k)) : Vec (n + k) :=
  joinVec (n := n) (b 0) (fun i => coord1 (b i.succ))

def blkEquiv (n k : ℕ) : Vec (n + k) ≃ᵐ BlockSpace (blkDim n k) where
  toFun := toBlk n k
  invFun := ofBlk n k
  left_inv x := by
    funext j
    change joinVec (splitLeft x) (fun i => x (Fin.natAdd n i)) j = x j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [joinVec, splitLeft]
    · simp [joinVec]
  right_inv b := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · funext i
      exact Fin.append_left (α := ℝ) (show Vec n from b 0) (fun i => coord1 (b i.succ)) i
    · funext l
      refine (Fin.append_right (α := ℝ) (show Vec n from b 0)
        (fun i => coord1 (b i.succ)) i).trans ?_
      exact congrArg (show Vec 1 from b i.succ) (Subsingleton.elim (α := Fin 1) _ _)
  measurable_toFun := by
    refine measurable_pi_iff.2 fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · exact measurable_splitLeft
    · exact measurable_pi_iff.2 fun _ => measurable_pi_apply (Fin.natAdd n i)
  measurable_invFun := by
    refine measurable_pi_iff.2 fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have : Measurable fun b : BlockSpace (blkDim n k) => (show Vec n from b 0) i :=
        (measurable_pi_apply (X := fun _ : Fin n => ℝ) i).comp (measurable_pi_apply 0)
      refine Eq.mp (congrArg Measurable (funext fun b => ?_)) this
      exact (Fin.append_left (α := ℝ) (show Vec n from b 0) (fun i => coord1 (b i.succ)) i).symm
    · have : Measurable fun b : BlockSpace (blkDim n k) => coord1 (b i.succ) :=
        (measurable_pi_apply (X := fun _ : Fin 1 => ℝ) 0).comp (measurable_pi_apply i.succ)
      refine Eq.mp (congrArg Measurable (funext fun b => ?_)) this
      exact (Fin.append_right (α := ℝ) (show Vec n from b 0) (fun i => coord1 (b i.succ)) i).symm

theorem blkEquiv_sq (n k : ℕ) (x : Vec (n + k)) :
    blockSqNorm (toBlk n k x) = eucSqNorm x := by
  unfold blockSqNorm
  rw [Fin.sum_univ_succ]
  have h1 : ∀ i : Fin k, eucSqNorm (toBlk n k x i.succ) = x (Fin.natAdd n i) ^ 2 := by
    intro i
    change ∑ _l : Fin 1, x (Fin.natAdd n i) ^ 2 = _
    simp
  have h0 : eucSqNorm (toBlk n k x 0) = ∑ i : Fin n, x (Fin.castAdd k i) ^ 2 := rfl
  simp only [h1, h0]
  exact (Fin.sum_univ_add (fun j => x j ^ 2)).symm

private theorem toBlk_sub (n k : ℕ) (x y : Vec (n + k)) :
    toBlk n k x - toBlk n k y = toBlk n k (x - y) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> rfl

theorem blk_cost (n k : ℕ) (x y : Vec (n + k)) :
    blockSqNorm (blkEquiv n k x - blkEquiv n k y) = eucSqNorm (x - y) := by
  change blockSqNorm (toBlk n k x - toBlk n k y) = _
  rw [toBlk_sub, blkEquiv_sq]

private theorem pi_cons_eq {k : ℕ} {d : Fin (k + 1) → ℕ} (ν : Measure (Vec (d 0)))
    (M : (i : Fin k) → Measure (Vec (d i.succ))) [hν : IsProbabilityMeasure ν]
    [hM : ∀ i, IsProbabilityMeasure (M i)] (ρ : Measure (BlockSpace d))
    (h : ∀ s : (j : Fin (k + 1)) → Set (Vec (d j)), (∀ j, MeasurableSet (s j)) →
      ρ (univ.pi s) = ν (s 0) * ∏ i : Fin k, M i (s i.succ)) :
    Measure.pi (Fin.cons (α := fun j => Measure (Vec (d j))) ν M) = ρ := by
  have hp : ∀ j, IsProbabilityMeasure (Fin.cons (α := fun j => Measure (Vec (d j))) ν M j) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.cons_zero]; infer_instance
    · rw [Fin.cons_succ]; infer_instance
  refine Measure.pi_eq fun s hs => ?_
  rw [h s hs, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private theorem split_rect {n k : ℕ} (μ : Measure (Vec (n + k))) [IsProbabilityMeasure μ]
    (A : Set (Vec n)) (B : Fin k → Set (Vec 1)) (hA : MeasurableSet A)
    (hB : ∀ i, MeasurableSet (B i)) :
    splitTargetLaw μ {x : Vec (n + k) | splitLeft x ∈ A ∧
        ∀ i : Fin k, (fun _ : Fin 1 => x (Fin.natAdd n i)) ∈ B i} =
      μ.map splitLeft A * ∏ i : Fin k, uniformCubeMeasure 1 (B i) := by
  have hset : (fun z : Vec n × Vec k => joinVec z.1 z.2) ⁻¹' {x : Vec (n + k) |
      splitLeft x ∈ A ∧ ∀ i : Fin k, (fun _ : Fin 1 => x (Fin.natAdd n i)) ∈ B i} =
      A ×ˢ (univ.pi fun i : Fin k => (fun (t : ℝ) (_ : Fin 1) => t) ⁻¹' (B i)) := by
    ext z
    have h1 : splitLeft (joinVec z.1 z.2) = z.1 := by
      funext i; simp [splitLeft, joinVec]
    have h2 : ∀ i, joinVec z.1 z.2 (Fin.natAdd n i) = z.2 i := by
      intro i; simp [joinVec]
    change (splitLeft (joinVec z.1 z.2) ∈ A ∧
      ∀ i : Fin k, (fun _ : Fin 1 => joinVec z.1 z.2 (Fin.natAdd n i)) ∈ B i) ↔ _
    rw [h1]
    simp only [h2, mem_prod, mem_univ_pi, mem_preimage]
  have hm : MeasurableSet {x : Vec (n + k) | splitLeft x ∈ A ∧
      ∀ i : Fin k, (fun _ : Fin 1 => x (Fin.natAdd n i)) ∈ B i} := by
    refine (measurable_splitLeft hA).inter (?_ : MeasurableSet
      {x : Vec (n + k) | ∀ i : Fin k, (fun _ : Fin 1 => x (Fin.natAdd n i)) ∈ B i})
    have : {x : Vec (n + k) | ∀ i : Fin k, (fun _ : Fin 1 => x (Fin.natAdd n i)) ∈ B i} =
        ⋂ i : Fin k, (fun x : Vec (n + k) => fun _ : Fin 1 => x (Fin.natAdd n i)) ⁻¹' B i := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_iff.2 fun _ => measurable_pi_apply (Fin.natAdd n i)) (hB i)
  unfold splitTargetLaw
  rw [Measure.map_apply measurable_joinVec hm, hset, Measure.prod_prod]
  congr 1
  rw [uniformCube_one]
  unfold uniformCubeMeasure
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => (Measure.map_apply measurable_constFin (hB i)).symm

theorem target_block {n k : ℕ} (μ : Measure (Vec (n + k))) [IsProbabilityMeasure μ] :
    (splitTargetLaw μ).map (blkEquiv n k) =
      targetProdLaw (μ.map (blkEquiv n k)) (fun _ : Fin k => uniformCubeMeasure 1) := by
  have hb0 : blockMargin (μ.map (blkEquiv n k)) 0 = μ.map (splitLeft : Vec (n + k) → Vec n) := by
    unfold blockMargin
    rw [Measure.map_map (measurable_pi_apply _) (blkEquiv n k).measurable]
    rfl
  have hP : IsProbabilityMeasure (blockMargin (μ.map (blkEquiv n k)) 0) := by
    rw [hb0]
    exact isProbabilityMeasure_map_of_measurable μ measurable_splitLeft
  symm
  refine pi_cons_eq (d := blkDim n k) (blockMargin (μ.map (blkEquiv n k)) 0)
    (fun _ : Fin k => uniformCubeMeasure 1)
    (hν := hP)
    (hM := fun _ => (inferInstance : IsProbabilityMeasure (uniformCubeMeasure 1))) _ ?_
  intro s hs
  rw [Measure.map_apply (blkEquiv n k).measurable (MeasurableSet.univ_pi hs), hb0]
  refine Eq.trans ?_ (split_rect μ (s 0) (fun i => s i.succ) (hs 0) (fun i => hs i.succ))
  congr 1
  ext x
  refine mem_univ_pi.trans ?_
  rw [Fin.forall_fin_succ]
  rfl

private theorem measurable_updBlk {k : ℕ} {d : Fin (k + 1) → ℕ} (i : Fin (k + 1)) :
    Measurable (fun z : BlockSpace d × Vec (d i) =>
      (Function.update z.1 i z.2 : BlockSpace d)) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j = i
  · subst h
    simpa only [Function.update_self] using
      (measurable_snd : Measurable (Prod.snd : BlockSpace d × Vec (d j) → _))
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_fst

private theorem upd_same {k : ℕ} {d : Fin (k + 1) → ℕ} (b : BlockSpace d) (i : Fin (k + 1))
    (v : Vec (d i)) : Function.update b i v i = v := Function.update_self _ _ _

private theorem upd_ne {k : ℕ} {d : Fin (k + 1) → ℕ} (b : BlockSpace d) (i j : Fin (k + 1))
    (v : Vec (d i)) (h : j ≠ i) : Function.update b i v j = b j := Function.update_of_ne h _ _

theorem replace_block {n k : ℕ} (μ : Measure (Vec (n + k))) [IsProbabilityMeasure μ]
    (i : Fin k) :
    replaceBlockLaw (μ.map (blkEquiv n k)) (fun _ : Fin k => uniformCubeMeasure 1) i =
      (resample μ (Fin.natAdd n i)).map (blkEquiv n k) := by
  rw [resample_map μ _ (blkEquiv n k).measurable]
  have hu : ((μ.map (blkEquiv n k)).prod (uniformCubeMeasure 1)) =
      (μ.prod uniformIntervalMeasure).map
        (Prod.map (blkEquiv n k) (fun (t : ℝ) (_ : Fin 1) => t)) := by
    rw [uniformCube_one, Measure.map_prod_map _ _ (blkEquiv n k).measurable measurable_constFin]
  refine (congrArg (Measure.map (fun z : BlockSpace (blkDim n k) × Vec (blkDim n k i.succ) =>
      (Function.update z.1 i.succ z.2 : BlockSpace (blkDim n k)))) hu).trans ?_
  refine (Measure.map_map (measurable_updBlk (d := blkDim n k) i.succ)
    ((blkEquiv n k).measurable.prodMap measurable_constFin)).trans ?_
  congr 1
  funext z j
  refine Fin.cases ?_ (fun l => ?_) j
  · refine (upd_ne (d := blkDim n k) _ _ _ _ (Fin.succ_ne_zero i).symm).trans ?_
    funext a
    exact (Function.update_of_ne (natAdd_ne_castAdd (n := n) a i) z.2 z.1).symm
  · by_cases h : l = i
    · subst h
      refine (upd_same (d := blkDim n k) _ _ _).trans ?_
      funext a
      exact (Function.update_self (Fin.natAdd n l) z.2 z.1).symm
    · refine (upd_ne (d := blkDim n k) _ _ _ _ (fun h' => h (Fin.succ_injective _ h'))).trans ?_
      funext a
      exact (Function.update_of_ne (fun h' => h ((Fin.natAdd_inj n).1 h')) z.2 z.1).symm

/-! ### Permuting coordinates -/

private theorem comp_eq_piCongr {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') :
    (fun x : ι' → ℝ => fun i => x (e i)) =
      MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm := by
  funext x i
  have h := Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) e.symm x (e i)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

private theorem mp_comp {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') :
    MeasurePreserving (fun x : ι' → ℝ => fun i => x (e i)) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e.symm
  convert h using 1
  exact comp_eq_piCongr e

private theorem mp_comp_emb {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') :
    MeasurableEmbedding (fun x : ι' → ℝ => fun i => x (e i)) := by
  rw [comp_eq_piCongr e]
  exact MeasurableEquiv.measurableEmbedding _

def permE {N : ℕ} (σ : Equiv.Perm (Fin N)) : Vec N ≃ᵐ Vec N where
  toFun x := fun i => x (σ i)
  invFun x := fun i => x (σ.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  measurable_toFun := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.2 fun _ => measurable_pi_apply _

private theorem permE_mp {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (permE σ) volume volume := mp_comp σ

private theorem permE_cost {N : ℕ} (σ : Equiv.Perm (Fin N)) (x y : Vec N) :
    eucSqNorm (permE σ x - permE σ y) = eucSqNorm (x - y) :=
  Equiv.sum_comp σ (fun i => ((x - y) i) ^ 2)

private theorem law_perm {N : ℕ} (f : Vec N → ℝ) (σ : Equiv.Perm (Fin N)) :
    (lawOfDensity f).map (permE σ) = lawOfDensity (fun x => f ((permE σ).symm x)) := by
  ext s hs
  unfold lawOfDensity
  rw [Measure.map_apply (permE σ).measurable hs, withDensity_apply _ hs,
    withDensity_apply _ ((permE σ).measurable hs)]
  refine Eq.trans ?_ ((permE_mp σ).setLIntegral_comp_preimage_emb (permE σ).measurableEmbedding
    (fun x => ENNReal.ofReal (f ((permE σ).symm x))) s)
  simp

private theorem iso_perm {N : ℕ} {f : Vec N → ℝ} (hf : IsotropicLogConcave f)
    (σ : Equiv.Perm (Fin N)) : IsotropicLogConcave (fun x => f ((permE σ).symm x)) := by
  have hint : ∀ g : Vec N → ℝ, (∫ x, g (permE σ x)) = ∫ x, g x := fun g =>
    (permE_mp σ).integral_comp (permE σ).measurableEmbedding g
  refine ⟨⟨fun x => hf.nonneg _, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← (permE_mp σ).integrable_comp_emb (permE σ).measurableEmbedding]
    refine hf.integrable.congr (ae_of_all _ fun x => ?_)
    simp
  · rw [← hint]; simpa using hf.mass
  · intro x y t h0 h1
    exact hf.logConcave _ _ t h0 h1
  · intro i
    rw [← hint]
    simp only [MeasurableEquiv.symm_apply_apply]
    exact hf.mean_zero (σ i)
  · intro i j
    rw [← hint]
    simp only [MeasurableEquiv.symm_apply_apply]
    exact (hf.cov_eq_id (σ i) (σ j)).trans (by simp)

private theorem marginal_swap {N : ℕ} (f : Vec N → ℝ) (a b : Fin N) (t : ℝ) :
    marginalDensity (fun x => f ((permE (Equiv.swap a b)).symm x)) b t =
      marginalDensity f a t := by
  unfold marginalDensity
  let e : {j : Fin N // j ≠ b} ≃ {j : Fin N // j ≠ a} :=
    (Equiv.swap a b).subtypeEquiv (fun j => by
      rw [not_iff_not]
      constructor
      · rintro rfl; simp
      · intro h
        have := congrArg (Equiv.swap a b) h
        simpa using this)
  rw [← (mp_comp e).integral_comp
    (mp_comp_emb e)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change f _ = f _
  congr 1
  funext j
  change insertCoord b t (fun i => y (e i)) ((Equiv.swap a b).symm j) = insertCoord a t y j
  unfold insertCoord
  by_cases h : j = a
  · subst h; simp
  · have h' : (Equiv.swap a b).symm j ≠ b := by
      intro h2
      apply h
      have := congrArg (Equiv.swap a b) h2
      simpa using this
    rw [dite_eq_right h, dite_eq_right h']
    refine congrArg y (Subtype.ext ?_)
    simp [e]

theorem law_prob {N : ℕ} {f : Vec N → ℝ} (hf : LogConcaveDensity f) :
    IsProbabilityMeasure (lawOfDensity f) :=
  isProbabilityMeasure_lawOfDensity hf.nonneg hf.integrable hf.mass

theorem integrable_coord_sq {N : ℕ} {f : Vec N → ℝ} (hf : IsotropicLogConcave f)
    (i : Fin N) : Integrable (fun x => (x i) ^ 2 * f x) := by
  by_contra h
  have h1 := hf.cov_eq_id i i
  have h2 : (∫ x, x i * x i * f x) = 0 := by
    apply integral_undef
    simpa [pow_two] using h
  simp [h2] at h1

theorem integrable_sq_law {N : ℕ} {f : Vec N → ℝ} (hf : IsotropicLogConcave f) :
    Integrable (fun x => eucSqNorm x) (lawOfDensity f) := by
  unfold lawOfDensity
  rw [integrable_withDensity_iff_integrable_smul₀'
    hf.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have : Integrable (fun x : Vec N => ∑ i, (x i) ^ 2 * f x) :=
    integrable_finsetSum _ fun i _ => integrable_coord_sq hf i
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hf.nonneg x), eucSqNorm,
    Finset.mul_sum, mul_comm]

theorem integrable_sq_cube : Integrable (fun y => eucSqNorm y) (uniformCubeMeasure 1) := by
  have h : Integrable (fun t : ℝ => t ^ 2) uniformIntervalMeasure := by
    unfold uniformIntervalMeasure
    rw [integrable_withDensity_iff_integrable_smul₀'
      integrable_uniformIntervalDensity.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    by_contra h
    have h1 := uniformIntervalDensity_moments.2.1
    rw [integral_undef] at h1
    · norm_num at h1
    · intro h2
      apply h
      refine h2.congr (ae_of_all _ fun t => ?_)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (uniformIntervalDensity_nonneg t), mul_comm]
  rw [uniformCube_one, integrable_map_measure
    measurable_eucSqNorm.aestronglyMeasurable measurable_constFin.aemeasurable]
  simpa [Function.comp_def, eucSqNorm] using h

/-- The one-coordinate estimate, transferred from the last coordinate to an arbitrary one. -/
theorem resample_bound {C : ℝ} {m : ℕ}
    (hC : ∀ f : Vec (m + 1) → ℝ, IsotropicLogConcave f →
      w2Sq (lawOfDensity f) (splitTargetLaw (n := m) (k := 1) (lawOfDensity f)) ≤
        C * scalarDeficit (marginalDensity f (Fin.natAdd m 0)))
    {f : Vec (m + 1) → ℝ} (hf : IsotropicLogConcave f) (ι : Fin (m + 1)) :
    w2Sq (lawOfDensity f) (resample (lawOfDensity f) ι) ≤
      C * scalarDeficit (marginalDensity f ι) := by
  let l : Fin (m + 1) := Fin.natAdd m 0
  let σ := Equiv.swap ι l
  have hf' := iso_perm hf σ
  have := law_prob hf.toLogConcaveDensity
  have := law_prob hf'.toLogConcaveDensity
  have h := hC _ hf'
  rw [show marginalDensity (fun x => f ((permE σ).symm x)) (Fin.natAdd m 0) =
    marginalDensity f ι from funext fun t => marginal_swap f ι l t, splitTarget_one] at h
  refine le_trans (le_of_eq ?_) h
  have hres : resample (lawOfDensity (fun x => f ((permE σ).symm x))) (Fin.natAdd m 0) =
      (resample (lawOfDensity f) ι).map (permE σ) := by
    rw [resample_map _ _ (permE σ).measurable, ← law_perm]
    unfold resample
    have hu : (((lawOfDensity f).map (permE σ)).prod uniformIntervalMeasure) =
        ((lawOfDensity f).prod uniformIntervalMeasure).map (Prod.map (permE σ) id) := by
      rw [← Measure.map_prod_map _ _ (permE σ).measurable measurable_id, Measure.map_id]
    rw [hu, Measure.map_map (measurable_upd _) ((permE σ).measurable.prodMap measurable_id)]
    congr 1
    funext z j
    change Function.update (fun i => z.1 (σ i)) l z.2 j = Function.update z.1 ι z.2 (σ j)
    by_cases hj : j = l
    · subst hj; simp [σ]
    · have : σ j ≠ ι := by
        intro h2
        apply hj
        have := congrArg σ h2
        simpa [σ] using this
      rw [Function.update_of_ne hj, Function.update_of_ne this]
  rw [hres, ← law_perm]
  exact (w2SqWith_map_equiv (permE σ) (permE_cost σ) _ _).symm

/-! ### The zero-dimensional horizontal block -/

theorem split_general_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec (0 + 1) → ℝ), IsotropicLogConcave f →
      w2Sq (lawOfDensity f) (splitTargetLaw (n := 0) (k := 1) (lawOfDensity f)) ≤
        C * scalarDeficit (marginalDensity f (Fin.natAdd 0 0)) := by
  obtain ⟨C, hC, h⟩ := quantile_transport_bound
  refine ⟨C, hC, fun f hf => ?_⟩
  have := law_prob hf.toLogConcaveDensity
  have hp := (marginalDensity_scalarLogConcave hf (Fin.natAdd 0 0)).1
  have hm : ∀ t, marginalDensity f (Fin.natAdd 0 0) t = f (fun _ => t) := by
    intro t
    have : IsEmpty {j : Fin (0 + 1) // j ≠ Fin.natAdd 0 0} :=
      ⟨fun j => j.2 (Subsingleton.elim (α := Fin 1) _ _)⟩
    unfold marginalDensity
    rw [Measure.volume_pi_eq_dirac (fun i => isEmptyElim i), integral_dirac]
    congr 1
    funext j
    have : j = Fin.natAdd 0 0 := Subsingleton.elim (α := Fin 1) _ _
    simp [insertCoord, this]
  have hfe : (fun x : Vec 1 => marginalDensity f (Fin.natAdd 0 0) (x 0)) = f := by
    funext x
    rw [hm]
    congr 1
    funext j
    exact congrArg x (Subsingleton.elim (α := Fin 1) _ _)
  have ht : splitTargetLaw (n := 0) (k := 1) (lawOfDensity f) = uniformCubeMeasure 1 := by
    unfold splitTargetLaw
    have : IsProbabilityMeasure ((lawOfDensity f).map (splitLeft : Vec (0 + 1) → Vec 0)) :=
      isProbabilityMeasure_map_of_measurable _ measurable_splitLeft
    have : (fun z : Vec 0 × Vec 1 => joinVec z.1 z.2) = Prod.snd := by
      funext z j
      have hj : j = Fin.natAdd 0 (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [hj]
      simp only [joinVec, Fin.append_right]
      rfl
    rw [this]
    simpa using (Measure.map_snd_prod
      (μ := (lawOfDensity f).map (splitLeft : Vec (0 + 1) → Vec 0)) (ν := uniformCubeMeasure 1))
  have h1 := h _ hp
  rw [hfe] at h1
  rw [ht]
  exact h1

theorem eucInner_combo {n : ℕ} (u x y : Vec n) (a b : ℝ) :
    eucInner u (a • x + b • y) = a * eucInner u x + b * eucInner u y := by
  simp only [eucInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem measurable_eucInner {n : ℕ} (u : Vec n) : Measurable (eucInner u) :=
  by
  unfold eucInner
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

private theorem ennreal_logConcave {N : ℕ} {f : Vec N → ℝ} (hf : LogConcaveDensity f)
    {l : ℝ} (h0 : 0 < l) (h1 : l < 1) (x y : Vec N) :
    ENNReal.ofReal (f x) ^ l * ENNReal.ofReal (f y) ^ (1 - l) ≤
      ENNReal.ofReal (f (l • x + (1 - l) • y)) := by
  have h := hf.logConcave y x l h0 h1
  rw [ENNReal.ofReal_rpow_of_nonneg (hf.nonneg _) h0.le,
    ENNReal.ofReal_rpow_of_nonneg (hf.nonneg _) (by linarith),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf.nonneg _) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm, add_comm]
  exact h

private theorem integral_add3 {N : ℕ} {a b c : Vec N → ℝ} (ha : Integrable a)
    (hb : Integrable b) (hc : Integrable c) :
    (∫ x, (a x + b x + c x)) = (∫ x, a x) + (∫ x, b x) + ∫ x, c x := by
  have hab : Integrable (fun x => a x + b x) := ha.add hb
  rw [integral_add hab hc, integral_add ha hb]
theorem resample_cost_two {m : ℕ} {f : Vec (m + 1) → ℝ} (hf : IsotropicLogConcave f) :
    w2Sq (lawOfDensity f) (splitTargetLaw (n := m) (k := 1) (lawOfDensity f)) ≤ 4 := by
  have := law_prob hf.toLogConcaveDensity
  rw [splitTarget_one]
  let l : Fin (m + 1) := Fin.natAdd m 0
  let μ := lawOfDensity f
  let G : Vec (m + 1) × ℝ → Vec (m + 1) × Vec (m + 1) := fun z => (z.1, Function.update z.1 l z.2)
  have hG : Measurable G := measurable_fst.prodMk (measurable_upd l)
  have hcost : ∀ z : Vec (m + 1) × ℝ, eucSqNorm ((G z).1 - (G z).2) = (z.1 l - z.2) ^ 2 := by
    intro z
    unfold eucSqNorm
    rw [Finset.sum_eq_single l]
    · simp [G]
    · intro j _ hj; simp [G, Function.update_of_ne hj]
    · simp
  have hX : Integrable (fun x : Vec (m + 1) => (x l) ^ 2) μ := by
    refine (integrable_sq_law hf).mono'
      ((measurable_pi_apply l).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ l)
  have hU : Integrable (fun t : ℝ => t ^ 2) uniformIntervalMeasure := by
    have h := integrable_sq_cube
    rw [uniformCube_one, integrable_map_measure
      measurable_eucSqNorm.aestronglyMeasurable measurable_constFin.aemeasurable] at h
    simpa [Function.comp_def, eucSqNorm] using h
  have hXv : (∫ x : Vec (m + 1), (x l) ^ 2 ∂μ) = 1 := by
    change (∫ x : Vec (m + 1), (x l) ^ 2 ∂(volume.withDensity _)) = 1
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hf.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have := hf.cov_eq_id l l
    rw [if_pos rfl] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hf.nonneg x)]
    ring
  have hUv : (∫ t : ℝ, t ^ 2 ∂uniformIntervalMeasure) = 1 := by
    unfold uniformIntervalMeasure
    rw [integral_withDensity_eq_integral_toReal_smul₀
      integrable_uniformIntervalDensity.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← uniformIntervalDensity_moments.2.1]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (uniformIntervalDensity_nonneg t)]
    ring
  have h1 : Integrable (fun z : Vec (m + 1) × ℝ => (z.1 l) ^ 2) (μ.prod uniformIntervalMeasure) :=
    hX.comp_fst _
  have h2 : Integrable (fun z : Vec (m + 1) × ℝ => z.2 ^ 2) (μ.prod uniformIntervalMeasure) :=
    hU.comp_snd _
  have hb : Integrable (fun z : Vec (m + 1) × ℝ => 2 * (z.1 l) ^ 2 + 2 * z.2 ^ 2)
      (μ.prod uniformIntervalMeasure) := (h1.const_mul 2).add (h2.const_mul 2)
  have hm : Measurable (fun z : Vec (m + 1) × ℝ => (z.1 l - z.2) ^ 2) :=
    (((measurable_pi_apply l).comp measurable_fst).sub measurable_snd).pow_const 2
  have hle : ∀ z : Vec (m + 1) × ℝ, (z.1 l - z.2) ^ 2 ≤ 2 * (z.1 l) ^ 2 + 2 * z.2 ^ 2 :=
    fun z => by nlinarith [sq_nonneg (z.1 l + z.2)]
  have hi : Integrable (fun z : Vec (m + 1) × ℝ => (z.1 l - z.2) ^ 2)
      (μ.prod uniformIntervalMeasure) :=
    hb.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle z)
  have hsm : Measurable (fun z : Vec (m + 1) × Vec (m + 1) => eucSqNorm (z.1 - z.2)) :=
    measurable_eucSqNorm.comp (measurable_fst.sub measurable_snd)
  have : IsProbabilityMeasure ((μ.prod uniformIntervalMeasure).map G) :=
    isProbabilityMeasure_map_of_measurable _ hG
  have key := w2SqWith_le_of_coupling (sqDist := fun x y : Vec (m + 1) => eucSqNorm (x - y))
    (fun x y => eucSqNorm_nonneg _) (P := μ) (Q := resample μ l)
    ((μ.prod uniformIntervalMeasure).map G)
    (by rw [Measure.map_map measurable_fst hG]
        exact (Measure.map_fst_prod (μ := μ) (ν := uniformIntervalMeasure)).trans (by simp))
    (by rw [Measure.map_map measurable_snd hG]; rfl)
    (by rw [integrable_map_measure hsm.aestronglyMeasurable hG.aemeasurable]
        exact hi.congr (ae_of_all _ fun z => (hcost z).symm))
  refine key.trans ?_
  rw [integral_map hG.aemeasurable hsm.aestronglyMeasurable]
  simp only [hcost]
  calc _ ≤ ∫ z : Vec (m + 1) × ℝ, (2 * (z.1 l) ^ 2 + 2 * z.2 ^ 2)
        ∂(μ.prod uniformIntervalMeasure) := integral_mono hi hb hle
    _ = 4 := by
      rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul,
        integral_fun_fst (fun x : Vec (m + 1) => (x l) ^ 2),
        integral_fun_snd (fun t : ℝ => t ^ 2), hXv, hUv]
      simp; norm_num

/-! ### Gluing of couplings and the triangle inequality for `w2Sq` -/

theorem le_of_eps {a b K : ℝ} (hK : 0 < K) (h : ∀ ε : ℝ, 0 < ε → a ≤ b + K * ε) :
    a ≤ b := by
  by_contra hlt
  have hlt' : 0 < (a - b) / 2 := by linarith [not_le.1 hlt]
  have h1 := h ((a - b) / 2 * K⁻¹) (mul_pos hlt' (inv_pos.2 hK))
  have h2 : K * ((a - b) / 2 * K⁻¹) = (a - b) / 2 := by
    rw [mul_comm K, mul_assoc, inv_mul_cancel₀ hK.ne', mul_one]
  rw [h2] at h1
  linarith

private theorem glue_fst {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (Q : Measure A) [SFinite Q]
    (κ : ProbabilityTheory.Kernel A B) (η : ProbabilityTheory.Kernel A C)
    [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.IsMarkovKernel η] :
    (Q.compProd (κ.prod η)).map (fun w : A × B × C => (w.1, w.2.1)) = Q.compProd κ := by
  have hm : Measurable (fun w : A × B × C => (w.1, w.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a => ?_
  have e : Prod.mk a ⁻¹' ((fun w : A × B × C => (w.1, w.2.1)) ⁻¹' s) =
      (Prod.mk a ⁻¹' s) ×ˢ (univ : Set C) := by
    ext ⟨b, c⟩
    simp
  rw [ProbabilityTheory.Kernel.prod_apply, e, Measure.prod_prod, measure_univ, mul_one]

private theorem glue_snd {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (Q : Measure A) [SFinite Q]
    (κ : ProbabilityTheory.Kernel A B) (η : ProbabilityTheory.Kernel A C)
    [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.IsMarkovKernel η] :
    (Q.compProd (κ.prod η)).map (fun w : A × B × C => (w.1, w.2.2)) = Q.compProd η := by
  have hm : Measurable (fun w : A × B × C => (w.1, w.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a => ?_
  have e : Prod.mk a ⁻¹' ((fun w : A × B × C => (w.1, w.2.2)) ⁻¹' s) =
      (univ : Set B) ×ˢ (Prod.mk a ⁻¹' s) := by
    ext ⟨b, c⟩
    simp
  rw [ProbabilityTheory.Kernel.prod_apply, e, Measure.prod_prod, measure_univ, one_mul]

/-- Gluing lemma: two couplings with a common middle marginal live on one space. -/
private theorem glue {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
    (π₁ : Measure (X × Y)) (π₂ : Measure (Y × Z))
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h : π₁.map Prod.snd = π₂.map Prod.fst) :
    ∃ ρ : Measure (Y × X × Z), IsProbabilityMeasure ρ ∧
      ρ.map (fun w => (w.2.1, w.1)) = π₁ ∧ ρ.map (fun w => (w.1, w.2.2)) = π₂ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Measure (Y × X), σ = π₁.map Prod.swap := ⟨_, rfl⟩
  have hσp : IsProbabilityMeasure σ := by
    rw [hσ]
    exact isProbabilityMeasure_map_of_measurable π₁ measurable_swap
  have h1 : σ.fst = π₂.fst := by
    rw [hσ, Measure.fst_map_swap]
    exact h
  have e1 : σ.fst.compProd σ.condKernel = σ := σ.disintegrate σ.condKernel
  have e2 : π₂.fst.compProd π₂.condKernel = π₂ := π₂.disintegrate π₂.condKernel
  have hm : Measurable (fun w : Y × X × Z => (w.1, w.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine ⟨π₂.fst.compProd (σ.condKernel.prod π₂.condKernel), inferInstance, ?_, ?_⟩
  · have g : (π₂.fst.compProd (σ.condKernel.prod π₂.condKernel)).map
        (fun w : Y × X × Z => (w.1, w.2.1)) = σ :=
      (glue_fst π₂.fst σ.condKernel π₂.condKernel).trans (by rw [← h1]; exact e1)
    have g2 : (σ.map Prod.swap) = π₁ := by
      rw [hσ, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
    rw [← g2]
    conv_rhs => rw [← g]
    exact (Measure.map_map measurable_swap hm).symm
  · exact (glue_snd π₂.fst σ.condKernel π₂.condKernel).trans e2

theorem measurable_cost {n : ℕ} :
    Measurable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) :=
  measurable_eucSqNorm.comp (measurable_fst.sub measurable_snd)

theorem w2_symm {n : ℕ} (P Q : Measure (Vec n)) : w2Sq P Q = w2Sq Q P :=
  w2SqWith_symm (sqDist := fun x y : Vec n => eucSqNorm (x - y))
    (fun x y => eucSqNorm_sub_comm x y) measurable_cost P Q

/-- Couplings whose cost is as close to `w2Sq` as we like. -/
theorem w2_coupling {n : ℕ} (P Q : Measure (Vec n)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : Integrable (fun x => eucSqNorm x) P)
    (hQ : Integrable (fun x => eucSqNorm x) Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Measure (Vec n × Vec n), IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧
      π.map Prod.snd = Q ∧ Integrable (fun z => eucSqNorm (z.1 - z.2)) π ∧
      (∫ z, eucSqNorm (z.1 - z.2) ∂π) < w2Sq P Q + ε := by
  have h1 : Integrable (fun z : Vec n × Vec n => eucSqNorm z.1) (P.prod Q) := hP.comp_fst _
  have h2 : Integrable (fun z : Vec n × Vec n => eucSqNorm z.2) (P.prod Q) := hQ.comp_snd _
  have hi : Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) (P.prod Q) := by
    have hb : Integrable (fun z : Vec n × Vec n => 2 * (eucSqNorm z.1 + eucSqNorm z.2))
        (P.prod Q) := (h1.add h2).const_mul 2
    refine hb.mono' measurable_cost.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
    exact eucSqNorm_sub_le _ _
  have hmem : ∃ π : Measure (Vec n × Vec n),
      IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧ π.map Prod.snd = Q ∧
      Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) π ∧
      (∫ z : Vec n × Vec n, eucSqNorm (z.1 - z.2) ∂(P.prod Q)) =
        ∫ z, eucSqNorm (z.1 - z.2) ∂π :=
    ⟨P.prod Q, inferInstance, by simp, by simp, hi, rfl⟩
  have hne : Set.Nonempty {c : ℝ | ∃ π : Measure (Vec n × Vec n),
      IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧ π.map Prod.snd = Q ∧
      Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) π ∧
      c = ∫ z, eucSqNorm (z.1 - z.2) ∂π} :=
    ⟨_, hmem⟩
  have hlt : sInf {c : ℝ | ∃ π : Measure (Vec n × Vec n),
      IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧ π.map Prod.snd = Q ∧
      Integrable (fun z : Vec n × Vec n => eucSqNorm (z.1 - z.2)) π ∧
      c = ∫ z, eucSqNorm (z.1 - z.2) ∂π} < w2Sq P Q + ε := by
    change w2Sq P Q < w2Sq P Q + ε
    linarith
  obtain ⟨c, ⟨π, a, b, d, e, hc⟩, hcl⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨π, a, b, d, e, by rw [← hc]; exact hcl⟩

private theorem cost_young {n : ℕ} {s t : ℝ} (ht : 0 < t) (hts : t * s = 1)
    (x y z : Vec n) :
    eucSqNorm (x - z) ≤ (1 + s) * eucSqNorm (x - y) + (1 + t) * eucSqNorm (y - z) := by
  unfold eucSqNorm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  have key := mul_nonneg ht.le (sq_nonneg (s * (x i - y i) - (y i - z i)))
  have e : (1 + s) * (x i - y i) ^ 2 + (1 + t) * (y i - z i) ^ 2 - (x i - z i) ^ 2 =
      t * (s * (x i - y i) - (y i - z i)) ^ 2 := by
    linear_combination (-s * (x i - y i) ^ 2 + 2 * (x i - y i) * (y i - z i)) * hts
  linarith

/-- Weighted triangle inequality for the squared distance. -/
theorem w2_young {n : ℕ} (P Q R : Measure (Vec n)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hP : Integrable (fun x => eucSqNorm x) P) (hQ : Integrable (fun x => eucSqNorm x) Q)
    (hR : Integrable (fun x => eucSqNorm x) R)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hts : t * s = 1) :
    w2Sq P R ≤ (1 + s) * w2Sq P Q + (1 + t) * w2Sq Q R := by
  refine le_of_eps (K := 2 + s + t) (by positivity) fun ε hε => ?_
  obtain ⟨π₁, hp1, a1, b1, i1, c1⟩ := w2_coupling P Q hP hQ hε
  obtain ⟨π₂, hp2, a2, b2, i2, c2⟩ := w2_coupling Q R hQ hR hε
  obtain ⟨ρ, hρ, g1, g2⟩ := glue π₁ π₂ (b1.trans a2.symm)
  have hm1 : Measurable (fun w : Vec n × Vec n × Vec n => (w.2.1, w.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have hm2 : Measurable (fun w : Vec n × Vec n × Vec n => (w.1, w.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have j1 : Integrable (fun w : Vec n × Vec n × Vec n => eucSqNorm (w.2.1 - w.1)) ρ := by
    rw [← g1] at i1
    exact (integrable_map_measure measurable_cost.aestronglyMeasurable hm1.aemeasurable).1 i1
  have j2 : Integrable (fun w : Vec n × Vec n × Vec n => eucSqNorm (w.1 - w.2.2)) ρ := by
    rw [← g2] at i2
    exact (integrable_map_measure measurable_cost.aestronglyMeasurable hm2.aemeasurable).1 i2
  have v1 : (∫ z, eucSqNorm (z.1 - z.2) ∂π₁) =
      ∫ w : Vec n × Vec n × Vec n, eucSqNorm (w.2.1 - w.1) ∂ρ := by
    rw [← g1]
    exact integral_map hm1.aemeasurable measurable_cost.aestronglyMeasurable
  have v2 : (∫ z, eucSqNorm (z.1 - z.2) ∂π₂) =
      ∫ w : Vec n × Vec n × Vec n, eucSqNorm (w.1 - w.2.2) ∂ρ := by
    rw [← g2]
    exact integral_map hm2.aemeasurable measurable_cost.aestronglyMeasurable
  have hb : Integrable (fun w : Vec n × Vec n × Vec n =>
      (1 + s) * eucSqNorm (w.2.1 - w.1) + (1 + t) * eucSqNorm (w.1 - w.2.2)) ρ :=
    (j1.const_mul (1 + s)).add (j2.const_mul (1 + t))
  have hle : ∀ w : Vec n × Vec n × Vec n, eucSqNorm (w.2.1 - w.2.2) ≤
      (1 + s) * eucSqNorm (w.2.1 - w.1) + (1 + t) * eucSqNorm (w.1 - w.2.2) :=
    fun w => cost_young ht hts _ _ _
  have hi : Integrable (fun w : Vec n × Vec n × Vec n => eucSqNorm (w.2.1 - w.2.2)) ρ := by
    refine hb.mono' (measurable_cost.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
    exact hle w
  have hρ' : IsProbabilityMeasure (ρ.map Prod.snd) :=
    isProbabilityMeasure_map_of_measurable ρ measurable_snd
  have m1 : (ρ.map Prod.snd).map Prod.fst = P := by
    rw [← a1, ← g1, Measure.map_map measurable_fst measurable_snd,
      Measure.map_map measurable_fst hm1] <;> rfl
  have m2 : (ρ.map Prod.snd).map Prod.snd = R := by
    rw [← b2, ← g2, Measure.map_map measurable_snd measurable_snd,
      Measure.map_map measurable_snd hm2] <;> rfl
  have key : w2Sq P R ≤ ∫ z, eucSqNorm (z.1 - z.2) ∂(ρ.map Prod.snd) :=
    w2SqWith_le_of_coupling (sqDist := fun x y : Vec n => eucSqNorm (x - y))
      (fun x y => eucSqNorm_nonneg _) (ρ.map Prod.snd) m1 m2
      ((integrable_map_measure measurable_cost.aestronglyMeasurable
        measurable_snd.aemeasurable).2 hi)
  have v3 : (∫ z, eucSqNorm (z.1 - z.2) ∂(ρ.map Prod.snd)) =
      ∫ w : Vec n × Vec n × Vec n, eucSqNorm (w.2.1 - w.2.2) ∂ρ :=
    integral_map measurable_snd.aemeasurable measurable_cost.aestronglyMeasurable
  have v4 : (∫ w : Vec n × Vec n × Vec n, eucSqNorm (w.2.1 - w.2.2) ∂ρ) ≤
      (1 + s) * (∫ z, eucSqNorm (z.1 - z.2) ∂π₁) +
        (1 + t) * ∫ z, eucSqNorm (z.1 - z.2) ∂π₂ := by
    refine (integral_mono hi hb hle).trans (le_of_eq ?_)
    rw [integral_add (j1.const_mul (1 + s)) (j2.const_mul (1 + t)), integral_const_mul,
      integral_const_mul, v1, v2]
  have k1 := mul_le_mul_of_nonneg_left c1.le (by positivity : (0 : ℝ) ≤ 1 + s)
  have k2 := mul_le_mul_of_nonneg_left c2.le (by positivity : (0 : ℝ) ≤ 1 + t)
  rw [v3] at key
  linarith

/-- Triangle inequality for the quadratic Wasserstein distance. -/
theorem w2_triangle {n : ℕ} (P Q R : Measure (Vec n)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hP : Integrable (fun x => eucSqNorm x) P) (hQ : Integrable (fun x => eucSqNorm x) Q)
    (hR : Integrable (fun x => eucSqNorm x) R) :
    Real.sqrt (w2Sq P R) ≤ Real.sqrt (w2Sq P Q) + Real.sqrt (w2Sq Q R) := by
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt (w2Sq P Q) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt (w2Sq Q R) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := by rw [hb]; exact Real.sqrt_nonneg _
  have ha2 : w2Sq P Q = a ^ 2 := by rw [ha, Real.sq_sqrt (w2Sq_nonneg _ _)]
  have hb2 : w2Sq Q R = b ^ 2 := by rw [hb, Real.sq_sqrt (w2Sq_nonneg _ _)]
  rw [← ha, ← hb]
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  refine le_of_eps (K := a + b + 1) (by linarith) fun ε hε => ?_
  have hA : 0 < a + ε := by linarith
  have hB : 0 < b + ε := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = (b + ε) / (a + ε) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact div_pos hB hA
  have e1 : s * (a + ε) = b + ε := by rw [hs]; exact div_mul_cancel₀ _ hA.ne'
  have ht0 : 0 < s⁻¹ := inv_pos.2 hs0
  have hts : s⁻¹ * s = 1 := inv_mul_cancel₀ hs0.ne'
  have e2 : s⁻¹ * (b + ε) = a + ε := by rw [← e1, ← mul_assoc, hts, one_mul]
  have h := w2_young P Q R hP hQ hR hs0 ht0 hts
  rw [ha2, hb2] at h
  have f1 : s * a ≤ b + ε := by nlinarith [mul_pos hs0 hε]
  have f2 : s⁻¹ * b ≤ a + ε := by nlinarith [mul_pos ht0 hε]
  have g1 := mul_le_mul_of_nonneg_right f1 ha0
  have g2 := mul_le_mul_of_nonneg_right f2 hb0
  nlinarith

/-! ### Resampling a coordinate is a contraction -/

theorem integrable_sq_unif :
    Integrable (fun t : ℝ => t ^ 2) uniformIntervalMeasure := by
  have h := integrable_sq_cube
  rw [uniformCube_one, integrable_map_measure
    measurable_eucSqNorm.aestronglyMeasurable measurable_constFin.aemeasurable] at h
  simpa [Function.comp_def, eucSqNorm] using h

theorem resample_prob {N : ℕ} (μ : Measure (Vec N)) [IsProbabilityMeasure μ]
    (ι : Fin N) : IsProbabilityMeasure (resample μ ι) :=
  isProbabilityMeasure_map_of_measurable _ (measurable_upd ι)

theorem resample_sq {N : ℕ} (μ : Measure (Vec N)) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x => eucSqNorm x) μ) (ι : Fin N) :
    Integrable (fun x => eucSqNorm x) (resample μ ι) := by
  unfold resample
  refine (integrable_map_measure measurable_eucSqNorm.aestronglyMeasurable
    (measurable_upd ι).aemeasurable).2 ?_
  have h1 : Integrable (fun z : Vec N × ℝ => eucSqNorm z.1) (μ.prod uniformIntervalMeasure) :=
    hμ.comp_fst _
  have h2 : Integrable (fun z : Vec N × ℝ => z.2 ^ 2) (μ.prod uniformIntervalMeasure) :=
    integrable_sq_unif.comp_snd _
  have hb : Integrable (fun z : Vec N × ℝ => eucSqNorm z.1 + z.2 ^ 2)
      (μ.prod uniformIntervalMeasure) := h1.add h2
  refine hb.mono' (measurable_eucSqNorm.comp (measurable_upd ι)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  change ‖eucSqNorm (Function.update z.1 ι z.2)‖ ≤ eucSqNorm z.1 + z.2 ^ 2
  rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
  unfold eucSqNorm
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin N)), (Function.update z.1 ι z.2 j) ^ 2 ≤
      (z.1 j) ^ 2 + (if j = ι then z.2 ^ 2 else 0) := by
    intro j _
    by_cases h : j = ι
    · rw [h, Function.update_self, if_pos rfl]
      linarith [sq_nonneg (z.1 ι)]
    · simp [h]
  refine (Finset.sum_le_sum hj).trans (le_of_eq ?_)
  simp [Finset.sum_add_distrib]

private theorem resample_cost_le {N : ℕ} (a b : Vec N) (ι : Fin N) (t : ℝ) :
    eucSqNorm (Function.update a ι t - Function.update b ι t) ≤ eucSqNorm (a - b) := by
  unfold eucSqNorm
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : j = ι
  · have h0 : (Function.update a ι t - Function.update b ι t) j = 0 := by
      rw [h]; simp
    rw [h0, zero_pow two_ne_zero]
    exact sq_nonneg _
  · have h0 : (Function.update a ι t - Function.update b ι t) j = (a - b) j := by
      simp [Function.update_of_ne h]
    exact le_of_eq (by rw [h0])

theorem w2_resample_le {N : ℕ} (P Q : Measure (Vec N)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : Integrable (fun x => eucSqNorm x) P)
    (hQ : Integrable (fun x => eucSqNorm x) Q) (ι : Fin N) :
    w2Sq (resample P ι) (resample Q ι) ≤ w2Sq P Q := by
  refine le_of_eps (K := 1) one_pos fun ε hε => ?_
  obtain ⟨π, hp, a, b, hi, hc⟩ := w2_coupling P Q hP hQ hε
  let E : (Vec N × Vec N) × ℝ → Vec N × Vec N := fun z =>
    (Function.update z.1.1 ι z.2, Function.update z.1.2 ι z.2)
  have hF : Measurable (Prod.map Prod.fst id : (Vec N × Vec N) × ℝ → Vec N × ℝ) :=
    measurable_fst.prodMap measurable_id
  have hS : Measurable (Prod.map Prod.snd id : (Vec N × Vec N) × ℝ → Vec N × ℝ) :=
    measurable_snd.prodMap measurable_id
  have hE : Measurable E := ((measurable_upd ι).comp hF).prodMk ((measurable_upd ι).comp hS)
  have hu1 : P.prod uniformIntervalMeasure =
      (π.prod uniformIntervalMeasure).map (Prod.map Prod.fst id) := by
    rw [← a, ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id]
  have hu2 : Q.prod uniformIntervalMeasure =
      (π.prod uniformIntervalMeasure).map (Prod.map Prod.snd id) := by
    rw [← b, ← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id]
  have m1 : ((π.prod uniformIntervalMeasure).map E).map Prod.fst = resample P ι := by
    unfold resample
    rw [hu1, Measure.map_map measurable_fst hE, Measure.map_map (measurable_upd ι) hF] <;> rfl
  have m2 : ((π.prod uniformIntervalMeasure).map E).map Prod.snd = resample Q ι := by
    unfold resample
    rw [hu2, Measure.map_map measurable_snd hE, Measure.map_map (measurable_upd ι) hS] <;> rfl
  have hprob : IsProbabilityMeasure ((π.prod uniformIntervalMeasure).map E) :=
    isProbabilityMeasure_map_of_measurable _ hE
  have hb : Integrable (fun z : (Vec N × Vec N) × ℝ => eucSqNorm (z.1.1 - z.1.2))
      (π.prod uniformIntervalMeasure) := hi.comp_fst _
  have hle : ∀ z : (Vec N × Vec N) × ℝ,
      eucSqNorm ((E z).1 - (E z).2) ≤ eucSqNorm (z.1.1 - z.1.2) :=
    fun z => resample_cost_le _ _ _ _
  have hi' : Integrable (fun z : (Vec N × Vec N) × ℝ => eucSqNorm ((E z).1 - (E z).2))
      (π.prod uniformIntervalMeasure) := by
    refine hb.mono' (measurable_cost.comp hE).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
    exact hle z
  have key : w2Sq (resample P ι) (resample Q ι) ≤
      ∫ z, eucSqNorm (z.1 - z.2) ∂((π.prod uniformIntervalMeasure).map E) :=
    w2SqWith_le_of_coupling (sqDist := fun x y : Vec N => eucSqNorm (x - y))
      (fun x y => eucSqNorm_nonneg _) ((π.prod uniformIntervalMeasure).map E) m1 m2
      ((integrable_map_measure measurable_cost.aestronglyMeasurable hE.aemeasurable).2 hi')
  have v1 : (∫ z, eucSqNorm (z.1 - z.2) ∂((π.prod uniformIntervalMeasure).map E)) =
      ∫ z : (Vec N × Vec N) × ℝ, eucSqNorm ((E z).1 - (E z).2)
        ∂(π.prod uniformIntervalMeasure) :=
    integral_map hE.aemeasurable measurable_cost.aestronglyMeasurable
  have v2 : (∫ z : (Vec N × Vec N) × ℝ, eucSqNorm (z.1.1 - z.1.2)
      ∂(π.prod uniformIntervalMeasure)) = ∫ z, eucSqNorm (z.1 - z.2) ∂π := by
    rw [integral_fun_fst (fun x : Vec N × Vec N => eucSqNorm (x.1 - x.2))]
    simp
  have v3 := integral_mono hi' hb hle
  rw [v1] at key
  linarith

/-! ### Second moments of log-concave densities (Borell's lemma) -/

private theorem pl_ae {n : ℕ} {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {F g k : Vec n → ℝ≥0∞}
    (hF : AEMeasurable F) (hg : AEMeasurable g) (hk : AEMeasurable k)
    (hyp : ∀ x y, F x ^ l * g y ^ (1 - l) ≤ k (l • x + (1 - l) • y)) :
    (∫⁻ x, F x) ^ l * (∫⁻ x, g x) ^ (1 - l) ≤ ∫⁻ x, k x := by
  have low : ∀ {F : Vec n → ℝ≥0∞}, AEMeasurable F → ∃ F' : Vec n → ℝ≥0∞, Measurable F' ∧
      (∀ x, F' x ≤ F x) ∧ (∫⁻ x, F' x) = ∫⁻ x, F x := by
    intro F hF
    let N := toMeasurable volume {x | F x ≠ hF.mk F x}
    have hN : volume N = 0 := by rw [measure_toMeasurable]; exact hF.ae_eq_mk
    refine ⟨Nᶜ.indicator (hF.mk F),
      hF.measurable_mk.indicator (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ N
      · rw [indicator_of_notMem (by simpa using hx)]; exact zero_le
      · rw [indicator_of_mem (by simpa using hx)]
        have : F x = hF.mk F x := by
          by_contra h
          exact hx (subset_toMeasurable _ _ h)
        exact this.ge
    · refine lintegral_congr_ae ?_
      have hN' : ∀ᵐ x, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
      filter_upwards [hN', hF.ae_eq_mk] with x hx h2
      rw [indicator_of_mem (by simpa using hx), h2]
  have up : ∃ k' : Vec n → ℝ≥0∞, Measurable k' ∧ (∀ x, k x ≤ k' x) ∧
      (∫⁻ x, k' x) = ∫⁻ x, k x := by
    let N := toMeasurable volume {x | k x ≠ hk.mk k x}
    have hN : volume N = 0 := by rw [measure_toMeasurable]; exact hk.ae_eq_mk
    refine ⟨fun x => hk.mk k x + N.indicator (fun _ => (⊤ : ℝ≥0∞)) x,
      hk.measurable_mk.add (measurable_const.indicator (measurableSet_toMeasurable _ _)), ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ N
      · simp [indicator_of_mem hx]
      · have : k x = hk.mk k x := by
          by_contra h
          exact hx (subset_toMeasurable _ _ h)
        simp [indicator_of_notMem hx, this]
    · refine lintegral_congr_ae ?_
      have hN' : ∀ᵐ x, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
      filter_upwards [hN', hk.ae_eq_mk] with x hx h2
      simp [indicator_of_notMem hx, h2]
  obtain ⟨F', mF, lF, eF⟩ := low hF
  obtain ⟨g', mg, lg, eg⟩ := low hg
  obtain ⟨k', mk, lk, ek⟩ := up
  rw [← eF, ← eg, ← ek]
  refine PDE.PrekopaLeindlerProof.ennreal_vec n h0 h1 mF mg mk fun x y => ?_
  exact (mul_le_mul' (ENNReal.rpow_le_rpow (lF x) h0.le)
    (ENNReal.rpow_le_rpow (lg y) (by linarith))).trans ((hyp x y).trans (lk _))

private theorem pl_sets {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f) {l : ℝ}
    (h0 : 0 < l) (h1 : l < 1) {A B D : Set (Vec n)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hD : MeasurableSet D)
    (h : ∀ x ∈ A, ∀ y ∈ B, l • x + (1 - l) • y ∈ D) :
    lawOfDensity f A ^ l * lawOfDensity f B ^ (1 - l) ≤ lawOfDensity f D := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (f x)) :=
    hf.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  unfold lawOfDensity
  rw [withDensity_apply _ hA, withDensity_apply _ hB, withDensity_apply _ hD,
    ← lintegral_indicator hA, ← lintegral_indicator hB, ← lintegral_indicator hD]
  refine pl_ae h0 h1 (hm.indicator hA) (hm.indicator hB) (hm.indicator hD) fun x y => ?_
  by_cases hx : x ∈ A
  swap
  · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos h0, zero_mul]; exact zero_le
  by_cases hy : y ∈ B
  swap
  · rw [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos (by linarith : 0 < 1 - l), mul_zero]
    exact zero_le
  rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem (h x hx y hy)]
  exact ennreal_logConcave hf h0 h1 x y

private theorem borell_tail {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f) :
    ∃ R : ℝ, 0 < R ∧ ∀ m : ℕ, lawOfDensity f {x | (2 * m + 1) * R ≤ ‖x‖} ≤
      ENNReal.ofReal ((1 / 3) ^ (m + 1)) := by
  have hP := law_prob hf
  obtain ⟨K, hK, hKc⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := lawOfDensity f))) (ENNReal.ofReal (1 / 4))
    (by simp)
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  let R := max R0 0 + 1
  have hR : 0 < R := by positivity
  have hms : ∀ c : ℝ, MeasurableSet {x : Vec n | c ≤ ‖x‖} := fun c =>
    measurableSet_le measurable_const measurable_norm
  have hD : lawOfDensity f {x | R ≤ ‖x‖} ≤ ENNReal.ofReal (1 / 4) := by
    refine (measure_mono fun x hx => ?_).trans (hKc _ rfl)
    intro hxK
    have h1 := hR0 x hxK
    have h2 : R ≤ ‖x‖ := hx
    have h3 : R0 ≤ max R0 0 := le_max_left _ _
    simp only [R] at h2
    linarith
  have hB : ENNReal.ofReal (3 / 4) ≤ lawOfDensity f {x | R ≤ ‖x‖}ᶜ := by
    rw [prob_compl_eq_one_sub (hms R)]
    refine le_trans (le_of_eq ?_) (tsub_le_tsub_left hD 1)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  refine ⟨R, hR, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, pow_one]
    exact hD.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0 : ℝ) < m + 1 := by linarith
  let l : ℝ := ((m : ℝ) + 1)⁻¹
  have hl : l * (m + 1) = 1 := inv_mul_cancel₀ hmp.ne'
  have h0 : 0 < l := inv_pos.2 hmp
  have h1 : l < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have key := pl_sets hf h0 h1 (hms ((2 * m + 1) * R)) (hms R).compl (hms R) (by
    intro x hx y hy
    have hx' : (2 * m + 1) * R ≤ ‖x‖ := hx
    have hy' : ‖y‖ < R := by simpa using hy
    change R ≤ ‖l • x + (1 - l) • y‖
    have h2 : ‖l • x‖ - ‖(1 - l) • y‖ ≤ ‖l • x + (1 - l) • y‖ := by
      have := norm_sub_norm_le (l • x) (-((1 - l) • y))
      simpa using this
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h0.le,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 - l)] at h2
    have h3 : l * ((2 * m + 1) * R) ≤ l * ‖x‖ := mul_le_mul_of_nonneg_left hx' h0.le
    have h4 : (1 - l) * ‖y‖ ≤ (1 - l) * R := mul_le_mul_of_nonneg_left hy'.le (by linarith)
    have h5 : l * ((2 * m + 1) * R) = 2 * R - l * R := by
      have : l * ((2 * m + 1) * R) = 2 * (l * (m + 1)) * R - l * R := by ring
      rw [this, hl]; ring
    linarith)
  set a := lawOfDensity f {x | (2 * (m : ℝ) + 1) * R ≤ ‖x‖}
  have h34 : ENNReal.ofReal (3 / 4) ≤ lawOfDensity f {x | R ≤ ‖x‖}ᶜ ^ (1 - l) := by
    refine le_trans ?_ (ENNReal.rpow_le_rpow hB (by linarith))
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    calc (3 / 4 : ℝ) = (3 / 4) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have h5 : a ^ l ≤ ENNReal.ofReal (1 / 3) := by
    have h6 : a ^ l * ENNReal.ofReal (3 / 4) ≤ ENNReal.ofReal (1 / 4) :=
      (mul_le_mul' le_rfl h34).trans (key.trans hD)
    have h7 : ENNReal.ofReal (3 / 4) * ENNReal.ofReal (4 / 3) = 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    calc a ^ l = a ^ l * ENNReal.ofReal (3 / 4) * ENNReal.ofReal (4 / 3) := by
          rw [mul_assoc, h7, mul_one]
      _ ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (4 / 3) := mul_le_mul' h6 le_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have h8 := ENNReal.rpow_le_rpow h5 hmp.le
  rw [← ENNReal.rpow_mul, hl, ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (by norm_num)] at h8
  refine h8.trans (le_of_eq ?_)
  congr 1
  exact_mod_cast Real.rpow_natCast (1 / 3 : ℝ) (m + 1)

private theorem logConcave_norm_sq {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f) :
    Integrable (fun x => ‖x‖ ^ 2) (lawOfDensity f) := by
  have hP := law_prob hf
  obtain ⟨R, hR, hT⟩ := borell_tail hf
  have hms : ∀ c : ℝ, MeasurableSet {x : Vec n | c ≤ ‖x‖} := fun c =>
    measurableSet_le measurable_const measurable_norm
  let c : ℕ → ℝ := fun m => ((2 * m + 3) * R) ^ 2
  have hc : ∀ m, 0 ≤ c m := fun m => sq_nonneg _
  have hpt : ∀ x : Vec n, ENNReal.ofReal (‖x‖ ^ 2) ≤ ENNReal.ofReal (R ^ 2) +
      ∑' m : ℕ, {x : Vec n | (2 * m + 1) * R ≤ ‖x‖}.indicator
        (fun _ => ENNReal.ofReal (c m)) x := by
    intro x
    by_cases hx : ‖x‖ ≤ R
    · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hx 2)).trans
        le_self_add
    · push Not at hx
      let s := (‖x‖ / R - 1) / 2
      have hs : 0 ≤ s := by
        have : 1 ≤ ‖x‖ / R := by rw [le_div_iff₀ hR]; linarith
        simp only [s]; linarith
      have hsx : ‖x‖ = (2 * s + 1) * R := by simp only [s]; field_simp; ring
      let m := ⌊s⌋₊
      have h1 : (m : ℝ) ≤ s := Nat.floor_le hs
      have h2 : s < m + 1 := Nat.lt_floor_add_one s
      have hmem : x ∈ {x : Vec n | (2 * (m : ℝ) + 1) * R ≤ ‖x‖} := by
        change (2 * (m : ℝ) + 1) * R ≤ ‖x‖
        rw [hsx]; exact mul_le_mul_of_nonneg_right (by linarith) hR.le
      refine le_trans ?_ (le_trans (ENNReal.le_tsum m) le_add_self)
      rw [indicator_of_mem hmem]
      apply ENNReal.ofReal_le_ofReal
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [hsx]; exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  have hsum : Summable (fun m : ℕ => c m * (1 / 3) ^ (m + 1)) := by
    have g : ∀ k : ℕ, Summable (fun m : ℕ => (m : ℝ) ^ k * (1 / 3 : ℝ) ^ m) := fun k =>
      summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
    have := (((g 2).mul_left (4 * R ^ 2 / 3)).add ((g 1).mul_left (12 * R ^ 2 / 3))).add
      ((g 0).mul_left (9 * R ^ 2 / 3))
    refine this.congr fun m => ?_
    simp only [c]; ring
  refine ⟨(measurable_norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)]
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun m => (measurable_const.indicator (hms _)).aemeasurable]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ?_⟩
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun m => ?_) (lt_top_iff_ne_top.2 hsum.tsum_ofReal_ne_top)
  rw [lintegral_indicator_const (hms _), ENNReal.ofReal_mul (hc m)]
  exact mul_le_mul' le_rfl (hT m)

theorem logConcave_moments {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f) :
    (∀ i, Integrable (fun x : Vec n => x i * f x)) ∧
    (∀ i j, Integrable (fun x : Vec n => x i * x j * f x)) := by
  have h := logConcave_norm_sq hf
  unfold lawOfDensity at h
  rw [integrable_withDensity_iff_integrable_smul₀'
    hf.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  have hc : ∀ (x : Vec n) i, |x i| ≤ ‖x‖ := fun x i => norm_le_pi_norm x i
  constructor
  · intro i
    refine (hf.integrable.add h).mono' ((measurable_pi_apply i).aestronglyMeasurable.mul
      hf.integrable.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have hx := hf.nonneg x
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx, Pi.add_apply, smul_eq_mul,
      ENNReal.toReal_ofReal hx]
    have : |x i| ≤ 1 + ‖x‖ ^ 2 := by nlinarith [hc x i, sq_nonneg (‖x‖ - 1), norm_nonneg x]
    nlinarith
  · intro i j
    refine h.mono' (((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable.mul
      hf.integrable.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have hx := hf.nonneg x
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx, smul_eq_mul,
      ENNReal.toReal_ofReal hx]
    have : |x i| * |x j| ≤ ‖x‖ * ‖x‖ :=
      mul_le_mul (hc x i) (hc x j) (abs_nonneg _) (norm_nonneg _)
    nlinarith

/-! ### Affine whitening -/

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem psd_factor {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ∃ a : Matrix (Fin n) (Fin n) ℝ, S = a.conjTranspose * a :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg

private theorem eucInner_hyperplane_null {n : ℕ} (u m : Vec n) (hu : u ≠ 0) :
    volume {x : Vec n | eucInner u (x - m) = 0} = 0 := by
  let L : Vec n →ₗ[ℝ] ℝ :=
    { toFun := eucInner u
      map_add' := fun x y => by simp [eucInner, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [eucInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun i _ => by ring }
  let s := AffineSubspace.mk' m (LinearMap.ker L)
  have hs : s ≠ ⊤ := by
    intro h
    have h1 : u + m ∈ s := h ▸ AffineSubspace.mem_top ℝ _ _
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker] at h1
    have h2 : eucInner u u = 0 := by
      have h3 : L u = 0 := by simpa using h1
      exact h3
    rw [eucInner_self] at h2
    apply hu
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).1 h2 i
      (Finset.mem_univ i)
    simpa using this
  have h := Measure.addHaar_affineSubspace volume s hs
  have e : {x : Vec n | eucInner u (x - m) = 0} = (s : Set (Vec n)) := by
    ext x
    exact (AffineSubspace.mem_mk' (p := m) (direction := LinearMap.ker L) (q := x)).symm
  rw [e]
  exact h

theorem affine_cv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) (m : Vec n)
    (g : Vec n → ℝ) :
    (∫ x, g x) = (∫ y, |A.det| * g (m + A.mulVec y)) ∧
      (Integrable g ↔ Integrable (fun y => |A.det| * g (m + A.mulVec y))) := by
  let L : Vec n →L[ℝ] Vec n := (Matrix.toLin' A).toContinuousLinearMap
  have hL : ∀ y, L y = A.mulVec y := fun y => by simp [L]
  have hd : ∀ y ∈ (univ : Set (Vec n)), HasFDerivWithinAt (fun y => m + A.mulVec y) L univ y := by
    intro y _
    have : HasFDerivAt (fun y => m + L y) L y := L.hasFDerivAt.const_add m
    simp only [hL] at this
    exact this.hasFDerivWithinAt
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hA)
  have hinj : InjOn (fun y => m + A.mulVec y) univ := by
    intro x _ y _ h
    exact Matrix.mulVec_injective_iff_isUnit.2 hu (add_left_cancel h)
  have himg : (fun y => m + A.mulVec y) '' univ = univ := by
    rw [image_univ, range_eq_univ]
    intro x
    obtain ⟨y, hy⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu (x - m)
    exact ⟨y, by simp only [hy]; abel⟩
  have hdet : L.det = A.det := by
    change LinearMap.det (Matrix.toLin' A) = _
    exact LinearMap.det_toLin' A
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ hd hinj g
  have h2 := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
    hd hinj g
  rw [himg, hdet] at h1 h2
  simp only [Measure.restrict_univ, integrableOn_univ, smul_eq_mul] at h1 h2
  exact ⟨h1, h2⟩

private theorem gradVec_affine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : Vec n)
    {b : Vec n → ℝ} (hb : Differentiable ℝ b) (y : Vec n) (i : Fin n) :
    gradVec (fun y => b (m + A.mulVec y)) y i = ∑ j, A j i * gradVec b (m + A.mulVec y) j := by
  let L : Vec n →L[ℝ] Vec n := (Matrix.toLin' A).toContinuousLinearMap
  have hL : ∀ y, L y = A.mulVec y := fun y => by simp [L]
  have h1 : HasFDerivAt (fun y => m + A.mulVec y) L y := by
    have : HasFDerivAt (fun y => m + L y) L y := L.hasFDerivAt.const_add m
    simpa only [hL] using this
  have h2 := (hb (m + A.mulVec y)).hasFDerivAt.comp y h1
  have h3 : fderiv ℝ (fun y => b (m + A.mulVec y)) y =
      (fderiv ℝ b (m + A.mulVec y)).comp L := h2.fderiv
  change fderiv ℝ (fun y => b (m + A.mulVec y)) y (stdBasis i) = _
  rw [h3, ContinuousLinearMap.comp_apply, hL]
  have h4 : A.mulVec (stdBasis i) = ∑ j, A j i • (stdBasis j : Vec n) := by
    funext k
    simp [stdBasis, Finset.sum_apply, Pi.single_apply]
  rw [h4, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
/-- **Section 4, eq. (4.3):** Whitened Poincaré constant for full-dimensional log-concave laws,
derived from `SongZhangThm61` via affine change of variables. -/
theorem whitened_poincare_of_song_zhang
    (hSZ : SongZhangThm61) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (f : Vec n → ℝ),
        LogConcaveDensity f →
        ∀ (M_cov : ℝ), 0 ≤ M_cov →
          (∀ u : Vec n, eucSqNorm u = 1 →
            (∫ x, (eucInner u x - ∫ y, eucInner u y * f y) ^ 2 * f x) ≤ M_cov) →
          ∀ (b : Vec n → ℝ), ContDiff ℝ ∞ b →
            (∃ B : ℝ, ∀ x, |b x| ≤ B ∧ eucSqNorm (gradVec b x) ≤ B) →
            (∫ x, (b x - ∫ y, b y * f y) ^ 2 * f x) ≤
              C * M_cov * ∫ x, eucSqNorm (gradVec b x) * f x := by
  obtain ⟨C, hC, h⟩ := hSZ
  refine ⟨C, hC, fun n hn f hf M hM hcov b hb hB => ?_⟩
  obtain ⟨B, hB⟩ := hB
  obtain ⟨hc1, hc2⟩ := logConcave_moments hf
  let m : Vec n := fun i => ∫ x, x i * f x
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∫ x, (x i - m i) * (x j - m j) * f x
  have hSi : ∀ i j, Integrable (fun x : Vec n => (x i - m i) * (x j - m j) * f x) := by
    intro i j
    refine (((hc2 i j).sub ((hc1 i).const_mul (m j))).sub
      (((hc1 j).const_mul (m i)).sub (hf.integrable.const_mul (m i * m j)))).congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hexp : ∀ (u v : Vec n) (x : Vec n), eucInner u (x - m) * eucInner v (x - m) * f x =
      ∑ i, ∑ j, u i * v j * ((x i - m i) * (x j - m j) * f x) := by
    intro u v x
    simp only [eucInner, Pi.sub_apply, Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hquad : ∀ u v : Vec n,
      Integrable (fun x => eucInner u (x - m) * eucInner v (x - m) * f x) ∧
      (∫ x, eucInner u (x - m) * eucInner v (x - m) * f x) = ∑ i, ∑ j, u i * v j * S i j := by
    intro u v
    simp only [hexp]
    refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hSi i j).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hSi i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hSi i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hSpd : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, S, Matrix.of_apply, star_trivial]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    · intro u hu
      have e : star u ⬝ᵥ S.mulVec u = ∑ i, ∑ j, u i * u j * S i j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_trivial]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e, ← (hquad u u).2]
      have hnn : ∀ x : Vec n, 0 ≤ eucInner u (x - m) * eucInner u (x - m) * f x := fun x =>
        mul_nonneg (mul_self_nonneg _) (hf.nonneg x)
      refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 => ?_
      have h1 := (integral_eq_zero_iff_of_nonneg hnn (hquad u u).1).1 h0.symm
      have h2 : ∀ᵐ x : Vec n, eucInner u (x - m) ≠ 0 :=
        measure_eq_zero_iff_ae_notMem.1 (eucInner_hyperplane_null u m hu)
      have h3 : f =ᵐ[volume] fun _ => 0 := by
        filter_upwards [h1, h2] with x hx hx2
        have : eucInner u (x - m) * eucInner u (x - m) * f x = 0 := hx
        exact (mul_eq_zero.1 this).resolve_left (mul_self_ne_zero.2 hx2)
      have h4 := integral_congr_ae h3
      rw [hf.mass] at h4
      simp at h4
  obtain ⟨a, ha⟩ := psd_factor hSpd.posSemidef
  let A : Matrix (Fin n) (Fin n) ℝ := a.transpose
  have hAS : A * A.transpose = S := by
    rw [ha]; simp [A, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hdet : A.det ≠ 0 := by
    intro h0
    have := hSpd.det_pos
    rw [← hAS, Matrix.det_mul, h0, zero_mul] at this
    exact lt_irrefl _ this
  have hdu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  let D := |A.det|
  have hD : 0 < D := abs_pos.2 hdet
  let φ : Vec n → Vec n := fun y => m + A.mulVec y
  let ft : Vec n → ℝ := fun y => D * f (φ y)
  have hcv : ∀ g : Vec n → ℝ, (∫ y, g (φ y) * ft y) = ∫ x, g x * f x := by
    intro g
    rw [(affine_cv A hdet m (fun x => g x * f x)).1]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [ft, φ, D]; ring)
  have hinv : ∀ (y : Vec n) i, y i = eucInner (fun j => A⁻¹ i j) (φ y - m) := by
    intro y i
    have h1 : φ y - m = A.mulVec y := by simp [φ]
    have h2 : A⁻¹.mulVec (A.mulVec y) = y := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdu, Matrix.one_mulVec]
    rw [h1]
    exact (congrFun h2 i).symm
  have hlin : ∀ u : Vec n, (∫ x, eucInner u x * f x) = eucInner u m := by
    intro u
    have e : (fun x => eucInner u x * f x) = fun x => ∑ i, u i * (x i * f x) := by
      funext x; simp only [eucInner, Finset.sum_mul, mul_assoc]
    rw [e, integral_finsetSum _ fun i _ => (hc1 i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hsubi : ∀ u x : Vec n, eucInner u (x - m) = eucInner u x - eucInner u m := by
    intro u x
    simp only [eucInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hiso : IsotropicLogConcave ft := by
    refine ⟨⟨fun y => mul_nonneg hD.le (hf.nonneg _), (affine_cv A hdet m f).2.1 hf.integrable,
      ((affine_cv A hdet m f).1).symm.trans hf.mass, ?_⟩, ?_, ?_⟩
    · intro x y t h0 h1
      have e : φ ((1 - t) • x + t • y) = (1 - t) • φ x + t • φ y := by
        simp only [φ, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
        funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [ft]
      rw [e, Real.mul_rpow hD.le (hf.nonneg _), Real.mul_rpow hD.le (hf.nonneg _)]
      have hDD : D ^ (1 - t) * D ^ t = D := by
        rw [← Real.rpow_add hD]; simp
      calc _ = (D ^ (1 - t) * D ^ t) * (f (φ x) ^ (1 - t) * f (φ y) ^ t) := by ring
        _ ≤ _ := by
          rw [hDD]
          exact mul_le_mul_of_nonneg_left (hf.logConcave _ _ t h0 h1) hD.le
    · intro i
      have e : (fun y : Vec n => y i * ft y) =
          fun y => (fun x => eucInner (fun j => A⁻¹ i j) (x - m)) (φ y) * ft y := by
        funext y; rw [hinv y i]
      rw [e]
      refine (hcv (fun x => eucInner (fun j => A⁻¹ i j) (x - m))).trans ?_
      simp only [hsubi, sub_mul]
      have i1 : Integrable (fun x => eucInner (fun j => A⁻¹ i j) x * f x) := by
        have e : (fun x : Vec n => eucInner (fun j => A⁻¹ i j) x * f x) =
            fun x => ∑ k, A⁻¹ i k * (x k * f x) := by
          funext x; simp only [eucInner, Finset.sum_mul, mul_assoc]
        rw [e]; exact integrable_finsetSum _ fun k _ => (hc1 k).const_mul _
      rw [integral_sub i1 (hf.integrable.const_mul _), hlin, integral_const_mul, hf.mass]
      ring
    · intro i j
      have e : (fun y : Vec n => y i * y j * ft y) = fun y => (fun x =>
          eucInner (fun j => A⁻¹ i j) (x - m) * eucInner (fun k => A⁻¹ j k) (x - m)) (φ y) *
            ft y := by
        funext y; rw [hinv y i, hinv y j]
      rw [e]
      refine (hcv (fun x =>
        eucInner (fun j => A⁻¹ i j) (x - m) * eucInner (fun k => A⁻¹ j k) (x - m))).trans ?_
      rw [(hquad _ _).2]
      have h1 : A⁻¹ * S * (A⁻¹).transpose = 1 := by
        rw [← hAS, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdu, Matrix.one_mul,
          ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdu, Matrix.transpose_one]
      have h2 := congrFun (congrFun h1 i) j
      rw [Matrix.one_apply] at h2
      rw [← h2]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hSM : ∀ g : Vec n, (∑ i, ∑ j, g i * g j * S i j) ≤ M * eucSqNorm g := by
    intro g
    by_cases h0 : eucSqNorm g = 0
    · have hg : g = 0 := by
        funext i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (g i))).1 h0 i
          (Finset.mem_univ i)
        simpa using this
      simp [hg, eucSqNorm]
    · have hpos : 0 < eucSqNorm g := lt_of_le_of_ne (eucSqNorm_nonneg _) (Ne.symm h0)
      let u : Vec n := (Real.sqrt (eucSqNorm g))⁻¹ • g
      have hu : eucSqNorm u = 1 := by
        rw [eucSqNorm_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ h0]
      have h1 := hcov u hu
      rw [hlin] at h1
      have h2 : (∫ x, (eucInner u x - eucInner u m) ^ 2 * f x) = ∑ i, ∑ j, u i * u j * S i j := by
        rw [← (hquad u u).2]
        exact integral_congr_ae (ae_of_all _ fun x => by simp only [hsubi]; ring)
      have h3 : (∑ i, ∑ j, u i * u j * S i j) =
          (eucSqNorm g)⁻¹ * ∑ i, ∑ j, g i * g j * S i j := by
        have h4 : (eucSqNorm g)⁻¹ =
            (Real.sqrt (eucSqNorm g))⁻¹ * (Real.sqrt (eucSqNorm g))⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hpos.le]
        rw [h4]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [u, Pi.smul_apply, smul_eq_mul]; ring
      rw [h2, h3, inv_mul_le_iff₀ hpos] at h1
      linarith
  have hgrad : ∀ y, eucSqNorm (gradVec (fun y => b (φ y)) y) ≤
      M * eucSqNorm (gradVec b (φ y)) := by
    intro y
    refine le_trans (le_of_eq ?_) (hSM _)
    unfold eucSqNorm
    simp only [φ, gradVec_affine A m (hb.differentiable (by simp)) y]
    rw [← hAS]
    simp only [pow_two, Finset.sum_mul_sum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  have hbt : ContDiff ℝ ∞ (fun y => b (φ y)) := by
    have h1 : ContDiff ℝ ∞ (fun y : Vec n => (Matrix.toLin' A).toContinuousLinearMap y) :=
      ContinuousLinearMap.contDiff _
    exact hb.comp (contDiff_const.add h1)
  have main := h n hn ft hiso (fun y => b (φ y)) hbt ⟨B + M * B, fun y =>
    ⟨(hB _).1.trans (le_add_of_nonneg_right (mul_nonneg hM hB0)),
      (hgrad y).trans ((mul_le_mul_of_nonneg_left (hB _).2 hM).trans
        (le_add_of_nonneg_left hB0))⟩⟩
  have hbf : (∫ y, b (φ y) * ft y) = ∫ x, b x * f x := hcv b
  rw [hbf] at main
  have hvar : (∫ x, (b (φ x) - ∫ y, b y * f y) ^ 2 * ft x) =
      ∫ x, (b x - ∫ y, b y * f y) ^ 2 * f x := hcv (fun x => (b x - ∫ y, b y * f y) ^ 2)
  rw [hvar] at main
  refine main.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [← hcv (fun x => eucSqNorm (gradVec b x)), ← integral_const_mul]
  have hcg : ∀ {g : Vec n → ℝ}, ContDiff ℝ ∞ g → Continuous (fun x => eucSqNorm (gradVec g x)) := by
    intro g hg
    refine continuous_eucSqNorm.comp (continuous_pi fun i => ?_)
    exact (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfi := hiso.integrable
  have hbd : ∀ {g : Vec n → ℝ} (c : ℝ), Continuous g → (∀ y, 0 ≤ g y ∧ g y ≤ c) →
      Integrable (fun y => g y * ft y) := by
    intro g c hg hgc
    refine hfi.bdd_mul (c := c) hg.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (hgc y).1]; exact (hgc y).2
  have hφc : Continuous φ := by
    have h1 : Continuous (fun y : Vec n => (Matrix.toLin' A).toContinuousLinearMap y) :=
      ContinuousLinearMap.continuous _
    exact continuous_const.add h1
  refine integral_mono (hbd (M * B) (hcg hbt) fun y => ⟨eucSqNorm_nonneg _, (hgrad y).trans
      (mul_le_mul_of_nonneg_left (hB _).2 hM)⟩)
    ((hbd B ((hcg hb).comp hφc) fun y => ⟨eucSqNorm_nonneg _, (hB _).2⟩).const_mul M) fun y => ?_
  have := mul_le_mul_of_nonneg_right (hgrad y) (hiso.nonneg y)
  simpa only [mul_assoc, Function.comp] using this

/-! ### Conditional moments by a shifted Prékopa--Leindler argument -/

theorem slice_mp (n : ℕ) :
    MeasurePreserving (fun q : ℝ × Vec n => (joinVec q.2 (fun _ : Fin 1 => q.1) : Vec (n + 1)))
      volume volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm
  convert h using 1
  funext q j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have e : Fin.last n = Fin.natAdd n (0 : Fin 1) := rfl
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_same]
    rw [e]
    simp only [joinVec, Fin.append_right]
  · have e : i.castSucc = Fin.castAdd 1 i := rfl
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    rw [← Fin.succAbove_last_apply i, Fin.insertNth_apply_succAbove, Fin.succAbove_last_apply, e]
    simp only [joinVec, Fin.append_left]

private theorem marginal_slice {n : ℕ} (g : Vec (n + 1) → ℝ) (t : ℝ) :
    marginalDensity g (Fin.natAdd n 0) t = ∫ x : Vec n, g (joinVec x (fun _ : Fin 1 => t)) := by
  unfold marginalDensity
  let e : Fin n ≃ {j : Fin (n + 1) // j ≠ Fin.natAdd n 0} := finSuccAboveEquiv (Fin.last n)
  rw [← (mp_comp e).integral_comp (mp_comp_emb e)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change g _ = g _
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · unfold insertCoord
    rw [dite_eq_right (natAdd_ne_castAdd i (0 : Fin 1))]
    simp only [joinVec, Fin.append_left]
    refine congrArg y (Subtype.ext ?_)
    exact (Fin.succAbove_last_apply i).symm
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [insertCoord, joinVec]

theorem joinVec_combo {n : ℕ} (x y : Vec n) (z w a b : ℝ) :
    a • joinVec x (fun _ : Fin 1 => z) + b • joinVec y (fun _ : Fin 1 => w) =
      joinVec (a • x + b • y) (fun _ : Fin 1 => a * z + b * w) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [joinVec]

def Jn {n : ℕ} (z : ℝ) (x : Vec n) : Vec (n + 1) := joinVec x (fun _ : Fin 1 => z)

theorem measurable_Jn {n : ℕ} : Measurable (fun q : ℝ × Vec n => Jn q.1 q.2) :=
  (slice_mp n).measurable

/-- One Prékopa--Leindler step between two horizontal slices. -/
private theorem slice_step {n : ℕ} {f : Vec (n + 1) → ℝ} (hf : LogConcaveDensity f)
    (hfm : Measurable f) (u : Vec n) {l : ℝ} (h0 : 0 < l) (h1 : l ≤ 1 / 2) (z w : ℝ) :
    (∫⁻ x : Vec n, {x : Vec n | 60 ≤ l * eucInner u x}.indicator
        (fun x => ENNReal.ofReal ((l * eucInner u x) ^ 2) * ENNReal.ofReal (f (Jn z x))) x) ^ l *
      (∫⁻ x : Vec n, {x : Vec n | -2 ≤ eucInner u x}.indicator
        (fun x => ENNReal.ofReal (f (Jn w x))) x) ^ (1 - l) ≤
      ∫⁻ x : Vec n, ENNReal.ofReal ((eucInner u x + 2) ^ 2 / 60) *
        ENNReal.ofReal (f (Jn (l * z + (1 - l) * w) x)) := by
  have hu := measurable_eucInner u
  have hJ : ∀ t : ℝ, Measurable (fun x : Vec n => ENNReal.ofReal (f (Jn t x))) := fun t =>
    (hfm.comp (measurable_Jn.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  refine PDE.PrekopaLeindlerProof.ennreal_vec n h0 (by linarith) ?_ ?_ ?_ ?_
  · exact (((hu.const_mul l).pow_const 2).ennreal_ofReal.mul (hJ z)).indicator
      (measurableSet_le measurable_const (hu.const_mul l))
  · exact (hJ w).indicator (measurableSet_le measurable_const hu)
  · exact (((hu.add_const 2).pow_const 2).div_const 60).ennreal_ofReal.mul (hJ _)
  · intro x y
    by_cases hx : 60 ≤ l * eucInner u x
    swap
    · rw [indicator_of_notMem (by exact hx), ENNReal.zero_rpow_of_pos h0, zero_mul]
      exact zero_le
    by_cases hy : -2 ≤ eucInner u y
    swap
    · rw [indicator_of_notMem (a := y) (by exact hy),
        ENNReal.zero_rpow_of_pos (by linarith : 0 < 1 - l), mul_zero]
      exact zero_le
    rw [indicator_of_mem (by exact hx), indicator_of_mem (a := y) (by exact hy),
      ENNReal.mul_rpow_of_nonneg _ _ h0.le, mul_assoc]
    refine mul_le_mul' ?_ ?_
    · rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) h0.le]
      apply ENNReal.ofReal_le_ofReal
      rw [eucInner_combo]
      set a := l * eucInner u x with ha
      have hv : a ≤ a + (1 - l) * eucInner u y + 2 := by nlinarith
      have h2 : (a ^ 2) ^ l ≤ a := by
        calc (a ^ 2) ^ l ≤ (a ^ 2) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by nlinarith) h1
          _ = a := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
      refine h2.trans ?_
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    · refine (ennreal_logConcave hf h0 (by linarith) _ _).trans (le_of_eq ?_)
      rw [Jn, Jn, Jn, joinVec_combo]

private theorem slice_lintegral {n : ℕ} {F : Vec (n + 1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ t : ℝ, ∫⁻ x : Vec n, F (Jn t x)) = ∫⁻ w, F w := by
  rw [← (slice_mp n).lintegral_comp hF]
  exact (lintegral_prod _ (hF.comp (slice_mp n).measurable).aemeasurable).symm

private theorem Jn_left {n : ℕ} (z : ℝ) (x : Vec n) : splitLeft (n := n) (k := 1) (Jn z x) = x := by
  funext i; simp [splitLeft, Jn, joinVec]

private theorem left_moments {n : ℕ} {f : Vec (n + 1) → ℝ} (hf : IsotropicLogConcave f)
    (u : Vec n) (hu : eucSqNorm u = 1) :
    Integrable (fun w => eucInner u (splitLeft (n := n) (k := 1) w) * f w) ∧
    Integrable (fun w => eucInner u (splitLeft (n := n) (k := 1) w) ^ 2 * f w) ∧
    (∫ w, eucInner u (splitLeft (n := n) (k := 1) w) * f w) = 0 ∧
    (∫ w, eucInner u (splitLeft (n := n) (k := 1) w) ^ 2 * f w) = 1 := by
  have h2 : ∀ i j, Integrable (fun w : Vec (n + 1) => w i * w j * f w) := by
    intro i j
    refine ((integrable_coord_sq hf i).add (integrable_coord_sq hf j)).mono'
      ((((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable).mul
        hf.integrable.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg w), Pi.add_apply, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg w)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (w i + w j), sq_nonneg (w i - w j), sq_nonneg (w i),
      sq_nonneg (w j)]
  have h1 : ∀ i, Integrable (fun w : Vec (n + 1) => w i * f w) := by
    intro i
    refine (hf.integrable.add (integrable_coord_sq hf i)).mono'
      ((measurable_pi_apply i).aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg w), Pi.add_apply]
    have : |w i| ≤ 1 + w i ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w i + 1), sq_nonneg (w i - 1)]
    nlinarith [hf.nonneg w]
  have e1 : (fun w => eucInner u (splitLeft (n := n) (k := 1) w) * f w) =
      fun w => ∑ i : Fin n, u i * (w (Fin.castAdd 1 i) * f w) := by
    funext w
    simp only [eucInner, splitLeft, Finset.sum_mul, mul_assoc]
  have e2 : (fun w => eucInner u (splitLeft (n := n) (k := 1) w) ^ 2 * f w) =
      fun w => ∑ i : Fin n, ∑ j : Fin n,
        u i * u j * (w (Fin.castAdd 1 i) * w (Fin.castAdd 1 j) * f w) := by
    funext w
    simp only [eucInner, splitLeft, pow_two, Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]
  refine ⟨integrable_finsetSum _ fun i _ => (h1 _).const_mul _,
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h2 _ _).const_mul _,
    ?_, ?_⟩
  · rw [integral_finsetSum _ fun i _ => (h1 _).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hf.mean_zero, mul_zero]
  · rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h2 _ _).const_mul _]
    rw [← hu]
    unfold eucSqNorm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (h2 _ _).const_mul _, Finset.sum_eq_single i]
    · rw [integral_const_mul, hf.cov_eq_id, ite_eq_left rfl]; ring
    · intro j _ hj
      rw [integral_const_mul, hf.cov_eq_id, ite_eq_right, mul_zero]
      exact fun h => hj (by simpa using h.symm)
    · simp

private theorem lint_aff {K : ℝ → ℝ≥0∞} (hK : Measurable K) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫⁻ w, K (a + c * w)) = ENNReal.ofReal |c⁻¹| * ∫⁻ t, K t := by
  have h3 : Measurable (fun t => K (a + t)) := hK.comp (measurable_const_add _)
  have h := lintegral_map (μ := volume) h3 (measurable_const_mul c)
  rw [Real.map_volume_mul_left hc.ne', lintegral_smul_measure, lintegral_add_left_eq_self K a] at h
  exact h.symm

theorem eucInner_smul_left {n : ℕ} (c : ℝ) (x y : Vec n) :
    eucInner (c • x) y = c * eucInner x y := by
  unfold eucInner
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

private theorem ofReal_int_le {N : ℕ} {g : Vec N → ℝ} (hg : Integrable g) :
    ENNReal.ofReal (∫ x, g x) ≤ ∫⁻ x, ENNReal.ofReal (g x) := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le
private theorem slice_tail {n : ℕ} {f : Vec (n + 1) → ℝ} (hf : IsotropicLogConcave f)
    (hfm : Measurable f) (u : Vec n) (hu : eucSqNorm u = 1) {l H : ℝ} (h0 : 0 < l)
    (h1 : l ≤ 1 / 2) (hH0 : 0 < H) (hH : ∀ t, marginalDensity f (Fin.natAdd n 0) t ≤ H) (z : ℝ) :
    (∫⁻ x : Vec n, {x : Vec n | 60 ≤ l * eucInner u x}.indicator
        (fun x => ENNReal.ofReal ((l * eucInner u x) ^ 2) * ENNReal.ofReal (f (Jn z x))) x) ^ l ≤
      ENNReal.ofReal (1 / 3) * ENNReal.ofReal H ^ l := by
  obtain ⟨i1, i2, m1, m2⟩ := left_moments hf u hu
  have hum := measurable_eucInner u
  have hsl : Measurable (splitLeft : Vec (n + 1) → Vec n) := measurable_splitLeft (k := 1)
  have hl1 : 0 < 1 - l := by linarith
  set B := ∫⁻ x : Vec n, {x : Vec n | 60 ≤ l * eucInner u x}.indicator
        (fun x => ENNReal.ofReal ((l * eucInner u x) ^ 2) * ENNReal.ofReal (f (Jn z x))) x
  let A : ℝ → ℝ≥0∞ := fun w => ∫⁻ x : Vec n, {x : Vec n | -2 ≤ eucInner u x}.indicator
        (fun x => ENNReal.ofReal (f (Jn w x))) x
  let KF : Vec (n + 1) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal ((eucInner u (splitLeft (n := n) (k := 1) w) + 2) ^ 2 / 60) *
      ENNReal.ofReal (f w)
  have hKF : Measurable KF :=
    ((((hum.comp hsl).add_const 2).pow_const 2).div_const 60).ennreal_ofReal.mul
      hfm.ennreal_ofReal
  let K : ℝ → ℝ≥0∞ := fun t => ∫⁻ x : Vec n, KF (Jn t x)
  have hKm : Measurable K := (hKF.comp measurable_Jn).lintegral_prod_right'
  have hKtot : ∫⁻ t, K t = ENNReal.ofReal (1 / 12) := by
    rw [show (∫⁻ t, K t) = ∫⁻ w, KF w from slice_lintegral hKF]
    have : ∀ w, KF w = ENNReal.ofReal ((1 / 60) *
        (eucInner u (splitLeft (n := n) (k := 1) w) ^ 2 * f w +
          4 * (eucInner u (splitLeft (n := n) (k := 1) w) * f w) + 4 * f w)) := by
      intro w
      change ENNReal.ofReal _ * ENNReal.ofReal _ = _
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp only [this]
    have hi := ((i2.add (i1.const_mul 4)).add (hf.integrable.const_mul 4)).const_mul (1 / 60)
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_const_mul, integral_add3 i2 (i1.const_mul 4) (hf.integrable.const_mul 4),
        integral_const_mul, integral_const_mul, m1, m2, hf.mass]
      norm_num
    · exact hi
    · refine ae_of_all _ fun w => ?_
      have : (1 / 60 : ℝ) * (eucInner u (splitLeft (n := n) (k := 1) w) ^ 2 * f w +
          4 * (eucInner u (splitLeft (n := n) (k := 1) w) * f w) + 4 * f w) =
          (eucInner u (splitLeft (n := n) (k := 1) w) + 2) ^ 2 * f w / 60 := by ring
      have h5 := hf.nonneg w
      change (0 : ℝ) ≤ 1 / 60 * _
      rw [this]
      positivity
  have hKaff : ∫⁻ w, K (l * z + (1 - l) * w) ≤ ENNReal.ofReal (1 / 6) := by
    have e := lint_aff hKm (l * z) hl1
    rw [e, hKtot, ← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have : |(1 - l)⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.2 hl1), inv_le_comm₀ hl1 (by norm_num)]; linarith
    linarith
  have hAtot : ENNReal.ofReal (1 / 2) ≤ ∫⁻ w, A w := by
    let AF : Vec (n + 1) → ℝ≥0∞ := {w | -2 ≤ eucInner u (splitLeft (n := n) (k := 1) w)}.indicator
      (fun w => ENNReal.ofReal (f w))
    have hAF : Measurable AF := hfm.ennreal_ofReal.indicator
      (measurableSet_le measurable_const (hum.comp hsl))
    have eA : ∀ w x, AF (Jn w x) = {x : Vec n | -2 ≤ eucInner u x}.indicator
        (fun x => ENNReal.ofReal (f (Jn w x))) x := by
      intro w x
      simp only [AF, indicator, mem_ofPred_eq, Jn_left]
    have e : ∫⁻ w, A w = ∫⁻ w, AF w := by
      rw [← slice_lintegral hAF]
      simp only [eA]; rfl
    rw [e]
    have hq : ∀ w, ENNReal.ofReal (f w -
        eucInner u (splitLeft (n := n) (k := 1) w) ^ 2 * f w / 4) ≤ AF w := by
      intro w
      by_cases hw : -2 ≤ eucInner u (splitLeft (n := n) (k := 1) w)
      · rw [show AF w = ENNReal.ofReal (f w) from indicator_of_mem (by exact hw) _]
        apply ENNReal.ofReal_le_ofReal
        have := mul_nonneg (sq_nonneg (eucInner u (splitLeft (n := n) (k := 1) w))) (hf.nonneg w)
        linarith
      · rw [ENNReal.ofReal_of_nonpos]
        · exact zero_le
        · push Not at hw
          have : 4 ≤ eucInner u (splitLeft (n := n) (k := 1) w) ^ 2 := by nlinarith
          nlinarith [hf.nonneg w]
    refine le_trans ?_ (lintegral_mono hq)
    have hi := hf.integrable.sub (i2.div_const 4)
    refine le_trans ?_ (ofReal_int_le hi)
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub hf.integrable (i2.div_const 4), integral_div, m2, hf.mass]
    norm_num
  have hAle : ∀ᵐ w, A w ≤ ENNReal.ofReal H := by
    have hfi : Integrable (fun q : ℝ × Vec n => f (Jn q.1 q.2)) (volume.prod volume) :=
      (slice_mp n).integrable_comp_of_integrable hf.integrable
    filter_upwards [hfi.prod_right_ae] with w hw
    calc A w ≤ ∫⁻ x : Vec n, ENNReal.ofReal (f (Jn w x)) :=
          lintegral_mono fun x => indicator_le_self _ _ x
      _ = ENNReal.ofReal (∫ x : Vec n, f (Jn w x)) :=
          (ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ fun x => hf.nonneg _)).symm
      _ ≤ ENNReal.ofReal H := by
          apply ENNReal.ofReal_le_ofReal
          have := hH w
          rwa [marginal_slice] at this
  have hstep : ∀ᵐ w, B ^ l * A w ≤ ENNReal.ofReal H ^ l * K (l * z + (1 - l) * w) := by
    filter_upwards [hAle] with w hw
    have hs := slice_step hf.toLogConcaveDensity hfm u h0 h1 z w
    have hK : (∫⁻ x : Vec n, ENNReal.ofReal ((eucInner u x + 2) ^ 2 / 60) *
        ENNReal.ofReal (f (Jn (l * z + (1 - l) * w) x))) = K (l * z + (1 - l) * w) := by
      simp only [K, KF, Jn_left]
    rw [hK] at hs
    have hA : A w = A w ^ l * A w ^ (1 - l) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ h0.le hl1.le]; simp
    calc B ^ l * A w = A w ^ l * (B ^ l * A w ^ (1 - l)) := by
          conv_lhs => rw [hA]
          ring
      _ ≤ ENNReal.ofReal H ^ l * K (l * z + (1 - l) * w) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hw h0.le) hs
  have hAm : Measurable A := by
    have : Measurable (Function.uncurry fun (w : ℝ) (x : Vec n) =>
        {x : Vec n | -2 ≤ eucInner u x}.indicator (fun x => ENNReal.ofReal (f (Jn w x))) x) := by
      have h3 := (hfm.comp measurable_Jn).ennreal_ofReal.indicator
        (measurableSet_le (measurable_const (a := (-2 : ℝ)))
          (hum.comp (measurable_snd : Measurable (Prod.snd : ℝ × Vec n → Vec n))))
      exact h3
    exact this.lintegral_prod_right'
  have hint := lintegral_mono_ae hstep
  have hKc : Measurable (fun w => K (l * z + (1 - l) * w)) :=
    hKm.comp ((measurable_const_mul (1 - l)).const_add (l * z))
  rw [lintegral_const_mul _ hAm, lintegral_const_mul _ hKc] at hint
  have hfin : B ^ l * ENNReal.ofReal (1 / 2) ≤
      ENNReal.ofReal H ^ l * ENNReal.ofReal (1 / 6) :=
    (mul_le_mul' le_rfl hAtot).trans (hint.trans (mul_le_mul' le_rfl hKaff))
  have h2 : ENNReal.ofReal (1 / 2) * ENNReal.ofReal 2 = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  calc B ^ l = B ^ l * ENNReal.ofReal (1 / 2) * ENNReal.ofReal 2 := by
        rw [mul_assoc, h2, mul_one]
    _ ≤ ENNReal.ofReal H ^ l * ENNReal.ofReal (1 / 6) * ENNReal.ofReal 2 :=
        mul_le_mul' hfin le_rfl
    _ = _ := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (by norm_num), mul_comm]
        norm_num

private theorem slice_half {n : ℕ} {f : Vec (n + 1) → ℝ} (hf : IsotropicLogConcave f)
    (hfm : Measurable f) (u : Vec n) (hu : eucSqNorm u = 1) {H : ℝ} (hH0 : 0 < H)
    (hH : ∀ t, marginalDensity f (Fin.natAdd n 0) t ≤ H) (z : ℝ)
    (hi : Integrable (fun x : Vec n => f (Jn z x)))
    (hp : 0 < marginalDensity f (Fin.natAdd n 0) z) :
    (∫⁻ x : Vec n, ENNReal.ofReal ((max (eucInner u x) 0) ^ 2 * f (Jn z x))) ≤
      ENNReal.ofReal (3601 * (2 + Real.log (H / marginalDensity f (Fin.natAdd n 0) z)) ^ 2 *
        marginalDensity f (Fin.natAdd n 0) z) := by
  set p := marginalDensity f (Fin.natAdd n 0) z with hpdef
  set r := Real.log (H / p) with hr
  have hr0 : 0 ≤ r := Real.log_nonneg (by rw [le_div_iff₀ hp]; simpa using hH z)
  have h2r : 0 < 2 + r := by linarith
  let l := (2 + r)⁻¹
  have h0 : 0 < l := inv_pos.2 h2r
  have h1 : l ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have ht := slice_tail hf hfm u hu h0 h1 hH0 hH z
  set B := ∫⁻ x : Vec n, {x : Vec n | 60 ≤ l * eucInner u x}.indicator
        (fun x => ENNReal.ofReal ((l * eucInner u x) ^ 2) * ENNReal.ofReal (f (Jn z x))) x
  have hB : B ≤ ENNReal.ofReal p := by
    have h3 := ENNReal.rpow_le_rpow ht h2r.le
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ h2r.le, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ h2r.ne', ENNReal.rpow_one, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) h2r.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)] at h3
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 : (1 / 3 : ℝ) ^ (2 + r) ≤ Real.exp (-1) ^ (2 + r) := by
      refine Real.rpow_le_rpow (by norm_num) ?_ h2r.le
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
    have h5 : Real.exp (-1) ^ (2 + r) ≤ p / H := by
      rw [← Real.exp_mul]
      have : p / H = Real.exp (-r) := by
        rw [Real.exp_neg, hr, Real.exp_log (div_pos hH0 hp), inv_div]
      rw [this]
      exact Real.exp_le_exp.2 (by linarith)
    calc (1 / 3 : ℝ) ^ (2 + r) * H ≤ p / H * H :=
          mul_le_mul_of_nonneg_right (h4.trans h5) hH0.le
      _ = p := div_mul_cancel₀ _ hH0.ne'
  have hmass : ∫⁻ x : Vec n, ENNReal.ofReal (f (Jn z x)) = ENNReal.ofReal p := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => hf.nonneg _), hpdef,
      marginal_slice]
    rfl
  have hJ : Measurable (fun x : Vec n => ENNReal.ofReal (f (Jn z x))) :=
    (hfm.comp (measurable_Jn.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  have hpt : ∀ x : Vec n, ENNReal.ofReal ((max (eucInner u x) 0) ^ 2 * f (Jn z x)) ≤
      ENNReal.ofReal ((2 + r) ^ 2) * (ENNReal.ofReal 3600 * ENNReal.ofReal (f (Jn z x)) +
        {x : Vec n | 60 ≤ l * eucInner u x}.indicator
        (fun x => ENNReal.ofReal ((l * eucInner u x) ^ 2) * ENNReal.ofReal (f (Jn z x))) x) := by
    intro x
    have hfx := hf.nonneg (Jn z x)
    have hs : eucInner u x = (2 + r) * (l * eucInner u x) := by
      rw [← mul_assoc, mul_inv_cancel₀ h2r.ne', one_mul]
    by_cases hx : 60 ≤ l * eucInner u x
    · rw [indicator_of_mem (by exact hx), ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hpos : 0 ≤ eucInner u x := by rw [hs]; nlinarith
      rw [max_eq_left hpos]
      have : eucInner u x ^ 2 = (2 + r) ^ 2 * (l * eucInner u x) ^ 2 := by
        conv_lhs => rw [hs]
        ring
      rw [this]
      nlinarith [mul_nonneg (sq_nonneg (2 + r)) hfx]
    · rw [indicator_of_notMem (by exact hx), add_zero, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      push Not at hx
      have hm : max (eucInner u x) 0 ≤ (2 + r) * 60 := by
        refine max_le ?_ (by positivity)
        rw [hs]; exact mul_le_mul_of_nonneg_left hx.le h2r.le
      have hm2 : (max (eucInner u x) 0) ^ 2 ≤ ((2 + r) * 60) ^ 2 :=
        pow_le_pow_left₀ (le_max_right _ _) hm 2
      calc _ ≤ ((2 + r) * 60) ^ 2 * f (Jn z x) := mul_le_mul_of_nonneg_right hm2 hfx
        _ = _ := by ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hJ.const_mul _),
    lintegral_const_mul _ hJ, hmass]
  calc _ ≤ ENNReal.ofReal ((2 + r) ^ 2) *
        (ENNReal.ofReal 3600 * ENNReal.ofReal p + ENNReal.ofReal p) :=
        mul_le_mul' le_rfl (add_le_add le_rfl hB)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) hp.le,
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; ring

private theorem eucInner_neg_left {n : ℕ} (u x : Vec n) : eucInner (-u) x = -eucInner u x := by
  simp [eucInner, Finset.sum_neg_distrib]

private theorem slice_second {n : ℕ} {f : Vec (n + 1) → ℝ} (hf : IsotropicLogConcave f)
    (hfm : Measurable f) (u : Vec n) (hu : eucSqNorm u = 1) {H : ℝ} (hH0 : 0 < H)
    (hH : ∀ t, marginalDensity f (Fin.natAdd n 0) t ≤ H) (z : ℝ)
    (hi : Integrable (fun x : Vec n => f (Jn z x)))
    (hp : 0 < marginalDensity f (Fin.natAdd n 0) z) :
    Integrable (fun x : Vec n => eucInner u x ^ 2 * f (Jn z x)) ∧
    (∫ x : Vec n, eucInner u x ^ 2 * f (Jn z x)) ≤
      7202 * (2 + Real.log (H / marginalDensity f (Fin.natAdd n 0) z)) ^ 2 *
        marginalDensity f (Fin.natAdd n 0) z := by
  have a := slice_half hf hfm u hu hH0 hH z hi hp
  have b := slice_half hf hfm (-u) (by rw [eucSqNorm_neg, hu]) hH0 hH z hi hp
  set D := 3601 * (2 + Real.log (H / marginalDensity f (Fin.natAdd n 0) z)) ^ 2 *
        marginalDensity f (Fin.natAdd n 0) z
  have hD : 0 ≤ D := by positivity
  have hJ : Measurable (fun x : Vec n => f (Jn z x)) :=
    hfm.comp (measurable_Jn.comp (measurable_const.prodMk measurable_id))
  have hum := measurable_eucInner u
  have hle : (∫⁻ x : Vec n, ENNReal.ofReal (eucInner u x ^ 2 * f (Jn z x))) ≤
      ENNReal.ofReal (D + D) := by
    rw [ENNReal.ofReal_add hD hD]
    refine le_trans ?_ (add_le_add a b)
    have hmm : Measurable (fun x : Vec n =>
        ENNReal.ofReal (max (eucInner u x) 0 ^ 2 * f (Jn z x))) :=
      (((hum.max measurable_const).pow_const 2).mul hJ).ennreal_ofReal
    rw [← lintegral_add_left hmm]
    refine lintegral_mono fun x => ?_
    have hfx := hf.nonneg (Jn z x)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [eucInner_neg_left, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hfx
    rcases le_total 0 (eucInner u x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; simp
    · rw [max_eq_right h, max_eq_left (by linarith)]; simp
  have hnn : 0 ≤ᵐ[volume] fun x : Vec n => eucInner u x ^ 2 * f (Jn z x) :=
    ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hf.nonneg _)
  have hms : AEStronglyMeasurable (fun x : Vec n => eucInner u x ^ 2 * f (Jn z x)) volume :=
    ((hum.pow_const 2).mul hJ).aestronglyMeasurable
  refine ⟨⟨hms, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hms]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans ?_
    rw [ENNReal.toReal_ofReal (by linarith)]
    simp only [D]
    linarith

/-- **Section 4, eq. (4.4):** Conditional mean and covariance operator norm bound
`|m_z| + ‖Cov(μ_z)‖_op^{1/2} ≤ C (1 + r(z))` via Prékopa–Leindler on `χ(z)`. -/
theorem conditional_moment_bound :
    ∃ (d₀ C : ℝ), 0 < d₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (V : Vec (n + 1) → ℝ) (α β : ℝ),
        SmoothStrongPotential V α β →
        IsotropicLogConcave (fun w => Real.exp (-V w)) →
        let p := marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)
        scalarDeficit p ≤ d₀ →
        let r : ℝ → ℝ := fun z => Real.log (densitySup p / p z)
        ∀ z : ℝ,
          Real.sqrt (eucSqNorm (sliceMean V p z)) ≤ C * (1 + r z) ∧
          ∀ u : Vec n, eucSqNorm u = 1 →
            (∫ x, (eucInner u (x - sliceMean V p z)) ^ 2 * sliceDensity V p z x) ≤
              (C * (1 + r z)) ^ 2 := by
  refine ⟨1, 170, one_pos, by norm_num, fun n hn V α β hV hf => ?_⟩
  intro p _ r z
  let f : Vec (n + 1) → ℝ := fun w => Real.exp (-V w)
  have hfm : Measurable f := (Real.continuous_exp.comp hV.smooth.continuous.neg).measurable
  obtain ⟨hH0, hH, -⟩ :=
    scalar_deficit_identity (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  have hps : p z = ∫ x : Vec n, f (Jn z x) := marginal_slice f z
  by_cases hi : Integrable (fun x : Vec n => f (Jn z x))
  swap
  · have hp0 : p z = 0 := by rw [hps, integral_undef hi]
    have hq : ∀ x, sliceDensity V p z x = 0 := fun x => by simp [sliceDensity, hp0]
    have hr : r z = 0 := by simp [r, hp0]
    have hm : sliceMean V p z = 0 := by funext i; simp [sliceMean, hq]
    rw [hr, hm]
    constructor
    · rw [eucSqNorm_zero, Real.sqrt_zero]; norm_num
    · intro u _
      simp only [hq, mul_zero, integral_zero]
      norm_num
  have hp : 0 < p z := by rw [hps]; exact integral_exp_pos hi
  have hr0 : 0 ≤ r z := Real.log_nonneg (by rw [le_div_iff₀ hp]; simpa using hH z)
  have hq : ∀ x, sliceDensity V p z x = f (Jn z x) / p z := fun x => rfl
  have hqi : Integrable (sliceDensity V p z) := hi.div_const _
  have hq0 : ∀ x, 0 ≤ sliceDensity V p z x := fun x =>
    div_nonneg (Real.exp_pos _).le hp.le
  have hq1 : ∫ x, sliceDensity V p z x = 1 := by
    simp only [hq]
    rw [integral_div, ← hps, div_self hp.ne']
  set D := 7202 * (2 + r z) ^ 2 with hD
  have hsec : ∀ u : Vec n, eucSqNorm u = 1 →
      Integrable (fun x => eucInner u x ^ 2 * sliceDensity V p z x) ∧
      (∫ x, eucInner u x ^ 2 * sliceDensity V p z x) ≤ D := by
    intro u hu
    obtain ⟨a, b⟩ := slice_second hf hfm u hu hH0 hH z hi hp
    have e : (fun x => eucInner u x ^ 2 * sliceDensity V p z x) =
        fun x => eucInner u x ^ 2 * f (Jn z x) / p z := by
      funext x; rw [hq, mul_div_assoc]
    rw [e]
    refine ⟨a.div_const _, ?_⟩
    rw [integral_div, div_le_iff₀ hp]
    exact b
  have hcoord : ∀ i : Fin n, Integrable (fun x : Vec n => x i * sliceDensity V p z x) := by
    intro i
    have h1 := (hsec (Pi.single i 1) (by
      simp [eucSqNorm, Pi.single_apply, ite_pow])).1
    have h2 : ∀ x : Vec n, eucInner (Pi.single i 1) x = x i := fun x => by
      simp [eucInner, Pi.single_apply]
    simp only [h2] at h1
    refine (hqi.add h1).mono'
      ((measurable_pi_apply i).aestronglyMeasurable.mul hqi.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq0 x), Pi.add_apply]
    have : |x i| ≤ 1 + x i ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i + 1), sq_nonneg (x i - 1)]
    nlinarith [hq0 x]
  have hlin : ∀ u : Vec n, Integrable (fun x => eucInner u x * sliceDensity V p z x) ∧
      (∫ x, eucInner u x * sliceDensity V p z x) = eucInner u (sliceMean V p z) := by
    intro u
    have e : (fun x => eucInner u x * sliceDensity V p z x) =
        fun x => ∑ i : Fin n, u i * (x i * sliceDensity V p z x) := by
      funext x; simp only [eucInner, Finset.sum_mul, mul_assoc]
    rw [e]
    refine ⟨integrable_finsetSum _ fun i _ => (hcoord i).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun i _ => (hcoord i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hvar : ∀ u : Vec n, eucSqNorm u = 1 →
      (∫ x, (eucInner u (x - sliceMean V p z)) ^ 2 * sliceDensity V p z x) =
        (∫ x, eucInner u x ^ 2 * sliceDensity V p z x) - eucInner u (sliceMean V p z) ^ 2 := by
    intro u hu
    set a := eucInner u (sliceMean V p z) with ha
    have e : (fun x => (eucInner u (x - sliceMean V p z)) ^ 2 * sliceDensity V p z x) =
        fun x => eucInner u x ^ 2 * sliceDensity V p z x +
          -2 * a * (eucInner u x * sliceDensity V p z x) + a ^ 2 * sliceDensity V p z x := by
      funext x
      have : eucInner u (x - sliceMean V p z) = eucInner u x - a := by
        simp only [ha, eucInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [this]; ring
    rw [e, integral_add3 (hsec u hu).1 ((hlin u).1.const_mul _) (hqi.const_mul _),
      integral_const_mul, integral_const_mul, (hlin u).2, hq1, ← ha]
    ring
  have hDC : D ≤ (170 * (1 + r z)) ^ 2 := by rw [hD]; nlinarith
  have hvn : ∀ u : Vec n,
      0 ≤ ∫ x, (eucInner u (x - sliceMean V p z)) ^ 2 * sliceDensity V p z x := fun u =>
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hq0 x)
  constructor
  · refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans ?_ hDC⟩
    by_cases h0 : eucSqNorm (sliceMean V p z) = 0
    · rw [h0]; positivity
    have hpos : 0 < eucSqNorm (sliceMean V p z) :=
      lt_of_le_of_ne (eucSqNorm_nonneg _) (Ne.symm h0)
    set N := eucSqNorm (sliceMean V p z) with hN
    let u : Vec n := (Real.sqrt N)⁻¹ • sliceMean V p z
    have hu : eucSqNorm u = 1 := by
      rw [eucSqNorm_smul, inv_pow, Real.sq_sqrt hpos.le, ← hN, inv_mul_cancel₀ h0]
    have hum : eucInner u (sliceMean V p z) ^ 2 = N := by
      have : eucInner u (sliceMean V p z) = (Real.sqrt N)⁻¹ * N := by
        rw [show eucInner u (sliceMean V p z) = _ from eucInner_smul_left _ _ _, eucInner_self]
      rw [this, mul_pow, inv_pow, Real.sq_sqrt hpos.le]
      field_simp
    have h1 := hvn u
    rw [hvar u hu, hum] at h1
    linarith [(hsec u hu).2]
  · intro u hu
    rw [hvar u hu]
    nlinarith [(hsec u hu).2, sq_nonneg (eucInner u (sliceMean V p z))]

/-- Log-concavity with a quadratic gain `κ`. -/
def StrongLC {N : ℕ} (κ : ℝ) (g : Vec N → ℝ) : Prop :=
  ∀ x y : Vec N, ∀ t : ℝ, 0 < t → t < 1 →
    g x ^ (1 - t) * g y ^ t * Real.exp (κ / 2 * (t * (1 - t)) * eucSqNorm (x - y)) ≤
      g ((1 - t) • x + t • y)

/-! ### Laplace transforms of measures with all exponential moments -/

def ExpInt {N : ℕ} (w : Vec N → ℝ) : Prop :=
  ∀ r : ℝ, Integrable (fun x : Vec N => Real.exp (r * ‖x‖) * w x)

def Lap {N : ℕ} (w : Vec N → ℝ) (y : Vec N) : ℝ :=
  ∫ x : Vec N, Real.exp (eucInner x y) * w x

def dualV {N : ℕ} (x : Vec N) : Vec N →L[ℝ] ℝ :=
  ∑ i : Fin N, x i • (ContinuousLinearMap.proj i : Vec N →L[ℝ] ℝ)

private theorem dualV_apply {N : ℕ} (x v : Vec N) : dualV x v = eucInner x v := by
  have h : (∑ i : Fin N, x i • (ContinuousLinearMap.proj i : Vec N →L[ℝ] ℝ)) v =
      ∑ i : Fin N, x i * v i := by
    first
      | simp
      | (rw [_root_.sum_apply]
         rfl)
  exact h

private theorem continuous_dualV {N : ℕ} : Continuous (dualV : Vec N → Vec N →L[ℝ] ℝ) := by
  change Continuous (fun x : Vec N =>
    ∑ i : Fin N, x i • (ContinuousLinearMap.proj i : Vec N →L[ℝ] ℝ))
  first
    | fun_prop
    | exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const

private theorem continuous_inner_left {N : ℕ} (y : Vec N) :
    Continuous (fun x : Vec N => eucInner x y) := by
  unfold eucInner
  fun_prop

private theorem eucInner_abs_le {N : ℕ} (x y : Vec N) :
    |eucInner x y| ≤ (N : ℝ) * ‖x‖ * ‖y‖ := by
  unfold eucInner
  calc |∑ i : Fin N, x i * y i| ≤ ∑ i : Fin N, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, ‖x‖ * ‖y‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (abs_nonneg _)
          (norm_nonneg _)
    _ = (N : ℝ) * ‖x‖ * ‖y‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private theorem dualV_norm_le {N : ℕ} (x : Vec N) : ‖dualV x‖ ≤ (N : ℝ) * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Nat.cast_nonneg N) (norm_nonneg x)) fun v => ?_
  rw [dualV_apply, Real.norm_eq_abs]
  exact eucInner_abs_le x v

private theorem expInt_meas {N : ℕ} {w : Vec N → ℝ} (hw : ExpInt w) :
    AEStronglyMeasurable w volume := by
  have h := (hw 0).aestronglyMeasurable
  simpa using h

private theorem lap_int {N : ℕ} {w : Vec N → ℝ} (hw : ExpInt w) (y : Vec N) :
    Integrable (fun x : Vec N => Real.exp (eucInner x y) * w x) := by
  refine (hw ((N : ℝ) * ‖y‖)).norm.mono'
    ((Real.continuous_exp.comp (continuous_inner_left y)).aestronglyMeasurable.mul
      (expInt_meas hw)) (ae_of_all _ fun x => ?_)
  have h1 : eucInner x y ≤ (N : ℝ) * ‖y‖ * ‖x‖ := by
    have h2 := (le_abs_self _).trans (eucInner_abs_le x y)
    linarith
  simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1) (abs_nonneg _)

private theorem lap_dom {N : ℕ} (w : Vec N → ℝ) {R : ℝ} (x z : Vec N) (hz : ‖z‖ ≤ R) :
    ‖(Real.exp (eucInner x z) * w x) • dualV x‖ ≤
      (N : ℝ) * ‖Real.exp (((N : ℝ) * R + 1) * ‖x‖) * w x‖ := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have k2 := dualV_norm_le x
  have k3 : ‖x‖ ≤ Real.exp ‖x‖ := by linarith [Real.add_one_le_exp ‖x‖]
  have k4 : eucInner x z ≤ (N : ℝ) * R * ‖x‖ := by
    have h1 := (le_abs_self _).trans (eucInner_abs_le x z)
    have h2 := mul_le_mul_of_nonneg_left hz (mul_nonneg hN (norm_nonneg x))
    linarith
  have k5 : Real.exp (eucInner x z) * ‖x‖ ≤ Real.exp (((N : ℝ) * R + 1) * ‖x‖) := by
    calc Real.exp (eucInner x z) * ‖x‖ ≤ Real.exp ((N : ℝ) * R * ‖x‖) * Real.exp ‖x‖ :=
          mul_le_mul (Real.exp_le_exp.2 k4) k3 (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  rw [norm_smul]
  simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
  calc Real.exp (eucInner x z) * |w x| * ‖dualV x‖
      ≤ Real.exp (eucInner x z) * |w x| * ((N : ℝ) * ‖x‖) :=
        mul_le_mul_of_nonneg_left k2 (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    _ = (N : ℝ) * |w x| * (Real.exp (eucInner x z) * ‖x‖) := by ring
    _ ≤ (N : ℝ) * |w x| * Real.exp (((N : ℝ) * R + 1) * ‖x‖) :=
        mul_le_mul_of_nonneg_left k5 (mul_nonneg hN (abs_nonneg _))
    _ = _ := by ring

private theorem lap_meas' {N : ℕ} {w : Vec N → ℝ} (hw : ExpInt w) (y : Vec N) :
    AEStronglyMeasurable (fun x : Vec N => (Real.exp (eucInner x y) * w x) • dualV x) volume :=
  (lap_int hw y).aestronglyMeasurable.smul continuous_dualV.aestronglyMeasurable

private theorem lap_hasFDerivAt {N : ℕ} {w : Vec N → ℝ} (hw : ExpInt w) (y : Vec N) :
    HasFDerivAt (Lap w) (∫ x : Vec N, (Real.exp (eucInner x y) * w x) • dualV x) y := by
  change HasFDerivAt (fun z : Vec N => ∫ x : Vec N, Real.exp (eucInner x z) * w x) _ y
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun z x => Real.exp (eucInner x z) * w x)
    (F' := fun z x => (Real.exp (eucInner x z) * w x) • dualV x)
    (bound := fun x => (N : ℝ) * ‖Real.exp (((N : ℝ) * (‖y‖ + 1) + 1) * ‖x‖) * w x‖)
    (Metric.ball_mem_nhds y one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun z => (lap_int hw z).aestronglyMeasurable
  · exact lap_int hw y
  · exact lap_meas' hw y
  · refine ae_of_all _ fun x z hz => ?_
    refine lap_dom w x z ?_
    have h1 : ‖z - y‖ < 1 := by
      rw [← dist_eq_norm]
      exact hz
    have h2 : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
      simpa using norm_add_le (z - y) y
    linarith
  · exact (hw _).norm.const_mul _
  · refine ae_of_all _ fun x z _ => ?_
    have h0 : (fun z : Vec N => eucInner x z) = fun z => dualV x z :=
      funext fun z => (dualV_apply x z).symm
    have h1 : HasFDerivAt (fun z : Vec N => eucInner x z) (dualV x) z := by
      rw [h0]
      exact (dualV x).hasFDerivAt
    refine (h1.exp.mul_const (w x)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    change w x * (Real.exp (eucInner x z) * dualV x v) =
      Real.exp (eucInner x z) * w x * dualV x v
    ring

private theorem lap_fderiv_apply {N : ℕ} {w : Vec N → ℝ} (hw : ExpInt w) (y v : Vec N) :
    fderiv ℝ (Lap w) y v = Lap (fun x => eucInner x v * w x) y := by
  have hi : Integrable (fun x : Vec N => (Real.exp (eucInner x y) * w x) • dualV x) :=
    ((hw ((N : ℝ) * ‖y‖ + 1)).norm.const_mul (N : ℝ)).mono' (lap_meas' hw y)
      (ae_of_all _ fun x => lap_dom w x y le_rfl)
  rw [(lap_hasFDerivAt hw y).fderiv, ContinuousLinearMap.integral_apply hi v]
  change _ = ∫ x : Vec N, Real.exp (eucInner x y) * (eucInner x v * w x)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change Real.exp (eucInner x y) * w x * dualV x v = _
  rw [dualV_apply]
  ring

private theorem expInt_mul {N : ℕ} {w : Vec N → ℝ} (hw : ExpInt w) (v : Vec N) :
    ExpInt (fun x => eucInner x v * w x) := by
  unfold ExpInt
  intro r
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc : Continuous (fun x : Vec N => Real.exp (r * ‖x‖)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_norm)
  refine ((hw (r + 1)).norm.const_mul ((N : ℝ) * ‖v‖)).mono'
    (hc.aestronglyMeasurable.mul
      ((continuous_inner_left v).aestronglyMeasurable.mul (expInt_meas hw)))
    (ae_of_all _ fun x => ?_)
  have k1 := eucInner_abs_le x v
  have k3 : ‖x‖ ≤ Real.exp ‖x‖ := by linarith [Real.add_one_le_exp ‖x‖]
  have k4 : Real.exp (r * ‖x‖) * |eucInner x v| ≤
      (N : ℝ) * ‖v‖ * Real.exp ((r + 1) * ‖x‖) := by
    calc Real.exp (r * ‖x‖) * |eucInner x v|
        ≤ Real.exp (r * ‖x‖) * ((N : ℝ) * ‖x‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left k1 (Real.exp_pos _).le
      _ = (N : ℝ) * ‖v‖ * Real.exp (r * ‖x‖) * ‖x‖ := by ring
      _ ≤ (N : ℝ) * ‖v‖ * Real.exp (r * ‖x‖) * Real.exp ‖x‖ :=
          mul_le_mul_of_nonneg_left k3
            (mul_nonneg (mul_nonneg hN (norm_nonneg _)) (Real.exp_pos _).le)
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
  calc Real.exp (r * ‖x‖) * (|eucInner x v| * |w x|)
      = Real.exp (r * ‖x‖) * |eucInner x v| * |w x| := by ring
    _ ≤ (N : ℝ) * ‖v‖ * Real.exp ((r + 1) * ‖x‖) * |w x| :=
        mul_le_mul_of_nonneg_right k4 (abs_nonneg _)
    _ = _ := by ring

private theorem lap_contDiff_nat {N : ℕ} (m : ℕ) :
    ∀ w : Vec N → ℝ, ExpInt w → ContDiff ℝ m (Lap w) := by
  induction m with
  | zero =>
    intro w hw
    rw [Nat.cast_zero]
    exact contDiff_zero.2
      (continuous_iff_continuousAt.2 fun y => (lap_hasFDerivAt hw y).continuousAt)
  | succ m ih =>
    intro w hw
    first
      | rw [Nat.cast_succ]
      | push_cast
    refine contDiff_succ_iff_fderiv.2 ⟨fun y => (lap_hasFDerivAt hw y).differentiableAt,
      fun h => absurd h (by
        first
          | exact WithTop.natCast_ne_top _
          | simp
          | exact WithTop.coe_ne_top), contDiff_clm_apply_iff.2 fun v => ?_⟩
    have e : (fun y => fderiv ℝ (Lap w) y v) = Lap (fun x => eucInner x v * w x) :=
      funext fun y => lap_fderiv_apply hw y v
    rw [e]
    exact ih _ (expInt_mul hw v)

private theorem lap_contDiff {N : ℕ} {w : Vec N → ℝ} (hw : ExpInt w) : ContDiff ℝ ∞ (Lap w) :=
  contDiff_infty.2 fun m => lap_contDiff_nat m w hw

/-- The logarithm of a Laplace transform is convex. -/
private theorem lap_convex {N : ℕ} {w : Vec N → ℝ} (hw : ExpInt w) (h0 : ∀ x, 0 ≤ w x)
    (hpos : ∀ y, 0 < Lap w y) : ConvexOn ℝ univ (fun y => Real.log (Lap w y)) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
  obtain ⟨P, hP⟩ : ∃ P, Real.exp P = Lap w y := ⟨_, Real.exp_log (hpos y)⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Real.exp Q = Lap w z := ⟨_, Real.exp_log (hpos z)⟩
  change Real.log (Lap w (a • y + b • z)) ≤ a * Real.log (Lap w y) + b * Real.log (Lap w z)
  rw [← hP, ← hQ, Real.log_exp, Real.log_exp, Real.log_le_iff_le_exp (hpos _)]
  have hpt : ∀ x : Vec N, Real.exp (eucInner x (a • y + b • z)) * w x ≤
      Real.exp (a * P + b * Q) * (a * (Real.exp (-P) * (Real.exp (eucInner x y) * w x)) +
        b * (Real.exp (-Q) * (Real.exp (eucInner x z) * w x))) := by
    intro x
    have h : Real.exp (a * (eucInner x y - P) + b * (eucInner x z - Q)) ≤
        a * Real.exp (eucInner x y - P) + b * Real.exp (eucInner x z - Q) :=
      convexOn_exp.2 (mem_univ (eucInner x y - P)) (mem_univ (eucInner x z - Q)) ha hb hab
    have e1 : Real.exp (a * eucInner x y + b * eucInner x z) = Real.exp (a * P + b * Q) *
        Real.exp (a * (eucInner x y - P) + b * (eucInner x z - Q)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (eucInner x y - P) = Real.exp (-P) * Real.exp (eucInner x y) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (eucInner x z - Q) = Real.exp (-Q) * Real.exp (eucInner x z) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e2, e3] at h
    rw [eucInner_combo, e1, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (h0 x))
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    ring
  have iy := ((lap_int hw y).const_mul (Real.exp (-P))).const_mul a
  have iz := ((lap_int hw z).const_mul (Real.exp (-Q))).const_mul b
  have hv : (∫ x : Vec N, Real.exp (a * P + b * Q) *
      (a * (Real.exp (-P) * (Real.exp (eucInner x y) * w x)) +
        b * (Real.exp (-Q) * (Real.exp (eucInner x z) * w x)))) =
      Real.exp (a * P + b * Q) * (a * (Real.exp (-P) * Lap w y) +
        b * (Real.exp (-Q) * Lap w z)) := by
    rw [integral_const_mul, integral_add iy iz]
    simp only [integral_const_mul]
    rfl
  have hR : Integrable (fun x : Vec N => Real.exp (a * P + b * Q) *
      (a * (Real.exp (-P) * (Real.exp (eucInner x y) * w x)) +
        b * (Real.exp (-Q) * (Real.exp (eucInner x z) * w x)))) :=
    (iy.add iz).const_mul _
  have h := integral_mono (lap_int hw (a • y + b • z)) hR hpt
  have u1 : Real.exp (-P) * Lap w y = 1 := by
    rw [← hP, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have u2 : Real.exp (-Q) * Lap w z = 1 := by
    rw [← hQ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine le_trans h (le_of_eq ?_)
  refine hv.trans ?_
  rw [u1, u2, mul_one, mul_one, hab, mul_one]

/-! ### Hessian bounds from convexity along lines -/

private theorem clm_sum {N : ℕ} (L : Vec N →L[ℝ] ℝ) (v : Vec N) :
    L v = ∑ i, v i * L (stdBasis i) := by
  have h : v = ∑ i, v i • (stdBasis i : Vec N) := by
    funext k
    simp [stdBasis, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

private theorem line_deriv {N : ℕ} {V : Vec N → ℝ} (hV : Differentiable ℝ V) (x v : Vec N)
    (t : ℝ) : HasDerivAt (fun s : ℝ => V (x + s • v))
      (∑ i, v i * partialDeriv V i (x + t • v)) t := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    have h : HasDerivAt (fun s : ℝ => x + s • v) ((1 : ℝ) • v) t :=
      ((hasDerivAt_id' t).smul_const v).const_add x
    rwa [one_smul] at h
  have h2 : HasDerivAt (fun s : ℝ => V (x + s • v)) (fderiv ℝ V (x + t • v) v) t :=
    (hV (x + t • v)).hasFDerivAt.comp_hasDerivAt t h1
  exact h2.congr_deriv (clm_sum _ v)

private theorem differentiable_partial {N : ℕ} {V : Vec N → ℝ} (hV : ContDiff ℝ ∞ V)
    (i : Fin N) : Differentiable ℝ (partialDeriv V i) := by
  have h : ContDiff ℝ 1 (fderiv ℝ V) := by
    first
      | exact (contDiff_infty.1 hV 2).fderiv_right (by norm_num)
      | exact (contDiff_infty.1 hV 2).fderiv_right (by simp [one_add_one_eq_two])
      | exact hV.fderiv_right (by simp)
      | exact hV.fderiv_right (mod_cast le_top)
  have h3 : ContDiff ℝ 1 (fun x => fderiv ℝ V x (stdBasis i)) := h.clm_apply contDiff_const
  exact h3.differentiable (by simp)

private theorem line_hess {N : ℕ} {V : Vec N → ℝ} (hV : ContDiff ℝ ∞ V) (x v : Vec N) :
    HasDerivAt (fun t : ℝ => ∑ i, v i * partialDeriv V i (x + t • v))
      (∑ i, ∑ j, v i * hessMat V x i j * v j) 0 := by
  have h : ∀ i, HasDerivAt (fun t : ℝ => v i * partialDeriv V i (x + t • v))
      (v i * ∑ j, v j * partialDeriv (partialDeriv V i) j (x + (0 : ℝ) • v)) 0 := fun i =>
    (line_deriv (differentiable_partial hV i) x v 0).const_mul (v i)
  have h2 : HasDerivAt (fun t : ℝ => ∑ i, v i * partialDeriv V i (x + t • v))
      (∑ i, v i * ∑ j, v j * partialDeriv (partialDeriv V i) j (x + (0 : ℝ) • v)) 0 := by
    first
      | exact HasDerivAt.fun_sum fun i _ => h i
      | exact HasDerivAt.sum fun i _ => h i
  refine h2.congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
  rw [zero_smul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change v i * (v j * partialDeriv (partialDeriv V i) j x) =
    v i * partialDeriv (partialDeriv V i) j x * v j
  ring

private theorem convex_second {ψ ψ' : ℝ → ℝ} {h : ℝ} (hc : ConvexOn ℝ univ ψ)
    (h1 : ∀ t, HasDerivAt ψ (ψ' t) t) (h2 : HasDerivAt ψ' h 0) : 0 ≤ h := by
  have hm : ∀ s t, s < t → ψ' s ≤ ψ' t := by
    intro s t hst
    have e : ∀ u, deriv ψ u = ψ' u := fun u => (h1 u).deriv
    first
      | exact (hc.le_slope_of_hasDerivAt (mem_univ s) (mem_univ t) hst (h1 s)).trans
          (hc.slope_le_of_hasDerivAt (mem_univ s) (mem_univ t) hst (h1 t))
      | (rw [← e s, ← e t]
         exact hc.monotoneOn_deriv (fun u _ => (h1 u).differentiableAt) (mem_univ s)
          (mem_univ t) hst.le)
  have h3 := hasDerivAt_iff_tendsto_slope.1 h2
  refine ge_of_tendsto' h3 fun t => ?_
  rw [slope_def_field]
  rcases lt_trichotomy t 0 with ht | ht | ht
  · exact div_nonneg_of_nonpos (by linarith [hm t 0 ht]) (by linarith)
  · rw [ht]
    simp
  · exact div_nonneg (by linarith [hm 0 t ht]) (by linarith)

private theorem sq_line {N : ℕ} (x v : Vec N) (t : ℝ) :
    eucSqNorm (x + t • v) = eucSqNorm x + t * (2 * eucInner x v) + t ^ 2 * eucSqNorm v := by
  rw [eucSqNorm_add, eucSqNorm_smul, eucInner_comm x (t • v), eucInner_smul_left,
    eucInner_comm v x]
  ring

private theorem hess_of_convex {N : ℕ} {V : Vec N → ℝ} (hV : ContDiff ℝ ∞ V) {σ c : ℝ}
    (hc : ConvexOn ℝ univ (fun y : Vec N => σ * V y + c * eucSqNorm y)) (x v : Vec N) :
    0 ≤ σ * (∑ i, ∑ j, v i * hessMat V x i j * v j) + 2 * c * eucSqNorm v := by
  have hψ : ConvexOn ℝ univ (fun t : ℝ => σ * V (x + t • v) +
      c * (eucSqNorm x + t * (2 * eucInner x v) + t ^ 2 * eucSqNorm v)) := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    have h := hc.2 (mem_univ (x + s • v)) (mem_univ (x + t • v)) ha hb hab
    have e2 : a • (x + s • v) + b • (x + t • v) = x + (a • s + b • t) • v := by
      obtain rfl : b = 1 - a := by linarith
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e2] at h
    simp only [sq_line] at h
    exact h
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => σ * V (x + t • v) +
      c * (eucSqNorm x + t * (2 * eucInner x v) + t ^ 2 * eucSqNorm v))
      ((fun t : ℝ => σ * (∑ i, v i * partialDeriv V i (x + t • v)) +
        c * (2 * eucInner x v + 2 * t * eucSqNorm v)) t) t := by
    intro t
    have a1 := (line_deriv (hV.differentiable (by simp)) x v t).const_mul σ
    have b1 := ((hasDerivAt_id' t).mul_const (2 * eucInner x v)).const_add (eucSqNorm x)
    have b2 := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul_const (eucSqNorm v)
    have b3 : HasDerivAt (fun t : ℝ =>
        c * (eucSqNorm x + t * (2 * eucInner x v) + t * t * eucSqNorm v))
        (c * (1 * (2 * eucInner x v) + (1 * t + t * 1) * eucSqNorm v)) t :=
      (b1.add b2).const_mul c
    have b4 : HasDerivAt (fun t : ℝ =>
        c * (eucSqNorm x + t * (2 * eucInner x v) + t ^ 2 * eucSqNorm v))
        (c * (2 * eucInner x v + 2 * t * eucSqNorm v)) t := by
      have e : (fun t : ℝ =>
          c * (eucSqNorm x + t * (2 * eucInner x v) + t ^ 2 * eucSqNorm v)) = fun t : ℝ =>
          c * (eucSqNorm x + t * (2 * eucInner x v) + t * t * eucSqNorm v) :=
        funext fun t => by ring
      rw [e]
      exact b3.congr_deriv (by ring)
    exact a1.add b4
  have h2 : HasDerivAt (fun t : ℝ => σ * (∑ i, v i * partialDeriv V i (x + t • v)) +
        c * (2 * eucInner x v + 2 * t * eucSqNorm v))
      (σ * (∑ i, ∑ j, v i * hessMat V x i j * v j) + c * (2 * eucSqNorm v)) 0 := by
    have b1 := (line_hess hV x v).const_mul σ
    have b0 := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (eucSqNorm v)).const_add
      (2 * eucInner x v)
    have b2 : HasDerivAt (fun t : ℝ => c * (2 * eucInner x v + 2 * t * eucSqNorm v))
        (c * (2 * 1 * eucSqNorm v)) 0 := b0.const_mul c
    exact b1.add (b2.congr_deriv (by ring))
  have h3 := convex_second hψ h1 h2
  linarith

private theorem quad_one {N : ℕ} (c : ℝ) (v : Vec N) :
    ∑ i : Fin N, ∑ j : Fin N, v i * (c • (1 : Matrix (Fin N) (Fin N) ℝ)) i j * v j =
      c * eucSqNorm v := by
  unfold eucSqNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    ring
  · intro j _ hj
    rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hj), smul_eq_mul]
    ring
  · intro h
    exact absurd (Finset.mem_univ i) h

private theorem potential_of_convex {N : ℕ} {V : Vec N → ℝ} {α β : ℝ} (h0 : 0 < α)
    (hab : α ≤ β) (hV : ContDiff ℝ ∞ V)
    (hl : ConvexOn ℝ univ (fun y : Vec N => 1 * V y + (-α / 2) * eucSqNorm y))
    (hu : ConvexOn ℝ univ (fun y : Vec N => (-1) * V y + (β / 2) * eucSqNorm y)) :
    SmoothStrongPotential V α β := by
  refine ⟨h0, hab, hV, fun x v => ?_, fun x v => ?_⟩
  · rw [quad_one]
    have h := hess_of_convex hV hl x v
    linarith
  · rw [quad_one]
    have h := hess_of_convex hV hu x v
    linarith

private theorem sq_combo {N : ℕ} (y z : Vec N) (t : ℝ) :
    eucSqNorm ((1 - t) • y + t • z) = (1 - t) * eucSqNorm y + t * eucSqNorm z -
      t * (1 - t) * eucSqNorm (y - z) := by
  unfold eucSqNorm
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem convex_of_strongLC {N : ℕ} {V : Vec N → ℝ} {α : ℝ}
    (h : StrongLC α (fun y => Real.exp (-V y))) :
    ConvexOn ℝ univ (fun y : Vec N => 1 * V y + (-α / 2) * eucSqNorm y) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  change 1 * V ((1 - b) • y + b • z) + (-α / 2) * eucSqNorm ((1 - b) • y + b • z) ≤
    (1 - b) * (1 * V y + (-α / 2) * eucSqNorm y) + b * (1 * V z + (-α / 2) * eucSqNorm z)
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · rw [← hb0]
    simp
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · obtain rfl : b = 1 := by linarith
    simp
  have key : Real.exp (-V y) ^ (1 - b) * Real.exp (-V z) ^ b *
      Real.exp (α / 2 * (b * (1 - b)) * eucSqNorm (y - z)) ≤
        Real.exp (-V ((1 - b) • y + b • z)) := h y z b hb0 (by linarith)
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at key
  rw [sq_combo]
  linarith

/-! ### Gaussian smoothing: the potential -/

private theorem norm_sq_le_euc {N : ℕ} (x : Vec N) : ‖x‖ ^ 2 ≤ eucSqNorm x := by
  have h : ‖x‖ ≤ Real.sqrt (eucSqNorm x) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  calc ‖x‖ ^ 2 ≤ Real.sqrt (eucSqNorm x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = eucSqNorm x := Real.sq_sqrt (eucSqNorm_nonneg x)

def gK (N : ℕ) (δ : ℝ) : ℝ := Real.sqrt ((1 + δ) / (2 * Real.pi * δ)) ^ N

/-- For `δ > 0`, density of `(X + √δ G) / √(1 + δ)` for `X` of density `g` and independent standard Gaussian `G`. -/
def gH {N : ℕ} (δ : ℝ) (g : Vec N → ℝ) (y : Vec N) : ℝ :=
  gK N δ * ∫ x : Vec N, g x * Real.exp (-eucSqNorm (Real.sqrt (1 + δ) • y - x) / (2 * δ))

def gw {N : ℕ} (δ : ℝ) (g : Vec N → ℝ) (x : Vec N) : ℝ :=
  g x * Real.exp (-eucSqNorm x / (2 * δ))

def gV {N : ℕ} (δ : ℝ) (g : Vec N → ℝ) (y : Vec N) : ℝ :=
  -Real.log (gK N δ) + (1 + δ) / δ / 2 * eucSqNorm y -
    Real.log (Lap (gw δ g) ((Real.sqrt (1 + δ) / δ) • y))

theorem gK_pos {N : ℕ} {δ : ℝ} (hδ : 0 < δ) : 0 < gK N δ := by
  unfold gK
  have h : 0 < (1 + δ) / (2 * Real.pi * δ) := by positivity
  exact pow_pos (Real.sqrt_pos.2 h) N

private theorem gw_expInt {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec N → ℝ}
    (hg : LogConcaveDensity g) : ExpInt (gw δ g) := by
  unfold ExpInt
  intro r
  have c1 : Continuous (fun x : Vec N => Real.exp (r * ‖x‖)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_norm)
  have c2 : Continuous (fun x : Vec N => Real.exp (-eucSqNorm x / (2 * δ))) :=
    Real.continuous_exp.comp (continuous_eucSqNorm.neg.div_const _)
  refine (hg.integrable.const_mul (Real.exp (r ^ 2 * δ / 2))).mono'
    (c1.aestronglyMeasurable.mul
      (hg.integrable.aestronglyMeasurable.mul c2.aestronglyMeasurable))
    (ae_of_all _ fun x => ?_)
  have hx := hg.nonneg x
  have hS := norm_sq_le_euc x
  have hexp : r * ‖x‖ + -eucSqNorm x / (2 * δ) ≤ r ^ 2 * δ / 2 := by
    have e : r ^ 2 * δ / 2 - (r * ‖x‖ + -eucSqNorm x / (2 * δ)) =
        ((r * δ - ‖x‖) ^ 2 + (eucSqNorm x - ‖x‖ ^ 2)) / (2 * δ) := by
      field_simp <;> ring
    have h1 : 0 ≤ ((r * δ - ‖x‖) ^ 2 + (eucSqNorm x - ‖x‖ ^ 2)) / (2 * δ) :=
      div_nonneg (add_nonneg (sq_nonneg _) (sub_nonneg.2 hS)) (by positivity)
    rw [← e] at h1
    exact sub_nonneg.1 h1
  unfold gw
  rw [Real.norm_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg hx (Real.exp_pos _).le))]
  calc Real.exp (r * ‖x‖) * (g x * Real.exp (-eucSqNorm x / (2 * δ)))
      = Real.exp (r * ‖x‖ + -eucSqNorm x / (2 * δ)) * g x := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (r ^ 2 * δ / 2) * g x :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp) hx

private theorem gw_nonneg {N : ℕ} {δ : ℝ} {g : Vec N → ℝ} (hg : LogConcaveDensity g)
    (x : Vec N) : 0 ≤ gw δ g x := mul_nonneg (hg.nonneg x) (Real.exp_pos _).le

private theorem gw_lap_pos {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec N → ℝ}
    (hg : LogConcaveDensity g) (y : Vec N) : 0 < Lap (gw δ g) y := by
  have hnn : ∀ x : Vec N, 0 ≤ Real.exp (eucInner x y) * gw δ g x := fun x =>
    mul_nonneg (Real.exp_pos _).le (gw_nonneg hg x)
  refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg hnn (lap_int (gw_expInt hδ hg) y)).1 h0.symm
  have h3 : g =ᵐ[volume] fun _ => 0 := by
    filter_upwards [h1] with x hx
    have hx' : Real.exp (eucInner x y) * (g x * Real.exp (-eucSqNorm x / (2 * δ))) = 0 := hx
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hx').resolve_left (Real.exp_ne_zero _))).resolve_right
      (Real.exp_ne_zero _)
  have h4 := integral_congr_ae h3
  rw [hg.mass] at h4
  simp at h4

theorem exp_gV {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec N → ℝ}
    (hg : LogConcaveDensity g) (y : Vec N) : Real.exp (-gV δ g y) = gH δ g y := by
  have ha : Real.sqrt (1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
  have e1 : -gV δ g y = Real.log (gK N δ) + (-((1 + δ) / δ / 2 * eucSqNorm y) +
      Real.log (Lap (gw δ g) ((Real.sqrt (1 + δ) / δ) • y))) := by
    unfold gV; ring
  rw [e1, Real.exp_add, Real.exp_add, Real.exp_log (gK_pos hδ),
    Real.exp_log (gw_lap_pos hδ hg _)]
  unfold gH Lap
  rw [← integral_const_mul (Real.exp (-((1 + δ) / δ / 2 * eucSqNorm y)))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change Real.exp (-((1 + δ) / δ / 2 * eucSqNorm y)) *
    (Real.exp (eucInner x ((Real.sqrt (1 + δ) / δ) • y)) *
      (g x * Real.exp (-eucSqNorm x / (2 * δ)))) =
    g x * Real.exp (-eucSqNorm (Real.sqrt (1 + δ) • y - x) / (2 * δ))
  have e2 : -eucSqNorm (Real.sqrt (1 + δ) • y - x) / (2 * δ) =
      -((1 + δ) / δ / 2 * eucSqNorm y) + (eucInner x ((Real.sqrt (1 + δ) / δ) • y) +
        -eucSqNorm x / (2 * δ)) := by
    rw [eucSqNorm_sub, eucSqNorm_smul, eucInner_smul_left, eucInner_comm x, eucInner_smul_left,
      ha]
    ring
  rw [e2, Real.exp_add, Real.exp_add]
  ring

private theorem quad_gain {N : ℕ} {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (a : ℝ) (Y X : Vec N) :
    κ * a ^ 2 / (1 + κ * δ) * eucSqNorm Y ≤
      κ * eucSqNorm X + eucSqNorm (a • Y - X) / δ := by
  have hc : 0 < 1 + κ * δ := by positivity
  have hc' : 1 + κ * δ ≠ 0 := hc.ne'
  have hδ' : δ ≠ 0 := hδ.ne'
  unfold eucSqNorm
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e : κ * X i ^ 2 + (a * Y i - X i) ^ 2 / δ - κ * a ^ 2 / (1 + κ * δ) * Y i ^ 2 =
      ((1 + κ * δ) * X i - a * Y i) ^ 2 / (δ * (1 + κ * δ)) := by
    field_simp <;> ring
  have h : 0 ≤ ((1 + κ * δ) * X i - a * Y i) ^ 2 / (δ * (1 + κ * δ)) := by positivity
  rw [← e] at h
  exact sub_nonneg.1 h

private theorem gauss_integrable {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec N → ℝ}
    (hg : LogConcaveDensity g) (p : Vec N) :
    Integrable (fun x : Vec N => g x * Real.exp (-eucSqNorm (p - x) / (2 * δ))) := by
  have c : Continuous (fun x : Vec N => Real.exp (-eucSqNorm (p - x) / (2 * δ))) :=
    Real.continuous_exp.comp
      ((continuous_eucSqNorm.comp (continuous_const.sub continuous_id)).neg.div_const _)
  refine hg.integrable.mono'
    (hg.integrable.aestronglyMeasurable.mul c.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hg.nonneg x) (Real.exp_pos _).le)]
  refine mul_le_of_le_one_right (hg.nonneg x) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (eucSqNorm_nonneg _)) (by positivity)

/-- Pointwise inequality behind the strong log-concavity of the Gaussian smoothing. -/
private theorem gauss_pointwise {N : ℕ} {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) {g : Vec N → ℝ}
    (hg : LogConcaveDensity g) (hs : StrongLC κ g) (a : ℝ) (y z x₁ x₂ : Vec N) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) :
    (g x₁ * Real.exp (-eucSqNorm (a • y - x₁) / (2 * δ))) ^ (1 - t) *
      (g x₂ * Real.exp (-eucSqNorm (a • z - x₂) / (2 * δ))) ^ t ≤
      g ((1 - t) • x₁ + t • x₂) * Real.exp (-eucSqNorm (a • ((1 - t) • y + t • z) -
        ((1 - t) • x₁ + t • x₂)) / (2 * δ)) *
        Real.exp (-(κ * a ^ 2 / (1 + κ * δ) / 2 * (t * (1 - t)) * eucSqNorm (y - z))) := by
  have hτ : 0 < t * (1 - t) := mul_pos h0 (by linarith)
  have hgx := hs x₁ x₂ t h0 h1
  have hq := quad_gain hκ hδ a (y - z) (x₁ - x₂)
  have v1 : a • ((1 - t) • y + t • z) - ((1 - t) • x₁ + t • x₂) =
      (1 - t) • (a • y - x₁) + t • (a • z - x₂) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have v2 : (a • y - x₁) - (a • z - x₂) = a • (y - z) - (x₁ - x₂) := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [v1, sq_combo, v2]
  rw [Real.mul_rpow (hg.nonneg _) (Real.exp_pos _).le,
    Real.mul_rpow (hg.nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
  set G := g ((1 - t) • x₁ + t • x₂)
  set S₁ := eucSqNorm (a • y - x₁)
  set S₂ := eucSqNorm (a • z - x₂)
  set S₃ := eucSqNorm (a • (y - z) - (x₁ - x₂))
  set DX := eucSqNorm (x₁ - x₂)
  set DY := eucSqNorm (y - z)
  set α := κ * a ^ 2 / (1 + κ * δ)
  set u := g x₁ ^ (1 - t) * g x₂ ^ t with hu
  have hu0 : 0 ≤ u := mul_nonneg (Real.rpow_nonneg (hg.nonneg _) _)
    (Real.rpow_nonneg (hg.nonneg _) _)
  have e1 : g x₁ ^ (1 - t) * Real.exp (-S₁ / (2 * δ) * (1 - t)) *
      (g x₂ ^ t * Real.exp (-S₂ / (2 * δ) * t)) =
      u * Real.exp (-S₁ / (2 * δ) * (1 - t) + -S₂ / (2 * δ) * t) := by
    rw [Real.exp_add, hu]; ring
  have e2 : G * Real.exp (-((1 - t) * S₁ + t * S₂ - t * (1 - t) * S₃) / (2 * δ)) *
      Real.exp (-(α / 2 * (t * (1 - t)) * DY)) =
      G * Real.exp (-((1 - t) * S₁ + t * S₂ - t * (1 - t) * S₃) / (2 * δ) +
        -(α / 2 * (t * (1 - t)) * DY)) := by
    rw [Real.exp_add]; ring
  rw [e1, e2]
  have hle : κ / 2 * (t * (1 - t)) * DX +
      (-((1 - t) * S₁ + t * S₂ - t * (1 - t) * S₃) / (2 * δ) +
        -(α / 2 * (t * (1 - t)) * DY)) ≥ -S₁ / (2 * δ) * (1 - t) + -S₂ / (2 * δ) * t := by
    have e : κ / 2 * (t * (1 - t)) * DX +
        (-((1 - t) * S₁ + t * S₂ - t * (1 - t) * S₃) / (2 * δ) +
          -(α / 2 * (t * (1 - t)) * DY)) - (-S₁ / (2 * δ) * (1 - t) + -S₂ / (2 * δ) * t) =
        t * (1 - t) / 2 * (κ * DX + S₃ / δ - α * DY) := by
      ring
    have h2 : 0 ≤ t * (1 - t) / 2 * (κ * DX + S₃ / δ - α * DY) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  calc u * Real.exp (-S₁ / (2 * δ) * (1 - t) + -S₂ / (2 * δ) * t)
      ≤ u * Real.exp (κ / 2 * (t * (1 - t)) * DX +
        (-((1 - t) * S₁ + t * S₂ - t * (1 - t) * S₃) / (2 * δ) +
          -(α / 2 * (t * (1 - t)) * DY))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) hu0
    _ = u * Real.exp (κ / 2 * (t * (1 - t)) * DX) *
        Real.exp (-((1 - t) * S₁ + t * S₂ - t * (1 - t) * S₃) / (2 * δ) +
          -(α / 2 * (t * (1 - t)) * DY)) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hgx (Real.exp_pos _).le

theorem gH_strongLC {N : ℕ} {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) {g : Vec N → ℝ}
    (hg : LogConcaveDensity g) (hs : StrongLC κ g) :
    StrongLC (κ * Real.sqrt (1 + δ) ^ 2 / (1 + κ * δ)) (gH δ g) := by
  unfold StrongLC
  intro y z t h0 h1
  let Φ : Vec N → Vec N → ℝ := fun y x =>
    g x * Real.exp (-eucSqNorm (Real.sqrt (1 + δ) • y - x) / (2 * δ))
  have hΦ0 : ∀ y x, 0 ≤ Φ y x := fun y x => mul_nonneg (hg.nonneg x) (Real.exp_pos _).le
  have hΦi : ∀ y, Integrable (Φ y) := fun y => gauss_integrable hδ hg (Real.sqrt (1 + δ) • y)
  have hJ0 : ∀ y, 0 ≤ ∫ x, Φ y x := fun y => integral_nonneg (hΦ0 y)
  have hH : ∀ y, gH δ g y = gK N δ * ∫ x, Φ y x := fun y => rfl
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = κ * Real.sqrt (1 + δ) ^ 2 / (1 + κ * δ) / 2 *
    (t * (1 - t)) * eucSqNorm (y - z) := ⟨_, rfl⟩
  have hm : ∀ y, AEMeasurable (fun x => ENNReal.ofReal (Φ y x)) := fun y =>
    (hΦi y).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hki : Integrable (fun x => Φ ((1 - t) • y + t • z) x * Real.exp (-E)) :=
    (hΦi _).mul_const _
  have et : 1 - (1 - t) = t := by ring
  have key := pl_ae (l := 1 - t) (by linarith) (by linarith) (hm y) (hm z)
    hki.aestronglyMeasurable.aemeasurable.ennreal_ofReal (by
      intro x₁ x₂
      rw [et, ENNReal.ofReal_rpow_of_nonneg (hΦ0 _ _) (by linarith),
        ENNReal.ofReal_rpow_of_nonneg (hΦ0 _ _) h0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hΦ0 _ _) _)]
      apply ENNReal.ofReal_le_ofReal
      rw [hE]
      exact gauss_pointwise hκ hδ hg hs (Real.sqrt (1 + δ)) y z x₁ x₂ h0 h1)
  rw [et, ← ofReal_integral_eq_lintegral_ofReal (hΦi y) (ae_of_all _ (hΦ0 y)),
    ← ofReal_integral_eq_lintegral_ofReal (hΦi z) (ae_of_all _ (hΦ0 z)),
    ← ofReal_integral_eq_lintegral_ofReal hki
      (ae_of_all _ fun x => mul_nonneg (hΦ0 _ x) (Real.exp_pos _).le),
    ENNReal.ofReal_rpow_of_nonneg (hJ0 _) (by linarith),
    ENNReal.ofReal_rpow_of_nonneg (hJ0 _) h0.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hJ0 _) _), integral_mul_const,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hJ0 _) (Real.exp_pos _).le)] at key
  rw [hH, hH, hH, ← hE]
  have hK := gK_pos (N := N) hδ
  rw [Real.mul_rpow hK.le (hJ0 _), Real.mul_rpow hK.le (hJ0 _)]
  have hKK : gK N δ ^ (1 - t) * gK N δ ^ t = gK N δ := by
    rw [← Real.rpow_add hK]; simp
  have hEE : Real.exp (-E) * Real.exp E = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc _ = gK N δ ^ (1 - t) * gK N δ ^ t *
        (((∫ x, Φ y x) ^ (1 - t) * (∫ x, Φ z x) ^ t) * Real.exp E) := by ring
    _ ≤ gK N δ * (((∫ x, Φ ((1 - t) • y + t • z) x) * Real.exp (-E)) * Real.exp E) := by
        rw [hKK]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right key (Real.exp_pos _).le) hK.le
    _ = _ := by rw [mul_assoc (∫ x, Φ ((1 - t) • y + t • z) x), hEE, mul_one]

theorem gauss_potential {N : ℕ} {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) {g : Vec N → ℝ}
    (hg : LogConcaveDensity g) (hs : StrongLC κ g) :
    SmoothStrongPotential (gV δ g) (κ * Real.sqrt (1 + δ) ^ 2 / (1 + κ * δ)) ((1 + δ) / δ) := by
  have ha : Real.sqrt (1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
  have hw := gw_expInt hδ hg
  have hc : 0 < 1 + κ * δ := by positivity
  refine potential_of_convex ?_ ?_ ?_ ?_ ?_
  · rw [ha]; positivity
  · rw [ha, div_le_div_iff₀ hc hδ]
    nlinarith
  · have c1 : ContDiff ℝ ∞ (fun y : Vec N => eucSqNorm y) := by
      unfold eucSqNorm
      first
        | fun_prop
        | exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2
    have c2 : ContDiff ℝ ∞ (fun y : Vec N => (Real.sqrt (1 + δ) / δ) • y) :=
      contDiff_id.const_smul _
    have c3 : ContDiff ℝ ∞ (fun y : Vec N =>
        Lap (gw δ g) ((Real.sqrt (1 + δ) / δ) • y)) := (lap_contDiff hw).comp c2
    change ContDiff ℝ ∞ (fun y : Vec N => -Real.log (gK N δ) +
      (1 + δ) / δ / 2 * eucSqNorm y -
        Real.log (Lap (gw δ g) ((Real.sqrt (1 + δ) / δ) • y)))
    exact (contDiff_const.add (contDiff_const.mul c1)).sub
      (c3.log fun y => (gw_lap_pos hδ hg _).ne')
  · refine convex_of_strongLC ?_
    have e : (fun y => Real.exp (-gV δ g y)) = gH δ g := funext fun y => exp_gV hδ hg y
    rw [e]
    exact gH_strongLC hκ hδ hg hs
  · have e : (fun y : Vec N => (-1) * gV δ g y + (1 + δ) / δ / 2 * eucSqNorm y) = fun y =>
        Real.log (gK N δ) + Real.log (Lap (gw δ g) ((Real.sqrt (1 + δ) / δ) • y)) := by
      funext y
      unfold gV
      ring
    rw [e]
    refine ⟨convex_univ, fun y _ z _ s t hs' ht hst => ?_⟩
    have h : Real.log (Lap (gw δ g) (s • ((Real.sqrt (1 + δ) / δ) • y) +
        t • ((Real.sqrt (1 + δ) / δ) • z))) ≤
        s * Real.log (Lap (gw δ g) ((Real.sqrt (1 + δ) / δ) • y)) +
          t * Real.log (Lap (gw δ g) ((Real.sqrt (1 + δ) / δ) • z)) :=
      (lap_convex hw (gw_nonneg hg) (gw_lap_pos hδ hg)).2 (mem_univ _) (mem_univ _) hs' ht hst
    have e2 : s • ((Real.sqrt (1 + δ) / δ) • y) + t • ((Real.sqrt (1 + δ) / δ) • z) =
        (Real.sqrt (1 + δ) / δ) • (s • y + t • z) := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e2] at h
    change Real.log (gK N δ) + Real.log (Lap (gw δ g)
        ((Real.sqrt (1 + δ) / δ) • (s • y + t • z))) ≤
      s * (Real.log (gK N δ) + Real.log (Lap (gw δ g) ((Real.sqrt (1 + δ) / δ) • y))) +
        t * (Real.log (gK N δ) + Real.log (Lap (gw δ g) ((Real.sqrt (1 + δ) / δ) • z)))
    have hk : s * Real.log (gK N δ) + t * Real.log (gK N δ) = Real.log (gK N δ) := by
      rw [← add_mul, hst, one_mul]
    linarith

/-! ### Gaussian smoothing: law, moments, transport cost and peak -/

theorem law_int {N : ℕ} {f : Vec N → ℝ} (h0 : ∀ x, 0 ≤ f x) (hf : Integrable f)
    (F : Vec N → ℝ) :
    (Integrable F (lawOfDensity f) ↔ Integrable (fun x => F x * f x)) ∧
      (∫ x, F x ∂(lawOfDensity f)) = ∫ x, F x * f x := by
  have hm := hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have ht : ∀ᵐ x : Vec N, ENNReal.ofReal (f x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have e : ∀ x, (ENNReal.ofReal (f x)).toReal • F x = F x * f x := fun x => by
    rw [ENNReal.toReal_ofReal (h0 x), smul_eq_mul, mul_comm]
  unfold lawOfDensity
  constructor
  · rw [integrable_withDensity_iff_integrable_smul₀' hm ht]
    simp only [e]
  · rw [integral_withDensity_eq_integral_toReal_smul₀ hm ht]
    simp only [e]

private theorem integral_add4 {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {a b c d : Ω → ℝ} (ha : Integrable a ρ) (hb : Integrable b ρ) (hc : Integrable c ρ)
    (hd : Integrable d ρ) :
    Integrable (fun x => a x + b x + c x + d x) ρ ∧
      (∫ x, (a x + b x + c x + d x) ∂ρ) =
        (∫ x, a x ∂ρ) + (∫ x, b x ∂ρ) + (∫ x, c x ∂ρ) + ∫ x, d x ∂ρ := by
  have h1 : Integrable (fun x => a x + b x) ρ := ha.add hb
  have h2 : Integrable (fun x => a x + b x + c x) ρ := h1.add hc
  exact ⟨h2.add hd, by rw [integral_add h2 hd, integral_add h1 hc, integral_add ha hb]⟩

private theorem int_mul_sq {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {p q : Ω → ℝ}
    (hp : Measurable p) (hq : Measurable q) (h1 : Integrable (fun x => p x ^ 2) ρ)
    (h2 : Integrable (fun x => q x ^ 2) ρ) : Integrable (fun x => p x * q x) ρ := by
  have hb : Integrable (fun x => p x ^ 2 + q x ^ 2) ρ := h1.add h2
  refine hb.mono' (hp.mul hq).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (p x + q x), sq_nonneg (p x - q x), sq_nonneg (p x),
    sq_nonneg (q x)]

/-- The standard Gaussian law on `Vec N`, as a product measure. -/
def gam (N : ℕ) : Measure (Vec N) :=
  Measure.pi (fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1)

theorem gam_prob (N : ℕ) : IsProbabilityMeasure (gam N) := by
  unfold gam
  infer_instance

private theorem gauss_one_sq :
    Integrable (fun t : ℝ => t ^ 2) (ProbabilityTheory.gaussianReal 0 1) ∧
      (∫ t : ℝ, t ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)) = 1 := by
  have h1 : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.memLp_id_gaussianReal' 2 (by simp)
  refine ⟨h1.integrable_sq, ?_⟩
  have h := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

private theorem gam_moments (N : ℕ) :
    (∀ i : Fin N, Integrable (fun u : Vec N => u i) (gam N)) ∧
    (∀ i : Fin N, (∫ u : Vec N, u i ∂(gam N)) = 0) ∧
    (∀ i j : Fin N, Integrable (fun u : Vec N => u i * u j) (gam N)) ∧
    (∀ i j : Fin N, (∫ u : Vec N, u i * u j ∂(gam N)) = if i = j then 1 else 0) := by
  obtain ⟨s1, s2⟩ := gauss_one_sq
  have hid : Integrable (fun t : ℝ => t) (ProbabilityTheory.gaussianReal 0 1) := by
    have h : Integrable (fun t : ℝ => 1 + t ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).add s1
    refine h.mono' measurable_id'.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (t + 1), sq_nonneg (t - 1)]
  have sq : ∀ i : Fin N, Integrable (fun u : Vec N => u i ^ 2) (gam N) := fun i =>
    integrable_comp_eval (X := fun _ : Fin N => ℝ)
      (μ := fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1) (i := i)
      (f := fun t : ℝ => t ^ 2) s1
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · exact integrable_comp_eval (X := fun _ : Fin N => ℝ)
      (μ := fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1) (i := i)
      (f := fun t : ℝ => t) hid
  · exact (integral_comp_eval (X := fun _ : Fin N => ℝ)
      (μ := fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1) (i := i)
      (f := fun t : ℝ => t) hid.aestronglyMeasurable).trans
        ProbabilityTheory.integral_id_gaussianReal
  · exact int_mul_sq (measurable_pi_apply i) (measurable_pi_apply j) (sq i) (sq j)
  · by_cases h : i = j
    · subst h
      rw [if_pos rfl]
      refine (integral_congr_ae (ae_of_all _ fun u : Vec N => (pow_two (u i)).symm)).trans ?_
      exact (integral_comp_eval (X := fun _ : Fin N => ℝ)
        (μ := fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1) (i := i)
        (f := fun t : ℝ => t ^ 2) s1.aestronglyMeasurable).trans s2
    · rw [if_neg h]
      have e : ∀ u : Vec N, u i * u j =
          ∏ k : Fin N, ((if k = i then u k else 1) * (if k = j then u k else 1)) := by
        intro u
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq',
          if_pos (Finset.mem_univ i), if_pos (Finset.mem_univ j)]
      refine (integral_congr_ae (ae_of_all _ e)).trans ?_
      refine (integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : Fin N => ℝ)
        (μ := fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1)
        (fun (k : Fin N) (t : ℝ) =>
          (if k = i then t else 1) * (if k = j then t else 1))).trans ?_
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [h]

/-- First and second moments of linear mixtures of `X ∼ g` and an independent Gaussian. -/
private theorem mix_moments {N : ℕ} {g : Vec N → ℝ} (hg : IsotropicLogConcave g) :
    (∀ (p q : ℝ) (i : Fin N), (∫ z : Vec N × Vec N, (p * z.1 i + q * z.2 i)
      ∂((lawOfDensity g).prod (gam N))) = 0) ∧
    (∀ (p q r s : ℝ) (i j : Fin N),
      Integrable (fun z : Vec N × Vec N => (p * z.1 i + q * z.2 i) * (r * z.1 j + s * z.2 j))
        ((lawOfDensity g).prod (gam N)) ∧
      (∫ z : Vec N × Vec N, (p * z.1 i + q * z.2 i) * (r * z.1 j + s * z.2 j)
        ∂((lawOfDensity g).prod (gam N))) = (p * r + q * s) * (if i = j then 1 else 0)) := by
  have hP := law_prob hg.toLogConcaveDensity
  have hG := gam_prob N
  obtain ⟨u1, u0, u2, uc⟩ := gam_moments N
  obtain ⟨c1, c2⟩ := logConcave_moments hg.toLogConcaveDensity
  have L := law_int hg.nonneg hg.integrable
  have x1 : ∀ i : Fin N, Integrable (fun x : Vec N => x i) (lawOfDensity g) := fun i =>
    (L (fun x => x i)).1.2 (c1 i)
  have x0 : ∀ i : Fin N, (∫ x : Vec N, x i ∂(lawOfDensity g)) = 0 := fun i =>
    (L (fun x => x i)).2.trans (hg.mean_zero i)
  have x2 : ∀ i j : Fin N, Integrable (fun x : Vec N => x i * x j) (lawOfDensity g) :=
    fun i j => (L (fun x => x i * x j)).1.2 (c2 i j)
  have xc : ∀ i j : Fin N, (∫ x : Vec N, x i * x j ∂(lawOfDensity g)) =
      if i = j then 1 else 0 := fun i j =>
    (L (fun x => x i * x j)).2.trans (hg.cov_eq_id i j)
  constructor
  · intro p q i
    have a1 : Integrable (fun z : Vec N × Vec N => p * z.1 i)
        ((lawOfDensity g).prod (gam N)) := ((x1 i).comp_fst (gam N)).const_mul p
    have a2 : Integrable (fun z : Vec N × Vec N => q * z.2 i)
        ((lawOfDensity g).prod (gam N)) := ((u1 i).comp_snd (lawOfDensity g)).const_mul q
    have f1 : (∫ z : Vec N × Vec N, z.1 i ∂((lawOfDensity g).prod (gam N))) = 0 := by
      have h := integral_fun_fst (μ := lawOfDensity g) (ν := gam N) (fun x : Vec N => x i)
      simp only [x0 i, smul_zero] at h
      exact h
    have f2 : (∫ z : Vec N × Vec N, z.2 i ∂((lawOfDensity g).prod (gam N))) = 0 := by
      have h := integral_fun_snd (μ := lawOfDensity g) (ν := gam N) (fun x : Vec N => x i)
      simp only [u0 i, smul_zero] at h
      exact h
    rw [integral_add a1 a2, integral_const_mul, integral_const_mul, f1, f2]
    ring
  · intro p q r s i j
    have j1 : Integrable (fun z : Vec N × Vec N => p * r * (z.1 i * z.1 j))
        ((lawOfDensity g).prod (gam N)) := ((x2 i j).comp_fst (gam N)).const_mul (p * r)
    have j2 : Integrable (fun z : Vec N × Vec N => p * s * (z.1 i * z.2 j))
        ((lawOfDensity g).prod (gam N)) := ((x1 i).mul_prod (u1 j)).const_mul (p * s)
    have j3 : Integrable (fun z : Vec N × Vec N => q * r * (z.1 j * z.2 i))
        ((lawOfDensity g).prod (gam N)) := ((x1 j).mul_prod (u1 i)).const_mul (q * r)
    have j4 : Integrable (fun z : Vec N × Vec N => q * s * (z.2 i * z.2 j))
        ((lawOfDensity g).prod (gam N)) :=
      ((u2 i j).comp_snd (lawOfDensity g)).const_mul (q * s)
    have k1 : (∫ z : Vec N × Vec N, z.1 i * z.1 j ∂((lawOfDensity g).prod (gam N))) =
        if i = j then 1 else 0 := by
      have h := integral_fun_fst (μ := lawOfDensity g) (ν := gam N)
        (fun x : Vec N => x i * x j)
      rw [probReal_univ, one_smul] at h
      exact h.trans (xc i j)
    have k2 : ∀ i j : Fin N,
        (∫ z : Vec N × Vec N, z.1 i * z.2 j ∂((lawOfDensity g).prod (gam N))) = 0 := by
      intro i j
      have h := integral_prod_mul (μ := lawOfDensity g) (ν := gam N)
        (fun x : Vec N => x i) (fun u : Vec N => u j)
      simp only [x0 i, zero_mul] at h
      exact h
    have k4 : (∫ z : Vec N × Vec N, z.2 i * z.2 j ∂((lawOfDensity g).prod (gam N))) =
        if i = j then 1 else 0 := by
      have h := integral_fun_snd (μ := lawOfDensity g) (ν := gam N)
        (fun x : Vec N => x i * x j)
      rw [probReal_univ, one_smul] at h
      exact h.trans (uc i j)
    have e : (fun z : Vec N × Vec N => (p * z.1 i + q * z.2 i) * (r * z.1 j + s * z.2 j)) =
        fun z => p * r * (z.1 i * z.1 j) + p * s * (z.1 i * z.2 j) +
          q * r * (z.1 j * z.2 i) + q * s * (z.2 i * z.2 j) := by
      funext z
      ring
    obtain ⟨h1, h2⟩ := integral_add4 j1 j2 j3 j4
    rw [e]
    refine ⟨h1, h2.trans ?_⟩
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      k1, k2 i j, k2 j i, k4]
    ring

/-- Affine images of the one-dimensional standard Gaussian. -/
private theorem gauss_affine {c : ℝ} (hc : c ≠ 0) :
    ∃ v : NNReal, v ≠ 0 ∧ (v : ℝ) = c ^ 2 ∧ ∀ m : ℝ,
      (ProbabilityTheory.gaussianReal 0 1).map (fun t => m + c * t) =
        ProbabilityTheory.gaussianReal m v := by
  refine ⟨NNReal.mk (c ^ 2) (sq_nonneg c), ?_, NNReal.coe_mk _ _, fun m => ?_⟩
  · intro h
    have h2 := congrArg NNReal.toReal h
    rw [NNReal.coe_mk, NNReal.coe_zero] at h2
    exact pow_ne_zero 2 hc h2
  · have h1 := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) c
    rw [mul_zero, mul_one] at h1
    have h2 := ProbabilityTheory.gaussianReal_map_const_add (μ := 0)
      (v := NNReal.mk (c ^ 2) (sq_nonneg c)) m
    rw [zero_add] at h2
    have h3 := Measure.map_map (μ := ProbabilityTheory.gaussianReal 0 1)
      (measurable_const_add m) (measurable_const_mul c)
    rw [h1, h2] at h3
    exact h3.symm

/-- A product of Gaussians has the product density. -/
theorem pi_gauss_density {N : ℕ} (m : Vec N) {v : NNReal} (hv : v ≠ 0) :
    Measure.pi (fun i => ProbabilityTheory.gaussianReal (m i) v) =
      (volume : Measure (Vec N)).withDensity (fun y : Vec N =>
        ENNReal.ofReal (∏ i, ProbabilityTheory.gaussianPDFReal (m i) v (y i))) := by
  refine Measure.pi_eq fun s hs => ?_
  have h1 : ∀ i, Integrable ((s i).indicator (ProbabilityTheory.gaussianPDFReal (m i) v)) :=
    fun i => (ProbabilityTheory.integrable_gaussianPDFReal _ _).indicator (hs i)
  have h2 : Integrable (fun y : Vec N =>
      ∏ i, (s i).indicator (ProbabilityTheory.gaussianPDFReal (m i) v) (y i)) :=
    Integrable.fintype_prod (μ := fun _ : Fin N => (volume : Measure ℝ))
      (f := fun i => (s i).indicator (ProbabilityTheory.gaussianPDFReal (m i) v)) h1
  have h0 : ∀ i t, 0 ≤ (s i).indicator (ProbabilityTheory.gaussianPDFReal (m i) v) t :=
    fun i t => indicator_nonneg (fun t _ => ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) t
  have e : ∀ y : Vec N, (univ.pi s).indicator (fun y : Vec N =>
      ENNReal.ofReal (∏ i, ProbabilityTheory.gaussianPDFReal (m i) v (y i))) y =
      ENNReal.ofReal
        (∏ i, (s i).indicator (ProbabilityTheory.gaussianPDFReal (m i) v) (y i)) := by
    intro y
    by_cases hy : y ∈ univ.pi s
    · rw [indicator_of_mem hy]
      refine congrArg ENNReal.ofReal (Finset.prod_congr rfl fun i _ => ?_)
      exact (indicator_of_mem (hy i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hy]
      obtain ⟨i, hi⟩ : ∃ i, y i ∉ s i := by
        by_contra h
        push Not at h
        exact hy fun i _ => h i
      have h5 : (∏ i, (s i).indicator
          (ProbabilityTheory.gaussianPDFReal (m i) v) (y i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
      rw [h5, ENNReal.ofReal_zero]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  refine (lintegral_congr e).trans ?_
  refine (ofReal_integral_eq_lintegral_ofReal h2
    (ae_of_all _ fun y => Finset.prod_nonneg fun i _ => h0 i (y i))).symm.trans ?_
  have h3 : (∫ y : Vec N,
      ∏ i, (s i).indicator (ProbabilityTheory.gaussianPDFReal (m i) v) (y i)) =
      ∏ i, ∫ t : ℝ, (s i).indicator (ProbabilityTheory.gaussianPDFReal (m i) v) t :=
    integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (E := fun _ : Fin N => ℝ)
      (fun i => (s i).indicator (ProbabilityTheory.gaussianPDFReal (m i) v))
  rw [h3, ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h0 i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h4 := ProbabilityTheory.gaussianReal_apply_eq_integral (m i) hv (s i)
  rw [← integral_indicator (hs i)] at h4
  exact h4.symm

theorem gauss_mass {N : ℕ} (m : Vec N) {v : NNReal} (hv : v ≠ 0) :
    (∫⁻ y : Vec N, ENNReal.ofReal
      (∏ i, ProbabilityTheory.gaussianPDFReal (m i) v (y i))) = 1 := by
  have hp : IsProbabilityMeasure
      (Measure.pi (fun i => ProbabilityTheory.gaussianReal (m i) v)) := inferInstance
  have h := hp.measure_univ
  rw [pi_gauss_density m hv, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  exact h

/-- Transition kernel of the smoothing, as a function of the new point `y`. -/
def kk (N : ℕ) (δ : ℝ) (y x : Vec N) : ℝ :=
  gK N δ * Real.exp (-eucSqNorm (Real.sqrt (1 + δ) • y - x) / (2 * δ))

theorem measurable_kk (N : ℕ) (δ : ℝ) :
    Measurable (fun p : Vec N × Vec N => ENNReal.ofReal (kk N δ p.2 p.1)) := by
  have h1 : Continuous (fun p : Vec N × Vec N => Real.sqrt (1 + δ) • p.2 - p.1) := by
    refine continuous_pi fun i => ?_
    change Continuous (fun p : Vec N × Vec N => Real.sqrt (1 + δ) * p.2 i - p.1 i)
    fun_prop
  have h2 : Continuous (fun p : Vec N × Vec N =>
      eucSqNorm (Real.sqrt (1 + δ) • p.2 - p.1)) := continuous_eucSqNorm.comp h1
  have h3 : Continuous (fun p : Vec N × Vec N => kk N δ p.2 p.1) :=
    continuous_const.mul (Real.continuous_exp.comp (h2.neg.div_const _))
  exact h3.measurable.ennreal_ofReal

private theorem exp_scale {δ : ℝ} (hδ : 0 < δ) (w : ℝ) :
    -w / (2 * (δ / (1 + δ))) = -((1 + δ) * w) / (2 * δ) := by
  have h1 : (1 + δ) ≠ 0 := by positivity
  have h2 : δ ≠ 0 := hδ.ne'
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have h3 : δ / (1 + δ) * (1 + δ) = δ := div_mul_cancel₀ _ h1
  linear_combination (2 * w) * h3

theorem kk_prod {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {v : NNReal}
    (hv : (v : ℝ) = δ / (1 + δ)) (y x : Vec N) :
    kk N δ y x = ∏ i, ProbabilityTheory.gaussianPDFReal
      ((Real.sqrt (1 + δ))⁻¹ * x i) v (y i) := by
  have h1 : 0 < 1 + δ := by linarith
  have ha : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.2 h1
  have ha2 : Real.sqrt (1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt h1.le
  have e1 : ∀ i : Fin N,
      ProbabilityTheory.gaussianPDFReal ((Real.sqrt (1 + δ))⁻¹ * x i) v (y i) =
      Real.sqrt ((1 + δ) / (2 * Real.pi * δ)) *
        Real.exp (-(Real.sqrt (1 + δ) * y i - x i) ^ 2 / (2 * δ)) := by
    intro i
    have s1 : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ =
        Real.sqrt ((1 + δ) / (2 * Real.pi * δ)) := by
      rw [← Real.sqrt_inv, hv, ← mul_div_assoc, inv_div]
    have s2 : Real.sqrt (1 + δ) * y i - x i =
        Real.sqrt (1 + δ) * (y i - (Real.sqrt (1 + δ))⁻¹ * x i) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    have s3 : -(y i - (Real.sqrt (1 + δ))⁻¹ * x i) ^ 2 / (2 * (v : ℝ)) =
        -(Real.sqrt (1 + δ) * y i - x i) ^ 2 / (2 * δ) := by
      rw [s2, mul_pow, ha2, hv]
      exact exp_scale hδ _
    unfold ProbabilityTheory.gaussianPDFReal
    rw [s1, s3]
  have s4 : -eucSqNorm (Real.sqrt (1 + δ) • y - x) / (2 * δ) =
      ∑ i, -(Real.sqrt (1 + δ) * y i - x i) ^ 2 / (2 * δ) := by
    unfold eucSqNorm
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_div]
  refine Eq.trans ?_ (Finset.prod_congr rfl fun i _ => (e1 i).symm)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← s4]
  rfl

theorem sm_var {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : NNReal, v ≠ 0 ∧ (v : ℝ) = δ / (1 + δ) ∧ ∀ m : ℝ,
      (ProbabilityTheory.gaussianReal 0 1).map
        (fun t => m + (Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ * t) =
        ProbabilityTheory.gaussianReal m v := by
  have h1 : 0 < 1 + δ := by linarith
  have ha : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.2 h1
  have hs : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  obtain ⟨v, hv0, hv, hm⟩ := gauss_affine (mul_pos (inv_pos.2 ha) hs).ne'
  refine ⟨v, hv0, ?_, hm⟩
  rw [hv, mul_pow, inv_pow, Real.sq_sqrt h1.le, Real.sq_sqrt hδ.le, div_eq_inv_mul]

/-- The smoothing map `(x, u) ↦ (x + √δ u) / √(1 + δ)`. -/
def mixS (N : ℕ) (δ : ℝ) (z : Vec N × Vec N) : Vec N := fun i =>
  (Real.sqrt (1 + δ))⁻¹ * z.1 i + (Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ * z.2 i

private theorem measurable_mixS (N : ℕ) (δ : ℝ) : Measurable (mixS N δ) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable (fun z : Vec N × Vec N => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h2 : Measurable (fun z : Vec N × Vec N => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (h1.const_mul _).add (h2.const_mul _)

private theorem gam_map {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Vec N) :
    (gam N).map (fun u : Vec N => mixS N δ (x, u)) =
      (volume : Measure (Vec N)).withDensity (fun y => ENNReal.ofReal (kk N δ y x)) := by
  obtain ⟨v, hv0, hv, hm⟩ := sm_var hδ
  have hf : ∀ i : Fin N, AEMeasurable (fun t : ℝ => (Real.sqrt (1 + δ))⁻¹ * x i +
      (Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ * t) (ProbabilityTheory.gaussianReal 0 1) :=
    fun i => ((measurable_const_mul _).const_add _).aemeasurable
  have hσ : ∀ i : Fin N, SigmaFinite ((ProbabilityTheory.gaussianReal 0 1).map
      (fun t : ℝ => (Real.sqrt (1 + δ))⁻¹ * x i +
        (Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ * t)) := fun i => by
    rw [hm]
    infer_instance
  have h := Measure.pi_map_pi (μ := fun _ : Fin N => ProbabilityTheory.gaussianReal 0 1)
    (f := fun (i : Fin N) (t : ℝ) => (Real.sqrt (1 + δ))⁻¹ * x i +
      (Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ * t) (hμ := hσ) hf
  have e1 : (fun i : Fin N => (ProbabilityTheory.gaussianReal 0 1).map
      (fun t : ℝ => (Real.sqrt (1 + δ))⁻¹ * x i +
        (Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ * t)) =
      fun i => ProbabilityTheory.gaussianReal ((Real.sqrt (1 + δ))⁻¹ * x i) v :=
    funext fun i => hm _
  refine Eq.trans h ?_
  refine (congrArg (fun M : Fin N → Measure ℝ => Measure.pi M) e1).trans ?_
  refine (pi_gauss_density (fun i => (Real.sqrt (1 + δ))⁻¹ * x i) hv0).trans ?_
  exact congrArg (fun F : Vec N → ℝ≥0∞ => (volume : Measure (Vec N)).withDensity F)
    (funext fun y => congrArg ENNReal.ofReal (kk_prod hδ hv y x).symm)

private theorem gH_lint {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec N → ℝ}
    (hg : LogConcaveDensity g) (y : Vec N) :
    ENNReal.ofReal (gH δ g y) =
      ∫⁻ x : Vec N, ENNReal.ofReal (g x) * ENNReal.ofReal (kk N δ y x) := by
  have hK := (gK_pos (N := N) hδ).le
  have hi : Integrable (fun x : Vec N => gK N δ *
      (g x * Real.exp (-eucSqNorm (Real.sqrt (1 + δ) • y - x) / (2 * δ)))) :=
    (gauss_integrable hδ hg (Real.sqrt (1 + δ) • y)).const_mul (gK N δ)
  have e : gH δ g y = ∫ x : Vec N, gK N δ *
      (g x * Real.exp (-eucSqNorm (Real.sqrt (1 + δ) • y - x) / (2 * δ))) :=
    (integral_const_mul _ _).symm
  rw [e, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x =>
    mul_nonneg hK (mul_nonneg (hg.nonneg x) (Real.exp_pos _).le))]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (hg.nonneg x)]
  refine congrArg ENNReal.ofReal ?_
  unfold kk
  ring

/-- `gH δ g` is the density of `(X + √δ G) / √(1 + δ)`. -/
private theorem gH_law {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec N → ℝ}
    (hg : LogConcaveDensity g) :
    ((lawOfDensity g).prod (gam N)).map (mixS N δ) = lawOfDensity (gH δ g) := by
  have hP := law_prob hg
  have hG := gam_prob N
  have hS := measurable_mixS N δ
  ext s hs
  rw [Measure.map_apply hS hs, Measure.prod_apply (hS hs)]
  have hin : ∀ x : Vec N, gam N (Prod.mk x ⁻¹' (mixS N δ ⁻¹' s)) =
      ∫⁻ y in s, ENNReal.ofReal (kk N δ y x) := by
    intro x
    have hm : Measurable (fun u : Vec N => mixS N δ (x, u)) := hS.comp measurable_prodMk_left
    have h1 : gam N (Prod.mk x ⁻¹' (mixS N δ ⁻¹' s)) =
        ((gam N).map (fun u : Vec N => mixS N δ (x, u))) s := (Measure.map_apply hm hs).symm
    rw [h1, gam_map hδ x, withDensity_apply _ hs]
  refine (lintegral_congr hin).trans ?_
  have ha := hg.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hF : Measurable (fun x : Vec N => ∫⁻ y in s, ENNReal.ofReal (kk N δ y x)) :=
    (measurable_kk N δ).lintegral_prod_right'
  unfold lawOfDensity
  rw [lintegral_withDensity_eq_lintegral_mul₀ ha hF.aemeasurable, withDensity_apply _ hs]
  have e : ∀ x : Vec N, ((fun x => ENNReal.ofReal (g x)) *
      fun x => ∫⁻ y in s, ENNReal.ofReal (kk N δ y x)) x =
      ∫⁻ y in s, ENNReal.ofReal (g x) * ENNReal.ofReal (kk N δ y x) := fun x =>
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  refine (lintegral_congr e).trans ?_
  refine (lintegral_lintegral_swap (μ := (volume : Measure (Vec N)))
    (ν := (volume : Measure (Vec N)).restrict s)
    (f := fun x y => ENNReal.ofReal (g x) * ENNReal.ofReal (kk N δ y x)) ?_).trans ?_
  · exact ha.comp_fst.mul (measurable_kk N δ).aemeasurable
  · exact lintegral_congr fun y => (gH_lint hδ hg y).symm

theorem gH_nonneg {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec N → ℝ}
    (hg : LogConcaveDensity g) (y : Vec N) : 0 ≤ gH δ g y := by
  rw [← exp_gV hδ hg]
  exact (Real.exp_pos _).le

theorem gH_continuous {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec N → ℝ}
    (hg : LogConcaveDensity g) : Continuous (gH δ g) := by
  have e : gH δ g = fun y => Real.exp (-gV δ g y) := funext fun y => (exp_gV hδ hg y).symm
  have c1 : Continuous (fun y : Vec N => Lap (gw δ g) ((Real.sqrt (1 + δ) / δ) • y)) :=
    (lap_contDiff (gw_expInt hδ hg)).continuous.comp (continuous_const_smul _)
  have c2 : Continuous (fun y : Vec N => gV δ g y) := by
    change Continuous (fun y : Vec N => -Real.log (gK N δ) +
      (1 + δ) / δ / 2 * eucSqNorm y -
        Real.log (Lap (gw δ g) ((Real.sqrt (1 + δ) / δ) • y)))
    exact (continuous_const.add (continuous_const.mul continuous_eucSqNorm)).sub
      (c1.log fun y => (gw_lap_pos hδ hg _).ne')
  rw [e]
  exact Real.continuous_exp.comp c2.neg

theorem gH_mass {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec N → ℝ}
    (hg : LogConcaveDensity g) : Integrable (gH δ g) ∧ (∫ y, gH δ g y) = 1 := by
  have hP := law_prob hg
  have hG := gam_prob N
  have hp : IsProbabilityMeasure (lawOfDensity (gH δ g)) := by
    rw [← gH_law hδ hg]
    exact isProbabilityMeasure_map_of_measurable _ (measurable_mixS N δ)
  have h1 : (∫⁻ y, ENNReal.ofReal (gH δ g y)) = 1 := by
    have h := hp.measure_univ
    unfold lawOfDensity at h
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h
  have h0 : 0 ≤ᵐ[volume] gH δ g := ae_of_all _ (gH_nonneg hδ hg)
  have hi : Integrable (gH δ g) := by
    refine ⟨(gH_continuous hδ hg).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0, h1]
    exact ENNReal.one_lt_top
  refine ⟨hi, ENNReal.ofReal_eq_one.1 ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi h0, h1]

private theorem mix_consts {δ : ℝ} (hδ : 0 < δ) :
    (Real.sqrt (1 + δ))⁻¹ * (Real.sqrt (1 + δ))⁻¹ +
        (Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ * ((Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ) = 1 ∧
      ((Real.sqrt (1 + δ))⁻¹ - 1) * ((Real.sqrt (1 + δ))⁻¹ - 1) +
        (Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ * ((Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ) ≤
          2 * δ := by
  have h1 : 0 < 1 + δ := by linarith
  have ha : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.2 h1
  have ha2 : Real.sqrt (1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt h1.le
  have hs : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hab : Real.sqrt (1 + δ) * (Real.sqrt (1 + δ))⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have hb0 : 0 < (Real.sqrt (1 + δ))⁻¹ := inv_pos.2 ha
  generalize (Real.sqrt (1 + δ))⁻¹ = b at hab hb0 ⊢
  generalize Real.sqrt (1 + δ) = a at ha ha2 hab
  generalize Real.sqrt δ = s at hs ⊢
  have hb : b * b * (1 + δ) = 1 := by
    rw [← ha2]
    linear_combination (a * b + 1) * hab
  have hbb : 0 < b * b := mul_pos hb0 hb0
  have hbd : 0 < b * b * δ := mul_pos hbb hδ
  have hle : b * b ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by
    by_contra h
    push Not at h
    have h2 := mul_pos hb0 (sub_pos.2 h)
    linarith
  have h3 := mul_nonneg hδ.le (sub_nonneg.2 hle)
  have h4 := mul_nonneg hb0.le (sub_nonneg.2 hb1)
  have e1 : b * b + b * s * (b * s) = 1 := by linear_combination hb + b * b * hs
  refine ⟨e1, ?_⟩
  linarith

theorem gH_moments {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec N → ℝ}
    (hg : IsotropicLogConcave g) :
    (∀ i, (∫ y, y i * gH δ g y) = 0) ∧
      (∀ i j, (∫ y, y i * y j * gH δ g y) = if i = j then 1 else 0) := by
  have hlc := hg.toLogConcaveDensity
  obtain ⟨M1, M2⟩ := mix_moments hg
  have T : ∀ F : Vec N → ℝ, Measurable F → (∫ y, F y * gH δ g y) =
      ∫ z, F (mixS N δ z) ∂((lawOfDensity g).prod (gam N)) := by
    intro F hF
    rw [← (law_int (gH_nonneg hδ hlc) (gH_mass hδ hlc).1 F).2, ← gH_law hδ hlc,
      integral_map (measurable_mixS N δ).aemeasurable hF.aestronglyMeasurable]
  constructor
  · intro i
    exact (T (fun y => y i) (measurable_pi_apply i)).trans
      (M1 (Real.sqrt (1 + δ))⁻¹ ((Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ) i)
  · intro i j
    refine (T (fun y => y i * y j)
      ((measurable_pi_apply i).mul (measurable_pi_apply j))).trans ?_
    refine (M2 (Real.sqrt (1 + δ))⁻¹ ((Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ)
      (Real.sqrt (1 + δ))⁻¹ ((Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ) i j).2.trans ?_
    rw [(mix_consts hδ).1, one_mul]

private theorem gH_w2 {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec N → ℝ}
    (hg : IsotropicLogConcave g) :
    w2Sq (lawOfDensity (gH δ g)) (lawOfDensity g) ≤ (N : ℝ) * (2 * δ) := by
  have hlc := hg.toLogConcaveDensity
  have hP := law_prob hlc
  have hG := gam_prob N
  have M3 := fun i : Fin N => (mix_moments hg).2 ((Real.sqrt (1 + δ))⁻¹ - 1)
    ((Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ) ((Real.sqrt (1 + δ))⁻¹ - 1)
    ((Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ) i i
  have hS := measurable_mixS N δ
  have hE : Measurable (fun z : Vec N × Vec N => (mixS N δ z, z.1)) := hS.prodMk measurable_fst
  have hcost : ∀ z : Vec N × Vec N, eucSqNorm (mixS N δ z - z.1) =
      ∑ i : Fin N, (((Real.sqrt (1 + δ))⁻¹ - 1) * z.1 i +
        (Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ * z.2 i) *
          (((Real.sqrt (1 + δ))⁻¹ - 1) * z.1 i +
            (Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ * z.2 i) := by
    intro z
    unfold eucSqNorm
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((Real.sqrt (1 + δ))⁻¹ * z.1 i +
      (Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ * z.2 i - z.1 i) ^ 2 = _
    ring
  have hi : Integrable (fun z : Vec N × Vec N => eucSqNorm (mixS N δ z - z.1))
      ((lawOfDensity g).prod (gam N)) := by
    simp only [hcost]
    exact integrable_finsetSum _ fun i _ => (M3 i).1
  have hv : (∫ z : Vec N × Vec N, eucSqNorm (mixS N δ z - z.1)
      ∂((lawOfDensity g).prod (gam N))) ≤ (N : ℝ) * (2 * δ) := by
    simp only [hcost]
    rw [integral_finsetSum _ fun i _ => (M3 i).1]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        (∫ z : Vec N × Vec N, (((Real.sqrt (1 + δ))⁻¹ - 1) * z.1 i +
          (Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ * z.2 i) *
            (((Real.sqrt (1 + δ))⁻¹ - 1) * z.1 i +
              (Real.sqrt (1 + δ))⁻¹ * Real.sqrt δ * z.2 i)
          ∂((lawOfDensity g).prod (gam N))) ≤ 2 * δ := by
      intro i _
      rw [(M3 i).2, if_pos rfl, mul_one]
      exact (mix_consts hδ).2
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hprob : IsProbabilityMeasure (((lawOfDensity g).prod (gam N)).map
      (fun z : Vec N × Vec N => (mixS N δ z, z.1))) :=
    isProbabilityMeasure_map_of_measurable _ hE
  have m1 : (((lawOfDensity g).prod (gam N)).map
      (fun z : Vec N × Vec N => (mixS N δ z, z.1))).map Prod.fst = lawOfDensity (gH δ g) :=
    (Measure.map_map measurable_fst hE).trans (gH_law hδ hlc)
  have m2 : (((lawOfDensity g).prod (gam N)).map
      (fun z : Vec N × Vec N => (mixS N δ z, z.1))).map Prod.snd = lawOfDensity g :=
    (Measure.map_map measurable_snd hE).trans
      ((Measure.map_fst_prod (μ := lawOfDensity g) (ν := gam N)).trans (by simp))
  have key := w2SqWith_le_of_coupling (sqDist := fun x y : Vec N => eucSqNorm (x - y))
    (fun x y => eucSqNorm_nonneg _) (((lawOfDensity g).prod (gam N)).map
      (fun z : Vec N × Vec N => (mixS N δ z, z.1))) m1 m2
    ((integrable_map_measure measurable_cost.aestronglyMeasurable hE.aemeasurable).2 hi)
  refine le_trans key (le_trans (le_of_eq ?_) hv)
  exact integral_map hE.aemeasurable measurable_cost.aestronglyMeasurable

/-! The peak of the last marginal. -/

private theorem slice_lint {n : ℕ} {F : Vec (n + 1) → ℝ≥0∞} (hF : AEMeasurable F) :
    (∫⁻ w, F w) = ∫⁻ t : ℝ, ∫⁻ x : Vec n, F (Jn t x) := by
  have hmp : Measure.map (fun q : ℝ × Vec n => Jn q.1 q.2) volume =
      (volume : Measure (Vec (n + 1))) := (slice_mp n).map_eq
  have hF' : AEMeasurable F (Measure.map (fun q : ℝ × Vec n => Jn q.1 q.2) volume) := by
    rw [hmp]
    exact hF
  have h := lintegral_map' hF' measurable_Jn.aemeasurable
  rw [hmp] at h
  refine h.trans ?_
  exact lintegral_prod _ (hF'.comp_aemeasurable measurable_Jn.aemeasurable)

theorem Jn_last {n : ℕ} (t : ℝ) (x : Vec n) : Jn t x (Fin.natAdd n 0) = t := by
  simp [Jn, joinVec]

theorem Jn_cast {n : ℕ} (t : ℝ) (x : Vec n) (i : Fin n) :
    Jn t x (Fin.castAdd 1 i) = x i := by
  simp [Jn, joinVec]

private theorem kk_slice {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {v : NNReal} (hv0 : v ≠ 0)
    (hv : (v : ℝ) = δ / (1 + δ)) (t : ℝ) (w : Vec (n + 1)) :
    (∫⁻ x : Vec n, ENNReal.ofReal (kk (n + 1) δ (Jn t x) w)) =
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal
        ((Real.sqrt (1 + δ))⁻¹ * w (Fin.natAdd n 0)) v t) := by
  have e : ∀ x : Vec n, ENNReal.ofReal (kk (n + 1) δ (Jn t x) w) =
      ENNReal.ofReal (∏ i : Fin n, ProbabilityTheory.gaussianPDFReal
        ((Real.sqrt (1 + δ))⁻¹ * w (Fin.castAdd 1 i)) v (x i)) *
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal
        ((Real.sqrt (1 + δ))⁻¹ * w (Fin.natAdd n 0)) v t) := by
    intro x
    have hnn : 0 ≤ ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal
        ((Real.sqrt (1 + δ))⁻¹ * w (Fin.castAdd 1 i)) v (x i) :=
      Finset.prod_nonneg fun i _ => ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
    rw [← ENNReal.ofReal_mul hnn]
    refine congrArg ENNReal.ofReal ?_
    refine (kk_prod hδ hv (Jn t x) w).trans ?_
    refine (Fin.prod_univ_castSucc _).trans ?_
    refine congrArg₂ (fun r s : ℝ => r * s) (Finset.prod_congr rfl fun i _ => ?_) ?_
    · exact congrArg (ProbabilityTheory.gaussianPDFReal
        ((Real.sqrt (1 + δ))⁻¹ * w (Fin.castAdd 1 i)) v) (Jn_cast t x i)
    · exact congrArg (ProbabilityTheory.gaussianPDFReal
        ((Real.sqrt (1 + δ))⁻¹ * w (Fin.natAdd n 0)) v) (Jn_last t x)
  refine (lintegral_congr e).trans ?_
  refine (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).trans ?_
  have h := gauss_mass (fun i : Fin n => (Real.sqrt (1 + δ))⁻¹ * w (Fin.castAdd 1 i)) hv0
  exact (congrArg (fun r : ℝ≥0∞ => r * ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal
    ((Real.sqrt (1 + δ))⁻¹ * w (Fin.natAdd n 0)) v t)) h).trans (one_mul _)

private theorem gauss_flip {δ : ℝ} (hδ : 0 < δ) {v : NNReal} (hv : (v : ℝ) = δ / (1 + δ))
    (t : ℝ) :
    (∫⁻ z : ℝ, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal
      ((Real.sqrt (1 + δ))⁻¹ * z) v t)) = ENNReal.ofReal (Real.sqrt (1 + δ)) := by
  have h1 : 0 < 1 + δ := by linarith
  have ha : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.2 h1
  have ha2 : Real.sqrt (1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt h1.le
  obtain ⟨v', hv'⟩ : ∃ v' : NNReal, (v' : ℝ) = δ := ⟨NNReal.mk δ hδ.le, rfl⟩
  have hv0 : v' ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hv'
    exact hδ.ne hv'
  have e : ∀ z : ℝ, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal
      ((Real.sqrt (1 + δ))⁻¹ * z) v t) = ENNReal.ofReal (Real.sqrt (1 + δ)) *
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal (Real.sqrt (1 + δ) * t) v' z) := by
    intro z
    rw [← ENNReal.ofReal_mul ha.le]
    refine congrArg ENNReal.ofReal ?_
    have s1 : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ =
        Real.sqrt (1 + δ) * (Real.sqrt (2 * Real.pi * (v' : ℝ)))⁻¹ := by
      rw [hv, hv', ← mul_div_assoc,
        Real.sqrt_div (show (0 : ℝ) ≤ 2 * Real.pi * δ by positivity), inv_div, div_eq_mul_inv]
    have s2 : z - Real.sqrt (1 + δ) * t =
        -(Real.sqrt (1 + δ) * (t - (Real.sqrt (1 + δ))⁻¹ * z)) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
      ring
    have s3 : -(t - (Real.sqrt (1 + δ))⁻¹ * z) ^ 2 / (2 * (v : ℝ)) =
        -(z - Real.sqrt (1 + δ) * t) ^ 2 / (2 * (v' : ℝ)) := by
      rw [s2, neg_sq, mul_pow, ha2, hv, hv']
      exact exp_scale hδ _
    unfold ProbabilityTheory.gaussianPDFReal
    rw [s1, s3, mul_assoc]
  refine (lintegral_congr e).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ProbabilityTheory.lintegral_gaussianPDFReal_eq_one _ hv0, mul_one]

private theorem pdf_last_meas {n : ℕ} (δ : ℝ) (v : NNReal) (t : ℝ) :
    Measurable (fun w : Vec (n + 1) => ENNReal.ofReal
      (ProbabilityTheory.gaussianPDFReal
        ((Real.sqrt (1 + δ))⁻¹ * w (Fin.natAdd n 0)) v t)) := by
  have h2 : Continuous (fun w : Vec (n + 1) => (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
      Real.exp (-(t - (Real.sqrt (1 + δ))⁻¹ * w (Fin.natAdd n 0)) ^ 2 /
        (2 * (v : ℝ)))) := by
    fun_prop
  have e : (fun w : Vec (n + 1) => ProbabilityTheory.gaussianPDFReal
      ((Real.sqrt (1 + δ))⁻¹ * w (Fin.natAdd n 0)) v t) =
      fun w : Vec (n + 1) => (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(t - (Real.sqrt (1 + δ))⁻¹ * w (Fin.natAdd n 0)) ^ 2 /
          (2 * (v : ℝ))) := by
    funext w
    first
      | rfl
      | (unfold ProbabilityTheory.gaussianPDFReal; rfl)
  have h3 : Continuous (fun w : Vec (n + 1) => ProbabilityTheory.gaussianPDFReal
      ((Real.sqrt (1 + δ))⁻¹ * w (Fin.natAdd n 0)) v t) := by
    rw [e]
    exact h2
  exact h3.measurable.ennreal_ofReal

/-- Tonelli for a kernel `K` against a weight `G`, with all functions abstract. -/
private theorem swap_abs {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A)
    (ν : Measure B) [SFinite μ] [SFinite ν] (G R : B → ℝ≥0∞) (K : A → B → ℝ≥0∞)
    (L : A → ℝ≥0∞) (hG : AEMeasurable G ν) (hK : Measurable (fun q : A × B => K q.1 q.2))
    (hG' : ∀ w, G w ≠ ⊤) (h1 : ∀ x, L x = ∫⁻ w, G w * K x w ∂ν)
    (h2 : ∀ w, (∫⁻ x, K x w ∂μ) = R w) :
    (∫⁻ x, L x ∂μ) = ∫⁻ w, G w * R w ∂ν := by
  have hg : AEMeasurable (fun q : A × B => G q.2) (μ.prod ν) := hG.comp_snd
  have hu : AEMeasurable (Function.uncurry fun (x : A) (w : B) => G w * K x w) (μ.prod ν) :=
    hg.mul hK.aemeasurable
  have h3 : ∀ w, (∫⁻ x, G w * K x w ∂μ) = G w * R w := fun w => by
    rw [lintegral_const_mul' _ _ (hG' w), h2 w]
  exact (lintegral_congr h1).trans ((lintegral_lintegral_swap hu).trans (lintegral_congr h3))

private theorem meas_left {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {F : A → B → C} (h : Measurable (fun q : A × B => F q.1 q.2)) (a : A) :
    Measurable (F a) := h.comp measurable_prodMk_left

private theorem meas_pair {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {K : B → B → ℝ≥0∞} (hK : Measurable (fun p : B × B => K p.2 p.1)) {J : A → B}
    (hJ : Measurable J) : Measurable (fun q : A × B => K (J q.1) q.2) :=
  hK.comp (measurable_snd.prodMk (hJ.comp measurable_fst))

private theorem slice_ker_meas {n : ℕ} (δ t : ℝ) :
    Measurable (fun q : Vec n × Vec (n + 1) =>
      ENNReal.ofReal (kk (n + 1) δ (Jn t q.1) q.2)) :=
  meas_pair (K := fun y x : Vec (n + 1) => ENNReal.ofReal (kk (n + 1) δ y x))
    (J := fun x : Vec n => (Jn t x : Vec (n + 1))) (measurable_kk (n + 1) δ)
    (meas_left (F := fun (z : ℝ) (x : Vec n) => (Jn z x : Vec (n + 1))) measurable_Jn t)

set_option maxHeartbeats 4000000 in
private theorem gH_slice_swap_J {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec (n + 1) → ℝ}
    (hg : LogConcaveDensity g) {v : NNReal} (hv0 : v ≠ 0) (hv : (v : ℝ) = δ / (1 + δ))
    (t : ℝ) :
    (∫⁻ x : Vec n, ENNReal.ofReal (gH δ g (Jn t x))) =
      ∫⁻ w : Vec (n + 1), ENNReal.ofReal (g w) *
        ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal
          ((Real.sqrt (1 + δ))⁻¹ * w (Fin.natAdd n 0)) v t) :=
  swap_abs (volume : Measure (Vec n)) (volume : Measure (Vec (n + 1)))
    (fun w => ENNReal.ofReal (g w))
    (fun w => ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal
      ((Real.sqrt (1 + δ))⁻¹ * w (Fin.natAdd n 0)) v t))
    (fun x w => ENNReal.ofReal (kk (n + 1) δ (Jn t x) w))
    (fun x => ENNReal.ofReal (gH δ g (Jn t x)))
    hg.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (slice_ker_meas δ t) (fun _ => ENNReal.ofReal_ne_top)
    (fun x => gH_lint hδ hg (Jn t x)) (fun w => kk_slice hδ hv0 hv t w)

set_option maxHeartbeats 4000000 in
/-- Integrating the kernel over a horizontal slice of the new point. -/
private theorem gH_slice_swap {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec (n + 1) → ℝ}
    (hg : LogConcaveDensity g) {v : NNReal} (hv0 : v ≠ 0) (hv : (v : ℝ) = δ / (1 + δ))
    (t : ℝ) :
    (∫⁻ x : Vec n, ENNReal.ofReal (gH δ g (joinVec x (fun _ : Fin 1 => t)))) =
      ∫⁻ w : Vec (n + 1), ENNReal.ofReal (g w) *
        ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal
          ((Real.sqrt (1 + δ))⁻¹ * w (Fin.natAdd n 0)) v t) :=
  gH_slice_swap_J hδ hg hv0 hv t

set_option maxHeartbeats 1000000 in
private theorem gH_slice_lint {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec (n + 1) → ℝ}
    (hg : LogConcaveDensity g) {v : NNReal} (hv0 : v ≠ 0) (hv : (v : ℝ) = δ / (1 + δ))
    (t : ℝ) :
    (∫⁻ x : Vec n, ENNReal.ofReal (gH δ g (joinVec x (fun _ : Fin 1 => t)))) ≤
      ∫⁻ z : ℝ, ∫⁻ x : Vec n, ENNReal.ofReal (g (Jn z x)) *
        ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal
          ((Real.sqrt (1 + δ))⁻¹ * (Jn z x : Vec (n + 1)) (Fin.natAdd n 0)) v t) := by
  have ha := hg.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hF : AEMeasurable (fun w : Vec (n + 1) => ENNReal.ofReal (g w) *
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal
        ((Real.sqrt (1 + δ))⁻¹ * w (Fin.natAdd n 0)) v t)) :=
    ha.mul (pdf_last_meas δ v t).aemeasurable
  rw [gH_slice_swap hδ hg hv0 hv t]
  exact le_of_eq (slice_lint hF)

set_option maxHeartbeats 1000000 in
private theorem slice_mass_le {n : ℕ} {δ : ℝ} {g : Vec (n + 1) → ℝ}
    (hg : LogConcaveDensity g) {H : ℝ}
    (hH : ∀ t, marginalDensity g (Fin.natAdd n 0) t ≤ H) (v : NNReal) (t : ℝ) :
    ∀ᵐ z : ℝ, (∫⁻ x : Vec n, ENNReal.ofReal (g (Jn z x)) *
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal
        ((Real.sqrt (1 + δ))⁻¹ * (Jn z x : Vec (n + 1)) (Fin.natAdd n 0)) v t)) ≤
      ENNReal.ofReal H * ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal
        ((Real.sqrt (1 + δ))⁻¹ * z) v t) := by
  have hgi : Integrable (fun q : ℝ × Vec n => g (Jn q.1 q.2)) (volume.prod volume) :=
    (slice_mp n).integrable_comp_of_integrable hg.integrable
  filter_upwards [hgi.prod_right_ae] with z hz
  have hz' : Integrable (fun x : Vec n => g (Jn z x)) := hz
  have h3 : (∫ x : Vec n, g (Jn z x)) ≤ H := by
    have h4 := hH z
    rw [marginal_slice] at h4
    exact h4
  have h5 : (∫⁻ x : Vec n, ENNReal.ofReal (g (Jn z x))) ≤ ENNReal.ofReal H := by
    rw [← ofReal_integral_eq_lintegral_ofReal hz' (ae_of_all _ fun x => hg.nonneg _)]
    exact ENNReal.ofReal_le_ofReal h3
  simp only [Jn_last]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' h5 le_rfl

set_option maxHeartbeats 1000000 in
private theorem gH_marg_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec (n + 1) → ℝ}
    (hg : LogConcaveDensity g) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ t, marginalDensity g (Fin.natAdd n 0) t ≤ H) (t : ℝ) :
    marginalDensity (gH δ g) (Fin.natAdd n 0) t ≤ Real.sqrt (1 + δ) * H := by
  have hR : 0 ≤ Real.sqrt (1 + δ) * H := mul_nonneg (Real.sqrt_nonneg _) hH0
  obtain ⟨v, hv0, hv, -⟩ := sm_var hδ
  rw [marginal_slice]
  by_cases hi : Integrable (fun x : Vec n => gH δ g (joinVec x (fun _ : Fin 1 => t)))
  swap
  · rw [integral_undef hi]
    exact hR
  rw [← ENNReal.ofReal_le_ofReal_iff hR,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => gH_nonneg hδ hg _)]
  refine (gH_slice_lint hδ hg hv0 hv t).trans ?_
  refine (lintegral_mono_ae (slice_mass_le hg hH v t)).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gauss_flip hδ hv t,
    ← ENNReal.ofReal_mul hH0, mul_comm H]

private theorem gH_marg_pos {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {g : Vec (n + 1) → ℝ}
    (hg : LogConcaveDensity g) :
    ∃ t, 0 < marginalDensity (gH δ g) (Fin.natAdd n 0) t := by
  have hJi : Integrable (fun q : ℝ × Vec n => gH δ g (Jn q.1 q.2)) (volume.prod volume) :=
    (slice_mp n).integrable_comp_of_integrable (gH_mass hδ hg).1
  obtain ⟨t, ht⟩ := hJi.prod_right_ae.exists
  refine ⟨t, ?_⟩
  have e : ∀ x : Vec n, gH δ g (joinVec x (fun _ : Fin 1 => t)) =
      Real.exp (-gV δ g (joinVec x (fun _ : Fin 1 => t))) := fun x => (exp_gV hδ hg _).symm
  have ht1 : Integrable (fun x : Vec n => gH δ g (joinVec x (fun _ : Fin 1 => t))) := ht
  have ht2 : Integrable (fun x : Vec n =>
      Real.exp (-gV δ g (joinVec x (fun _ : Fin 1 => t)))) := ht1.congr (ae_of_all _ e)
  rw [marginal_slice, integral_congr_ae (ae_of_all _ e)]
  exact integral_exp_pos ht2

private theorem deficit_le {H H' δ : ℝ} (hH' : 0 < H') (hH : 0 < H) (hδ : 0 < δ)
    (h : H' ≤ Real.sqrt (1 + δ) * H) (h0 : 0 ≤ 1 - 1 / (12 * H ^ 2)) :
    1 - 1 / (12 * H' ^ 2) ≤ 1 - 1 / (12 * H ^ 2) + δ := by
  have h1 : 0 < 1 + δ := by linarith
  have k1 : H' ^ 2 ≤ (1 + δ) * H ^ 2 := by
    have h2 := pow_le_pow_left₀ hH'.le h 2
    rw [mul_pow, Real.sq_sqrt h1.le] at h2
    exact h2
  have k2 : 1 / (12 * ((1 + δ) * H ^ 2)) ≤ 1 / (12 * H' ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have k3 : 1 / (12 * ((1 + δ) * H ^ 2)) = 1 / (12 * H ^ 2) / (1 + δ) := by
    rw [div_div]
    congr 1
    ring
  rw [k3] at k2
  generalize 1 / (12 * H ^ 2) = q at h0 k2 ⊢
  have k4 : q - δ ≤ q / (1 + δ) := by
    rw [le_div_iff₀ h1]
    nlinarith [mul_nonneg hδ.le h0, sq_nonneg δ]
  linarith

/-- Moments, transport cost and peak of the Gaussian smoothing `gH δ g` for small `δ`.
Regularity and log-concavity are not part of it: they are proved in `gauss_potential`. -/
private theorem gauss_close {n : ℕ} {g : Vec (n + 1) → ℝ} (hg : IsotropicLogConcave g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Integrable (gH δ g) ∧ (∫ y, gH δ g y) = 1 ∧
      (∀ i, (∫ y, y i * gH δ g y) = 0) ∧
      (∀ i j, (∫ y, y i * y j * gH δ g y) = if i = j then 1 else 0) ∧
      w2Sq (lawOfDensity (gH δ g)) (lawOfDensity g) ≤ ε ∧
      scalarDeficit (marginalDensity (gH δ g) (Fin.natAdd n 0)) ≤
        scalarDeficit (marginalDensity g (Fin.natAdd n 0)) + ε := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨δ, hδe⟩ : ∃ δ : ℝ, δ = ε / (2 * ((n : ℝ) + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδe]
    positivity
  have hδN : 2 * ((n : ℝ) + 1) * δ = ε := by
    rw [hδe]
    field_simp
  have hδε : δ ≤ ε := by
    have h1 : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ.le
    linarith
  have hlc := hg.toLogConcaveDensity
  obtain ⟨hi, hmass⟩ := gH_mass hδ hlc
  obtain ⟨m1, m2⟩ := gH_moments hδ hg
  refine ⟨δ, hδ, hi, hmass, m1, m2, ?_, ?_⟩
  · refine (gH_w2 hδ hg).trans (le_of_eq ?_)
    rw [← hδN]
    push_cast
    ring
  · obtain ⟨hH0, hH, -, -, hd, -⟩ :=
      scalar_deficit_identity (marginalDensity_scalarLogConcave hg (Fin.natAdd n 0)).1
    have hle := gH_marg_le hδ hlc (le_of_lt hH0) hH
    obtain ⟨t, ht⟩ := gH_marg_pos hδ hlc
    have hb : BddAbove (range (marginalDensity (gH δ g) (Fin.natAdd n 0))) := by
      refine ⟨Real.sqrt (1 + δ) * densitySup (marginalDensity g (Fin.natAdd n 0)), ?_⟩
      rintro _ ⟨s, rfl⟩
      exact hle s
    have h1 : 0 < densitySup (marginalDensity (gH δ g) (Fin.natAdd n 0)) :=
      lt_of_lt_of_le ht (le_csSup hb (mem_range_self t))
    have h2 : densitySup (marginalDensity (gH δ g) (Fin.natAdd n 0)) ≤
        Real.sqrt (1 + δ) * densitySup (marginalDensity g (Fin.natAdd n 0)) := by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨s, rfl⟩
      exact hle s
    have h3 := deficit_le h1 hH0 hδ h2 hd
    unfold scalarDeficit
    linarith

/-- The law of `(X + √δ G) / √(1 + δ)` with `X` of density `g` and `G` Gaussian.
It stays isotropic, and its potential is smooth with two-sided Hessian bounds. -/
private theorem gauss_smooth {n : ℕ} {κ : ℝ} {g : Vec (n + 1) → ℝ} (hκ : 0 < κ)
    (hg : IsotropicLogConcave g) (hs : StrongLC κ g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Vec (n + 1) → ℝ) (α β : ℝ), SmoothStrongPotential V α β ∧
      IsotropicLogConcave (fun w => Real.exp (-V w)) ∧
      w2Sq (lawOfDensity (fun w => Real.exp (-V w))) (lawOfDensity g) ≤ ε ∧
      scalarDeficit (marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)) ≤
        scalarDeficit (marginalDensity g (Fin.natAdd n 0)) + ε := by
  obtain ⟨δ, hδ, hi, hmass, hm, hc, hw, hd⟩ := gauss_close hg hε
  have hlc := hg.toLogConcaveDensity
  have e : (fun w => Real.exp (-gV δ g w)) = gH δ g := funext fun w => exp_gV hδ hlc w
  refine ⟨gV δ g, _, _, gauss_potential hκ hδ hlc hs, ?_, ?_, ?_⟩
  · rw [e]
    refine ⟨⟨fun y => ?_, hi, hmass, ?_⟩, hm, hc⟩
    · rw [← exp_gV hδ hlc]
      exact (Real.exp_pos _).le
    · intro y z t h0 h1
      have hnn : ∀ y, 0 ≤ gH δ g y := fun y => by
        rw [← exp_gV hδ hlc]
        exact (Real.exp_pos _).le
      refine le_trans ?_ (gH_strongLC hκ hδ hlc hs y z t h0 h1)
      refine le_mul_of_one_le_right
        (mul_nonneg (Real.rpow_nonneg (hnn _) _) (Real.rpow_nonneg (hnn _) _))
        (Real.one_le_exp ?_)
      exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg h0.le (by linarith)))
        (eucSqNorm_nonneg _)
  · rw [e]
    exact hw
  · rw [e]
    exact hd

/-! ### Whitening the Gaussian tilt: linear algebra -/

def kd {N : ℕ} (i j : Fin N) : ℝ := if i = j then 1 else 0

private theorem kd_self {N : ℕ} (i : Fin N) : kd i i = 1 := by
  unfold kd
  exact if_pos rfl

private theorem kd_ne {N : ℕ} {i j : Fin N} (h : i ≠ j) : kd i j = 0 := by
  unfold kd
  exact if_neg h

theorem kd_symm {N : ℕ} (i j : Fin N) : kd i j = kd j i := by
  unfold kd
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem kd_sum {N : ℕ} (x : Fin N → ℝ) (e : Fin N) : ∑ b, x b * kd b e = x e := by
  unfold kd
  rw [Finset.sum_eq_single e]
  · rw [if_pos rfl, mul_one]
  · intro b _ hb
    rw [if_neg hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ e) h

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem psd_root {N : ℕ} {T : Matrix (Fin N) (Fin N) ℝ} (hT : T.PosSemidef) :
    ∃ R : Matrix (Fin N) (Fin N) ℝ, R.PosSemidef ∧ R * R = T :=
  ⟨CFC.sqrt T, Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg T),
    CFC.sqrt_mul_sqrt_self T hT.nonneg⟩

private theorem psd_col {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.PosSemidef)
    (d : Vec N) : (∑ a, d a ^ 2) ≤ ∑ a, (R.mulVec d a + d a) ^ 2 := by
  have h : 0 ≤ ∑ a, d a * R.mulVec d a := by
    have h1 := hR.dotProduct_mulVec_nonneg d
    simpa only [dotProduct, Pi.star_apply, star_trivial] using h1
  have h2 : 0 ≤ ∑ a, R.mulVec d a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have e : (∑ a, (R.mulVec d a + d a) ^ 2) =
      (∑ a, R.mulVec d a ^ 2) + 2 * (∑ a, d a * R.mulVec d a) + ∑ a, d a ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  linarith

set_option maxHeartbeats 1000000 in
/-- The Schur complement along `e`, with `1` put back in place `(e, e)`, is positive. -/
private theorem schur_psd {N : ℕ} (e : Fin N) {S T : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosDef) (hT : ∀ a b, T a b = S a b - S a e * S b e / S e e + kd a e * kd b e) :
    T.PosSemidef := by
  have hs : 0 < S e e := hS.diag_pos
  have sym : ∀ i j, S i j = S j i := by
    intro i j
    have h := hS.1.apply i j
    rw [star_trivial] at h
    exact h.symm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial]
    rw [hT, hT, sym b a]
    ring
  obtain ⟨P, hP⟩ : ∃ P : Fin N → ℝ, ∀ a, (∑ b, S a b * v b) = P a := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, (∑ a, v a * S a e) = L := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = L / S e e := ⟨_, rfl⟩
  have hcS : c * S e e = L := by rw [hc]; exact div_mul_cancel₀ _ hs.ne'
  have hPe : P e = L := by
    rw [← hP, ← hL]
    exact Finset.sum_congr rfl fun b _ => by rw [sym e b, mul_comm]
  obtain ⟨w, hw⟩ : ∃ w : Fin N → ℝ, ∀ a, w a = v a - c * kd a e := ⟨_, fun _ => rfl⟩
  have inner : ∀ a, (∑ b, S a b * w b) = P a - c * S a e := by
    intro a
    have h1 : (∑ b, S a b * w b) = (∑ b, S a b * v b) - c * ∑ b, S a b * kd b e := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [hw b]; ring
    have h2 : (∑ b, S a b * kd b e) = S a e := kd_sum (fun b => S a b) e
    rw [h1, h2, hP]
  have hQ : 0 ≤ ∑ a, w a * ∑ b, S a b * w b := by
    have h1 := hS.posSemidef.dotProduct_mulVec_nonneg w
    simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial] using h1
  have outer : (∑ a, w a * ∑ b, S a b * w b) =
      (∑ a, v a * P a) - c * (∑ a, v a * S a e) - c * (∑ a, P a * kd a e) +
        c * c * ∑ a, S a e * kd a e := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [inner a, hw a]; ring
  have k1 : (∑ a, P a * kd a e) = P e := kd_sum P e
  have k2 : (∑ a, S a e * kd a e) = S e e := kd_sum (fun a => S a e) e
  have k3 : (∑ a, v a * kd a e) = v e := kd_sum v e
  rw [outer, hL, k1, k2, hPe] at hQ
  have t1 : ∀ a, (∑ b, T a b * v b) = P a - S a e * c + kd a e * v e := by
    intro a
    have h1 : (∑ b, T a b * v b) = (∑ b, S a b * v b) -
        S a e / S e e * (∑ b, v b * S b e) + kd a e * ∑ b, v b * kd b e := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [hT a b]; ring
    rw [h1, k3, hP, hL, hc]
    ring
  have t2 : (∑ a, v a * ∑ b, T a b * v b) =
      (∑ a, v a * P a) - c * (∑ a, v a * S a e) + v e * ∑ a, v a * kd a e := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [t1 a]; ring
  have goal' : 0 ≤ ∑ a, v a * ∑ b, T a b * v b := by
    rw [t2, hL, k3]
    have h3 : c * c * S e e = c * L := by rw [mul_assoc, hcS]
    have h4 := mul_self_nonneg (v e)
    linarith
  have h5 : star v ⬝ᵥ T.mulVec v = ∑ a, v a * ∑ b, T a b * v b := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
  rw [h5]
  exact goal'

set_option maxHeartbeats 1000000 in
/-- A square root `A Aᵀ = S` whose row `e` is a multiple of the basis vector `e`,
with an explicit bound for its distance from the identity. -/
theorem whiten_root {N : ℕ} (e : Fin N) {S : Matrix (Fin N) (Fin N) ℝ}
    (hS : S.PosDef) :
    ∃ A : Matrix (Fin N) (Fin N) ℝ, A * A.transpose = S ∧
      (∀ j, A e j = Real.sqrt (S e e) * kd j e) ∧
      ∀ i j, (A i j - kd i j - (S i e / Real.sqrt (S e e) - kd i e) * kd j e) ^ 2 ≤
        ∑ a, (S a j - S a e * S j e / S e e + kd a e * kd j e - kd a j) ^ 2 := by
  have hs : 0 < S e e := hS.diag_pos
  have hσ : 0 < Real.sqrt (S e e) := Real.sqrt_pos.2 hs
  have hσσ : Real.sqrt (S e e) * Real.sqrt (S e e) = S e e := Real.mul_self_sqrt hs.le
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin N) (Fin N) ℝ,
      ∀ a b, T a b = S a b - S a e * S b e / S e e + kd a e * kd b e :=
    ⟨Matrix.of fun a b => S a b - S a e * S b e / S e e + kd a e * kd b e, fun _ _ => rfl⟩
  obtain ⟨R, hR, hRR⟩ := psd_root (schur_psd e hS hT)
  have symR : ∀ i j, R i j = R j i := by
    intro i j
    have h := hR.1.apply i j
    rw [star_trivial] at h
    exact h.symm
  have hRT : ∀ a j, (∑ b, R a b * R b j) = T a j := by
    intro a j
    rw [← hRR, Matrix.mul_apply]
  have hcol : ∀ j a, R.mulVec (fun b => R b j - kd b j) a + (R a j - kd a j) =
      T a j - kd a j := by
    intro j a
    have h1 : R.mulVec (fun b => R b j - kd b j) a = ∑ b, R a b * (R b j - kd b j) := rfl
    have h2 : (∑ b, R a b * (R b j - kd b j)) =
        (∑ b, R a b * R b j) - ∑ b, R a b * kd b j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    have h3 : (∑ b, R a b * kd b j) = R a j := kd_sum (fun b => R a b) j
    rw [h1, h2, h3, hRT]
    ring
  have hbd : ∀ j, (∑ a, (R a j - kd a j) ^ 2) ≤ ∑ a, (T a j - kd a j) ^ 2 := by
    intro j
    have h1 := psd_col hR (fun b => R b j - kd b j)
    simp only [hcol j] at h1
    exact h1
  have hRe : ∀ a, R a e = kd a e := by
    have h1 := hbd e
    have h2 : (∑ a, (T a e - kd a e) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have h3 : S a e * S e e / S e e = S a e := mul_div_cancel_right₀ _ hs.ne'
      rw [hT, h3, kd_self]
      ring
    rw [h2] at h1
    intro a
    have h4 : (R a e - kd a e) ^ 2 ≤ ∑ a, (R a e - kd a e) ^ 2 :=
      Finset.single_le_sum (f := fun a => (R a e - kd a e) ^ 2)
        (fun a _ => sq_nonneg _) (Finset.mem_univ a)
    have h5 : (R a e - kd a e) ^ 2 = 0 := le_antisymm (h4.trans h1) (sq_nonneg _)
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h5)
  obtain ⟨c, hc⟩ : ∃ c : Fin N → ℝ, ∀ i, c i = S i e / Real.sqrt (S e e) - kd i e :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin N) (Fin N) ℝ, ∀ i j, A i j = R i j + c i * kd j e :=
    ⟨Matrix.of fun i j => R i j + c i * kd j e, fun _ _ => rfl⟩
  refine ⟨A, ?_, fun j => ?_, fun i j => ?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    have h1 : (∑ k, A i k * A.transpose k j) = (∑ k, R i k * R k j) +
        c j * (∑ k, R i k * kd k e) + c i * (∑ k, R j k * kd k e) +
          c i * c j * ∑ k, kd k e * kd k e := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.transpose_apply, hA, hA, symR k j]
      ring
    have h2 : (∑ k, R i k * kd k e) = R i e := kd_sum (fun k => R i k) e
    have h3 : (∑ k, R j k * kd k e) = R j e := kd_sum (fun k => R j k) e
    have h4 : (∑ k, kd k e * kd k e) = kd e e := kd_sum (fun k => kd k e) e
    have h5 : S i e / Real.sqrt (S e e) * (S j e / Real.sqrt (S e e)) =
        S i e * S j e / S e e := by
      rw [div_mul_div_comm, hσσ]
    rw [h1, h2, h3, h4, hRT, hRe, hRe, hT, hc, hc, kd_self]
    linear_combination h5
  · have h6 : S e e / Real.sqrt (S e e) = Real.sqrt (S e e) := Real.div_sqrt
    rw [hA, symR e j, hRe, hc, kd_self, h6]
    ring
  · have h7 : A i j - kd i j - (S i e / Real.sqrt (S e e) - kd i e) * kd j e =
        R i j - kd i j := by
      rw [hA, hc]
      ring
    rw [h7]
    have h8 : (R i j - kd i j) ^ 2 ≤ ∑ a, (R a j - kd a j) ^ 2 :=
      Finset.single_le_sum (f := fun a => (R a j - kd a j) ^ 2)
        (fun a _ => sq_nonneg _) (Finset.mem_univ i)
    refine h8.trans ((hbd j).trans (le_of_eq ?_))
    exact Finset.sum_congr rfl fun a _ => by rw [hT a j]

private theorem det_tendsto {N : ℕ} {A : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ}
    (h : ∀ i j, Tendsto (fun k => A k i j) atTop (𝓝 (B i j))) :
    Tendsto (fun k => (A k).det) atTop (𝓝 B.det) := by
  simp only [Matrix.det_apply']
  exact tendsto_finsetSum _ fun σ _ =>
    tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => h _ _)

theorem inv_tendsto {N : ℕ} {A : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.det ≠ 0)
    (h : ∀ i j, Tendsto (fun k => A k i j) atTop (𝓝 (B i j))) (i j : Fin N) :
    Tendsto (fun k => (A k)⁻¹ i j) atTop (𝓝 (B⁻¹ i j)) := by
  have e : ∀ M : Matrix (Fin N) (Fin N) ℝ, M⁻¹ i j =
      (M.det)⁻¹ * (M.updateRow j (Pi.single i 1)).det := by
    intro M
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
  rw [e B]
  refine Tendsto.congr (fun k => (e (A k)).symm) ?_
  refine ((det_tendsto h).inv₀ hB).mul (det_tendsto fun a b => ?_)
  by_cases ha : a = j
  · subst ha
    simp only [Matrix.updateRow_self]
    exact tendsto_const_nhds
  · simp only [Matrix.updateRow_ne ha]
    exact h a b

theorem root_tendsto {N : ℕ} (e : Fin N) {S A : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (hS : ∀ i j, Tendsto (fun k => S k i j) atTop (𝓝 (kd i j)))
    (hA : ∀ k i j, (A k i j - kd i j -
      (S k i e / Real.sqrt (S k e e) - kd i e) * kd j e) ^ 2 ≤
        ∑ a, (S k a j - S k a e * S k j e / S k e e + kd a e * kd j e - kd a j) ^ 2)
    (i j : Fin N) : Tendsto (fun k => A k i j) atTop (𝓝 (kd i j)) := by
  have h1 : (kd e e : ℝ) ≠ 0 := by rw [kd_self]; exact one_ne_zero
  have r0 : ∀ a, Tendsto (fun k => S k a e * S k j e / S k e e) atTop
      (𝓝 (kd a e * kd j e / kd e e)) := fun a => ((hS a e).mul (hS j e)).div (hS e e) h1
  have r1 : Tendsto (fun k => ∑ a, (S k a j - S k a e * S k j e / S k e e +
      kd a e * kd j e - kd a j) ^ 2) atTop
      (𝓝 (∑ a, (kd a j - kd a e * kd j e / kd e e + kd a e * kd j e - kd a j) ^ 2)) :=
    tendsto_finsetSum _ fun a _ => (((((hS a j).sub (r0 a)).add
      (tendsto_const_nhds (x := kd a e * kd j e))).sub
        (tendsto_const_nhds (x := kd a j))).pow 2)
  have r2 : (∑ a, (kd a j - kd a e * kd j e / kd e e + kd a e * kd j e - kd a j) ^ 2) =
      (0 : ℝ) := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [kd_self]
    ring
  rw [r2] at r1
  have r3 := r1.sqrt
  rw [Real.sqrt_zero] at r3
  have r4 : Tendsto (fun k => A k i j - kd i j -
      (S k i e / Real.sqrt (S k e e) - kd i e) * kd j e) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => by
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (hA k i j)) r3
  have s1 := (hS e e).sqrt
  rw [kd_self, Real.sqrt_one] at s1
  have s2 : Tendsto (fun k => S k i e / Real.sqrt (S k e e)) atTop (𝓝 (kd i e / 1)) :=
    (hS i e).div s1 one_ne_zero
  have r5 : Tendsto (fun k => (S k i e / Real.sqrt (S k e e) - kd i e) * kd j e) atTop
      (𝓝 ((kd i e / 1 - kd i e) * kd j e)) :=
    (s2.sub (tendsto_const_nhds (x := kd i e))).mul (tendsto_const_nhds (x := kd j e))
  have r6 := (r4.add r5).add (tendsto_const_nhds (x := kd i j))
  have e1 : (0 : ℝ) + (kd i e / 1 - kd i e) * kd j e + kd i j = kd i j := by ring
  rw [e1] at r6
  exact r6.congr fun k => by ring

/-! ### Whitening the Gaussian tilt: densities -/

set_option maxHeartbeats 1000000 in
/-- Mean and covariance of a log-concave density, and the density whitened by any root. -/
theorem whiten_data {n : ℕ} {f : Vec n → ℝ} (hf : LogConcaveDensity f) :
    ∃ (m : Vec n) (S : Matrix (Fin n) (Fin n) ℝ), (∀ i, m i = ∫ x, x i * f x) ∧
      (∀ i j, S i j = (∫ x, x i * x j * f x) - m i * m j) ∧ S.PosDef ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A * A.transpose = S → A.det ≠ 0 ∧
        IsotropicLogConcave (fun y => |A.det| * f (m + A.mulVec y)) := by
  obtain ⟨hc1, hc2⟩ := logConcave_moments hf
  let m : Vec n := fun i => ∫ x, x i * f x
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∫ x, (x i - m i) * (x j - m j) * f x
  have hSi : ∀ i j, Integrable (fun x : Vec n => (x i - m i) * (x j - m j) * f x) := by
    intro i j
    refine (((hc2 i j).sub ((hc1 i).const_mul (m j))).sub
      (((hc1 j).const_mul (m i)).sub (hf.integrable.const_mul (m i * m j)))).congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hexp : ∀ (u v : Vec n) (x : Vec n), eucInner u (x - m) * eucInner v (x - m) * f x =
      ∑ i, ∑ j, u i * v j * ((x i - m i) * (x j - m j) * f x) := by
    intro u v x
    simp only [eucInner, Pi.sub_apply, Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hquad : ∀ u v : Vec n,
      Integrable (fun x => eucInner u (x - m) * eucInner v (x - m) * f x) ∧
      (∫ x, eucInner u (x - m) * eucInner v (x - m) * f x) = ∑ i, ∑ j, u i * v j * S i j := by
    intro u v
    simp only [hexp]
    refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hSi i j).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hSi i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hSi i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hSpd : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, S, Matrix.of_apply, star_trivial]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    · intro u hu
      have e : star u ⬝ᵥ S.mulVec u = ∑ i, ∑ j, u i * u j * S i j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_trivial]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e, ← (hquad u u).2]
      have hnn : ∀ x : Vec n, 0 ≤ eucInner u (x - m) * eucInner u (x - m) * f x := fun x =>
        mul_nonneg (mul_self_nonneg _) (hf.nonneg x)
      refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 => ?_
      have h1 := (integral_eq_zero_iff_of_nonneg hnn (hquad u u).1).1 h0.symm
      have h2 : ∀ᵐ x : Vec n, eucInner u (x - m) ≠ 0 :=
        measure_eq_zero_iff_ae_notMem.1 (eucInner_hyperplane_null u m hu)
      have h3 : f =ᵐ[volume] fun _ => 0 := by
        filter_upwards [h1, h2] with x hx hx2
        have : eucInner u (x - m) * eucInner u (x - m) * f x = 0 := hx
        exact (mul_eq_zero.1 this).resolve_left (mul_self_ne_zero.2 hx2)
      have h4 := integral_congr_ae h3
      rw [hf.mass] at h4
      simp at h4
  refine ⟨m, S, fun _ => rfl, fun i j => ?_, hSpd, fun A hAS => ?_⟩
  · have e : ∀ x : Vec n, (x i - m i) * (x j - m j) * f x =
        (x i * x j * f x - m j * (x i * f x)) - (m i * (x j * f x) - m i * m j * f x) := by
      intro x
      ring
    have i1 : Integrable (fun x : Vec n => x i * x j * f x - m j * (x i * f x)) :=
      (hc2 i j).sub ((hc1 i).const_mul (m j))
    have i2 : Integrable (fun x : Vec n => m i * (x j * f x) - m i * m j * f x) :=
      ((hc1 j).const_mul (m i)).sub (hf.integrable.const_mul (m i * m j))
    have mi : ∀ i, (∫ x, x i * f x) = m i := fun _ => rfl
    have h1 : S i j = ∫ x, (x i - m i) * (x j - m j) * f x := rfl
    rw [h1, integral_congr_ae (ae_of_all _ e), integral_sub i1 i2,
      integral_sub (hc2 i j) ((hc1 i).const_mul (m j)),
      integral_sub ((hc1 j).const_mul (m i)) (hf.integrable.const_mul (m i * m j)),
      integral_const_mul (m j), integral_const_mul (m i), integral_const_mul (m i * m j),
      hf.mass, mi i, mi j]
    ring
  have hdet : A.det ≠ 0 := by
    intro h0
    have := hSpd.det_pos
    rw [← hAS, Matrix.det_mul, h0, zero_mul] at this
    exact lt_irrefl _ this
  have hdu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  let D := |A.det|
  have hD : 0 < D := abs_pos.2 hdet
  let φ : Vec n → Vec n := fun y => m + A.mulVec y
  let ft : Vec n → ℝ := fun y => D * f (φ y)
  have hcv : ∀ g : Vec n → ℝ, (∫ y, g (φ y) * ft y) = ∫ x, g x * f x := by
    intro g
    rw [(affine_cv A hdet m (fun x => g x * f x)).1]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [ft, φ, D]; ring)
  have hinv : ∀ (y : Vec n) i, y i = eucInner (fun j => A⁻¹ i j) (φ y - m) := by
    intro y i
    have h1 : φ y - m = A.mulVec y := by simp [φ]
    have h2 : A⁻¹.mulVec (A.mulVec y) = y := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdu, Matrix.one_mulVec]
    rw [h1]
    exact (congrFun h2 i).symm
  have hlin : ∀ u : Vec n, (∫ x, eucInner u x * f x) = eucInner u m := by
    intro u
    have e : (fun x => eucInner u x * f x) = fun x => ∑ i, u i * (x i * f x) := by
      funext x; simp only [eucInner, Finset.sum_mul, mul_assoc]
    rw [e, integral_finsetSum _ fun i _ => (hc1 i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hsubi : ∀ u x : Vec n, eucInner u (x - m) = eucInner u x - eucInner u m := by
    intro u x
    simp only [eucInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hiso : IsotropicLogConcave ft := by
    refine ⟨⟨fun y => mul_nonneg hD.le (hf.nonneg _), (affine_cv A hdet m f).2.1 hf.integrable,
      ((affine_cv A hdet m f).1).symm.trans hf.mass, ?_⟩, ?_, ?_⟩
    · intro x y t h0 h1
      have e : φ ((1 - t) • x + t • y) = (1 - t) • φ x + t • φ y := by
        simp only [φ, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
        funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [ft]
      rw [e, Real.mul_rpow hD.le (hf.nonneg _), Real.mul_rpow hD.le (hf.nonneg _)]
      have hDD : D ^ (1 - t) * D ^ t = D := by
        rw [← Real.rpow_add hD]; simp
      calc _ = (D ^ (1 - t) * D ^ t) * (f (φ x) ^ (1 - t) * f (φ y) ^ t) := by ring
        _ ≤ _ := by
          rw [hDD]
          exact mul_le_mul_of_nonneg_left (hf.logConcave _ _ t h0 h1) hD.le
    · intro i
      have e : (fun y : Vec n => y i * ft y) =
          fun y => (fun x => eucInner (fun j => A⁻¹ i j) (x - m)) (φ y) * ft y := by
        funext y; rw [hinv y i]
      rw [e]
      refine (hcv (fun x => eucInner (fun j => A⁻¹ i j) (x - m))).trans ?_
      simp only [hsubi, sub_mul]
      have i1 : Integrable (fun x => eucInner (fun j => A⁻¹ i j) x * f x) := by
        have e : (fun x : Vec n => eucInner (fun j => A⁻¹ i j) x * f x) =
            fun x => ∑ k, A⁻¹ i k * (x k * f x) := by
          funext x; simp only [eucInner, Finset.sum_mul, mul_assoc]
        rw [e]; exact integrable_finsetSum _ fun k _ => (hc1 k).const_mul _
      rw [integral_sub i1 (hf.integrable.const_mul _), hlin, integral_const_mul, hf.mass]
      ring
    · intro i j
      have e : (fun y : Vec n => y i * y j * ft y) = fun y => (fun x =>
          eucInner (fun j => A⁻¹ i j) (x - m) * eucInner (fun k => A⁻¹ j k) (x - m)) (φ y) *
            ft y := by
        funext y; rw [hinv y i, hinv y j]
      rw [e]
      refine (hcv (fun x =>
        eucInner (fun j => A⁻¹ i j) (x - m) * eucInner (fun k => A⁻¹ j k) (x - m))).trans ?_
      rw [(hquad _ _).2]
      have h1 : A⁻¹ * S * (A⁻¹).transpose = 1 := by
        rw [← hAS, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdu, Matrix.one_mul,
          ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdu, Matrix.transpose_one]
      have h2 := congrFun (congrFun h1 i) j
      rw [Matrix.one_apply] at h2
      rw [← h2]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  exact ⟨hdet, hiso⟩

theorem slc_const {N : ℕ} {κ c : ℝ} {g : Vec N → ℝ} (hc : 0 < c)
    (h0 : ∀ x, 0 ≤ g x) (h : StrongLC κ g) : StrongLC κ (fun x => c * g x) := by
  unfold StrongLC
  intro x y t ht0 ht1
  change (c * g x) ^ (1 - t) * (c * g y) ^ t *
    Real.exp (κ / 2 * (t * (1 - t)) * eucSqNorm (x - y)) ≤ c * g ((1 - t) • x + t • y)
  have cc : c ^ (1 - t) * c ^ t = c := by
    rw [← Real.rpow_add hc]; simp
  rw [Real.mul_rpow hc.le (h0 x), Real.mul_rpow hc.le (h0 y)]
  calc _ = (c ^ (1 - t) * c ^ t) * (g x ^ (1 - t) * g y ^ t *
        Real.exp (κ / 2 * (t * (1 - t)) * eucSqNorm (x - y))) := by ring
    _ ≤ _ := by
        rw [cc]
        exact mul_le_mul_of_nonneg_left (h x y t ht0 ht1) hc.le

theorem slc_affine {N : ℕ} {κ C : ℝ} {g : Vec N → ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (h0 : ∀ x, 0 ≤ g x) (h : StrongLC κ g) (A : Matrix (Fin N) (Fin N) ℝ) (m : Vec N)
    (hq : ∀ v : Vec N, eucSqNorm v ≤ C * eucSqNorm (A.mulVec v)) :
    StrongLC (κ / C) (fun y => g (m + A.mulVec y)) := by
  unfold StrongLC
  intro x y t ht0 ht1
  change g (m + A.mulVec x) ^ (1 - t) * g (m + A.mulVec y) ^ t *
    Real.exp (κ / C / 2 * (t * (1 - t)) * eucSqNorm (x - y)) ≤
      g (m + A.mulVec ((1 - t) • x + t • y))
  have e : m + A.mulVec ((1 - t) • x + t • y) =
      (1 - t) • (m + A.mulVec x) + t • (m + A.mulVec y) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have d : (m + A.mulVec x) - (m + A.mulVec y) = A.mulVec (x - y) := by
    rw [Matrix.mulVec_sub]
    abel
  have key := h (m + A.mulVec x) (m + A.mulVec y) t ht0 ht1
  rw [d] at key
  rw [e]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (mul_nonneg (Real.rpow_nonneg (h0 _) _) (Real.rpow_nonneg (h0 _) _))) key
  have h3 : eucSqNorm (x - y) / C ≤ eucSqNorm (A.mulVec (x - y)) := by
    rw [div_le_iff₀ hC]
    linarith [hq (x - y)]
  have h4 : 0 ≤ κ / 2 * (t * (1 - t)) :=
    mul_nonneg (by linarith) (mul_nonneg ht0.le (by linarith))
  calc κ / C / 2 * (t * (1 - t)) * eucSqNorm (x - y)
      = κ / 2 * (t * (1 - t)) * (eucSqNorm (x - y) / C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 h4

theorem inv_quad {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Vec N, eucSqNorm v ≤ C * eucSqNorm (A.mulVec v) := by
  have hC0 : 0 ≤ ∑ i, eucSqNorm (fun j => A⁻¹ i j) :=
    Finset.sum_nonneg fun i _ => eucSqNorm_nonneg _
  refine ⟨1 + ∑ i, eucSqNorm (fun j => A⁻¹ i j), by linarith, fun v => ?_⟩
  have h1 : A⁻¹.mulVec (A.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA),
      Matrix.one_mulVec]
  have h2 : ∀ i, v i = eucInner (fun j => A⁻¹ i j) (A.mulVec v) := fun i =>
    (congrFun h1 i).symm
  have h3 : eucSqNorm v ≤ (∑ i, eucSqNorm (fun j => A⁻¹ i j)) * eucSqNorm (A.mulVec v) := by
    rw [Finset.sum_mul]
    change (∑ i, v i ^ 2) ≤ _
    refine Finset.sum_le_sum fun i _ => ?_
    have h4 := eucInner_sq_le (fun j => A⁻¹ i j) (A.mulVec v)
    rw [← h2 i] at h4
    exact h4
  have h5 := eucSqNorm_nonneg (A.mulVec v)
  linarith

/-- The Gaussian tilt of `f` with parameter `1 / (k + 1)`, not normalised. -/
def th {N : ℕ} (f : Vec N → ℝ) (k : ℕ) (x : Vec N) : ℝ :=
  f x * Real.exp (-(1 / ((k : ℝ) + 1)) / 2 * eucSqNorm x)

/-- The normalised Gaussian tilt. -/
def tn {N : ℕ} (f : Vec N → ℝ) (k : ℕ) (x : Vec N) : ℝ :=
  (∫ w, th f k w)⁻¹ * th f k x

theorem dk_pos (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := by positivity

private theorem th_nonneg {N : ℕ} {f : Vec N → ℝ} (hf : LogConcaveDensity f) (k : ℕ)
    (x : Vec N) : 0 ≤ th f k x := mul_nonneg (hf.nonneg x) (Real.exp_pos _).le

theorem th_le {N : ℕ} {f : Vec N → ℝ} (hf : LogConcaveDensity f) (k : ℕ)
    (x : Vec N) : th f k x ≤ f x := by
  refine mul_le_of_le_one_right (hf.nonneg x) (Real.exp_le_one_iff.2 ?_)
  have h1 := dk_pos k
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (eucSqNorm_nonneg x)

private theorem th_meas {N : ℕ} {f : Vec N → ℝ} (hf : LogConcaveDensity f) (k : ℕ) :
    AEStronglyMeasurable (th f k) volume := by
  have c : Continuous (fun x : Vec N =>
      Real.exp (-(1 / ((k : ℝ) + 1)) / 2 * eucSqNorm x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_eucSqNorm)
  exact hf.integrable.aestronglyMeasurable.mul c.aestronglyMeasurable

private theorem th_int {N : ℕ} {f : Vec N → ℝ} (hf : LogConcaveDensity f) (k : ℕ) :
    Integrable (th f k) := by
  refine hf.integrable.mono' (th_meas hf k) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (th_nonneg hf k x)]
  exact th_le hf k x

theorem th_pos {N : ℕ} {f : Vec N → ℝ} (hf : LogConcaveDensity f) (k : ℕ) :
    0 < ∫ w, th f k w := by
  refine lt_of_le_of_ne (integral_nonneg (th_nonneg hf k)) fun h0 => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (th_nonneg hf k) (th_int hf k)).1 h0.symm
  have h3 : f =ᵐ[volume] fun _ => 0 := by
    filter_upwards [h1] with x hx
    have hx' : f x * Real.exp (-(1 / ((k : ℝ) + 1)) / 2 * eucSqNorm x) = 0 := hx
    exact (mul_eq_zero.1 hx').resolve_right (Real.exp_ne_zero _)
  have h4 := integral_congr_ae h3
  rw [hf.mass] at h4
  simp at h4

theorem th_lim {N : ℕ} (f : Vec N → ℝ) (x : Vec N) :
    Tendsto (fun k => th f k x) atTop (𝓝 (f x)) := by
  have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun k : ℕ => -(1 / ((k : ℝ) + 1)) / 2 * eucSqNorm x) atTop
      (𝓝 (-0 / 2 * eucSqNorm x)) := (h1.neg.div_const 2).mul_const _
  have h3 : Tendsto (fun k : ℕ => f x *
      Real.exp (-(1 / ((k : ℝ) + 1)) / 2 * eucSqNorm x)) atTop
      (𝓝 (f x * Real.exp (-0 / 2 * eucSqNorm x))) :=
    ((Real.continuous_exp.tendsto _).comp h2).const_mul (f x)
  have e : f x * Real.exp (-0 / 2 * eucSqNorm x) = f x := by
    rw [neg_zero, zero_div, zero_mul, Real.exp_zero, mul_one]
  rw [e] at h3
  exact h3

private theorem th_slc {N : ℕ} {f : Vec N → ℝ} (hf : LogConcaveDensity f) (k : ℕ) :
    StrongLC (1 / ((k : ℝ) + 1)) (th f k) := by
  unfold StrongLC
  intro x y t h0 h1
  unfold th
  generalize 1 / ((k : ℝ) + 1) = δ
  have hc := sq_combo x y t
  rw [Real.mul_rpow (hf.nonneg x) (Real.exp_pos _).le,
    Real.mul_rpow (hf.nonneg y) (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul, hc]
  have e : -δ / 2 * ((1 - t) * eucSqNorm x + t * eucSqNorm y -
      t * (1 - t) * eucSqNorm (x - y)) = -δ / 2 * eucSqNorm x * (1 - t) +
        -δ / 2 * eucSqNorm y * t + δ / 2 * (t * (1 - t)) * eucSqNorm (x - y) := by
    ring
  rw [e, Real.exp_add, Real.exp_add]
  calc _ = f x ^ (1 - t) * f y ^ t * (Real.exp (-δ / 2 * eucSqNorm x * (1 - t)) *
        Real.exp (-δ / 2 * eucSqNorm y * t) *
          Real.exp (δ / 2 * (t * (1 - t)) * eucSqNorm (x - y))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hf.logConcave x y t h0 h1)
        (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _)).le

theorem tn_nonneg {N : ℕ} {f : Vec N → ℝ} (hf : LogConcaveDensity f) (k : ℕ)
    (x : Vec N) : 0 ≤ tn f k x :=
  mul_nonneg (inv_nonneg.2 (th_pos hf k).le) (th_nonneg hf k x)

theorem tn_slc {N : ℕ} {f : Vec N → ℝ} (hf : LogConcaveDensity f) (k : ℕ) :
    StrongLC (1 / ((k : ℝ) + 1)) (tn f k) :=
  slc_const (inv_pos.2 (th_pos hf k)) (th_nonneg hf k) (th_slc hf k)

theorem tn_density {N : ℕ} {f : Vec N → ℝ} (hf : LogConcaveDensity f) (k : ℕ) :
    LogConcaveDensity (tn f k) := by
  refine ⟨tn_nonneg hf k, (th_int hf k).const_mul _, ?_, ?_⟩
  · have h1 : (∫ x, tn f k x) = (∫ w, th f k w)⁻¹ * ∫ w, th f k w :=
      integral_const_mul _ _
    rw [h1]
    exact inv_mul_cancel₀ (th_pos hf k).ne'
  · intro x y t h0 h1
    refine le_trans ?_ (tn_slc hf k x y t h0 h1)
    refine le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg (tn_nonneg hf k _) _)
      (Real.rpow_nonneg (tn_nonneg hf k _) _)) (Real.one_le_exp ?_)
    have h2 := dk_pos k
    exact mul_nonneg (mul_nonneg (by linarith) (mul_nonneg h0.le (by linarith)))
      (eucSqNorm_nonneg _)

/-- Dominated convergence along the tilts. -/
private theorem tn_dct {N : ℕ} {f : Vec N → ℝ} (hf : LogConcaveDensity f)
    (G : ℕ → Vec N → ℝ) (G' B : Vec N → ℝ)
    (hG : ∀ k, AEStronglyMeasurable (G k) volume) (hB : Integrable (fun x => B x * f x))
    (hb : ∀ k x, |G k x| ≤ B x)
    (hl : ∀ x, Tendsto (fun k => G k x) atTop (𝓝 (G' x))) :
    Tendsto (fun k => ∫ x, G k x * tn f k x) atTop (𝓝 (∫ x, G' x * f x)) := by
  have dct : ∀ (G : ℕ → Vec N → ℝ) (G' B : Vec N → ℝ),
      (∀ k, AEStronglyMeasurable (G k) volume) → Integrable (fun x => B x * f x) →
      (∀ k x, |G k x| ≤ B x) → (∀ x, Tendsto (fun k => G k x) atTop (𝓝 (G' x))) →
      Tendsto (fun k => ∫ x, G k x * th f k x) atTop (𝓝 (∫ x, G' x * f x)) := by
    intro G G' B hG hB hb hl
    refine tendsto_integral_of_dominated_convergence (fun x => B x * f x)
      (fun k => (hG k).mul (th_meas hf k)) hB (fun k => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => (hl x).mul (th_lim f x))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (th_nonneg hf k x)]
    exact mul_le_mul (hb k x) (th_le hf k x) (th_nonneg hf k x)
      ((abs_nonneg _).trans (hb k x))
  have hZ := dct (fun _ _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => aestronglyMeasurable_const) (by simpa only [one_mul] using hf.integrable)
    (fun _ _ => le_of_eq abs_one) (fun _ => tendsto_const_nhds)
  simp only [one_mul] at hZ
  rw [hf.mass] at hZ
  have h1 : Tendsto (fun k => (∫ x, th f k x)⁻¹ * ∫ x, G k x * th f k x) atTop
      (𝓝 ((1 : ℝ)⁻¹ * ∫ x, G' x * f x)) :=
    (hZ.inv₀ one_ne_zero).mul (dct G G' B hG hB hb hl)
  rw [inv_one, one_mul] at h1
  refine h1.congr fun k => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (∫ w, th f k w)⁻¹ * (G k x * th f k x) = G k x * ((∫ w, th f k w)⁻¹ * th f k x)
  ring

theorem tn_mass_lim {N : ℕ} {f : Vec N → ℝ} (hf : LogConcaveDensity f) :
    Tendsto (fun k => ∫ x, th f k x) atTop (𝓝 1) := by
  have h : Tendsto (fun k => ∫ x, th f k x) atTop (𝓝 (∫ x, f x)) := by
    refine tendsto_integral_of_dominated_convergence f (fun k => th_meas hf k) hf.integrable
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => th_lim f x)
    rw [Real.norm_of_nonneg (th_nonneg hf k x)]
    exact th_le hf k x
  rw [hf.mass] at h
  exact h

theorem tn_fix {N : ℕ} {f : Vec N → ℝ} (hf : LogConcaveDensity f) (F : Vec N → ℝ)
    (hF : Measurable F) (hi : Integrable (fun x => F x * f x)) :
    Tendsto (fun k => ∫ x, F x * tn f k x) atTop (𝓝 (∫ x, F x * f x)) := by
  refine tn_dct hf (fun _ => F) F (fun x => |F x|) (fun _ => hF.aestronglyMeasurable) ?_
    (fun _ _ => le_rfl) (fun _ => tendsto_const_nhds)
  refine hi.abs.congr (ae_of_all _ fun x => ?_)
  change |F x * f x| = |F x| * f x
  rw [abs_mul, abs_of_nonneg (hf.nonneg x)]

private theorem iso_sq {N : ℕ} {f : Vec N → ℝ} (hf : IsotropicLogConcave f) :
    (∫ x, eucSqNorm x ∂(lawOfDensity f)) = (N : ℝ) := by
  have hc := (logConcave_moments hf.toLogConcaveDensity).2
  rw [(law_int hf.nonneg hf.integrable (fun x => eucSqNorm x)).2]
  have e : ∀ x : Vec N, eucSqNorm x * f x = ∑ i, x i * x i * f x := by
    intro x
    unfold eucSqNorm
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ fun i _ => hc i i]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)), (∫ x, x i * x i * f x) = 1 :=
    fun i _ => (hf.cov_eq_id i i).trans (if_pos rfl)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-! ### Whitening the Gaussian tilt: the last marginal -/

/-- An almost everywhere bound for a log-concave density holds everywhere. -/
private theorem sup_of_ae {p : ℝ → ℝ} (hp : ScalarLogConcave p) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ t, p t ≤ B) (t₀ : ℝ) : p t₀ ≤ B := by
  by_contra hlt
  push Not at hlt
  have ha : 0 < p t₀ := lt_of_le_of_lt hB hlt
  obtain ⟨y, hy, hpy⟩ : ∃ y, y ≠ t₀ ∧ 0 < p y := by
    by_contra hno
    push Not at hno
    have h1 : ({t₀} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
      compl_mem_ae_iff.2 (measure_singleton t₀)
    have h2 : p =ᵐ[volume] fun _ => 0 := by
      filter_upwards [h1] with y hy
      exact le_antisymm (hno y hy) (hp.nonneg y)
    have h3 := integral_congr_ae h2
    rw [hp.mass] at h3
    simp at h3
  have hl1 : Continuous (fun s : ℝ => (1 : ℝ) - s) := by fun_prop
  have hl2 : Continuous (fun s : ℝ => p t₀ ^ (1 - s)) :=
    (Real.continuous_const_rpow ha.ne').comp hl1
  have hc : Continuous (fun s : ℝ => p t₀ ^ (1 - s) * p y ^ s) :=
    hl2.mul (Real.continuous_const_rpow hpy.ne')
  have h0 : B < p t₀ ^ (1 - (0 : ℝ)) * p y ^ (0 : ℝ) := by
    rw [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    exact hlt
  have hO : IsOpen {s : ℝ | B < p t₀ ^ (1 - s) * p y ^ s} := isOpen_lt continuous_const hc
  obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 hO 0 h0
  have hyt : y - t₀ ≠ 0 := sub_ne_zero.2 hy
  have hsc : Continuous (fun t : ℝ => (t - t₀) / (y - t₀)) := by fun_prop
  have hU : IsOpen ((fun t : ℝ => (t - t₀) / (y - t₀)) ⁻¹' Ioo 0 (min η 1)) :=
    isOpen_Ioo.preimage hsc
  have hm : 0 < min η 1 := lt_min hη one_pos
  have hne : ((fun t : ℝ => (t - t₀) / (y - t₀)) ⁻¹' Ioo 0 (min η 1)).Nonempty := by
    refine ⟨t₀ + min η 1 / 2 * (y - t₀), ?_⟩
    have e : (t₀ + min η 1 / 2 * (y - t₀) - t₀) / (y - t₀) = min η 1 / 2 := by
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hyt]
    change (t₀ + min η 1 / 2 * (y - t₀) - t₀) / (y - t₀) ∈ Ioo 0 (min η 1)
    rw [e]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, htB, htU⟩ := (Measure.dense_of_ae h).exists_mem_open hU hne
  have htB' : p t ≤ B := htB
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (t - t₀) / (y - t₀) := ⟨_, rfl⟩
  have hsU : s ∈ Ioo 0 (min η 1) := by
    rw [hs]
    exact htU
  have hs1 : s < 1 := lt_of_lt_of_le hsU.2 (min_le_right _ _)
  have hsη : s < η := lt_of_lt_of_le hsU.2 (min_le_left _ _)
  have h5 : B < p t₀ ^ (1 - s) * p y ^ s := by
    have h6 : s ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hsU.1]
      exact hsη
    exact hb h6
  have h7 := hp.logConcave t₀ y s hsU.1 hs1
  have h8 : (1 - s) * t₀ + s * y = t := by
    have h9 : s * (y - t₀) = t - t₀ := by
      rw [hs]
      exact div_mul_cancel₀ _ hyt
    linear_combination h9
  rw [h8] at h7
  linarith

set_option maxHeartbeats 1000000 in
/-- The last marginal under an affine map whose last row is `(0, …, 0, σ)`. -/
private theorem marg_affine {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.det ≠ 0) {σ : ℝ} (hσ : 0 < σ)
    (hrow : ∀ j, A (Fin.natAdd n 0) j = σ * kd j (Fin.natAdd n 0)) (m : Vec (n + 1))
    (h : Vec (n + 1) → ℝ) (t : ℝ) :
    marginalDensity (fun y => |A.det| * h (m + A.mulVec y)) (Fin.natAdd n 0) t =
      σ * marginalDensity h (Fin.natAdd n 0) (m (Fin.natAdd n 0) + σ * t) := by
  obtain ⟨A', hA'⟩ : ∃ A' : Matrix (Fin n) (Fin n) ℝ,
      A' = Matrix.of fun i j => A (Fin.castAdd 1 i) (Fin.castAdd 1 j) := ⟨_, rfl⟩
  have hsub : A.submatrix (Fin.natAdd n (0 : Fin 1) : Fin (n + 1)).succAbove
      (Fin.natAdd n (0 : Fin 1) : Fin (n + 1)).succAbove = A' := by
    rw [hA']
    ext i j
    change A ((Fin.last n).succAbove i) ((Fin.last n).succAbove j) =
      A (Fin.castAdd 1 i) (Fin.castAdd 1 j)
    rw [Fin.succAbove_last_apply, Fin.succAbove_last_apply]
    rfl
  have hdet : A.det = σ * A'.det := by
    have h1 := Matrix.det_succ_row A (Fin.natAdd n (0 : Fin 1) : Fin (n + 1))
    refine h1.trans ?_
    refine (Finset.sum_eq_single (Fin.natAdd n (0 : Fin 1) : Fin (n + 1)) ?_ ?_).trans ?_
    · intro j _ hj
      have h2 : kd j (Fin.natAdd n (0 : Fin 1) : Fin (n + 1)) = 0 := kd_ne hj
      rw [hrow, h2]
      ring
    · intro h2
      exact absurd (Finset.mem_univ _) h2
    · have h3 : (-1 : ℝ) ^ (((Fin.natAdd n (0 : Fin 1) : Fin (n + 1)) : ℕ) +
          ((Fin.natAdd n (0 : Fin 1) : Fin (n + 1)) : ℕ)) = 1 := Even.neg_one_pow ⟨_, rfl⟩
      rw [hsub, hrow, kd_self, h3]
      ring
  have hd' : A'.det ≠ 0 := by
    intro h0
    apply hA
    rw [hdet, h0, mul_zero]
  have hmul : ∀ (x : Vec n) (j : Fin (n + 1)), A.mulVec (Jn t x) j =
      (∑ b : Fin n, A j (Fin.castAdd 1 b) * x b) + A j (Fin.natAdd n 0) * t := by
    intro x j
    refine (Fin.sum_univ_castSucc (fun b => A j b * (Jn t x : Vec (n + 1)) b)).trans ?_
    refine congrArg₂ (fun r s : ℝ => r + s) (Finset.sum_congr rfl fun b _ => ?_) ?_
    · exact congrArg (fun r : ℝ => A j (Fin.castAdd 1 b) * r) (Jn_cast t x b)
    · exact congrArg (fun r : ℝ => A j (Fin.natAdd n 0) * r) (Jn_last t x)
  have key : ∀ x : Vec n, m + A.mulVec (Jn t x) =
      Jn (m (Fin.natAdd n 0) + σ * t)
        ((fun i => m (Fin.castAdd 1 i) + A (Fin.castAdd 1 i) (Fin.natAdd n 0) * t) +
          A'.mulVec x) := by
    intro x
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Pi.add_apply, hmul, Jn_cast, Pi.add_apply]
      have h1 : A'.mulVec x i = ∑ b : Fin n, A (Fin.castAdd 1 i) (Fin.castAdd 1 b) * x b := by
        rw [hA']
        rfl
      rw [h1]
      ring
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [Pi.add_apply, hmul, Jn_last]
      have h2 : (∑ b : Fin n, A (Fin.natAdd n 0) (Fin.castAdd 1 b) * x b) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have h3 : kd (Fin.castAdd 1 b) (Fin.natAdd n (0 : Fin 1)) = 0 :=
          kd_ne (natAdd_ne_castAdd b 0)
        rw [hrow, h3]
        ring
      rw [h2, hrow, kd_self]
      ring
  have c1 : (∫ x : Vec n, h (Jn (m (Fin.natAdd n 0) + σ * t) x)) =
      ∫ x : Vec n, |A'.det| * h (Jn (m (Fin.natAdd n 0) + σ * t)
        ((fun i => m (Fin.castAdd 1 i) + A (Fin.castAdd 1 i) (Fin.natAdd n 0) * t) +
          A'.mulVec x)) :=
    (affine_cv A' hd' (fun i => m (Fin.castAdd 1 i) +
      A (Fin.castAdd 1 i) (Fin.natAdd n 0) * t)
        (fun x : Vec n => h (Jn (m (Fin.natAdd n 0) + σ * t) x))).1
  have c2 : marginalDensity h (Fin.natAdd n 0) (m (Fin.natAdd n 0) + σ * t) =
      ∫ x : Vec n, h (Jn (m (Fin.natAdd n 0) + σ * t) x) := marginal_slice h _
  have c3 : marginalDensity (fun y => |A.det| * h (m + A.mulVec y)) (Fin.natAdd n 0) t =
      ∫ x : Vec n, |A.det| * h (m + A.mulVec (Jn t x)) :=
    marginal_slice (fun y => |A.det| * h (m + A.mulVec y)) t
  rw [c3, c2, c1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change |A.det| * h (m + A.mulVec (Jn t x)) = σ * (|A'.det| * h _)
  rw [key x, hdet, abs_mul, abs_of_pos hσ, mul_assoc]

/-- A null-set statement pulled back along `t ↦ c + σ t`. -/
private theorem ae_affine {P : ℝ → Prop} (h : ∀ᵐ s, P s) (c : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∀ᵐ t, P (c + σ * t) := by
  have hN : volume {s | ¬ P s} = 0 := ae_iff.1 h
  have h1 : volume ((fun s : ℝ => c + s) ⁻¹' {s | ¬ P s}) = 0 := by
    rw [measure_preimage_add]
    exact hN
  have h2 : volume ((fun t : ℝ => σ * t) ⁻¹' ((fun s : ℝ => c + s) ⁻¹' {s | ¬ P s})) = 0 := by
    rw [Real.volume_preimage_mul_left hσ, h1, mul_zero]
  exact ae_iff.2 h2

private theorem tn_marg {n : ℕ} {f : Vec (n + 1) → ℝ} (hf : LogConcaveDensity f) (k : ℕ)
    {H : ℝ} (hH : ∀ t, marginalDensity f (Fin.natAdd n 0) t ≤ H) :
    ∀ᵐ s, marginalDensity (tn f k) (Fin.natAdd n 0) s ≤ (∫ w, th f k w)⁻¹ * H := by
  have hgi : Integrable (fun q : ℝ × Vec n => f (Jn q.1 q.2)) (volume.prod volume) :=
    (slice_mp n).integrable_comp_of_integrable hf.integrable
  have hZ := inv_nonneg.2 (th_pos hf k).le
  filter_upwards [hgi.prod_right_ae] with s hs
  have hs' : Integrable (fun x : Vec n => f (Jn s x)) := hs
  have e1 : marginalDensity (tn f k) (Fin.natAdd n 0) s =
      ∫ x : Vec n, tn f k (Jn s x) := marginal_slice _ _
  have e2 : marginalDensity f (Fin.natAdd n 0) s = ∫ x : Vec n, f (Jn s x) :=
    marginal_slice _ _
  have h1 : (∫ x : Vec n, tn f k (Jn s x)) ≤
      ∫ x : Vec n, (∫ w, th f k w)⁻¹ * f (Jn s x) :=
    integral_mono_of_nonneg (ae_of_all _ fun x => tn_nonneg hf k _) (hs'.const_mul _)
      (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (th_le hf k _) hZ)
  rw [integral_const_mul, ← e2] at h1
  rw [e1]
  exact h1.trans (mul_le_mul_of_nonneg_left (hH s) hZ)

set_option maxHeartbeats 1000000 in
/-- Gaussian tilt `f(w) exp(-δ|w|²/2)`, normalised and whitened, for small `δ`. -/
private theorem tilt_whiten (hW2Conv : VillaniW2Convergence) {n : ℕ} {f : Vec (n + 1) → ℝ}
    (hf : IsotropicLogConcave f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (κ : ℝ) (g : Vec (n + 1) → ℝ), 0 < κ ∧ IsotropicLogConcave g ∧ StrongLC κ g ∧
      w2Sq (lawOfDensity g) (lawOfDensity f) ≤ ε ∧
      scalarDeficit (marginalDensity g (Fin.natAdd n 0)) ≤
        scalarDeficit (marginalDensity f (Fin.natAdd n 0)) + ε := by
  have hlc := hf.toLogConcaveDensity
  obtain ⟨c1, c2⟩ := logConcave_moments hlc
  choose m S hm hSf hSpd hW using fun k => whiten_data (tn_density hlc k)
  choose A hAA hArow hAb using fun k => whiten_root (Fin.natAdd n (0 : Fin 1)) (hSpd k)
  have hdet : ∀ k, (A k).det ≠ 0 := fun k => (hW k (A k) (hAA k)).1
  have hiso : ∀ k, IsotropicLogConcave
      (fun y => |(A k).det| * tn f k (m k + (A k).mulVec y)) := fun k =>
    (hW k (A k) (hAA k)).2
  have hml : ∀ i, Tendsto (fun k => m k i) atTop (𝓝 0) := by
    intro i
    have h1 := tn_fix hlc (fun x => x i) (measurable_pi_apply i) (c1 i)
    rw [hf.mean_zero i] at h1
    exact h1.congr fun k => (hm k i).symm
  have hSl : ∀ i j, Tendsto (fun k => S k i j) atTop (𝓝 (kd i j)) := by
    intro i j
    have h1 := tn_fix hlc (fun x => x i * x j)
      ((measurable_pi_apply i).mul (measurable_pi_apply j)) (c2 i j)
    rw [hf.cov_eq_id i j] at h1
    have h2 := h1.sub ((hml i).mul (hml j))
    rw [mul_zero, sub_zero] at h2
    exact h2.congr fun k => (hSf k i j).symm
  have hAl := root_tendsto (Fin.natAdd n (0 : Fin 1)) hSl hAb
  have hinvl : ∀ i j, Tendsto (fun k => (A k)⁻¹ i j) atTop (𝓝 (kd i j)) := by
    intro i j
    have h0 : ∀ i j, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j = kd i j :=
      fun i j => Matrix.one_apply
    have hd1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det ≠ 0 := by
      rw [Matrix.det_one]
      exact one_ne_zero
    have h1 := inv_tendsto (A := A) hd1 (fun i j => by rw [h0]; exact hAl i j) i j
    rw [inv_one, h0] at h1
    exact h1
  -- transport cost
  have hsq : ∀ k, Integrable (fun x => eucSqNorm x)
      (lawOfDensity (fun y => |(A k).det| * tn f k (m k + (A k).mulVec y))) := fun k =>
    integrable_sq_law (hiso k)
  have hweak : ∀ φ : BoundedContinuousFunction (Vec (n + 1)) ℝ,
      Tendsto (fun k => ∫ x, φ x
        ∂(lawOfDensity (fun y => |(A k).det| * tn f k (m k + (A k).mulVec y)))) atTop
        (𝓝 (∫ x, φ x ∂(lawOfDensity f))) := by
    intro φ
    rw [(law_int hf.nonneg hf.integrable (fun x => φ x)).2]
    have h1 : Tendsto (fun k => ∫ x, φ ((A k)⁻¹.mulVec (x - m k)) * tn f k x) atTop
        (𝓝 (∫ x, φ x * f x)) := by
      refine tn_dct hlc (fun k x => φ ((A k)⁻¹.mulVec (x - m k))) (fun x => φ x)
        (fun _ => ‖φ‖) (fun k => ?_) (hf.integrable.const_mul _) (fun k x => ?_) fun x => ?_
      · have hc1 : Continuous (fun x : Vec (n + 1) => (A k)⁻¹.mulVec (x - m k)) := by
          refine continuous_pi fun i => ?_
          change Continuous (fun x : Vec (n + 1) => ∑ j, (A k)⁻¹ i j * (x j - m k j))
          fun_prop
        exact (φ.continuous.comp hc1).aestronglyMeasurable
      · rw [← Real.norm_eq_abs]
        exact φ.norm_coe_le_norm _
      · suffices h4 : Tendsto (fun k => (A k)⁻¹.mulVec (x - m k)) atTop (𝓝 x) from
          (φ.continuous.tendsto x).comp h4
        refine tendsto_pi_nhds.2 fun i => ?_
        change Tendsto (fun k => ∑ j, (A k)⁻¹ i j * (x j - m k j)) atTop (𝓝 (x i))
        have h2 : Tendsto (fun k => ∑ j, (A k)⁻¹ i j * (x j - m k j)) atTop
            (𝓝 (∑ j, kd i j * (x j - 0))) :=
          tendsto_finsetSum _ fun j _ =>
            (hinvl i j).mul (tendsto_const_nhds.sub (hml j))
        have h3 : (∑ j, kd i j * (x j - 0)) = x i := by
          rw [← kd_sum x i]
          exact Finset.sum_congr rfl fun j _ => by rw [kd_symm i j]; ring
        rw [h3] at h2
        exact h2
    refine h1.congr fun k => ?_
    have h2 := (affine_cv (A k) (hdet k) (m k)
      (fun x => φ ((A k)⁻¹.mulVec (x - m k)) * tn f k x)).1
    rw [(law_int (hiso k).nonneg (hiso k).integrable (fun x => φ x)).2]
    refine h2.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    change |(A k).det| * (φ ((A k)⁻¹.mulVec (m k + (A k).mulVec y - m k)) *
      tn f k (m k + (A k).mulVec y)) =
        φ y * (|(A k).det| * tn f k (m k + (A k).mulVec y))
    have h3 : (A k)⁻¹.mulVec (m k + (A k).mulVec y - m k) = y := by
      rw [add_sub_cancel_left, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet k)), Matrix.one_mulVec]
    rw [h3]
    ring
  have hsec : Tendsto (fun k => ∫ x, eucSqNorm x
      ∂(lawOfDensity (fun y => |(A k).det| * tn f k (m k + (A k).mulVec y)))) atTop
      (𝓝 (∫ x, eucSqNorm x ∂(lawOfDensity f))) := by
    rw [iso_sq hf]
    exact tendsto_const_nhds.congr fun k => (iso_sq (hiso k)).symm
  have hconv := @hW2Conv (n + 1)
    (fun k => lawOfDensity (fun y => |(A k).det| * tn f k (m k + (A k).mulVec y)))
    (lawOfDensity f) (fun k => ⟨law_prob (hiso k).toLogConcaveDensity, hsq k⟩)
    (law_prob hlc) (integrable_sq_law hf) hweak hsec
  -- the scale of the last coordinate
  have hσ : ∀ k, 0 < Real.sqrt (S k (Fin.natAdd n 0) (Fin.natAdd n 0)) := fun k =>
    Real.sqrt_pos.2 (hSpd k).diag_pos
  have hsc : Tendsto (fun k => Real.sqrt (S k (Fin.natAdd n 0) (Fin.natAdd n 0)) *
      (∫ w, th f k w)⁻¹) atTop (𝓝 1) := by
    have h1 := (hSl (Fin.natAdd n 0) (Fin.natAdd n 0)).sqrt.mul
      ((tn_mass_lim hlc).inv₀ one_ne_zero)
    rw [kd_self, Real.sqrt_one, inv_one, mul_one] at h1
    exact h1
  have h1ε : 1 < Real.sqrt (1 + ε) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  obtain ⟨k, hk1, hk2⟩ :=
    ((hconv.eventually (eventually_lt_nhds hε)).and
      (hsc.eventually (eventually_lt_nhds h1ε))).exists
  obtain ⟨C, hC, hq⟩ := inv_quad (hdet k)
  have hslc := slc_const (g := fun y => tn f k (m k + (A k).mulVec y)) (abs_pos.2 (hdet k))
    (fun y => tn_nonneg hlc k _)
    (slc_affine (dk_pos k) hC (tn_nonneg hlc k) (tn_slc hlc k) (A k) (m k) hq)
  refine ⟨_, _, div_pos (dk_pos k) hC, hiso k, hslc, le_of_lt hk1, ?_⟩
  -- the peak of the last marginal
  obtain ⟨hH0, hH, -, -, hd, -⟩ :=
    scalar_deficit_identity (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  have hsl := (marginalDensity_scalarLogConcave (hiso k) (Fin.natAdd n 0)).1
  have hH1 := (scalar_deficit_identity hsl).1
  have hae : ∀ᵐ t, marginalDensity
      (fun y => |(A k).det| * tn f k (m k + (A k).mulVec y)) (Fin.natAdd n 0) t ≤
      Real.sqrt (1 + ε) * densitySup (marginalDensity f (Fin.natAdd n 0)) := by
    filter_upwards [ae_affine (tn_marg hlc k hH) (m k (Fin.natAdd n 0)) (hσ k).ne'] with t ht
    rw [marg_affine (hdet k) (hσ k) (hArow k) (m k) (tn f k) t]
    refine (mul_le_mul_of_nonneg_left ht (hσ k).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk2.le (le_of_lt hH0)
  have hall := sup_of_ae hsl (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hH0)) hae
  have h2 : densitySup (marginalDensity
      (fun y => |(A k).det| * tn f k (m k + (A k).mulVec y)) (Fin.natAdd n 0)) ≤
      Real.sqrt (1 + ε) * densitySup (marginalDensity f (Fin.natAdd n 0)) := by
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨s, rfl⟩
    exact hall s
  exact deficit_le hH1 hH0 hε h2 hd

/-- Smooth strongly log-concave isotropic approximation, close in `W₂` and in deficit. -/
theorem smooth_approx (hW2Conv : VillaniW2Convergence) {n : ℕ} {f : Vec (n + 1) → ℝ}
    (hf : IsotropicLogConcave f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Vec (n + 1) → ℝ) (α β : ℝ), SmoothStrongPotential V α β ∧
      IsotropicLogConcave (fun w => Real.exp (-V w)) ∧
      w2Sq (lawOfDensity (fun w => Real.exp (-V w))) (lawOfDensity f) ≤ ε ∧
      scalarDeficit (marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)) ≤
        scalarDeficit (marginalDensity f (Fin.natAdd n 0)) + ε := by
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨κ, g, hκ, hg, hgs, w1, d1⟩ := tilt_whiten hW2Conv hf hε4
  obtain ⟨V, α, β, hV, hi, w2, d2⟩ := gauss_smooth hκ hg hgs hε4
  refine ⟨V, α, β, hV, hi, ?_, by linarith⟩
  have p1 := law_prob hf.toLogConcaveDensity
  have p2 := law_prob hg.toLogConcaveDensity
  have p3 := law_prob hi.toLogConcaveDensity
  have h := w2_young _ _ _ (integrable_sq_law hi) (integrable_sq_law hg) (integrable_sq_law hf)
    one_pos one_pos (one_mul (1 : ℝ))
  linarith

/-! ### Slices of a strongly convex potential -/

private theorem basis_sum {N : ℕ} (l : Fin N) (F : Fin N → ℝ) :
    ∑ i, (stdBasis l : Vec N) i * F i = F l := by
  rw [Finset.sum_eq_single l]
  · simp [stdBasis]
  · intro j _ hj
    have h : (stdBasis l : Vec N) j = 0 := by
      unfold stdBasis
      exact Pi.single_eq_of_ne hj _
    rw [h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ l) h

theorem basis_sq {N : ℕ} (l : Fin N) : eucSqNorm (stdBasis l : Vec N) = 1 := by
  have h := basis_sum l (fun i => (stdBasis l : Vec N) i)
  have h1 : (stdBasis l : Vec N) l = 1 := by simp [stdBasis]
  unfold eucSqNorm
  exact (Finset.sum_congr rfl fun i _ => pow_two _).trans (h.trans h1)

private theorem basis_quad {N : ℕ} (l : Fin N) (A : Matrix (Fin N) (Fin N) ℝ) :
    ∑ i, ∑ j, (stdBasis l : Vec N) i * A i j * (stdBasis l : Vec N) j = A l l := by
  have h : ∀ i, ∑ j, (stdBasis l : Vec N) i * A i j * (stdBasis l : Vec N) j =
      (stdBasis l : Vec N) i * A i l := fun i =>
    (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans
      (basis_sum l (fun j => (stdBasis l : Vec N) i * A i j))
  exact (Finset.sum_congr rfl fun i _ => h i).trans (basis_sum l (fun i => A i l))

private theorem line_hess_at {N : ℕ} {V : Vec N → ℝ} (hV : ContDiff ℝ ∞ V) (x v : Vec N)
    (t : ℝ) : HasDerivAt (fun s : ℝ => ∑ i, v i * partialDeriv V i (x + s • v))
      (∑ i, ∑ j, v i * hessMat V (x + t • v) i j * v j) t := by
  have h : ∀ i, HasDerivAt (fun s : ℝ => v i * partialDeriv V i (x + s • v))
      (v i * ∑ j, v j * partialDeriv (partialDeriv V i) j (x + t • v)) t := fun i =>
    (line_deriv (differentiable_partial hV i) x v t).const_mul (v i)
  have h2 : HasDerivAt (fun s : ℝ => ∑ i, v i * partialDeriv V i (x + s • v))
      (∑ i, v i * ∑ j, v j * partialDeriv (partialDeriv V i) j (x + t • v)) t := by
    first
      | exact HasDerivAt.fun_sum fun i _ => h i
      | exact HasDerivAt.sum fun i _ => h i
  refine h2.congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change v i * (v j * partialDeriv (partialDeriv V i) j (x + t • v)) =
    v i * partialDeriv (partialDeriv V i) j (x + t • v) * v j
  ring

/-- Second-order Taylor lower bound on the line. -/
private theorem taylor1 {ψ ψ' ψ'' : ℝ → ℝ} {c : ℝ} (h1 : ∀ t, HasDerivAt ψ (ψ' t) t)
    (h2 : ∀ t, HasDerivAt ψ' (ψ'' t) t) (h3 : ∀ t, c ≤ ψ'' t) (h : ℝ) :
    ψ 0 + h * ψ' 0 + c / 2 * h ^ 2 ≤ ψ h := by
  have d1 : ∀ u, HasDerivAt (fun u : ℝ => ψ u - (u * ψ' 0 + u * u * (c / 2)))
      (ψ' u - ψ' 0 - c * u) u := by
    intro u
    have b : HasDerivAt (fun u : ℝ => u * ψ' 0 + u * u * (c / 2))
        (1 * ψ' 0 + (1 * u + u * 1) * (c / 2)) u :=
      ((hasDerivAt_id' u).mul_const (ψ' 0)).add
        (((hasDerivAt_id' u).mul (hasDerivAt_id' u)).mul_const (c / 2))
    have b' : HasDerivAt (fun u : ℝ => ψ u - (u * ψ' 0 + u * u * (c / 2)))
        (ψ' u - (1 * ψ' 0 + (1 * u + u * 1) * (c / 2))) u := (h1 u).sub b
    exact b'.congr_deriv (by ring)
  have d2 : ∀ u, HasDerivAt (fun u : ℝ => ψ' u - ψ' 0 - c * u) (ψ'' u - c) u := by
    intro u
    have b : HasDerivAt (fun u : ℝ => ψ' u - ψ' 0 - c * u) (ψ'' u - c * 1) u :=
      ((h2 u).sub_const (ψ' 0)).sub ((hasDerivAt_id' u).const_mul c)
    exact b.congr_deriv (by ring)
  have hm : Monotone (fun u : ℝ => ψ' u - ψ' 0 - c * u) :=
    monotone_of_deriv_nonneg (fun u => (d2 u).differentiableAt) fun u => by
      rw [(d2 u).deriv]
      linarith [h3 u]
  have hcont : Continuous (fun u : ℝ => ψ u - (u * ψ' 0 + u * u * (c / 2))) :=
    continuous_iff_continuousAt.2 fun u => (d1 u).continuousAt
  have key : ψ 0 - (0 * ψ' 0 + 0 * 0 * (c / 2)) ≤ ψ h - (h * ψ' 0 + h * h * (c / 2)) := by
    rcases le_total 0 h with hh | hh
    · have mo : MonotoneOn (fun u : ℝ => ψ u - (u * ψ' 0 + u * u * (c / 2))) (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
          (fun u _ => (d1 u).differentiableAt.differentiableWithinAt) fun u hu => ?_
        rw [(d1 u).deriv]
        have h5 : (0 : ℝ) ≤ u := interior_subset hu
        have h6 : ψ' 0 - ψ' 0 - c * 0 ≤ ψ' u - ψ' 0 - c * u := hm h5
        linarith
      exact mo (mem_Ici.2 le_rfl) (mem_Ici.2 hh) hh
    · have mo : AntitoneOn (fun u : ℝ => ψ u - (u * ψ' 0 + u * u * (c / 2))) (Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn
          (fun u _ => (d1 u).differentiableAt.differentiableWithinAt) fun u hu => ?_
        rw [(d1 u).deriv]
        have h5 : u ≤ (0 : ℝ) := interior_subset hu
        have h6 : ψ' u - ψ' 0 - c * u ≤ ψ' 0 - ψ' 0 - c * 0 := hm h5
        linarith
      exact mo (mem_Iic.2 hh) (mem_Iic.2 le_rfl) hh
  nlinarith [key]

private theorem pot_lower {N : ℕ} {V : Vec N → ℝ} {α β : ℝ} (hV : SmoothStrongPotential V α β)
    (x v : Vec N) :
    V x + ∑ i, v i * partialDeriv V i x + α / 2 * eucSqNorm v ≤ V (x + v) := by
  have d := hV.smooth.differentiable (by simp)
  have h := taylor1 (ψ := fun t : ℝ => V (x + t • v))
    (ψ' := fun t : ℝ => ∑ i, v i * partialDeriv V i (x + t • v))
    (ψ'' := fun t : ℝ => ∑ i, ∑ j, v i * hessMat V (x + t • v) i j * v j)
    (c := α * eucSqNorm v) (fun t => line_deriv d x v t)
    (fun t => line_hess_at hV.smooth x v t)
    (fun t => by
      have h1 := hV.hess_lower (x + t • v) v
      rw [quad_one] at h1
      exact h1) 1
  simp only [zero_smul, add_zero, one_smul, one_mul, one_pow, mul_one] at h
  linarith

private theorem pot_upper {N : ℕ} {V : Vec N → ℝ} {α β : ℝ} (hV : SmoothStrongPotential V α β)
    (x v : Vec N) :
    V (x + v) ≤ V x + ∑ i, v i * partialDeriv V i x + β / 2 * eucSqNorm v := by
  have d := hV.smooth.differentiable (by simp)
  have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -V (x + t • v))
      (-(∑ i, v i * partialDeriv V i (x + t • v))) t := fun t => (line_deriv d x v t).neg
  have d2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -(∑ i, v i * partialDeriv V i (x + t • v)))
      (-(∑ i, ∑ j, v i * hessMat V (x + t • v) i j * v j)) t := fun t =>
    (line_hess_at hV.smooth x v t).neg
  have h := taylor1 (ψ := fun t : ℝ => -V (x + t • v))
    (ψ' := fun t : ℝ => -(∑ i, v i * partialDeriv V i (x + t • v)))
    (ψ'' := fun t : ℝ => -(∑ i, ∑ j, v i * hessMat V (x + t • v) i j * v j))
    (c := -(β * eucSqNorm v)) d1 d2
    (fun t => by
      have h1 := hV.hess_upper (x + t • v) v
      rw [quad_one] at h1
      exact neg_le_neg h1) 1
  simp only [zero_smul, add_zero, one_smul, one_mul, one_pow, mul_one] at h
  linarith

private theorem pot_upper_l {N : ℕ} {V : Vec N → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β) (l : Fin N) (x : Vec N) (t : ℝ) :
    V (x + t • (stdBasis l : Vec N)) ≤ V x + t * partialDeriv V l x + β / 2 * t ^ 2 := by
  have h := pot_upper hV x (t • (stdBasis l : Vec N))
  have h0 : ∑ i, (stdBasis l : Vec N) i * partialDeriv V i x = partialDeriv V l x :=
    basis_sum l (fun i => partialDeriv V i x)
  have e1 : ∑ i, (t • (stdBasis l : Vec N)) i * partialDeriv V i x = t * partialDeriv V l x := by
    rw [← h0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [e1, eucSqNorm_smul, basis_sq, mul_one] at h
  exact h

private theorem grad_sq {N : ℕ} {V : Vec N → ℝ} {α β : ℝ} (hV : SmoothStrongPotential V α β)
    (l : Fin N) (x : Vec N) (hβ : 0 < β) {m : ℝ} (hm : ∀ w, m ≤ V w) :
    partialDeriv V l x ^ 2 ≤ 2 * β * (V x - m) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, partialDeriv V l x = -(s * β) := by
    refine ⟨-(partialDeriv V l x) / β, ?_⟩
    rw [div_mul_cancel₀ _ hβ.ne', neg_neg]
  have h := (hm _).trans (pot_upper_l hV l x s)
  have h2 := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 2 * β)
  rw [hs] at h2 ⊢
  nlinarith [h2]

theorem pot_growth {N : ℕ} {V : Vec N → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β) :
    ∃ K : ℝ, ∀ w, α / 4 * eucSqNorm w - K ≤ V w := by
  have ha := hV.alpha_pos
  have ha' : α ≠ 0 := ha.ne'
  refine ⟨(∑ i, partialDeriv V i 0 ^ 2 / α) - V 0, fun w => ?_⟩
  have h := pot_lower hV 0 w
  rw [zero_add w] at h
  have key : ∀ a g : ℝ, -(α / 4 * a ^ 2 + g ^ 2 / α) ≤ a * g := by
    intro a g
    have e : a * g + (α / 4 * a ^ 2 + g ^ 2 / α) = (α / 2 * a + g) ^ 2 / α := by
      field_simp <;> ring
    have h3 := div_nonneg (sq_nonneg (α / 2 * a + g)) ha.le
    linarith
  have h2 : -(α / 4 * eucSqNorm w + ∑ i, partialDeriv V i 0 ^ 2 / α) ≤
      ∑ i, w i * partialDeriv V i 0 := by
    unfold eucSqNorm
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => key (w i) (partialDeriv V i 0)
  linarith

private theorem hess_ll {N : ℕ} {V : Vec N → ℝ} {α β : ℝ} (hV : SmoothStrongPotential V α β)
    (l : Fin N) (x : Vec N) :
    α ≤ partialDeriv (partialDeriv V l) l x ∧ partialDeriv (partialDeriv V l) l x ≤ β := by
  have h1 := hV.hess_lower x (stdBasis l)
  have h2 := hV.hess_upper x (stdBasis l)
  rw [quad_one, basis_sq, mul_one, basis_quad] at h1
  rw [quad_one, basis_sq, mul_one, basis_quad] at h2
  exact ⟨h1, h2⟩

private theorem dom_real {α β K y d s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 ≤ s)
    (g : α / 4 * s ≤ y + K) (q : d ^ 2 ≤ 2 * β * (y - -K)) :
    (1 + β + d ^ 2) * Real.exp (-y) ≤
      (1 + 5 * β) * Real.exp K * Real.exp (-(α / 8) * s) := by
  have hy : 0 ≤ y + K := le_trans (by positivity) g
  have e : Real.exp (-y) =
      Real.exp K * Real.exp (-(y + K) / 2) * Real.exp (-(y + K) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h4 := Real.exp_pos (-(y + K) / 2)
  have h5 := Real.exp_pos K
  have h1 : (y + K) * Real.exp (-(y + K) / 2) ≤ 2 := by
    have a1 := Real.add_one_le_exp ((y + K) / 2)
    have a2 : Real.exp ((y + K) / 2) * Real.exp (-(y + K) / 2) = 1 := by
      have a5 : (y + K) / 2 + -(y + K) / 2 = 0 := by ring
      rw [← Real.exp_add, a5, Real.exp_zero]
    have a3 := mul_le_mul_of_nonneg_right a1 h4.le
    nlinarith
  have h2 : Real.exp (-(y + K) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : Real.exp (-(y + K) / 2) ≤ Real.exp (-(α / 8) * s) :=
    Real.exp_le_exp.2 (by linarith)
  have h6 : (1 + β + d ^ 2) * Real.exp (-(y + K) / 2) ≤ 1 + 5 * β := by
    have b1 : (1 + β + d ^ 2) * Real.exp (-(y + K) / 2) ≤
        (1 + β + 2 * β * (y - -K)) * Real.exp (-(y + K) / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) h4.le
    have b2 : (1 + β) * Real.exp (-(y + K) / 2) ≤ (1 + β) * 1 :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have b3 : 2 * β * ((y + K) * Real.exp (-(y + K) / 2)) ≤ 2 * β * 2 :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith
  rw [e]
  calc (1 + β + d ^ 2) * (Real.exp K * Real.exp (-(y + K) / 2) * Real.exp (-(y + K) / 2))
      = (1 + β + d ^ 2) * Real.exp (-(y + K) / 2) *
          (Real.exp K * Real.exp (-(y + K) / 2)) := by ring
    _ ≤ (1 + 5 * β) * (Real.exp K * Real.exp (-(y + K) / 2)) :=
        mul_le_mul_of_nonneg_right h6 (mul_pos h5 h4).le
    _ ≤ (1 + 5 * β) * (Real.exp K * Real.exp (-(α / 8) * s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h5.le) (by linarith)
    _ = (1 + 5 * β) * Real.exp K * Real.exp (-(α / 8) * s) := by ring

theorem Jn_sq {n : ℕ} (z : ℝ) (x : Vec n) :
    eucSqNorm (Jn z x) = eucSqNorm x + z ^ 2 := by
  unfold eucSqNorm
  refine (Fin.sum_univ_castSucc _).trans ?_
  refine congrArg₂ (fun r s : ℝ => r + s) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · exact congrArg (fun r : ℝ => r ^ 2) (Jn_cast z x i)
  · exact congrArg (fun r : ℝ => r ^ 2) (Jn_last z x)

private theorem Jn_line {n : ℕ} (z : ℝ) (x : Vec n) :
    (Jn z x : Vec (n + 1)) = Jn 0 x + z • (stdBasis (Fin.natAdd n 0) : Vec (n + 1)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have h1 : (stdBasis (Fin.natAdd n 0) : Vec (n + 1)) (Fin.castAdd 1 i) = 0 := by
      unfold stdBasis
      exact Pi.single_eq_of_ne (natAdd_ne_castAdd i (0 : Fin 1)) _
    change Jn z x (Fin.castAdd 1 i) = Jn 0 x (Fin.castAdd 1 i) +
      z * (stdBasis (Fin.natAdd n 0) : Vec (n + 1)) (Fin.castAdd 1 i)
    rw [h1, Jn_cast, Jn_cast, mul_zero, add_zero]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have h1 : (stdBasis (Fin.natAdd n 0) : Vec (n + 1)) (Fin.natAdd n 0) = 1 := by
      simp [stdBasis]
    change Jn z x (Fin.natAdd n 0) = Jn 0 x (Fin.natAdd n 0) +
      z * (stdBasis (Fin.natAdd n 0) : Vec (n + 1)) (Fin.natAdd n 0)
    rw [h1, Jn_last, Jn_last, mul_one, zero_add]

theorem continuous_Jn {n : ℕ} :
    Continuous (fun q : ℝ × Vec n => (Jn q.1 q.2 : Vec (n + 1))) := by
  suffices h : ∀ j, Continuous (fun q : ℝ × Vec n => (Jn q.1 q.2 : Vec (n + 1)) j) from
    continuous_pi h
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have e : (fun q : ℝ × Vec n => (Jn q.1 q.2 : Vec (n + 1)) (Fin.castAdd 1 i)) =
        fun q => q.2 i := funext fun q => Jn_cast q.1 q.2 i
    rw [e]
    exact (continuous_apply i).comp continuous_snd
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have e : (fun q : ℝ × Vec n => (Jn q.1 q.2 : Vec (n + 1)) (Fin.natAdd n 0)) =
        fun q => q.1 := funext fun q => Jn_last q.1 q.2
    rw [e]
    exact continuous_fst

private theorem slice_deriv {n : ℕ} {F : Vec (n + 1) → ℝ} (hF : Differentiable ℝ F) (z : ℝ)
    (x : Vec n) : HasDerivAt (fun s : ℝ => F (Jn s x))
      (partialDeriv F (Fin.natAdd n 0) (Jn z x)) z := by
  have h := (line_deriv hF (Jn 0 x) (stdBasis (Fin.natAdd n 0)) z).congr_deriv
    (basis_sum (Fin.natAdd n 0) fun i =>
      partialDeriv F i (Jn 0 x + z • (stdBasis (Fin.natAdd n 0) : Vec (n + 1))))
  have e : (fun s : ℝ => F (Jn s x)) =
      fun s : ℝ => F (Jn 0 x + s • (stdBasis (Fin.natAdd n 0) : Vec (n + 1))) :=
    funext fun s => congrArg F (Jn_line s x)
  rw [e, Jn_line z x]
  exact h

/-- One Gaussian bound for all slices, uniform in the height. -/
theorem slice_dom {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β) :
    ∃ B a : ℝ, 0 < B ∧ 0 < a ∧ ∀ (z : ℝ) (x : Vec n),
      (1 + β + partialDeriv V (Fin.natAdd n 0) (Jn z x) ^ 2) * Real.exp (-V (Jn z x)) ≤
        B * Real.exp (-a * eucSqNorm x) := by
  obtain ⟨K, hK⟩ := pot_growth hV
  have hα := hV.alpha_pos
  have hβ : 0 < β := lt_of_lt_of_le hα hV.alpha_le_beta
  refine ⟨(1 + 5 * β) * Real.exp K, α / 8, by positivity, by positivity, fun z x => ?_⟩
  have hm : ∀ w, -K ≤ V w := fun w => by
    have h1 := hK w
    have h2 := mul_nonneg (by positivity : 0 ≤ α / 4) (eucSqNorm_nonneg w)
    linarith
  have g := hK (Jn z x)
  rw [Jn_sq] at g
  have g' : α / 4 * eucSqNorm x ≤ V (Jn z x) + K := by
    have h2 := mul_nonneg (by positivity : 0 ≤ α / 4) (sq_nonneg z)
    linarith
  exact dom_real hα hβ (eucSqNorm_nonneg x) g' (grad_sq hV (Fin.natAdd n 0) (Jn z x) hβ hm)

theorem gaussV (N : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Vec N => Real.exp (-a * eucSqNorm x)) := by
  have h : Integrable (fun x : Vec N => ∏ i : Fin N, Real.exp (-a * x i ^ 2)) :=
    Integrable.fintype_prod (μ := fun _ : Fin N => (volume : Measure ℝ))
      (f := fun (_ : Fin N) (t : ℝ) => Real.exp (-a * t ^ 2))
      (fun _ => integrable_exp_neg_mul_sq ha)
  refine h.congr (ae_of_all _ fun x => ?_)
  change ∏ i : Fin N, Real.exp (-a * x i ^ 2) = Real.exp (-a * ∑ i : Fin N, x i ^ 2)
  rw [← Real.exp_sum, Finset.mul_sum]

theorem gaussV_sq (N : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Vec N => eucSqNorm x * Real.exp (-a * eucSqNorm x)) := by
  have hc : Continuous (fun x : Vec N => eucSqNorm x * Real.exp (-a * eucSqNorm x)) :=
    continuous_eucSqNorm.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_eucSqNorm))
  have ha2 : 0 < a / 2 := by linarith
  have ha0 : a ≠ 0 := ha.ne'
  refine ((gaussV N ha2).const_mul (2 / a)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hs := eucSqNorm_nonneg x
  change ‖eucSqNorm x * Real.exp (-a * eucSqNorm x)‖ ≤
    2 / a * Real.exp (-(a / 2) * eucSqNorm x)
  rw [Real.norm_of_nonneg (mul_nonneg hs (Real.exp_pos _).le)]
  have a1 := Real.add_one_le_exp (a / 2 * eucSqNorm x)
  have e : Real.exp (-(a / 2) * eucSqNorm x) =
      Real.exp (a / 2 * eucSqNorm x) * Real.exp (-a * eucSqNorm x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : 2 / a * (a / 2 * eucSqNorm x) = eucSqNorm x := by
    have h3 : 2 / a * (a / 2) = 1 := by field_simp
    rw [← mul_assoc, h3, one_mul]
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc eucSqNorm x = 2 / a * (a / 2 * eucSqNorm x) := e2.symm
    _ ≤ 2 / a * Real.exp (a / 2 * eucSqNorm x) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Integral of a weight `c` against `exp (-V)` over the slice at height `z`. -/
def sl {n : ℕ} (V c : Vec (n + 1) → ℝ) (z : ℝ) : ℝ :=
  ∫ x : Vec n, c (Jn z x) * Real.exp (-V (Jn z x))

private theorem wt_cont {n : ℕ} {V c : Vec (n + 1) → ℝ} (hV : Continuous V)
    (hc : Continuous c) :
    Continuous (fun q : ℝ × Vec n => c (Jn q.1 q.2) * Real.exp (-V (Jn q.1 q.2))) :=
  (hc.comp continuous_Jn).mul (Real.continuous_exp.comp (hV.comp continuous_Jn).neg)

private theorem wt_bound {n : ℕ} {V c : Vec (n + 1) → ℝ} {β B a : ℝ}
    (hd : ∀ (z : ℝ) (x : Vec n),
      (1 + β + partialDeriv V (Fin.natAdd n 0) (Jn z x) ^ 2) * Real.exp (-V (Jn z x)) ≤
        B * Real.exp (-a * eucSqNorm x))
    (hb : ∀ w, |c w| ≤ 1 + β + partialDeriv V (Fin.natAdd n 0) w ^ 2) (z : ℝ) (x : Vec n) :
    ‖c (Jn z x) * Real.exp (-V (Jn z x))‖ ≤ B * Real.exp (-a * eucSqNorm x) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (hb _) (Real.exp_pos _).le).trans (hd z x)

private theorem sl_int {n : ℕ} {V c : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β) (hc : Continuous c)
    (hb : ∀ w, |c w| ≤ 1 + β + partialDeriv V (Fin.natAdd n 0) w ^ 2) :
    (∀ z, Integrable (fun x : Vec n => c (Jn z x) * Real.exp (-V (Jn z x)))) ∧
      Continuous (sl V c) := by
  obtain ⟨B, a, -, ha, hd⟩ := slice_dom hV
  have hG := (gaussV n ha).const_mul B
  have hj := wt_cont hV.smooth.continuous hc
  have hm : ∀ z : ℝ, AEStronglyMeasurable
      (fun x : Vec n => c (Jn z x) * Real.exp (-V (Jn z x))) volume := fun z =>
    (hj.comp (Continuous.prodMk_right z)).aestronglyMeasurable
  refine ⟨fun z => hG.mono' (hm z) (ae_of_all _ fun x => wt_bound hd hb z x), ?_⟩
  change Continuous (fun z : ℝ => ∫ x : Vec n, c (Jn z x) * Real.exp (-V (Jn z x)))
  exact MeasureTheory.continuous_of_dominated hm (fun z => ae_of_all _ fun x => wt_bound hd hb z x)
    hG (ae_of_all _ fun x => hj.comp (Continuous.prodMk_left x))

private theorem sl_deriv {n : ℕ} {V c dc c' : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β) (hc : Continuous c) (hc' : Continuous c')
    (hb : ∀ w, |c w| ≤ 1 + β + partialDeriv V (Fin.natAdd n 0) w ^ 2)
    (hb' : ∀ w, |c' w| ≤ 1 + β + partialDeriv V (Fin.natAdd n 0) w ^ 2)
    (hdc : ∀ (z : ℝ) (x : Vec n), HasDerivAt (fun s : ℝ => c (Jn s x)) (dc (Jn z x)) z)
    (he : ∀ w, c' w = dc w - c w * partialDeriv V (Fin.natAdd n 0) w) (z : ℝ) :
    HasDerivAt (sl V c) (sl V c' z) z := by
  obtain ⟨B, a, -, ha, hd⟩ := slice_dom hV
  have hG := (gaussV n ha).const_mul B
  have hj' := wt_cont hV.smooth.continuous hc'
  have hi := (sl_int hV hc hb).1
  have hdiff : ∀ (y : ℝ) (x : Vec n), HasDerivAt
      (fun s : ℝ => c (Jn s x) * Real.exp (-V (Jn s x)))
      (c' (Jn y x) * Real.exp (-V (Jn y x))) y := by
    intro y x
    have d0 : HasDerivAt (fun s : ℝ => -V (Jn s x))
        (-partialDeriv V (Fin.natAdd n 0) (Jn y x)) y :=
      (slice_deriv (hV.smooth.differentiable (by simp)) y x).neg
    have d2 : HasDerivAt (fun s : ℝ => Real.exp (-V (Jn s x)))
        (Real.exp (-V (Jn y x)) * -partialDeriv V (Fin.natAdd n 0) (Jn y x)) y := d0.exp
    have d3 : HasDerivAt (fun s : ℝ => c (Jn s x) * Real.exp (-V (Jn s x)))
        (dc (Jn y x) * Real.exp (-V (Jn y x)) + c (Jn y x) *
          (Real.exp (-V (Jn y x)) * -partialDeriv V (Fin.natAdd n 0) (Jn y x))) y :=
      (hdc y x).mul d2
    refine d3.congr_deriv ?_
    rw [he]
    ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Vec n)))
    (s := univ) (x₀ := z)
    (F := fun (s : ℝ) (x : Vec n) => c (Jn s x) * Real.exp (-V (Jn s x)))
    (F' := fun (s : ℝ) (x : Vec n) => c' (Jn s x) * Real.exp (-V (Jn s x)))
    (bound := fun x : Vec n => B * Real.exp (-a * eucSqNorm x))
    univ_mem (Eventually.of_forall fun y => (hi y).aestronglyMeasurable) (hi z)
    (hj'.comp (Continuous.prodMk_right z)).aestronglyMeasurable
    (ae_of_all _ fun x y _ => wt_bound hd hb' y x) hG
    (ae_of_all _ fun x y _ => hdiff y x)
  exact h.2

/-- The height marginal is positive and twice continuously differentiable. -/
theorem marg_data {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β) {p : ℝ → ℝ}
    (hp : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)) :
    (∀ z, p z = ∫ x : Vec n, Real.exp (-V (Jn z x))) ∧ (∀ z, 0 < p z) ∧
      ∃ p1 p2 : ℝ → ℝ, (∀ z, HasDerivAt p (p1 z) z) ∧ (∀ z, HasDerivAt p1 (p2 z) z) ∧
        Continuous p2 := by
  have hα := hV.alpha_pos
  have hβ : 0 < β := lt_of_lt_of_le hα hV.alpha_le_beta
  have e0 : ∀ z, p z = ∫ x : Vec n, Real.exp (-V (Jn z x)) := fun z => by
    rw [hp]
    exact marginal_slice (fun w => Real.exp (-V w)) z
  have hv1 := differentiable_partial hV.smooth (Fin.natAdd n 0)
  have hs2 : ContDiff ℝ ∞ (partialDeriv V (Fin.natAdd n 0)) := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ V) := by
      first
        | exact hV.smooth.fderiv_right (by simp)
        | exact (contDiff_infty_iff_fderiv.1 hV.smooth).2
        | exact hV.smooth.fderiv_right le_rfl
        | exact hV.smooth.fderiv_right (mod_cast le_top)
        | exact contDiff_infty.2 fun m =>
            (contDiff_infty.1 hV.smooth (m + 1)).fderiv_right (by norm_cast)
    exact h1.clm_apply contDiff_const
  have hv2 : Continuous (partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0)) :=
    (differentiable_partial hs2 (Fin.natAdd n 0)).continuous
  have c1 : Continuous (fun w : Vec (n + 1) => -partialDeriv V (Fin.natAdd n 0) w) :=
    hv1.continuous.neg
  have c2 : Continuous (fun w : Vec (n + 1) => partialDeriv V (Fin.natAdd n 0) w ^ 2 -
      partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) w) :=
    (hv1.continuous.pow 2).sub hv2
  have b0 : ∀ w : Vec (n + 1), |(fun _ : Vec (n + 1) => (1 : ℝ)) w| ≤
      1 + β + partialDeriv V (Fin.natAdd n 0) w ^ 2 := fun w => by
    change |(1 : ℝ)| ≤ _
    rw [abs_one]
    linarith [sq_nonneg (partialDeriv V (Fin.natAdd n 0) w)]
  have b1 : ∀ w : Vec (n + 1), |-partialDeriv V (Fin.natAdd n 0) w| ≤
      1 + β + partialDeriv V (Fin.natAdd n 0) w ^ 2 := fun w => by
    generalize partialDeriv V (Fin.natAdd n 0) w = q
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (q + 1), sq_nonneg (q - 1), sq_nonneg q]
  have b2 : ∀ w : Vec (n + 1), |partialDeriv V (Fin.natAdd n 0) w ^ 2 -
      partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) w| ≤
      1 + β + partialDeriv V (Fin.natAdd n 0) w ^ 2 := fun w => by
    obtain ⟨h1, h2⟩ := hess_ll hV (Fin.natAdd n 0) w
    have h3 := sq_nonneg (partialDeriv V (Fin.natAdd n 0) w)
    rw [abs_le]
    constructor <;> linarith
  have ep : p = sl V (fun _ => 1) := funext fun z => (e0 z).trans
    (integral_congr_ae (ae_of_all _ fun x => (one_mul _).symm))
  have hi0 := (sl_int hV continuous_const b0).1
  refine ⟨e0, fun z => ?_, sl V (fun w => -partialDeriv V (Fin.natAdd n 0) w),
    sl V (fun w => partialDeriv V (Fin.natAdd n 0) w ^ 2 -
      partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) w),
    fun z => ?_, fun z => ?_, (sl_int hV c2 b2).2⟩
  · have hi : Integrable (fun x : Vec n => Real.exp (-V (Jn z x))) :=
      (hi0 z).congr (ae_of_all _ fun x => one_mul _)
    rw [e0 z]
    exact integral_exp_pos hi
  · rw [ep]
    refine sl_deriv (dc := fun _ => 0) hV continuous_const c1 b0 b1
      (fun z x => hasDerivAt_const z (1 : ℝ)) (fun w => ?_) z
    change -partialDeriv V (Fin.natAdd n 0) w = 0 - 1 * partialDeriv V (Fin.natAdd n 0) w
    ring
  · refine sl_deriv (dc := fun w =>
        -partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) w)
      hV c1 c2 b1 b2 (fun z x => ?_) (fun w => ?_) z
    · exact (slice_deriv hv1 z x).neg
    · change partialDeriv V (Fin.natAdd n 0) w ^ 2 -
          partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) w =
        -partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) w -
          -partialDeriv V (Fin.natAdd n 0) w * partialDeriv V (Fin.natAdd n 0) w
      ring

theorem log_data {p p1 p2 : ℝ → ℝ} {H : ℝ} (hH : 0 < H) (hp : ∀ z, 0 < p z)
    (h1 : ∀ z, HasDerivAt p (p1 z) z) (h2 : ∀ z, HasDerivAt p1 (p2 z) z)
    (hc : Continuous p2) :
    Continuous (fun z => Real.log (H / p z)) ∧
      Continuous (deriv (deriv (fun z => Real.log (H / p z)))) := by
  have d1 : ∀ z, HasDerivAt (fun z => Real.log (H / p z)) (-(p1 z / p z)) z := by
    intro z
    have e : (fun z => Real.log (H / p z)) = fun z => Real.log H - Real.log (p z) :=
      funext fun z => Real.log_div hH.ne' (hp z).ne'
    rw [e]
    exact ((h1 z).log (hp z).ne').const_sub _
  have d2 : ∀ z, HasDerivAt (fun z => -(p1 z / p z))
      (-((p2 z * p z - p1 z * p1 z) / p z ^ 2)) z := fun z =>
    ((h2 z).div (h1 z) (hp z).ne').neg
  have e1 : deriv (fun z : ℝ => Real.log (H / p z)) = fun z : ℝ => -(p1 z / p z) :=
    funext fun z => (d1 z).deriv
  have e2 : deriv (fun z : ℝ => -(p1 z / p z)) =
      fun z : ℝ => -((p2 z * p z - p1 z * p1 z) / p z ^ 2) := funext fun z => (d2 z).deriv
  have cp : Continuous p := continuous_iff_continuousAt.2 fun z => (h1 z).continuousAt
  have cp1 : Continuous p1 := continuous_iff_continuousAt.2 fun z => (h2 z).continuousAt
  refine ⟨continuous_iff_continuousAt.2 fun z => (d1 z).continuousAt, ?_⟩
  rw [e1, e2]
  exact (((hc.mul cp).sub (cp1.mul cp1)).div (cp.pow 2)
    fun z => pow_ne_zero 2 (hp z).ne').neg

/-- The centered slice laws are probability measures with finite second moment. -/
theorem slice_prob {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β) {p : ℝ → ℝ} {z : ℝ}
    (hpz : p z = ∫ x : Vec n, Real.exp (-V (Jn z x))) (hp : 0 < p z) :
    IsProbabilityMeasure (lawOfDensity (centeredSliceDensity V p z)) ∧
      Integrable (fun x => eucSqNorm x) (lawOfDensity (centeredSliceDensity V p z)) := by
  obtain ⟨B, a, hB, ha, hd⟩ := slice_dom hV
  have hβ : 0 < β := lt_of_lt_of_le hV.alpha_pos hV.alpha_le_beta
  have hq : ∀ x, sliceDensity V p z x = Real.exp (-V (Jn z x)) / p z := fun x => rfl
  have hq0 : ∀ x, 0 ≤ sliceDensity V p z x := fun x => by
    rw [hq]
    exact div_nonneg (Real.exp_pos _).le hp.le
  have hBp : 0 ≤ B / p z := div_nonneg hB.le hp.le
  have hle : ∀ x, sliceDensity V p z x ≤ B / p z * Real.exp (-a * eucSqNorm x) := by
    intro x
    have h1 : Real.exp (-V (Jn z x)) ≤ B * Real.exp (-a * eucSqNorm x) :=
      le_trans (le_mul_of_one_le_left (Real.exp_pos _).le
        (by linarith [sq_nonneg (partialDeriv V (Fin.natAdd n 0) (Jn z x))])) (hd z x)
    rw [hq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
    exact h1
  have hcq : Continuous (sliceDensity V p z) := by
    have h1 : Continuous (fun x : Vec n => Real.exp (-V (Jn z x)) / p z) :=
      (Real.continuous_exp.comp ((hV.smooth.continuous.comp
        (continuous_Jn.comp (Continuous.prodMk_right z))).neg)).div_const _
    exact h1
  have hqi : Integrable (sliceDensity V p z) :=
    ((gaussV n ha).const_mul (B / p z)).mono' hcq.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hq0 x)]
        exact hle x)
  have hq1 : ∫ x, sliceDensity V p z x = 1 := by
    simp only [hq]
    rw [integral_div, ← hpz, div_self hp.ne']
  have hI : Integrable (fun y : Vec n =>
      eucSqNorm (y - sliceMean V p z) * sliceDensity V p z y) := by
    have hG : Integrable (fun y : Vec n =>
        2 * (B / p z) * (eucSqNorm y * Real.exp (-a * eucSqNorm y)) +
          2 * eucSqNorm (sliceMean V p z) * (B / p z) * Real.exp (-a * eucSqNorm y)) :=
      ((gaussV_sq n ha).const_mul _).add ((gaussV n ha).const_mul _)
    have hc : Continuous (fun y : Vec n =>
        eucSqNorm (y - sliceMean V p z) * sliceDensity V p z y) :=
      (continuous_eucSqNorm.comp (continuous_id.sub continuous_const)).mul hcq
    refine hG.mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (eucSqNorm_nonneg _) (hq0 y))]
    have h0 : 0 ≤ 2 * (eucSqNorm y + eucSqNorm (sliceMean V p z)) :=
      mul_nonneg (by norm_num) (add_nonneg (eucSqNorm_nonneg _) (eucSqNorm_nonneg _))
    refine (mul_le_mul (eucSqNorm_sub_le y (sliceMean V p z)) (hle y) (hq0 y) h0).trans
      (le_of_eq ?_)
    change 2 * (eucSqNorm y + eucSqNorm (sliceMean V p z)) *
        (B / p z * Real.exp (-a * eucSqNorm y)) =
      2 * (B / p z) * (eucSqNorm y * Real.exp (-a * eucSqNorm y)) +
        2 * eucSqNorm (sliceMean V p z) * (B / p z) * Real.exp (-a * eucSqNorm y)
    ring
  have hc0 : ∀ x, 0 ≤ centeredSliceDensity V p z x := fun x => hq0 _
  have hci : Integrable (centeredSliceDensity V p z) := hqi.comp_add_right (sliceMean V p z)
  have hc1 : (∫ x, centeredSliceDensity V p z x) = 1 :=
    (integral_add_right_eq_self (μ := (volume : Measure (Vec n))) (sliceDensity V p z)
      (sliceMean V p z)).trans hq1
  refine ⟨isProbabilityMeasure_lawOfDensity hc0 hci hc1, ?_⟩
  refine (law_int hc0 hci (fun x => eucSqNorm x)).1.2 ?_
  refine (hI.comp_add_right (sliceMean V p z)).congr (ae_of_all _ fun x => ?_)
  change eucSqNorm (x + sliceMean V p z - sliceMean V p z) *
    sliceDensity V p z (x + sliceMean V p z) = eucSqNorm x *
    sliceDensity V p z (x + sliceMean V p z)
  rw [add_sub_cancel_right]

/-! ### Helpers for `velocity_test` (IBP, Bochner, dense range, slice differentiation) -/

private theorem vt_contDiff_partial {N : ℕ} {g : Vec N → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin N) :
    ContDiff ℝ ∞ (partialDeriv g i) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ g) :=
    contDiff_infty.2 fun m => (contDiff_infty.1 hg (m + 1)).fderiv_right (by norm_cast)
  exact h1.clm_apply contDiff_const

private theorem vt_contDiff_one_partial {N : ℕ} {g : Vec N → ℝ} (hg : ContDiff ℝ 1 g) (i : Fin N) :
    Continuous (partialDeriv g i) :=
  (hg.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem vt_hasCompactSupport_partial {N : ℕ} {g : Vec N → ℝ}
    (hg : HasCompactSupport g) (i : Fin N) : HasCompactSupport (partialDeriv g i) :=
  (hg.fderiv ℝ).comp_left (g := fun L : Vec N →L[ℝ] ℝ => L (stdBasis i)) rfl

private theorem vt_hasCompactSupport_sq {N : ℕ} {g : Vec N → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x => g x ^ 2) :=
  hg.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num)

private theorem vt_hasCompactSupport_zero {N : ℕ} :
    HasCompactSupport (fun _ : Vec N => (0 : ℝ)) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp)

private theorem vt_hasCompactSupport_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Vec N → ℝ)
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (vt_hasCompactSupport_zero (N := N))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem vt_partial_hasDerivAt {N : ℕ} {g : Vec N → ℝ} {x : Vec N}
    (hg : DifferentiableAt ℝ g x) (i : Fin N) :
    HasDerivAt (fun t : ℝ => g (x + t • stdBasis i)) (partialDeriv g i x) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • stdBasis i) (stdBasis i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (stdBasis i)).const_add x
  have hx0 : x + (0 : ℝ) • stdBasis i = x := by simp
  have h2 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • stdBasis i) := by
    rw [hx0]; exact hg.hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

private theorem vt_partial_const {N : ℕ} (c : ℝ) (i : Fin N) (x : Vec N) :
    partialDeriv (fun _ : Vec N => c) i x = 0 :=
  (vt_partial_hasDerivAt (differentiableAt_const c) i).unique (hasDerivAt_const 0 c)

private theorem vt_partial_coord {N : ℕ} (k i : Fin N) (x : Vec N) :
    partialDeriv (fun y : Vec N => y k) i x = if k = i then 1 else 0 := by
  have hd : DifferentiableAt ℝ (fun y : Vec N => y k) x :=
    (ContinuousLinearMap.proj k : Vec N →L[ℝ] ℝ).differentiableAt
  have h1 := vt_partial_hasDerivAt hd i
  have heq : (fun t : ℝ => (x + t • stdBasis i) k) =
      fun t => x k + t * (if k = i then 1 else 0) := by
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis, Pi.single_apply]
  rw [heq] at h1
  have h2 : HasDerivAt (fun t : ℝ => x k + t * (if k = i then 1 else 0))
      (if k = i then 1 else 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (if k = i then (1 : ℝ) else 0)).const_add (x k)
  exact h1.unique h2

private theorem vt_partial_add {N : ℕ} {f g : Vec N → ℝ} {x : Vec N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin N) :
    partialDeriv (fun y => f y + g y) i x = partialDeriv f i x + partialDeriv g i x :=
  (vt_partial_hasDerivAt (hf.add hg) i).unique
    ((vt_partial_hasDerivAt hf i).add (vt_partial_hasDerivAt hg i))

private theorem vt_partial_sub {N : ℕ} {f g : Vec N → ℝ} {x : Vec N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin N) :
    partialDeriv (fun y => f y - g y) i x = partialDeriv f i x - partialDeriv g i x :=
  (vt_partial_hasDerivAt (hf.sub hg) i).unique
    ((vt_partial_hasDerivAt hf i).sub (vt_partial_hasDerivAt hg i))

private theorem vt_partial_neg {N : ℕ} {f : Vec N → ℝ} {x : Vec N}
    (hf : DifferentiableAt ℝ f x) (i : Fin N) :
    partialDeriv (fun y => -f y) i x = -partialDeriv f i x :=
  (vt_partial_hasDerivAt hf.neg i).unique (vt_partial_hasDerivAt hf i).neg

private theorem vt_partial_const_mul {N : ℕ} (c : ℝ) {f : Vec N → ℝ} {x : Vec N}
    (hf : DifferentiableAt ℝ f x) (i : Fin N) :
    partialDeriv (fun y => c * f y) i x = c * partialDeriv f i x :=
  (vt_partial_hasDerivAt (hf.const_mul c) i).unique ((vt_partial_hasDerivAt hf i).const_mul c)

private theorem vt_partial_mul {N : ℕ} {f g : Vec N → ℝ} {x : Vec N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin N) :
    partialDeriv (fun y => f y * g y) i x =
      partialDeriv f i x * g x + f x * partialDeriv g i x := by
  have h1 := vt_partial_hasDerivAt (hf.mul hg) i
  have h2 := (vt_partial_hasDerivAt hf i).mul (vt_partial_hasDerivAt hg i)
  simp only [zero_smul, add_zero] at h2
  exact h1.unique h2

private theorem vt_partial_sum {N : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Vec N → ℝ} {x : Vec N}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin N) :
    partialDeriv (fun y => ∑ k ∈ s, f k y) i x = ∑ k ∈ s, partialDeriv (f k) i x := by
  have hd : DifferentiableAt ℝ (fun y => ∑ k ∈ s, f k y) x :=
    DifferentiableAt.fun_sum hf
  have h1 := vt_partial_hasDerivAt hd i
  have h2 : HasDerivAt (fun t : ℝ => ∑ k ∈ s, f k (x + t • stdBasis i))
      (∑ k ∈ s, partialDeriv (f k) i x) 0 :=
    HasDerivAt.fun_sum fun k hk => vt_partial_hasDerivAt (hf k hk) i
  exact h1.unique h2

private theorem vt_partial_exp_neg {N : ℕ} {V : Vec N → ℝ} {x : Vec N}
    (hV : DifferentiableAt ℝ V x) (i : Fin N) :
    partialDeriv (fun y => Real.exp (-V y)) i x = -partialDeriv V i x * Real.exp (-V x) := by
  have hd : DifferentiableAt ℝ (fun y => Real.exp (-V y)) x := hV.fun_neg.exp
  have h1 := vt_partial_hasDerivAt hd i
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-V (x + t • stdBasis i)))
      (Real.exp (-V x) * -partialDeriv V i x) 0 := by
    have h0 := ((vt_partial_hasDerivAt hV i).fun_neg).exp
    simpa only [zero_smul, add_zero] using h0
  exact (h1.unique h2).trans (by ring)

private theorem vt_partial_comm {N : ℕ} {g : Vec N → ℝ} (hg : ContDiff ℝ ∞ g)
    (i j : Fin N) (x : Vec N) :
    partialDeriv (partialDeriv g i) j x = partialDeriv (partialDeriv g j) i x := by
  have hsymm : (fderiv ℝ (fderiv ℝ g) x (stdBasis j)) (stdBasis i) =
      (fderiv ℝ (fderiv ℝ g) x (stdBasis i)) (stdBasis j) :=
    (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq (stdBasis j) (stdBasis i)
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) x := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ g) :=
      (contDiff_infty.1 hg 2).fderiv_right (by norm_num)
    exact (h1.differentiable (by simp)) x
  have heval : ∀ a b : Fin N, partialDeriv (partialDeriv g a) b x =
      (fderiv ℝ (fderiv ℝ g) x (stdBasis b)) (stdBasis a) := fun a b => by
    let ev : (Vec N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (stdBasis a)
    have hcomp : HasFDerivAt (ev ∘ fderiv ℝ g) (ev.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
      ev.hasFDerivAt.comp x hfd.hasFDerivAt
    have heq : partialDeriv g a = ev ∘ fderiv ℝ g := rfl
    change fderiv ℝ (partialDeriv g a) x (stdBasis b) = _
    rw [heq, hcomp.fderiv]
    rfl
  rw [heval i j, heval j i, hsymm]

private theorem vt_integral_deriv_eq_zero {u u' : ℝ → ℝ} (hu : HasCompactSupport u)
    (hd : ∀ s, HasDerivAt u (u' s) s) (hc : Continuous u') :
    (∫ s : ℝ, u' s) = 0 := by
  obtain ⟨M, hM⟩ := hu.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max M 0 + 1
  have hR : 0 < R := by positivity
  have hsub : tsupport u ⊆ Ioo (-R) R := by
    intro s hs
    have h1 : |s| ≤ M := by
      have := hM hs
      rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    rw [mem_Ioo]
    have hMle : M ≤ max M 0 := le_max_left _ _
    rw [abs_le] at h1
    constructor <;> linarith
  have hzero : ∀ s, s ∉ Ioo (-R) R → u s = 0 ∧ u' s = 0 := fun s hs => by
    have hnt : s ∉ tsupport u := fun h => hs (hsub h)
    have hev : u =ᶠ[𝓝 s] 0 := notMem_tsupport_iff_eventuallyEq.1 hnt
    refine ⟨hev.self_of_nhds, ?_⟩
    exact (hd s).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)
  have hcompl : ∀ s ∉ Ioc (-R) R, u' s = 0 := fun s hs =>
    (hzero s fun h => hs ⟨h.1, h.2.le⟩).2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  have h1 : u R = 0 := (hzero R (by simp)).1
  have h2 : u (-R) = 0 := (hzero (-R) (by simp)).1
  rw [h1, h2, sub_self]

private theorem vt_integral_partial_zero {n : ℕ} {F : Vec n → ℝ}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) (i : Fin n) :
    (∫ x : Vec n, partialDeriv F i x) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
    have hint : Integrable (partialDeriv F i) volume :=
      (vt_contDiff_one_partial hF i).integrable_of_hasCompactSupport
        (vt_hasCompactSupport_partial hFc i)
    rw [← hmp.integral_comp' (g := partialDeriv F i)]
    have hint2 : Integrable (fun q : ℝ × Vec m => partialDeriv F i (e q)) (volume.prod volume) :=
      hmp.integrable_comp_of_integrable hint
    change (∫ q : ℝ × Vec m, partialDeriv F i (e q) ∂(volume.prod volume)) = 0
    rw [integral_prod_symm _ hint2]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    have he_eq : ∀ t : ℝ, e (t, y) = i.insertNth (0 : ℝ) y + t • stdBasis i := fun t => by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, stdBasis]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, stdBasis]
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => F (e (s, y))) (partialDeriv F i (e (t, y))) t := by
      intro t
      have heq : (fun s : ℝ => F (e (s, y))) = fun s => F (i.insertNth (0 : ℝ) y + s • stdBasis i) :=
        funext fun s => congrArg F (he_eq s)
      rw [heq]
      have h1 := line_deriv (hF.differentiable (by simp)) (i.insertNth (0 : ℝ) y) (stdBasis i) t
      rw [basis_sum, ← he_eq t] at h1
      exact h1
    have hcs : HasCompactSupport (fun s : ℝ => F (e (s, y))) := by
      obtain ⟨M, hM⟩ := hFc.isBounded.subset_closedBall (0 : Vec (m + 1))
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (max M 0)) ?_
      intro s hs
      rw [Function.mem_support] at hs
      have hmem : e (s, y) ∈ tsupport F := subset_tsupport F hs
      have hnorm : ‖e (s, y)‖ ≤ M := by
        have := hM hmem
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have hi : e (s, y) i = s := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      calc |s| = ‖e (s, y) i‖ := by rw [hi, Real.norm_eq_abs]
        _ ≤ ‖e (s, y)‖ := norm_le_pi_norm _ i
        _ ≤ M := hnorm
        _ ≤ max M 0 := le_max_left _ _
    have hcont : Continuous (fun s : ℝ => partialDeriv F i (e (s, y))) := by
      have heq : (fun s : ℝ => partialDeriv F i (e (s, y))) =
          fun s => partialDeriv F i (i.insertNth (0 : ℝ) y + s • stdBasis i) :=
        funext fun s => congrArg (partialDeriv F i) (he_eq s)
      rw [heq]
      exact (vt_contDiff_one_partial hF i).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    exact vt_integral_deriv_eq_zero hcs hd hcont

private theorem vt_ibp {n : ℕ} {V_t u v : Vec n → ℝ}
    (hV : ContDiff ℝ 1 V_t) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hcs : HasCompactSupport u ∨ HasCompactSupport v) (i : Fin n) :
    (∫ x : Vec n, partialDeriv u i x * v x * Real.exp (-V_t x)) =
      ∫ x : Vec n, u x * (v x * partialDeriv V_t i x - partialDeriv v i x) * Real.exp (-V_t x) := by
  let F : Vec n → ℝ := fun x => u x * v x * Real.exp (-V_t x)
  have hF_cd : ContDiff ℝ 1 F := (hu.mul hv).mul (Real.contDiff_exp.comp hV.neg)
  have hF_cs : HasCompactSupport F := by
    rcases hcs with hu_cs | hv_cs
    · exact (hu_cs.mul_right).mul_right
    · exact (hv_cs.mul_left).mul_right
  have h0 := vt_integral_partial_zero hF_cd hF_cs i
  have hdV := hV.differentiable (by simp)
  have hdu := hu.differentiable (by simp)
  have hdv := hv.differentiable (by simp)
  have hcalc : ∀ x : Vec n, partialDeriv F i x =
      partialDeriv u i x * v x * Real.exp (-V_t x) -
        u x * (v x * partialDeriv V_t i x - partialDeriv v i x) * Real.exp (-V_t x) := fun x => by
    change partialDeriv (fun y => (u y * v y) * Real.exp (-V_t y)) i x = _
    rw [vt_partial_mul ((hdu x).fun_mul (hdv x)) (hdV x).fun_neg.exp i,
      vt_partial_mul (hdu x) (hdv x) i, vt_partial_exp_neg (hdV x) i]
    ring
  simp_rw [hcalc] at h0
  have hcont1 : Continuous (fun x : Vec n => partialDeriv u i x * v x * Real.exp (-V_t x)) :=
    ((vt_contDiff_one_partial hu i).mul hv.continuous).mul (Real.continuous_exp.comp hV.continuous.neg)
  have hcont2 : Continuous (fun x : Vec n =>
      u x * (v x * partialDeriv V_t i x - partialDeriv v i x) * Real.exp (-V_t x)) :=
    (hu.continuous.mul ((hv.continuous.mul (vt_contDiff_one_partial hV i)).sub
      (vt_contDiff_one_partial hv i))).mul (Real.continuous_exp.comp hV.continuous.neg)
  have hcs1 : HasCompactSupport (fun x : Vec n => partialDeriv u i x * v x * Real.exp (-V_t x)) := by
    rcases hcs with hu_cs | hv_cs
    · exact ((vt_hasCompactSupport_partial hu_cs i).mul_right).mul_right
    · exact (hv_cs.mul_left).mul_right
  have hcs2 : HasCompactSupport (fun x : Vec n =>
      u x * (v x * partialDeriv V_t i x - partialDeriv v i x) * Real.exp (-V_t x)) := by
    rcases hcs with hu_cs | hv_cs
    · exact (hu_cs.mul_right).mul_right
    · exact (((hv_cs.mul_right).sub (vt_hasCompactSupport_partial hv_cs i)).mul_left).mul_right
  have hi1 := hcont1.integrable_of_hasCompactSupport (μ := volume) hcs1
  have hi2 := hcont2.integrable_of_hasCompactSupport (μ := volume) hcs2
  rw [integral_sub hi1 hi2] at h0
  linarith

def vt_L {n : ℕ} (V_t g : Vec n → ℝ) (x : Vec n) : ℝ :=
  -(∑ i : Fin n, partialDeriv (partialDeriv g i) i x) + eucInner (gradVec V_t x) (gradVec g x)

private theorem vt_L_eq_sum {n : ℕ} (V_t g : Vec n → ℝ) (x : Vec n) :
    vt_L V_t g x =
      ∑ i : Fin n, (partialDeriv g i x * partialDeriv V_t i x - partialDeriv (partialDeriv g i) i x) := by
  unfold vt_L eucInner gradVec
  rw [Finset.sum_sub_distrib, sub_eq_neg_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem vt_L_contDiff {n : ℕ} {V_t g : Vec n → ℝ}
    (hV : ContDiff ℝ ∞ V_t) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (vt_L V_t g) := by
  have heq : vt_L V_t g = fun x => ∑ i : Fin n,
      (partialDeriv g i x * partialDeriv V_t i x - partialDeriv (partialDeriv g i) i x) :=
    funext (vt_L_eq_sum V_t g)
  rw [heq]
  exact ContDiff.sum fun i _ =>
    ((vt_contDiff_partial hg i).mul (vt_contDiff_partial hV i)).sub
      (vt_contDiff_partial (vt_contDiff_partial hg i) i)

private theorem vt_L_hasCompactSupport {n : ℕ} {V_t g : Vec n → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (vt_L V_t g) := by
  have heq : vt_L V_t g = fun x => ∑ i : Fin n,
      (partialDeriv g i x * partialDeriv V_t i x - partialDeriv (partialDeriv g i) i x) :=
    funext (vt_L_eq_sum V_t g)
  rw [heq]
  exact vt_hasCompactSupport_sum Finset.univ _ fun i _ =>
    ((vt_hasCompactSupport_partial hg i).mul_right).sub
      (vt_hasCompactSupport_partial (vt_hasCompactSupport_partial hg i) i)

private theorem vt_ibp_L {n : ℕ} {V_t b g : Vec n → ℝ}
    (hV : ContDiff ℝ ∞ V_t) (hb : ContDiff ℝ 1 b) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (∫ x : Vec n, b x * vt_L V_t g x * Real.exp (-V_t x)) =
      ∫ x : Vec n, eucInner (gradVec b x) (gradVec g x) * Real.exp (-V_t x) := by
  have hV1 : ContDiff ℝ 1 V_t := hV.of_le (by simp)
  have hterm : ∀ i : Fin n,
      Integrable (fun x : Vec n =>
        b x * (partialDeriv g i x * partialDeriv V_t i x - partialDeriv (partialDeriv g i) i x) *
          Real.exp (-V_t x)) := fun i => by
    have hc : Continuous (fun x : Vec n =>
        b x * (partialDeriv g i x * partialDeriv V_t i x - partialDeriv (partialDeriv g i) i x) *
          Real.exp (-V_t x)) :=
      (hb.continuous.mul (((vt_contDiff_partial hg i).continuous.mul
        (vt_contDiff_partial hV i).continuous).sub
        (vt_contDiff_partial (vt_contDiff_partial hg i) i).continuous)).mul
        (Real.continuous_exp.comp hV.continuous.neg)
    have hcs : HasCompactSupport (fun x : Vec n =>
        b x * (partialDeriv g i x * partialDeriv V_t i x - partialDeriv (partialDeriv g i) i x) *
          Real.exp (-V_t x)) :=
      ((((vt_hasCompactSupport_partial hgc i).mul_right).sub
        (vt_hasCompactSupport_partial (vt_hasCompactSupport_partial hgc i) i)).mul_left).mul_right
    exact hc.integrable_of_hasCompactSupport hcs
  have hterm2 : ∀ i : Fin n,
      Integrable (fun x : Vec n => partialDeriv b i x * partialDeriv g i x * Real.exp (-V_t x)) :=
    fun i =>
      (((vt_contDiff_one_partial hb i).mul (vt_contDiff_partial hg i).continuous).mul
        (Real.continuous_exp.comp hV.continuous.neg)).integrable_of_hasCompactSupport
        (((vt_hasCompactSupport_partial hgc i).mul_left).mul_right)
  have e1 : (fun x : Vec n => b x * vt_L V_t g x * Real.exp (-V_t x)) =
      fun x => ∑ i : Fin n,
        b x * (partialDeriv g i x * partialDeriv V_t i x - partialDeriv (partialDeriv g i) i x) *
          Real.exp (-V_t x) := by
    funext x
    rw [vt_L_eq_sum, Finset.mul_sum, Finset.sum_mul]
  have e2 : (fun x : Vec n => eucInner (gradVec b x) (gradVec g x) * Real.exp (-V_t x)) =
      fun x => ∑ i : Fin n, partialDeriv b i x * partialDeriv g i x * Real.exp (-V_t x) := by
    funext x
    unfold eucInner gradVec
    rw [Finset.sum_mul]
  rw [e1, e2, integral_finsetSum _ fun i _ => hterm i, integral_finsetSum _ fun i _ => hterm2 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (vt_ibp hV1 hb ((vt_contDiff_partial hg i).of_le (by simp))
    (Or.inr (vt_hasCompactSupport_partial hgc i)) i).symm

private theorem vt_L_mean_zero {n : ℕ} {V_t g : Vec n → ℝ}
    (hV : ContDiff ℝ ∞ V_t) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (∫ x : Vec n, vt_L V_t g x * Real.exp (-V_t x)) = 0 := by
  have h := vt_ibp_L hV (b := fun _ => (1 : ℝ)) contDiff_const hg hgc
  simp only [one_mul] at h
  rw [h]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  have h0 : eucInner (gradVec (fun _ : Vec n => (1 : ℝ)) x) (gradVec g x) = 0 := by
    unfold eucInner gradVec
    exact Finset.sum_eq_zero fun i _ => by rw [vt_partial_const, zero_mul]
  change eucInner (gradVec (fun _ : Vec n => (1 : ℝ)) x) (gradVec g x) * Real.exp (-V_t x) = 0
  rw [h0, zero_mul]

private theorem vt_L_coord {n : ℕ} {V_t g : Vec n → ℝ}
    (hV : ContDiff ℝ ∞ V_t) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (k : Fin n) :
    (∫ x : Vec n, x k * vt_L V_t g x * Real.exp (-V_t x)) =
      ∫ x : Vec n, partialDeriv g k x * Real.exp (-V_t x) := by
  have h := vt_ibp_L hV (b := fun x : Vec n => x k)
    ((ContinuousLinearMap.proj k : Vec n →L[ℝ] ℝ).contDiff) hg hgc
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  congr 1
  unfold eucInner gradVec
  rw [Finset.sum_eq_single k]
  · rw [vt_partial_coord, ite_eq_left rfl, one_mul]
  · intro i _ hi
    rw [vt_partial_coord, ite_eq_right (Ne.symm hi), zero_mul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem vt_partial_L {n : ℕ} {V_t g : Vec n → ℝ}
    (hV : ContDiff ℝ ∞ V_t) (hg : ContDiff ℝ ∞ g) (j : Fin n) (x : Vec n) :
    partialDeriv (vt_L V_t g) j x =
      vt_L V_t (partialDeriv g j) x + ∑ i : Fin n, partialDeriv g i x * hessMat V_t x i j := by
  have heq : vt_L V_t g = fun y => ∑ i : Fin n,
      (partialDeriv g i y * partialDeriv V_t i y - partialDeriv (partialDeriv g i) i y) :=
    funext (vt_L_eq_sum V_t g)
  rw [heq]
  have hd_term : ∀ i : Fin n, DifferentiableAt ℝ (fun y =>
      partialDeriv g i y * partialDeriv V_t i y - partialDeriv (partialDeriv g i) i y) x := fun i =>
    (((vt_contDiff_partial hg i).differentiable (by simp) x).fun_mul
      ((vt_contDiff_partial hV i).differentiable (by simp) x)).fun_sub
      ((vt_contDiff_partial (vt_contDiff_partial hg i) i).differentiable (by simp) x)
  rw [vt_partial_sum Finset.univ (fun i _ => hd_term i) j, vt_L_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd1 := (vt_contDiff_partial hg i).differentiable (by simp) x
  have hd2 := (vt_contDiff_partial hV i).differentiable (by simp) x
  have hd3 := (vt_contDiff_partial (vt_contDiff_partial hg i) i).differentiable (by simp) x
  rw [vt_partial_sub (hd1.fun_mul hd2) hd3 j, vt_partial_mul hd1 hd2 j]
  have hc1 : partialDeriv (partialDeriv g i) j x = partialDeriv (partialDeriv g j) i x :=
    vt_partial_comm hg i j x
  have hc2 : partialDeriv (partialDeriv (partialDeriv g i) i) j x =
      partialDeriv (partialDeriv (partialDeriv g j) i) i x := by
    rw [vt_partial_comm (vt_contDiff_partial hg i) i j x]
    have hfun : partialDeriv (partialDeriv g i) j = partialDeriv (partialDeriv g j) i :=
      funext fun y => vt_partial_comm hg i j y
    rw [hfun]
  rw [hc1, hc2]
  change _ = _ + partialDeriv g i x * partialDeriv (partialDeriv V_t i) j x
  ring

private theorem vt_bochner_unnorm {n : ℕ} {V_t g : Vec n → ℝ}
    (hV : ContDiff ℝ ∞ V_t) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (∫ x : Vec n, (vt_L V_t g x) ^ 2 * Real.exp (-V_t x)) =
      (∫ x : Vec n, (∑ j : Fin n, ∑ i : Fin n, (partialDeriv (partialDeriv g j) i x) ^ 2) *
        Real.exp (-V_t x)) +
      ∫ x : Vec n, (∑ i : Fin n, ∑ j : Fin n,
        partialDeriv g i x * hessMat V_t x i j * partialDeriv g j x) * Real.exp (-V_t x) := by
  have h1 : (∫ x : Vec n, (vt_L V_t g x) ^ 2 * Real.exp (-V_t x)) =
      ∫ x : Vec n, eucInner (gradVec (vt_L V_t g) x) (gradVec g x) * Real.exp (-V_t x) := by
    have h := vt_ibp_L hV ((vt_L_contDiff hV hg).of_le (by simp)) hg hgc
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans h
    ring
  rw [h1]
  have hterm : ∀ j : Fin n, Integrable (fun x : Vec n =>
      partialDeriv (vt_L V_t g) j x * partialDeriv g j x * Real.exp (-V_t x)) := fun j =>
    (((vt_contDiff_partial (vt_L_contDiff hV hg) j).continuous.mul
      (vt_contDiff_partial hg j).continuous).mul
      (Real.continuous_exp.comp hV.continuous.neg)).integrable_of_hasCompactSupport
      (((vt_hasCompactSupport_partial hgc j).mul_left).mul_right)
  have htermA : ∀ j : Fin n, Integrable (fun x : Vec n =>
      partialDeriv g j x * vt_L V_t (partialDeriv g j) x * Real.exp (-V_t x)) := fun j =>
    (((vt_contDiff_partial hg j).continuous.mul
      (vt_L_contDiff hV (vt_contDiff_partial hg j)).continuous).mul
      (Real.continuous_exp.comp hV.continuous.neg)).integrable_of_hasCompactSupport
      (((vt_hasCompactSupport_partial hgc j).mul_right).mul_right)
  have htermB : ∀ j : Fin n, Integrable (fun x : Vec n =>
      (∑ i : Fin n, partialDeriv g i x * hessMat V_t x i j) * partialDeriv g j x *
        Real.exp (-V_t x)) := fun j => by
    have hc : Continuous (fun x : Vec n =>
        (∑ i : Fin n, partialDeriv g i x * hessMat V_t x i j) * partialDeriv g j x *
          Real.exp (-V_t x)) := by
      have hsum : Continuous (fun x : Vec n => ∑ i : Fin n, partialDeriv g i x * hessMat V_t x i j) :=
        continuous_finsetSum _ fun i _ => (vt_contDiff_partial hg i).continuous.mul
          (vt_contDiff_partial (vt_contDiff_partial hV i) j).continuous
      exact (hsum.mul (vt_contDiff_partial hg j).continuous).mul
        (Real.continuous_exp.comp hV.continuous.neg)
    exact hc.integrable_of_hasCompactSupport
      (((vt_hasCompactSupport_partial hgc j).mul_left).mul_right)
  have htermC : ∀ j : Fin n, Integrable (fun x : Vec n =>
      (∑ i : Fin n, (partialDeriv (partialDeriv g j) i x) ^ 2) * Real.exp (-V_t x)) := fun j => by
    have hc : Continuous (fun x : Vec n =>
        (∑ i : Fin n, (partialDeriv (partialDeriv g j) i x) ^ 2) * Real.exp (-V_t x)) :=
      (continuous_finsetSum _ fun i _ =>
        (vt_contDiff_partial (vt_contDiff_partial hg j) i).continuous.pow 2).mul
        (Real.continuous_exp.comp hV.continuous.neg)
    have hcs : HasCompactSupport (fun x : Vec n =>
        (∑ i : Fin n, (partialDeriv (partialDeriv g j) i x) ^ 2) * Real.exp (-V_t x)) :=
      (vt_hasCompactSupport_sum Finset.univ _ fun i _ =>
        vt_hasCompactSupport_sq (vt_hasCompactSupport_partial (vt_hasCompactSupport_partial hgc j) i)).mul_right
    exact hc.integrable_of_hasCompactSupport hcs
  have heq1 : (fun x : Vec n => eucInner (gradVec (vt_L V_t g) x) (gradVec g x) * Real.exp (-V_t x)) =
      fun x => ∑ j : Fin n, partialDeriv (vt_L V_t g) j x * partialDeriv g j x * Real.exp (-V_t x) := by
    funext x; unfold eucInner gradVec; rw [Finset.sum_mul]
  rw [heq1, integral_finsetSum _ fun j _ => hterm j]
  have hsplit : ∀ j : Fin n,
      (∫ x : Vec n, partialDeriv (vt_L V_t g) j x * partialDeriv g j x * Real.exp (-V_t x)) =
        (∫ x : Vec n, (∑ i : Fin n, (partialDeriv (partialDeriv g j) i x) ^ 2) * Real.exp (-V_t x)) +
        ∫ x : Vec n, (∑ i : Fin n, partialDeriv g i x * hessMat V_t x i j) *
          partialDeriv g j x * Real.exp (-V_t x) := fun j => by
    have heq : (fun x : Vec n => partialDeriv (vt_L V_t g) j x * partialDeriv g j x * Real.exp (-V_t x)) =
        fun x => partialDeriv g j x * vt_L V_t (partialDeriv g j) x * Real.exp (-V_t x) +
          (∑ i : Fin n, partialDeriv g i x * hessMat V_t x i j) * partialDeriv g j x *
            Real.exp (-V_t x) := by
      funext x
      rw [vt_partial_L hV hg j x]
      ring
    rw [heq, integral_add (htermA j) (htermB j)]
    congr 1
    rw [vt_ibp_L hV ((vt_contDiff_partial hg j).of_le (by simp))
      (vt_contDiff_partial hg j) (vt_hasCompactSupport_partial hgc j)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    congr 1
    unfold eucInner gradVec
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [← integral_finsetSum _ fun j _ => htermC j]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← Finset.sum_mul]
  · rw [← integral_finsetSum _ fun j _ => htermB j]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]

/-! ### Part 2: Slice potential, marginal second derivative, and Bochner inequality -/

def vt_V {n : ℕ} (V : Vec (n + 1) → ℝ) (t : ℝ) (x : Vec n) : ℝ := V (Jn t x)

def vt_f {n : ℕ} (V : Vec (n + 1) → ℝ) (p : ℝ → ℝ) (t : ℝ) (x : Vec n) : ℝ :=
  partialDeriv V (Fin.natAdd n 0) (Jn t x) -
    ∫ y : Vec n, partialDeriv V (Fin.natAdd n 0) (Jn t y) * sliceDensity V p t y

private theorem vt_Jn_contDiff {n : ℕ} (t : ℝ) : ContDiff ℝ ∞ (fun x : Vec n => Jn t x) := by
  refine contDiff_pi.2 fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have e : (fun x : Vec n => Jn t x (Fin.castAdd 1 i)) = fun x => x i :=
      funext fun x => Jn_cast t x i
    rw [e]
    exact contDiff_apply ℝ (fun _ : Fin n => ℝ) i
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have e : (fun x : Vec n => Jn t x (Fin.natAdd n 0)) = fun _ => t :=
      funext fun x => Jn_last t x
    rw [e]
    exact contDiff_const

private theorem vt_Jn_add_basis {n : ℕ} (t : ℝ) (x : Vec n) (i : Fin n) (s : ℝ) :
    Jn t (x + s • stdBasis i) = Jn t x + s • stdBasis (Fin.castAdd 1 i) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [Jn_cast, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis]
    by_cases h : k = i
    · subst h; simp
    · have h' : Fin.castAdd 1 k ≠ Fin.castAdd 1 i := fun he =>
        h (Fin.ext (by simpa using congrArg Fin.val he))
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    simp only [Jn_last, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis]
    rw [Pi.single_eq_of_ne (natAdd_ne_castAdd i (0 : Fin 1)).symm, mul_zero, add_zero]

private theorem vt_partial_Jn {n : ℕ} {F : Vec (n + 1) → ℝ} (hF : Differentiable ℝ F)
    (t : ℝ) (i : Fin n) (x : Vec n) :
    partialDeriv (fun y : Vec n => F (Jn t y)) i x = partialDeriv F (Fin.castAdd 1 i) (Jn t x) := by
  have hd : DifferentiableAt ℝ (fun y : Vec n => F (Jn t y)) x :=
    (hF (Jn t x)).comp x ((vt_Jn_contDiff t).differentiable (by simp) x)
  have h1 := vt_partial_hasDerivAt hd i
  have heq : (fun s : ℝ => F (Jn t (x + s • stdBasis i))) =
      fun s => F (Jn t x + s • stdBasis (Fin.castAdd 1 i)) :=
    funext fun s => congrArg F (vt_Jn_add_basis t x i s)
  rw [heq] at h1
  exact h1.unique (vt_partial_hasDerivAt (hF (Jn t x)) (Fin.castAdd 1 i))

private theorem vt_hess_Jn {n : ℕ} {V : Vec (n + 1) → ℝ} (hV : ContDiff ℝ ∞ V)
    (t : ℝ) (x : Vec n) (i j : Fin n) :
    hessMat (vt_V V t) x i j = hessMat V (Jn t x) (Fin.castAdd 1 i) (Fin.castAdd 1 j) := by
  unfold hessMat
  simp only [Matrix.of_apply]
  have hfun : partialDeriv (vt_V V t) i = fun y => partialDeriv V (Fin.castAdd 1 i) (Jn t y) :=
    funext fun y => vt_partial_Jn (hV.differentiable (by simp)) t i y
  rw [hfun]
  exact vt_partial_Jn (differentiable_partial hV (Fin.castAdd 1 i)) t j x

private theorem vt_slice_strongPotential {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β) (t : ℝ) :
    SmoothStrongPotential (vt_V V t) α β := by
  refine ⟨hV.alpha_pos, hV.alpha_le_beta, hV.smooth.comp (vt_Jn_contDiff t), ?_, ?_⟩
  · intro x v
    have hq := hV.hess_lower (Jn t x) (Jn 0 v)
    rw [quad_one, Jn_sq, zero_pow two_ne_zero, add_zero] at hq
    rw [quad_one]
    refine hq.trans (le_of_eq ?_)
    rw [Fin.sum_univ_castSucc]
    have hlast : (Jn 0 v) (Fin.last n) = 0 := Jn_last 0 v
    simp only [hlast, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_castSucc]
    simp only [hlast, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : (Jn 0 v) i.castSucc = v i := Jn_cast 0 v i
    have hj : (Jn 0 v) j.castSucc = v j := Jn_cast 0 v j
    rw [hi, hj]
    have h1 : hessMat V (Jn t x) i.castSucc j.castSucc = hessMat (vt_V V t) x i j :=
      (vt_hess_Jn hV.smooth t x i j).symm
    rw [h1]
  · intro x v
    have hq := hV.hess_upper (Jn t x) (Jn 0 v)
    rw [quad_one, Jn_sq, zero_pow two_ne_zero, add_zero] at hq
    rw [quad_one]
    refine (le_of_eq ?_).trans hq
    rw [Fin.sum_univ_castSucc]
    have hlast : (Jn 0 v) (Fin.last n) = 0 := Jn_last 0 v
    simp only [hlast, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_castSucc]
    simp only [hlast, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : (Jn 0 v) i.castSucc = v i := Jn_cast 0 v i
    have hj : (Jn 0 v) j.castSucc = v j := Jn_cast 0 v j
    rw [hi, hj]
    have h1 : hessMat V (Jn t x) i.castSucc j.castSucc = hessMat (vt_V V t) x i j :=
      (vt_hess_Jn hV.smooth t x i j).symm
    rw [h1]

private theorem vt_slice_density_props {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)) (t : ℝ) :
    p t = (∫ x : Vec n, Real.exp (-V (Jn t x))) ∧
    0 < p t ∧
    (∀ x : Vec n, 0 < sliceDensity V p t x) ∧
    Continuous (sliceDensity V p t) ∧
    LogConcaveDensity (sliceDensity V p t) := by
  obtain ⟨e0, hppos, -⟩ := marg_data hV hp
  have hpt : 0 < p t := hppos t
  have hcont : Continuous (sliceDensity V p t) :=
    (Real.continuous_exp.comp ((hV.smooth.continuous.comp
      (continuous_Jn.comp (Continuous.prodMk_right t))).neg)).div_const _
  obtain ⟨B, a, hB, ha, hd⟩ := slice_dom hV
  have hβ : 0 < β := lt_of_lt_of_le hV.alpha_pos hV.alpha_le_beta
  have hint : Integrable (sliceDensity V p t) := by
    refine ((gaussV n ha).const_mul (B / p t)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hpos : 0 < sliceDensity V p t x := div_pos (Real.exp_pos _) hpt
    rw [Real.norm_of_nonneg hpos.le]
    have h1 : Real.exp (-V (Jn t x)) ≤ B * Real.exp (-a * eucSqNorm x) :=
      le_trans (le_mul_of_one_le_left (Real.exp_pos _).le
        (by linarith [sq_nonneg (partialDeriv V (Fin.natAdd n 0) (Jn t x))])) (hd t x)
    show Real.exp (-V (Jn t x)) / p t ≤ B / p t * Real.exp (-a * eucSqNorm x)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpt]
    exact h1
  have hmass : (∫ x : Vec n, sliceDensity V p t x) = 1 := by
    change (∫ x : Vec n, Real.exp (-V (Jn t x)) / p t) = 1
    rw [integral_div, ← e0 t, div_self hpt.ne']
  have hlc : LogConcaveDensity (sliceDensity V p t) := by
    refine ⟨fun x => (div_pos (Real.exp_pos _) hpt).le, hint, hmass, fun x y s hs0 hs1 => ?_⟩
    have h1 := hf.logConcave (Jn t x) (Jn t y) s hs0 hs1
    have hcomb : (1 - s) • Jn t x + s • Jn t y = Jn t ((1 - s) • x + s • y) := by
      unfold Jn; rw [joinVec_combo]
      congr 1; funext _; ring
    rw [hcomb] at h1
    change (Real.exp (-V (Jn t x)) / p t) ^ (1 - s) * (Real.exp (-V (Jn t y)) / p t) ^ s ≤
      Real.exp (-V (Jn t ((1 - s) • x + s • y))) / p t
    rw [Real.div_rpow (Real.exp_pos _).le hpt.le, Real.div_rpow (Real.exp_pos _).le hpt.le,
      div_mul_div_comm, ← Real.rpow_add hpt]
    have hsum : 1 - s + s = 1 := by ring
    rw [hsum, Real.rpow_one]
    exact div_le_div_of_nonneg_right h1 hpt.le
  exact ⟨e0 t, hpt, fun x => div_pos (Real.exp_pos _) hpt, hcont, hlc⟩

private theorem vt_marg_explicit_derivs {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    {p : ℝ → ℝ} (hp : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)) :
    let p1 : ℝ → ℝ := sl V (fun w => -partialDeriv V (Fin.natAdd n 0) w)
    let p2 : ℝ → ℝ := sl V (fun w => partialDeriv V (Fin.natAdd n 0) w ^ 2 -
      partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) w)
    (∀ z, HasDerivAt p (p1 z) z) ∧ (∀ z, HasDerivAt p1 (p2 z) z) := by
  have hα := hV.alpha_pos
  have hβ : 0 < β := lt_of_lt_of_le hα hV.alpha_le_beta
  have e0 : ∀ z, p z = ∫ x : Vec n, Real.exp (-V (Jn z x)) := fun z => by
    rw [hp]; exact marginal_slice (fun w => Real.exp (-V w)) z
  have hv1 := differentiable_partial hV.smooth (Fin.natAdd n 0)
  have hs2 := vt_contDiff_partial hV.smooth (Fin.natAdd n 0)
  have hv2 : Continuous (partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0)) :=
    (differentiable_partial hs2 (Fin.natAdd n 0)).continuous
  have c1 : Continuous (fun w : Vec (n + 1) => -partialDeriv V (Fin.natAdd n 0) w) :=
    hv1.continuous.neg
  have c2 : Continuous (fun w : Vec (n + 1) => partialDeriv V (Fin.natAdd n 0) w ^ 2 -
      partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) w) :=
    (hv1.continuous.pow 2).sub hv2
  have b0 : ∀ w : Vec (n + 1), |(fun _ : Vec (n + 1) => (1 : ℝ)) w| ≤
      1 + β + partialDeriv V (Fin.natAdd n 0) w ^ 2 := fun w => by
    change |(1 : ℝ)| ≤ _; rw [abs_one]; linarith [sq_nonneg (partialDeriv V (Fin.natAdd n 0) w)]
  have b1 : ∀ w : Vec (n + 1), |-partialDeriv V (Fin.natAdd n 0) w| ≤
      1 + β + partialDeriv V (Fin.natAdd n 0) w ^ 2 := fun w => by
    generalize partialDeriv V (Fin.natAdd n 0) w = q
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q + 1), sq_nonneg (q - 1), sq_nonneg q]
  have b2 : ∀ w : Vec (n + 1), |partialDeriv V (Fin.natAdd n 0) w ^ 2 -
      partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) w| ≤
      1 + β + partialDeriv V (Fin.natAdd n 0) w ^ 2 := fun w => by
    obtain ⟨h1, h2⟩ := hess_ll hV (Fin.natAdd n 0) w
    have h3 := sq_nonneg (partialDeriv V (Fin.natAdd n 0) w)
    rw [abs_le]; constructor <;> linarith
  have ep : p = sl V (fun _ => 1) := funext fun z => (e0 z).trans
    (integral_congr_ae (ae_of_all _ fun x => (one_mul _).symm))
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [ep]
    refine sl_deriv (dc := fun _ => 0) hV continuous_const c1 b0 b1
      (fun z x => hasDerivAt_const z (1 : ℝ)) (fun w => by ring) z
  · refine sl_deriv (dc := fun w =>
        -partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) w)
      hV c1 c2 b1 b2 (fun z x => (slice_deriv hv1 z x).neg) (fun w => by ring) z

private theorem vt_f_props {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)) (t : ℝ) :
    Integrable (fun x : Vec n => vt_f V p t x * sliceDensity V p t x) ∧
    Integrable (fun x : Vec n => (vt_f V p t x) ^ 2 * sliceDensity V p t x) ∧
    (∫ x : Vec n, vt_f V p t x * sliceDensity V p t x) = 0 ∧
    deriv (deriv (fun z => Real.log (densitySup p / p z))) t =
      (∫ x : Vec n, partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) (Jn t x) *
        sliceDensity V p t x) -
      ∫ x : Vec n, (vt_f V p t x) ^ 2 * sliceDensity V p t x := by
  subst hp
  obtain ⟨hpt_eq, hpt, _, _, hlc⟩ := vt_slice_density_props hV hf rfl t
  obtain ⟨hH0, -⟩ := scalar_deficit_identity (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  obtain ⟨_, hp_all, -⟩ := marg_data hV (p := marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)) rfl
  obtain ⟨hp1, hp2⟩ := vt_marg_explicit_derivs hV (p := marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)) rfl
  set p := marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)
  set p1 : ℝ → ℝ := sl V (fun w => -partialDeriv V (Fin.natAdd n 0) w)
  set p2 : ℝ → ℝ := sl V (fun w => partialDeriv V (Fin.natAdd n 0) w ^ 2 -
    partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) w)
  have hβ : 0 < β := lt_of_lt_of_le hV.alpha_pos hV.alpha_le_beta
  have hv1 := (differentiable_partial hV.smooth (Fin.natAdd n 0)).continuous
  have hv2 := (differentiable_partial (vt_contDiff_partial hV.smooth (Fin.natAdd n 0))
    (Fin.natAdd n 0)).continuous
  have hi_vz : Integrable (fun x : Vec n =>
      partialDeriv V (Fin.natAdd n 0) (Jn t x) * sliceDensity V p t x) := by
    have h1 := (sl_int hV hv1 (fun w => by
      generalize partialDeriv V (Fin.natAdd n 0) w = q
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q + 1), sq_nonneg (q - 1), sq_nonneg q])).1 t
    exact (h1.div_const (p t)).congr (ae_of_all _ fun x => by dsimp only; simp only [sliceDensity, Jn]; ring)
  have hi_vz2 : Integrable (fun x : Vec n =>
      partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2 * sliceDensity V p t x) := by
    have h1 := (sl_int hV (c := fun w => partialDeriv V (Fin.natAdd n 0) w ^ 2) (hv1.pow 2) (fun w => by
      rw [abs_of_nonneg (sq_nonneg _)]; linarith)).1 t
    exact (h1.div_const (p t)).congr (ae_of_all _ fun x => by dsimp only; simp only [sliceDensity, Jn]; ring)
  have hi_vzz : Integrable (fun x : Vec n =>
      partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) (Jn t x) *
        sliceDensity V p t x) := by
    have h1 := (sl_int hV hv2 (fun w => by
      obtain ⟨h1, h2⟩ := hess_ll hV (Fin.natAdd n 0) w
      rw [abs_of_nonneg (by linarith [hV.alpha_pos])]
      linarith [sq_nonneg (partialDeriv V (Fin.natAdd n 0) w)])).1 t
    exact (h1.div_const (p t)).congr (ae_of_all _ fun x => by dsimp only; simp only [sliceDensity, Jn]; ring)
  set c : ℝ := ∫ y : Vec n, partialDeriv V (Fin.natAdd n 0) (Jn t y) * sliceDensity V p t y
  have hi_f : Integrable (fun x : Vec n => vt_f V p t x * sliceDensity V p t x) := by
    have heq : (fun x : Vec n => vt_f V p t x * sliceDensity V p t x) =
        fun x => partialDeriv V (Fin.natAdd n 0) (Jn t x) * sliceDensity V p t x -
          c * sliceDensity V p t x := by
      funext x; simp only [vt_f, c]; ring
    rw [heq]
    exact hi_vz.sub (hlc.integrable.const_mul c)
  have hi_f2 : Integrable (fun x : Vec n => (vt_f V p t x) ^ 2 * sliceDensity V p t x) := by
    have heq : (fun x : Vec n => (vt_f V p t x) ^ 2 * sliceDensity V p t x) =
        fun x => partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2 * sliceDensity V p t x +
          (-(2 * c)) * (partialDeriv V (Fin.natAdd n 0) (Jn t x) * sliceDensity V p t x) +
          c ^ 2 * sliceDensity V p t x := by
      funext x; simp only [vt_f, c]; ring
    rw [heq]
    exact (hi_vz2.add (hi_vz.const_mul (-(2 * c)))).add (hlc.integrable.const_mul (c ^ 2))
  have hmean : (∫ x : Vec n, vt_f V p t x * sliceDensity V p t x) = 0 := by
    have heq : (fun x : Vec n => vt_f V p t x * sliceDensity V p t x) =
        fun x => partialDeriv V (Fin.natAdd n 0) (Jn t x) * sliceDensity V p t x -
          c * sliceDensity V p t x := by
      funext x; simp only [vt_f, c]; ring
    rw [heq, integral_sub hi_vz (hlc.integrable.const_mul c), integral_const_mul, hlc.mass]
    simp [c]
  have hvar : (∫ x : Vec n, (vt_f V p t x) ^ 2 * sliceDensity V p t x) =
      (∫ x : Vec n, partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2 * sliceDensity V p t x) - c ^ 2 := by
    have heq : (fun x : Vec n => (vt_f V p t x) ^ 2 * sliceDensity V p t x) =
        fun x => partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2 * sliceDensity V p t x +
          (-(2 * c)) * (partialDeriv V (Fin.natAdd n 0) (Jn t x) * sliceDensity V p t x) +
          c ^ 2 * sliceDensity V p t x := by
      funext x; simp only [vt_f, c]; ring
    rw [heq, integral_add3 hi_vz2 (hi_vz.const_mul (-(2 * c))) (hlc.integrable.const_mul (c ^ 2)),
      integral_const_mul, integral_const_mul, hlc.mass]
    change _ + -(2 * c) * c + c ^ 2 * 1 = _
    ring
  have hr2 : deriv (deriv (fun z => Real.log (densitySup p / p z))) t =
      -((p2 t * p t - p1 t * p1 t) / p t ^ 2) := by
    have d1 : ∀ z, HasDerivAt (fun z => Real.log (densitySup p / p z)) (-(p1 z / p z)) z := by
      intro z
      have e : (fun z => Real.log (densitySup p / p z)) =
          fun z => Real.log (densitySup p) - Real.log (p z) :=
        funext fun z => Real.log_div hH0.ne' (hp_all z).ne'
      rw [e]
      exact ((hp1 z).log (hp_all z).ne').const_sub _
    have e1 : deriv (fun z => Real.log (densitySup p / p z)) = fun z => -(p1 z / p z) :=
      funext fun z => (d1 z).deriv
    rw [e1]
    exact (((hp2 t).div (hp1 t) (hp_all t).ne').neg).deriv
  have hp1_eq : p1 t / p t = -c := by
    change (∫ x : Vec n, -partialDeriv V (Fin.natAdd n 0) (Jn t x) * Real.exp (-V (Jn t x))) / p t = -c
    rw [← integral_div]
    have heq : (fun x : Vec n => -partialDeriv V (Fin.natAdd n 0) (Jn t x) * Real.exp (-V (Jn t x)) / p t) =
        fun x => -(partialDeriv V (Fin.natAdd n 0) (Jn t x) * sliceDensity V p t x) := by
      funext x; simp only [sliceDensity, Jn]; ring
    rw [heq, integral_neg]
  have hp2_eq : p2 t / p t =
      (∫ x : Vec n, partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2 * sliceDensity V p t x) -
      ∫ x : Vec n, partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) (Jn t x) *
        sliceDensity V p t x := by
    change (∫ x : Vec n, (partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2 -
        partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) (Jn t x)) *
        Real.exp (-V (Jn t x))) / p t = _
    rw [← integral_div]
    have heq : (fun x : Vec n => (partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2 -
        partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) (Jn t x)) *
        Real.exp (-V (Jn t x)) / p t) =
        fun x => partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2 * sliceDensity V p t x -
          partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) (Jn t x) *
            sliceDensity V p t x := by
      funext x; simp only [sliceDensity, Jn]; ring
    rw [heq, integral_sub hi_vz2 hi_vzz]
  refine ⟨hi_f, hi_f2, hmean, ?_⟩
  rw [hr2, hvar]
  have halg : -((p2 t * p t - p1 t * p1 t) / p t ^ 2) = -(p2 t / p t - (p1 t / p t) ^ 2) := by
    field_simp [hpt.ne']
  rw [halg, hp1_eq, hp2_eq]
  ring

private theorem vt_bochner_ineq {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    (t : ℝ) {g : Vec n → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (∫ x : Vec n, (∑ j : Fin n, ∑ i : Fin n, (partialDeriv (partialDeriv g j) i x) ^ 2) *
        sliceDensity V p t x) ≤
      deriv (deriv (fun z => Real.log (densitySup p / p z))) t +
        ∫ x : Vec n, (vt_L (vt_V V t) g x - vt_f V p t x) ^ 2 * sliceDensity V p t x := by
  obtain ⟨_, hpt, hpos, _, hlc⟩ := vt_slice_density_props hV hf hp t
  obtain ⟨hi_f, hi_f2, _, hr2⟩ := vt_f_props hV hf hp t
  have hVt : ContDiff ℝ ∞ (vt_V V t) := hV.smooth.comp (vt_Jn_contDiff t)
  have hL_cd : ContDiff ℝ ∞ (vt_L (vt_V V t) g) := vt_L_contDiff hVt hg
  have hL_cs : HasCompactSupport (vt_L (vt_V V t) g) := vt_L_hasCompactSupport hgc
  have hi_L2 : Integrable (fun x : Vec n => (vt_L (vt_V V t) g x) ^ 2 * sliceDensity V p t x) := by
    have hc : Continuous (fun x : Vec n => (vt_L (vt_V V t) g x) ^ 2 * sliceDensity V p t x) :=
      (hL_cd.continuous.pow 2).mul ((Real.continuous_exp.comp hVt.continuous.neg).div_const _)
    exact hc.integrable_of_hasCompactSupport ((vt_hasCompactSupport_sq hL_cs).mul_right)
  have hi_fL : Integrable (fun x : Vec n => vt_f V p t x * vt_L (vt_V V t) g x * sliceDensity V p t x) := by
    have hfc : Continuous (vt_f V p t) :=
      ((differentiable_partial hV.smooth (Fin.natAdd n 0)).continuous.comp
        (vt_Jn_contDiff t).continuous).sub continuous_const
    have hc : Continuous (fun x : Vec n => vt_f V p t x * vt_L (vt_V V t) g x * sliceDensity V p t x) :=
      (hfc.mul hL_cd.continuous).mul ((Real.continuous_exp.comp hVt.continuous.neg).div_const _)
    exact hc.integrable_of_hasCompactSupport ((hL_cs.mul_left).mul_right)
  have hexp : (∫ x : Vec n, (vt_L (vt_V V t) g x - vt_f V p t x) ^ 2 * sliceDensity V p t x) =
      (∫ x : Vec n, (vt_L (vt_V V t) g x) ^ 2 * sliceDensity V p t x) -
      2 * (∫ x : Vec n, vt_f V p t x * vt_L (vt_V V t) g x * sliceDensity V p t x) +
      ∫ x : Vec n, (vt_f V p t x) ^ 2 * sliceDensity V p t x := by
    have heq : (fun x : Vec n => (vt_L (vt_V V t) g x - vt_f V p t x) ^ 2 * sliceDensity V p t x) =
        fun x => (vt_L (vt_V V t) g x) ^ 2 * sliceDensity V p t x +
          (-2) * (vt_f V p t x * vt_L (vt_V V t) g x * sliceDensity V p t x) +
          (vt_f V p t x) ^ 2 * sliceDensity V p t x := by
      funext x; ring
    rw [heq, integral_add3 hi_L2 (hi_fL.const_mul (-2)) hi_f2, integral_const_mul]
    ring
  have hboch : (∫ x : Vec n, (vt_L (vt_V V t) g x) ^ 2 * sliceDensity V p t x) =
      (∫ x : Vec n, (∑ j : Fin n, ∑ i : Fin n, (partialDeriv (partialDeriv g j) i x) ^ 2) *
        sliceDensity V p t x) +
      ∫ x : Vec n, (∑ i : Fin n, ∑ j : Fin n,
        partialDeriv g i x * hessMat (vt_V V t) x i j * partialDeriv g j x) *
        sliceDensity V p t x := by
    have h := congrArg (· / p t) (vt_bochner_unnorm hVt hg hgc)
    rw [add_div] at h
    have hL : (∫ x : Vec n, (vt_L (vt_V V t) g x) ^ 2 * sliceDensity V p t x) =
        (∫ x : Vec n, (vt_L (vt_V V t) g x) ^ 2 * Real.exp (-vt_V V t x)) / p t := by
      rw [← integral_div]
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; simp only [sliceDensity, vt_V, Jn]; ring)
    have hR1 : (∫ x : Vec n, (∑ j : Fin n, ∑ i : Fin n, (partialDeriv (partialDeriv g j) i x) ^ 2) *
          sliceDensity V p t x) =
        (∫ x : Vec n, (∑ j : Fin n, ∑ i : Fin n, (partialDeriv (partialDeriv g j) i x) ^ 2) *
          Real.exp (-vt_V V t x)) / p t := by
      rw [← integral_div]
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; simp only [sliceDensity, vt_V, Jn]; ring)
    have hR2 : (∫ x : Vec n, (∑ i : Fin n, ∑ j : Fin n,
          partialDeriv g i x * hessMat (vt_V V t) x i j * partialDeriv g j x) * sliceDensity V p t x) =
        (∫ x : Vec n, (∑ i : Fin n, ∑ j : Fin n,
          partialDeriv g i x * hessMat (vt_V V t) x i j * partialDeriv g j x) * Real.exp (-vt_V V t x)) /
          p t := by
      rw [← integral_div]
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; simp only [sliceDensity, vt_V, Jn]; ring)
    rw [hL, hR1, hR2, h]
  have hfL : (∫ x : Vec n, vt_f V p t x * vt_L (vt_V V t) g x * sliceDensity V p t x) =
      ∫ x : Vec n, eucInner (gradVec (fun y => partialDeriv V (Fin.natAdd n 0) (Jn t y)) x)
        (gradVec g x) * sliceDensity V p t x := by
    have hVz_cd : ContDiff ℝ 1 (fun y : Vec n => partialDeriv V (Fin.natAdd n 0) (Jn t y)) :=
      ((vt_contDiff_partial hV.smooth (Fin.natAdd n 0)).comp (vt_Jn_contDiff t)).of_le (by simp)
    set c_vz : ℝ := ∫ y : Vec n, partialDeriv V (Fin.natAdd n 0) (Jn t y) * sliceDensity V p t y
    have h1 := congrArg (· / p t) (vt_ibp_L hVt (hVz_cd.sub (contDiff_const (c := c_vz))) hg hgc)
    simp only [← integral_div] at h1
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (h1.trans
      (integral_congr_ae (ae_of_all _ fun x => ?_)))
    · simp only [sliceDensity, vt_V, vt_f, c_vz, Jn]; ring
    · dsimp only
      have hgrad_eq : eucInner (gradVec (fun y => partialDeriv V (Fin.natAdd n 0) (Jn t y) - c_vz) x)
          (gradVec g x) =
          eucInner (gradVec (fun y => partialDeriv V (Fin.natAdd n 0) (Jn t y)) x) (gradVec g x) := by
        unfold eucInner gradVec
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [vt_partial_sub (hVz_cd.differentiable (by simp) x) (differentiableAt_const c_vz) i,
          vt_partial_const, sub_zero]
      rw [hgrad_eq]
      simp only [sliceDensity, vt_V, Jn]; ring
  -- Now combine into the full (n+1)-dimensional Hessian quadratic form at w = Jn (-1) (gradVec g x)
  have hquad_id : ∀ x : Vec n,
      (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        Jn (-1) (gradVec g x) a * hessMat V (Jn t x) a b * Jn (-1) (gradVec g x) b) =
      (∑ i : Fin n, ∑ j : Fin n,
        partialDeriv g i x * hessMat (vt_V V t) x i j * partialDeriv g j x) -
      2 * eucInner (gradVec (fun y => partialDeriv V (Fin.natAdd n 0) (Jn t y)) x) (gradVec g x) +
      partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) (Jn t x) := fun x => by
    rw [Fin.sum_univ_castSucc]
    have hsplit_inner : ∀ a : Fin (n + 1),
        (∑ b : Fin (n + 1), Jn (-1) (gradVec g x) a * hessMat V (Jn t x) a b *
          Jn (-1) (gradVec g x) b) =
        (∑ j : Fin n, Jn (-1) (gradVec g x) a * hessMat V (Jn t x) a (Fin.castAdd 1 j) *
          partialDeriv g j x) +
        Jn (-1) (gradVec g x) a * hessMat V (Jn t x) a (Fin.natAdd n 0) * (-1) := fun a => by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hj : Jn (-1) (gradVec g x) j.castSucc = partialDeriv g j x := Jn_cast (-1) _ j
        rw [hj]; rfl
      · have hlast : Jn (-1) (gradVec g x) (Fin.last n) = -1 := Jn_last (-1) _
        rw [hlast]; rfl
    simp_rw [hsplit_inner, Finset.sum_add_distrib]
    have hlast : Jn (-1) (gradVec g x) (Fin.last n) = -1 := Jn_last (-1) _
    have hcast : ∀ i : Fin n, Jn (-1) (gradVec g x) i.castSucc = partialDeriv g i x := fun i =>
      Jn_cast (-1) _ i
    simp_rw [hcast, hlast]
    have h1 : (∑ i : Fin n, ∑ j : Fin n,
        partialDeriv g i x * hessMat V (Jn t x) i.castSucc (Fin.castAdd 1 j) *
          partialDeriv g j x) =
        ∑ i : Fin n, ∑ j : Fin n,
          partialDeriv g i x * hessMat (vt_V V t) x i j * partialDeriv g j x :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        have hhij : hessMat V (Jn t x) i.castSucc (Fin.castAdd 1 j) = hessMat (vt_V V t) x i j :=
          (vt_hess_Jn hV.smooth t x i j).symm
        rw [hhij]
    have h2 : (∑ i : Fin n,
        partialDeriv g i x * hessMat V (Jn t x) i.castSucc (Fin.natAdd n 0) * (-1)) =
        -eucInner (gradVec (fun y => partialDeriv V (Fin.natAdd n 0) (Jn t y)) x) (gradVec g x) := by
      unfold eucInner gradVec
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [vt_partial_Jn (differentiable_partial hV.smooth (Fin.natAdd n 0)) t i x]
      change partialDeriv g i x * partialDeriv (partialDeriv V (Fin.castAdd 1 i)) (Fin.natAdd n 0) (Jn t x) * -1 = _
      rw [vt_partial_comm hV.smooth (Fin.castAdd 1 i) (Fin.natAdd n 0) (Jn t x)]
      ring
    have h3 : (∑ j : Fin n,
        -1 * hessMat V (Jn t x) (Fin.last n) (Fin.castAdd 1 j) * partialDeriv g j x) =
        -eucInner (gradVec (fun y => partialDeriv V (Fin.natAdd n 0) (Jn t y)) x) (gradVec g x) := by
      unfold eucInner gradVec
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [vt_partial_Jn (differentiable_partial hV.smooth (Fin.natAdd n 0)) t j x]
      change -1 * partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.castAdd 1 j) (Jn t x) * partialDeriv g j x = _
      ring
    have h4 : (-1 : ℝ) * hessMat V (Jn t x) (Fin.last n) (Fin.natAdd n 0) * (-1) =
        partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) (Jn t x) := by
      change (-1 : ℝ) * partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) (Jn t x) * (-1) = _
      ring
    rw [h1, h2, h3, h4]
    ring
  -- Integrability of the three pieces in the quadratic form
  have hi_H1 : Integrable (fun x : Vec n =>
      (∑ i : Fin n, ∑ j : Fin n,
        partialDeriv g i x * hessMat (vt_V V t) x i j * partialDeriv g j x) *
        sliceDensity V p t x) := by
    have hc : Continuous (fun x : Vec n =>
        (∑ i : Fin n, ∑ j : Fin n,
          partialDeriv g i x * hessMat (vt_V V t) x i j * partialDeriv g j x) *
          sliceDensity V p t x) :=
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((vt_contDiff_partial hg i).continuous.mul
          (vt_contDiff_partial (vt_contDiff_partial hVt i) j).continuous).mul
          (vt_contDiff_partial hg j).continuous).mul
        ((Real.continuous_exp.comp hVt.continuous.neg).div_const _)
    have hcs : HasCompactSupport (fun x : Vec n =>
        (∑ i : Fin n, ∑ j : Fin n,
          partialDeriv g i x * hessMat (vt_V V t) x i j * partialDeriv g j x) *
          sliceDensity V p t x) :=
      (vt_hasCompactSupport_sum Finset.univ _ fun i _ =>
        vt_hasCompactSupport_sum Finset.univ _ fun j _ =>
          ((vt_hasCompactSupport_partial hgc i).mul_right).mul_right).mul_right
    exact hc.integrable_of_hasCompactSupport hcs
  have hi_H2 : Integrable (fun x : Vec n =>
      eucInner (gradVec (fun y => partialDeriv V (Fin.natAdd n 0) (Jn t y)) x) (gradVec g x) *
        sliceDensity V p t x) := by
    have hVz_cd := (vt_contDiff_partial hV.smooth (Fin.natAdd n 0)).comp (vt_Jn_contDiff t)
    have hc : Continuous (fun x : Vec n =>
        eucInner (gradVec (fun y => partialDeriv V (Fin.natAdd n 0) (Jn t y)) x) (gradVec g x) *
          sliceDensity V p t x) :=
      (continuous_finsetSum _ fun i _ =>
        (vt_contDiff_partial hVz_cd i).continuous.mul (vt_contDiff_partial hg i).continuous).mul
        ((Real.continuous_exp.comp hVt.continuous.neg).div_const _)
    have hcs : HasCompactSupport (fun x : Vec n =>
        eucInner (gradVec (fun y => partialDeriv V (Fin.natAdd n 0) (Jn t y)) x) (gradVec g x) *
          sliceDensity V p t x) :=
      (vt_hasCompactSupport_sum Finset.univ _ fun i _ =>
        (vt_hasCompactSupport_partial hgc i).mul_left).mul_right
    exact hc.integrable_of_hasCompactSupport hcs
  have hi_H3 : Integrable (fun x : Vec n =>
      partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) (Jn t x) *
        sliceDensity V p t x) := by
    have hv2 := (differentiable_partial (vt_contDiff_partial hV.smooth (Fin.natAdd n 0))
      (Fin.natAdd n 0)).continuous
    have h1 := (sl_int hV hv2 (fun w => by
      obtain ⟨h1, h2⟩ := hess_ll hV (Fin.natAdd n 0) w
      rw [abs_of_nonneg (by linarith [hV.alpha_pos])]
      linarith [sq_nonneg (partialDeriv V (Fin.natAdd n 0) w)])).1 t
    exact (h1.div_const (p t)).congr (ae_of_all _ fun x => by dsimp only; simp only [sliceDensity, Jn]; ring)
  have hquad_nonneg : 0 ≤ (∫ x : Vec n, (∑ i : Fin n, ∑ j : Fin n,
        partialDeriv g i x * hessMat (vt_V V t) x i j * partialDeriv g j x) * sliceDensity V p t x) -
      2 * (∫ x : Vec n, eucInner (gradVec (fun y => partialDeriv V (Fin.natAdd n 0) (Jn t y)) x)
        (gradVec g x) * sliceDensity V p t x) +
      ∫ x : Vec n, partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) (Jn t x) *
        sliceDensity V p t x := by
    have hsum_eq : (∫ x : Vec n, (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          Jn (-1) (gradVec g x) a * hessMat V (Jn t x) a b * Jn (-1) (gradVec g x) b) *
          sliceDensity V p t x) =
        (∫ x : Vec n, (∑ i : Fin n, ∑ j : Fin n,
          partialDeriv g i x * hessMat (vt_V V t) x i j * partialDeriv g j x) * sliceDensity V p t x) -
        2 * (∫ x : Vec n, eucInner (gradVec (fun y => partialDeriv V (Fin.natAdd n 0) (Jn t y)) x)
          (gradVec g x) * sliceDensity V p t x) +
        ∫ x : Vec n, partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) (Jn t x) *
          sliceDensity V p t x := by
      have heq : (fun x : Vec n => (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            Jn (-1) (gradVec g x) a * hessMat V (Jn t x) a b * Jn (-1) (gradVec g x) b) *
            sliceDensity V p t x) =
          fun x => (∑ i : Fin n, ∑ j : Fin n,
            partialDeriv g i x * hessMat (vt_V V t) x i j * partialDeriv g j x) * sliceDensity V p t x +
          (-2) * (eucInner (gradVec (fun y => partialDeriv V (Fin.natAdd n 0) (Jn t y)) x)
            (gradVec g x) * sliceDensity V p t x) +
          partialDeriv (partialDeriv V (Fin.natAdd n 0)) (Fin.natAdd n 0) (Jn t x) *
            sliceDensity V p t x := by
        funext x; rw [hquad_id x]; ring
      rw [heq, integral_add3 hi_H1 (hi_H2.const_mul (-2)) hi_H3, integral_const_mul]
      ring
    rw [← hsum_eq]
    refine integral_nonneg fun x => ?_
    have hlow := hV.hess_lower (Jn t x) (Jn (-1) (gradVec g x))
    rw [quad_one] at hlow
    have hpos_q : 0 ≤ ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        Jn (-1) (gradVec g x) a * hessMat V (Jn t x) a b * Jn (-1) (gradVec g x) b :=
      le_trans (mul_nonneg hV.alpha_pos.le (eucSqNorm_nonneg _)) hlow
    exact mul_nonneg hpos_q (hpos x).le
  rw [hr2, hexp, hboch, hfL]
  linarith

/-! ### Part 3: Smooth cutoff, Liouville for `div(e^{-V_t} ∇h) = 0`, and dense range of `L` -/

def vt_unitBump : ContDiffBump (0 : ℝ) := ⟨1, 4, by norm_num, by norm_num⟩

def vt_radialBump (n : ℕ) (R : ℝ) (x : Vec n) : ℝ :=
  vt_unitBump (eucSqNorm x / R ^ 2)

private theorem vt_contDiff_eucSqNorm {n : ℕ} : ContDiff ℝ ∞ (eucSqNorm (n := n)) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).pow 2

private theorem vt_radialBump_contDiff {n : ℕ} (R : ℝ) : ContDiff ℝ ∞ (vt_radialBump n R) :=
  vt_unitBump.contDiff.comp (vt_contDiff_eucSqNorm.div_const (R ^ 2))

private theorem vt_radialBump_eq_one {n : ℕ} {R : ℝ} (hR : 0 < R) {x : Vec n}
    (hx : eucSqNorm x ≤ R ^ 2) : vt_radialBump n R x = 1 := by
  unfold vt_radialBump
  apply vt_unitBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (eucSqNorm_nonneg x) (sq_nonneg R))]
  exact (div_le_one (sq_pos_of_pos hR)).mpr hx

private theorem vt_radialBump_eq_zero {n : ℕ} {R : ℝ} (hR : 0 < R) {x : Vec n}
    (hx : 4 * R ^ 2 ≤ eucSqNorm x) : vt_radialBump n R x = 0 := by
  unfold vt_radialBump
  apply vt_unitBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (eucSqNorm_nonneg x) (sq_nonneg R))]
  exact (le_div_iff₀ (sq_pos_of_pos hR)).mpr (by dsimp only [vt_unitBump]; linarith)

private theorem vt_radialBump_hasCompactSupport {n : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (vt_radialBump n R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec n) (2 * R)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  have hsq : 4 * R ^ 2 ≤ eucSqNorm x := by
    have hpi : ∃ i : Fin n, 2 * R < |x i| := by
      by_contra hall; push Not at hall
      have : ‖x‖ ≤ 2 * R := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => hall i
      linarith
    rcases hpi with ⟨i, hi⟩
    have h1 : (2 * R) ^ 2 ≤ (x i) ^ 2 := by rw [← sq_abs (x i)]; nlinarith [abs_nonneg (x i)]
    have h2 : (x i) ^ 2 ≤ eucSqNorm x :=
      Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  exact hx (vt_radialBump_eq_zero hR hsq)

private theorem vt_radialBump_partialDeriv {n : ℕ} {R : ℝ} (_hR : 0 < R) (k : Fin n) (x : Vec n) :
    partialDeriv (vt_radialBump n R) k x =
      deriv vt_unitBump (eucSqNorm x / R ^ 2) * (2 * x k / R ^ 2) := by
  have h1 := vt_partial_hasDerivAt ((vt_radialBump_contDiff R).differentiable (by simp) x) k
  have hq : HasDerivAt (fun t : ℝ => eucSqNorm (x + t • stdBasis k) / R ^ 2) (2 * x k / R ^ 2) 0 := by
    have hpoly : (fun t : ℝ => eucSqNorm (x + t • stdBasis k) / R ^ 2) =
        fun t => (eucSqNorm x + 2 * x k * t + t ^ 2) / R ^ 2 := by
      funext t; congr 1
      rw [eucSqNorm_add, eucSqNorm_smul, basis_sq, mul_one]
      have h2 : eucInner x (t • stdBasis k) = x k * t := by
        unfold eucInner stdBasis; simp [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [h2]; ring
    rw [hpoly]
    have ha : HasDerivAt (fun t : ℝ => 2 * x k * t) (2 * x k) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 * x k)
    have hb : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hsum : HasDerivAt (fun t : ℝ => (eucSqNorm x + 2 * x k * t) + t ^ 2) (0 + 2 * x k + 0) 0 :=
      ((hasDerivAt_const (0 : ℝ) (eucSqNorm x)).add ha).add hb
    exact (by simpa using hsum : HasDerivAt (fun t : ℝ => eucSqNorm x + 2 * x k * t + t ^ 2)
      (2 * x k) 0).div_const (R ^ 2)
  have hb' : HasDerivAt (fun r : ℝ => (vt_unitBump : ℝ → ℝ) r)
      (deriv vt_unitBump (eucSqNorm x / R ^ 2)) (eucSqNorm (x + (0 : ℝ) • stdBasis k) / R ^ 2) := by
    have h0 : eucSqNorm (x + (0 : ℝ) • stdBasis k) / R ^ 2 = eucSqNorm x / R ^ 2 := by simp
    rw [h0]
    exact ((vt_unitBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
  exact h1.unique (HasDerivAt.comp (h := fun t : ℝ => eucSqNorm (x + t • stdBasis k) / R ^ 2)
    (h₂ := fun r : ℝ => (vt_unitBump : ℝ → ℝ) r) 0 hb' hq)

private theorem vt_radialBump_grad_bound {n : ℕ} :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : ℝ), 1 ≤ R → ∀ x : Vec n,
      eucSqNorm (gradVec (vt_radialBump n R) x) ≤ B / R ^ 2 := by
  have hcont : Continuous (deriv vt_unitBump) :=
    (vt_unitBump.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  have hsupp : HasCompactSupport (deriv vt_unitBump) := vt_unitBump.hasCompactSupport.deriv
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hsupp
  refine ⟨16 * (max M 1) ^ 2, by positivity, fun R hR x => ?_⟩
  have hR_pos : 0 < R := by linarith
  by_cases hx : 4 * R ^ 2 ≤ eucSqNorm x
  · have hzero : ∀ k : Fin n, partialDeriv (vt_radialBump n R) k x = 0 := fun k => by
      rw [vt_radialBump_partialDeriv hR_pos k x]
      have hd0 : deriv vt_unitBump (eucSqNorm x / R ^ 2) = 0 := by
        have hge4 : (4 : ℝ) ≤ eucSqNorm x / R ^ 2 := (le_div_iff₀ (sq_pos_of_pos hR_pos)).mpr (by linarith)
        have h0_right : ∀ t : ℝ, 4 ≤ t → vt_unitBump t = 0 := fun t ht => by
          apply vt_unitBump.zero_of_le_dist
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
          exact ht
        have h0_gt : ∀ t : ℝ, 4 < t → deriv vt_unitBump t = 0 := fun t ht => by
          have hev : (vt_unitBump : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => 0 := by
            filter_upwards [eventually_gt_nhds ht] with u hu
            exact h0_right u hu.le
          exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).deriv
        have hseq : Tendsto (fun m : ℕ => eucSqNorm x / R ^ 2 + 1 / ((m : ℝ) + 1)) atTop
            (𝓝 (eucSqNorm x / R ^ 2)) := by
          have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add h0
        have ht1 := hcont.continuousAt.tendsto.comp hseq
        have ht2 : Tendsto (fun m : ℕ => deriv vt_unitBump (eucSqNorm x / R ^ 2 + 1 / ((m : ℝ) + 1)))
            atTop (𝓝 0) := by
          refine tendsto_const_nhds.congr fun m => (h0_gt _ ?_).symm
          linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
        exact tendsto_nhds_unique ht1 ht2
      rw [hd0, zero_mul]
    unfold eucSqNorm gradVec
    simp only [hzero, sq, mul_zero, Finset.sum_const_zero]
    positivity
  · push Not at hx
    unfold eucSqNorm gradVec
    have hrew : ∀ k : Fin n, (partialDeriv (vt_radialBump n R) k x) ^ 2 =
        (deriv vt_unitBump (eucSqNorm x / R ^ 2)) ^ 2 * (4 / R ^ 4) * (x k) ^ 2 := fun k => by
      rw [vt_radialBump_partialDeriv hR_pos k x]; ring
    simp_rw [hrew, ← Finset.mul_sum]
    change (deriv vt_unitBump (eucSqNorm x / R ^ 2)) ^ 2 * (4 / R ^ 4) * eucSqNorm x ≤ _
    have hd_le : |deriv vt_unitBump (eucSqNorm x / R ^ 2)| ≤ max M 1 :=
      (hM _).trans (le_max_left M 1)
    have hd2 : (deriv vt_unitBump (eucSqNorm x / R ^ 2)) ^ 2 ≤ (max M 1) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (deriv vt_unitBump (eucSqNorm x / R ^ 2)), le_max_right M 1]) hd_le
    have h1 : (deriv vt_unitBump (eucSqNorm x / R ^ 2)) ^ 2 * (4 / R ^ 4) * eucSqNorm x ≤
        (max M 1) ^ 2 * (4 / R ^ 4) * (4 * R ^ 2) := by
      have h4R : 0 ≤ 4 / R ^ 4 := by positivity
      calc (deriv vt_unitBump (eucSqNorm x / R ^ 2)) ^ 2 * (4 / R ^ 4) * eucSqNorm x
          ≤ (max M 1) ^ 2 * (4 / R ^ 4) * eucSqNorm x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd2 h4R) (eucSqNorm_nonneg x)
        _ ≤ (max M 1) ^ 2 * (4 / R ^ 4) * (4 * R ^ 2) :=
            mul_le_mul_of_nonneg_left hx.le (by positivity)
    refine h1.trans (le_of_eq ?_)
    field_simp [hR_pos.ne']
    ring

private theorem vt_harmonic_const {n : ℕ} {V_t h_sm : Vec n → ℝ}
    (hV : ContDiff ℝ ∞ V_t) (hh : ContDiff ℝ ∞ h_sm)
    (hi : Integrable (fun x : Vec n => (h_sm x) ^ 2 * Real.exp (-V_t x)))
    (hw : ∀ φ : Vec n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x : Vec n, eucInner (gradVec h_sm x) (gradVec φ x) * Real.exp (-V_t x)) = 0) :
    ∀ x : Vec n, h_sm x = h_sm 0 := by
  obtain ⟨B, hB, hgradB⟩ := vt_radialBump_grad_bound (n := n)
  have hI_nonneg : 0 ≤ ∫ x : Vec n, (h_sm x) ^ 2 * Real.exp (-V_t x) :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hgrad_zero : ∀ x₀ : Vec n, eucSqNorm (gradVec h_sm x₀) = 0 := by
    intro x₀
    by_contra hne
    have hpos : 0 < eucSqNorm (gradVec h_sm x₀) * Real.exp (-V_t x₀) :=
      mul_pos (lt_of_le_of_ne (eucSqNorm_nonneg _) (Ne.symm hne)) (Real.exp_pos _)
    have hcont : Continuous (fun x : Vec n => eucSqNorm (gradVec h_sm x) * Real.exp (-V_t x)) :=
      (continuous_eucSqNorm.comp (continuous_pi fun i => (vt_contDiff_partial hh i).continuous)).mul
        (Real.continuous_exp.comp hV.continuous.neg)
    set c : ℝ := eucSqNorm (gradVec h_sm x₀) * Real.exp (-V_t x₀) / 2
    have hc : 0 < c := by positivity
    have hopen : IsOpen {x : Vec n | c < eucSqNorm (gradVec h_sm x) * Real.exp (-V_t x)} :=
      isOpen_lt continuous_const hcont
    have hx₀_mem : x₀ ∈ {x : Vec n | c < eucSqNorm (gradVec h_sm x) * Real.exp (-V_t x)} := by
      show c < _; dsimp [c]; linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen x₀ hx₀_mem
    have hvol_pos : 0 < (volume (Metric.ball x₀ δ)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hδ).ne'
        (MeasureTheory.measure_ball_lt_top).ne
    set I : ℝ := ∫ x : Vec n, (h_sm x) ^ 2 * Real.exp (-V_t x)
    -- Pick R large enough that ball x₀ δ ⊆ {eucSqNorm ≤ R^2} and 4 * B * I / R^2 < c * vol(ball)
    set R : ℝ := max 1 (max (Real.sqrt ((n : ℝ) * (‖x₀‖ + δ) ^ 2) + 1)
      (Real.sqrt (4 * B * I / (c * (volume (Metric.ball x₀ δ)).toReal)) + 1))
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := by linarith
    let χ : Vec n → ℝ := vt_radialBump n R
    have hχ_cd : ContDiff ℝ ∞ χ := vt_radialBump_contDiff R
    have hχ_cs : HasCompactSupport χ := vt_radialBump_hasCompactSupport hR_pos
    let φ : Vec n → ℝ := fun x => h_sm x * χ x ^ 2
    have hφ_cd : ContDiff ℝ ∞ φ := hh.mul (hχ_cd.pow 2)
    have hφ_cs : HasCompactSupport φ := (vt_hasCompactSupport_sq hχ_cs).mul_left
    have hφ0 := hw φ hφ_cd hφ_cs
    have hpoint : ∀ x : Vec n,
        (1 / 2 : ℝ) * (eucSqNorm (gradVec h_sm x) * χ x ^ 2 * Real.exp (-V_t x)) ≤
          eucInner (gradVec h_sm x) (gradVec φ x) * Real.exp (-V_t x) +
          (2 * B / R ^ 2) * ((h_sm x) ^ 2 * Real.exp (-V_t x)) := fun x => by
      have hgrad_φ : ∀ i : Fin n, partialDeriv φ i x =
          partialDeriv h_sm i x * χ x ^ 2 + 2 * h_sm x * χ x * partialDeriv χ i x := fun i => by
        have hhd := hh.differentiable (by simp) x
        have hχd := hχ_cd.differentiable (by simp) x
        have hχ2d : DifferentiableAt ℝ (fun y => χ y ^ 2) x := hχd.pow 2
        have h1 : partialDeriv (fun y => χ y ^ 2) i x = 2 * χ x * partialDeriv χ i x := by
          have heq : (fun y => χ y ^ 2) = fun y => χ y * χ y := funext fun y => sq _
          rw [heq, vt_partial_mul hχd hχd i]; ring
        change partialDeriv (fun y => h_sm y * χ y ^ 2) i x = _
        rw [vt_partial_mul hhd hχ2d i, h1]; ring
      have hinner : eucInner (gradVec h_sm x) (gradVec φ x) =
          eucSqNorm (gradVec h_sm x) * χ x ^ 2 +
          2 * h_sm x * χ x * eucInner (gradVec h_sm x) (gradVec χ x) := by
        unfold eucInner eucSqNorm gradVec
        simp_rw [hgrad_φ, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hcs : (1 / 2 : ℝ) * (eucSqNorm (gradVec h_sm x) * χ x ^ 2) ≤
          eucInner (gradVec h_sm x) (gradVec φ x) +
          2 * (h_sm x) ^ 2 * eucSqNorm (gradVec χ x) := by
        rw [hinner]
        unfold eucSqNorm eucInner gradVec
        simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith [sq_nonneg (partialDeriv h_sm i x * χ x + 2 * h_sm x * partialDeriv χ i x)]
      have hgb : eucSqNorm (gradVec χ x) ≤ B / R ^ 2 := hgradB R hR1 x
      have h2 : (1 / 2 : ℝ) * (eucSqNorm (gradVec h_sm x) * χ x ^ 2) ≤
          eucInner (gradVec h_sm x) (gradVec φ x) + 2 * (h_sm x) ^ 2 * (B / R ^ 2) :=
        hcs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgb (by positivity)))
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-V_t x)).le
      calc (1 / 2 : ℝ) * (eucSqNorm (gradVec h_sm x) * χ x ^ 2 * Real.exp (-V_t x))
          = (1 / 2 : ℝ) * (eucSqNorm (gradVec h_sm x) * χ x ^ 2) * Real.exp (-V_t x) := by ring
        _ ≤ (eucInner (gradVec h_sm x) (gradVec φ x) + 2 * (h_sm x) ^ 2 * (B / R ^ 2)) *
            Real.exp (-V_t x) := h3
        _ = eucInner (gradVec h_sm x) (gradVec φ x) * Real.exp (-V_t x) +
            (2 * B / R ^ 2) * ((h_sm x) ^ 2 * Real.exp (-V_t x)) := by ring
    have hi_L : Integrable (fun x : Vec n => eucSqNorm (gradVec h_sm x) * χ x ^ 2 * Real.exp (-V_t x)) := by
      have hcL : Continuous (fun x : Vec n => eucSqNorm (gradVec h_sm x) * χ x ^ 2 * Real.exp (-V_t x)) :=
        ((continuous_eucSqNorm.comp (continuous_pi fun i => (vt_contDiff_partial hh i).continuous)).mul
          (hχ_cd.continuous.pow 2)).mul (Real.continuous_exp.comp hV.continuous.neg)
      exact hcL.integrable_of_hasCompactSupport (((vt_hasCompactSupport_sq hχ_cs).mul_left).mul_right)
    have hi_R1 : Integrable (fun x : Vec n => eucInner (gradVec h_sm x) (gradVec φ x) * Real.exp (-V_t x)) := by
      have hcR : Continuous (fun x : Vec n => eucInner (gradVec h_sm x) (gradVec φ x) * Real.exp (-V_t x)) :=
        (continuous_finsetSum _ fun i _ =>
          (vt_contDiff_partial hh i).continuous.mul (vt_contDiff_partial hφ_cd i).continuous).mul
          (Real.continuous_exp.comp hV.continuous.neg)
      have hcsR : HasCompactSupport (fun x : Vec n => eucInner (gradVec h_sm x) (gradVec φ x) * Real.exp (-V_t x)) :=
        (vt_hasCompactSupport_sum Finset.univ _ fun i _ =>
          (vt_hasCompactSupport_partial hφ_cs i).mul_left).mul_right
      exact hcR.integrable_of_hasCompactSupport hcsR
    have hi_R : Integrable (fun x : Vec n =>
        eucInner (gradVec h_sm x) (gradVec φ x) * Real.exp (-V_t x) +
        (2 * B / R ^ 2) * ((h_sm x) ^ 2 * Real.exp (-V_t x))) :=
      hi_R1.add (hi.const_mul (2 * B / R ^ 2))
    have hint_le := integral_mono (hi_L.const_mul (1 / 2)) hi_R hpoint
    rw [integral_const_mul, integral_add hi_R1 (hi.const_mul _), hφ0, zero_add,
      integral_const_mul] at hint_le
    have hupper : (∫ x : Vec n, eucSqNorm (gradVec h_sm x) * χ x ^ 2 * Real.exp (-V_t x)) ≤
        4 * B * I / R ^ 2 := by
      change _ ≤ 4 * B * (∫ x : Vec n, (h_sm x) ^ 2 * Real.exp (-V_t x)) / R ^ 2
      have hring : 2 * B / R ^ 2 * (∫ x : Vec n, (h_sm x) ^ 2 * Real.exp (-V_t x)) =
          (1 / 2) * (4 * B * (∫ x : Vec n, (h_sm x) ^ 2 * Real.exp (-V_t x)) / R ^ 2) := by ring
      linarith
    have hball_one : ∀ x ∈ Metric.ball x₀ δ, χ x = 1 := fun x hx => by
      apply vt_radialBump_eq_one hR_pos
      have hnorm : ‖x‖ ≤ ‖x₀‖ + δ := by
        have hd : ‖x - x₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hx
        have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
        linarith
      have hsq_le : eucSqNorm x ≤ (n : ℝ) * (‖x₀‖ + δ) ^ 2 := by
        unfold eucSqNorm
        calc ∑ i : Fin n, (x i) ^ 2 ≤ ∑ _i : Fin n, (‖x₀‖ + δ) ^ 2 :=
              Finset.sum_le_sum fun i _ => by
                rw [← sq_abs (x i)]
                have hi : |x i| ≤ ‖x₀‖ + δ := (norm_le_pi_norm x i).trans hnorm
                exact sq_le_sq' (by linarith [abs_nonneg (x i)]) hi
          _ = (n : ℝ) * (‖x₀‖ + δ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hR_big : Real.sqrt ((n : ℝ) * (‖x₀‖ + δ) ^ 2) ≤ R :=
        le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
      have hsq_R : (n : ℝ) * (‖x₀‖ + δ) ^ 2 ≤ R ^ 2 := by
        calc (n : ℝ) * (‖x₀‖ + δ) ^ 2 = Real.sqrt ((n : ℝ) * (‖x₀‖ + δ) ^ 2) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ ≤ R ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg ((n : ℝ) * (‖x₀‖ + δ) ^ 2)]) hR_big
      exact hsq_le.trans hsq_R
    have hlower : c * (volume (Metric.ball x₀ δ)).toReal ≤
        ∫ x : Vec n, eucSqNorm (gradVec h_sm x) * χ x ^ 2 * Real.exp (-V_t x) := by
      have h1 : (∫ x in Metric.ball x₀ δ, c) = c * (volume (Metric.ball x₀ δ)).toReal := by
        rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      rw [← h1]
      have h2 : (∫ x in Metric.ball x₀ δ, c) ≤
          ∫ x in Metric.ball x₀ δ, eucSqNorm (gradVec h_sm x) * χ x ^ 2 * Real.exp (-V_t x) := by
        refine setIntegral_mono_on (integrableOn_const (by simp [MeasureTheory.measure_ball_lt_top.ne]))
          hi_L.integrableOn measurableSet_ball fun x hx => ?_
        rw [hball_one x hx, one_pow, mul_one]
        exact (hball hx).le
      exact h2.trans (setIntegral_le_integral hi_L (ae_of_all _ fun x =>
        mul_nonneg (mul_nonneg (eucSqNorm_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le))
    have hR_strict : Real.sqrt (4 * B * I / (c * (volume (Metric.ball x₀ δ)).toReal)) < R := by
      have h1 : Real.sqrt (4 * B * I / (c * (volume (Metric.ball x₀ δ)).toReal)) + 1 ≤ R :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hlt : 4 * B * I / (c * (volume (Metric.ball x₀ δ)).toReal) < R ^ 2 := by
      have hnn : 0 ≤ 4 * B * I / (c * (volume (Metric.ball x₀ δ)).toReal) := by positivity
      calc 4 * B * I / (c * (volume (Metric.ball x₀ δ)).toReal)
          = Real.sqrt (4 * B * I / (c * (volume (Metric.ball x₀ δ)).toReal)) ^ 2 :=
            (Real.sq_sqrt hnn).symm
        _ < R ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (4 * B * I / (c * (volume (Metric.ball x₀ δ)).toReal))]) hR_strict
    have hcontra : 4 * B * I / R ^ 2 < c * (volume (Metric.ball x₀ δ)).toReal := by
      rw [div_lt_iff₀ (sq_pos_of_pos hR_pos)]
      rw [div_lt_iff₀ (mul_pos hc hvol_pos)] at hlt
      linarith
    linarith
  have hfderiv0 : ∀ x : Vec n, fderiv ℝ h_sm x = 0 := fun x => by
    ext v
    rw [clm_sum]
    change (∑ i : Fin n, v i * partialDeriv h_sm i x) = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : partialDeriv h_sm i x = 0 := by
      have h0 := hgrad_zero x
      unfold eucSqNorm gradVec at h0
      have hsq : (partialDeriv h_sm i x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1 h0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.1 hsq
    rw [hi, mul_zero]
  intro x
  exact convex_univ.is_const_of_fderivWithin_eq_zero
    (fun y _ => (hh.differentiable (by simp) y).differentiableWithinAt)
    (fun y _ => by rw [fderivWithin_univ, hfderiv0 y]) (mem_univ x) (mem_univ 0)

private theorem vt_volume_ac_slice {n : ℕ} {q : Vec n → ℝ} (hqm : Measurable q) (hq : ∀ x, 0 < q x) :
    (volume : Measure (Vec n)) ≪ lawOfDensity q := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  unfold lawOfDensity at h0
  rw [withDensity_apply _ hs] at h0
  have hae : ∀ᵐ x ∂(volume.restrict s), ENNReal.ofReal (q x) = 0 :=
    (lintegral_eq_zero_iff hqm.ennreal_ofReal).1 h0
  have hne : ∀ x : Vec n, ENNReal.ofReal (q x) ≠ 0 := fun x =>
    (ENNReal.ofReal_pos.2 (hq x)).ne'
  have hall : ∀ᵐ x ∂(volume.restrict s), False := hae.mono fun x hx => hne x hx
  have h1 : (volume.restrict s) univ = 0 := by
    have := ae_iff.1 hall
    simpa using this
  simpa using h1

private theorem vt_dense_range (hVillani : VillaniSectionInputs)
    {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Vec n → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∫ x : Vec n, (vt_L (vt_V V t) g x - vt_f V p t x) ^ 2 * sliceDensity V p t x) ≤ ε ^ 2 := by
  obtain ⟨_, hpt, hpos, hcont_q, hlc⟩ := vt_slice_density_props hV hf hp t
  obtain ⟨hi_f, hi_f2, hmean_f, _⟩ := vt_f_props hV hf hp t
  have hVt : ContDiff ℝ ∞ (vt_V V t) := hV.smooth.comp (vt_Jn_contDiff t)
  set μ : Measure (Vec n) := lawOfDensity (sliceDensity V p t)
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_lawOfDensity hlc.nonneg hlc.integrable hlc.mass
  have hac : (volume : Measure (Vec n)) ≪ μ := vt_volume_ac_slice hcont_q.measurable hpos
  have hac_rev : μ ≪ (volume : Measure (Vec n)) := withDensity_absolutelyContinuous _ _
  -- Build the submodule S₀ of L(C_c^∞) inside Lp ℝ 2 μ
  let S₀ : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := { u | ∃ g : Vec n → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        ∀ᵐ x ∂μ, u x = vt_L (vt_V V t) g x }
      zero_mem' := ⟨fun _ => 0, contDiff_const,
        by simpa only [Pi.zero_def] using (HasCompactSupport.zero : HasCompactSupport (0 : Vec n → ℝ)),
        (Lp.coeFn_zero ℝ 2 μ).mono fun x hx => by
          rw [hx]; simp only [Pi.zero_apply, vt_L_eq_sum]
          exact (Finset.sum_eq_zero fun i _ => by
            have h0 : partialDeriv (fun _ : Vec n => (0 : ℝ)) i = fun _ => 0 :=
              funext fun y => vt_partial_const 0 i y
            rw [h0, vt_partial_const]; ring).symm⟩
      add_mem' := by
        rintro u v ⟨g₁, hg₁, hc₁, hu⟩ ⟨g₂, hg₂, hc₂, hv⟩
        refine ⟨fun x => g₁ x + g₂ x, hg₁.add hg₂, hc₁.add hc₂, ?_⟩
        filter_upwards [Lp.coeFn_add u v, hu, hv] with x hadd hux hvx
        rw [hadd, Pi.add_apply, hux, hvx, vt_L_eq_sum, vt_L_eq_sum, vt_L_eq_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : partialDeriv (fun y => g₁ y + g₂ y) i =
            fun y => partialDeriv g₁ i y + partialDeriv g₂ i y :=
          funext fun y => vt_partial_add (hg₁.differentiable (by simp) y)
            (hg₂.differentiable (by simp) y) i
        rw [h1, vt_partial_add ((vt_contDiff_partial hg₁ i).differentiable (by simp) x)
          ((vt_contDiff_partial hg₂ i).differentiable (by simp) x) i]
        ring
      smul_mem' := by
        rintro c u ⟨g, hg, hc, hu⟩
        refine ⟨fun x => c * g x, contDiff_const.mul hg, hc.mul_left, ?_⟩
        filter_upwards [Lp.coeFn_smul c u, hu] with x hsm hux
        rw [hsm, Pi.smul_apply, smul_eq_mul, hux, vt_L_eq_sum, vt_L_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : partialDeriv (fun y => c * g y) i = fun y => c * partialDeriv g i y :=
          funext fun y => vt_partial_const_mul c (hg.differentiable (by simp) y) i
        rw [h1, vt_partial_const_mul c ((vt_contDiff_partial hg i).differentiable (by simp) x) i]
        ring }
  let S : Submodule ℝ (Lp ℝ 2 μ) := S₀.topologicalClosure
  have hS_closed : IsClosed (S : Set (Lp ℝ 2 μ)) := S₀.isClosed_topologicalClosure
  have hS_comp : CompleteSpace S := hS_closed.completeSpace_coe
  have hfc : Continuous (vt_f V p t) :=
    ((differentiable_partial hV.smooth (Fin.natAdd n 0)).continuous.comp
      (vt_Jn_contDiff t).continuous).sub continuous_const
  have hf_memLp : MemLp (vt_f V p t) 2 μ :=
    (memLp_two_iff_integrable_sq hfc.aestronglyMeasurable).2
      ((law_int hlc.nonneg hlc.integrable (fun x => (vt_f V p t x) ^ 2)).1.2 hi_f2)
  let f_lp : Lp ℝ 2 μ := hf_memLp.toLp (vt_f V p t)
  let p_f : Lp ℝ 2 μ := S.starProjection f_lp
  have hp_f_mem : p_f ∈ S := S.starProjection_apply_mem f_lp
  let h_lp : Lp ℝ 2 μ := f_lp - p_f
  have hh_orth : h_lp ∈ Sᗮ := S.sub_starProjection_mem_orthogonal f_lp
  let h : Vec n → ℝ := fun x => h_lp x
  have hh_aesm_μ : AEStronglyMeasurable h μ := Lp.aestronglyMeasurable h_lp
  have hh_aesm : AEStronglyMeasurable h volume := hh_aesm_μ.mono_ac hac
  have hh_sq_μ : Integrable (fun x => (h x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hh_aesm_μ).1 (Lp.memLp h_lp)
  have hh_sq_vol : Integrable (fun x : Vec n => (h x) ^ 2 * Real.exp (-vt_V V t x)) volume := by
    have h1 := (law_int hlc.nonneg hlc.integrable (fun x => (h x) ^ 2)).1.1 hh_sq_μ
    exact (h1.const_mul (p t)).congr (ae_of_all _ fun x => by
      dsimp only
      simp only [sliceDensity, vt_V, Jn]
      field_simp [hpt.ne'])
  have hh_weak : ∀ g : Vec n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x : Vec n, h x * (-(∑ i : Fin n, partialDeriv (partialDeriv g i) i x) +
        eucInner (gradVec (vt_V V t) x) (gradVec g x)) * Real.exp (-vt_V V t x)) = 0 := by
    intro g hg hgc
    have hL_cd : ContDiff ℝ ∞ (vt_L (vt_V V t) g) := vt_L_contDiff hVt hg
    have hL_cs : HasCompactSupport (vt_L (vt_V V t) g) := vt_L_hasCompactSupport hgc
    have hL_sq_vol : Integrable (fun x : Vec n => (vt_L (vt_V V t) g x) ^ 2 * sliceDensity V p t x) :=
      ((hL_cd.continuous.pow 2).mul hcont_q).integrable_of_hasCompactSupport
        ((vt_hasCompactSupport_sq hL_cs).mul_right)
    have hL_memLp : MemLp (vt_L (vt_V V t) g) 2 μ :=
      (memLp_two_iff_integrable_sq hL_cd.continuous.aestronglyMeasurable).2
        ((law_int hlc.nonneg hlc.integrable (fun x => (vt_L (vt_V V t) g x) ^ 2)).1.2 hL_sq_vol)
    let u_lp : Lp ℝ 2 μ := hL_memLp.toLp (vt_L (vt_V V t) g)
    have hu_S : u_lp ∈ S :=
      Submodule.le_topologicalClosure S₀ ⟨g, hg, hgc, hL_memLp.coeFn_toLp⟩
    have hinner0 : inner ℝ u_lp h_lp = 0 := (Submodule.mem_orthogonal S h_lp).1 hh_orth u_lp hu_S
    rw [L2.inner_def] at hinner0
    have hint_eq : (∫ x, inner ℝ (u_lp x) (h_lp x) ∂μ) =
        ∫ x, h x * vt_L (vt_V V t) g x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hL_memLp.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]
    rw [hint_eq, (law_int hlc.nonneg hlc.integrable (fun x => h x * vt_L (vt_V V t) g x)).2] at hinner0
    have hmul := congrArg (p t * ·) hinner0
    rw [mul_zero, ← integral_const_mul] at hmul
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans hmul
    change h x * vt_L (vt_V V t) g x * Real.exp (-vt_V V t x) =
      p t * (h x * vt_L (vt_V V t) g x * (Real.exp (-vt_V V t x) / p t))
    field_simp [hpt.ne']
  obtain ⟨h_sm, hh_sm_cd, hh_sm_ae, hh_sm_weak⟩ :=
    hVillani.elliptic_reg (vt_V V t) α β (vt_slice_strongPotential hV t) h hh_aesm hh_sq_vol hh_weak
  have hh_sm_sq : Integrable (fun x : Vec n => (h_sm x) ^ 2 * Real.exp (-vt_V V t x)) volume :=
    hh_sq_vol.congr (hh_sm_ae.mono fun x hx => by dsimp only; rw [hx])
  have hh_sm_const : ∀ x : Vec n, h_sm x = h_sm 0 :=
    vt_harmonic_const hVt hh_sm_cd hh_sm_sq hh_sm_weak
  -- Show h_sm 0 = 0 using orthogonality to constants
  let one_lp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  have hone_S0 : ∀ u ∈ S₀, inner ℝ one_lp u = 0 := by
    rintro u ⟨g, hg, hgc, hu⟩
    rw [L2.inner_def]
    have heq : (∫ x, inner ℝ (one_lp x) (u x) ∂μ) = ∫ x, vt_L (vt_V V t) g x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, hu] with x h1 hux
      rw [h1, hux, RCLike.inner_apply, conj_trivial, mul_one]
    rw [heq, (law_int hlc.nonneg hlc.integrable (vt_L (vt_V V t) g)).2]
    have h0 := congrArg (· / p t) (vt_L_mean_zero hVt hg hgc)
    rw [zero_div, ← integral_div] at h0
    exact (integral_congr_ae (ae_of_all _ fun x => by simp only [sliceDensity, vt_V, Jn]; ring)).trans h0
  have hone_S : ∀ u ∈ S, inner ℝ one_lp u = 0 := by
    have hcl : IsClosed {u : Lp ℝ 2 μ | inner ℝ one_lp u = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact fun u hu => closure_minimal (fun v hv => hone_S0 v hv) hcl hu
  have hone_f : inner ℝ one_lp f_lp = 0 := by
    rw [L2.inner_def]
    have heq : (∫ x, inner ℝ (one_lp x) (f_lp x) ∂μ) = ∫ x, vt_f V p t x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, hf_memLp.coeFn_toLp] with x h1 hfx
      rw [h1, hfx, RCLike.inner_apply, conj_trivial, mul_one]
    rw [heq, (law_int hlc.nonneg hlc.integrable (vt_f V p t)).2, hmean_f]
  have hone_h : inner ℝ one_lp h_lp = 0 := by
    change inner ℝ one_lp (f_lp - p_f) = 0
    rw [inner_sub_right, hone_f, hone_S p_f hp_f_mem, sub_self]
  have hh_ae_μ : ∀ᵐ x ∂μ, h_lp x = h_sm 0 := by
    filter_upwards [hac_rev.ae_le hh_sm_ae] with x hx
    exact hx.symm.trans (hh_sm_const x)
  have hh0 : h_sm 0 = 0 := by
    rw [L2.inner_def] at hone_h
    have heq : (∫ x, inner ℝ (one_lp x) (h_lp x) ∂μ) = ∫ _x, h_sm 0 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, hh_ae_μ] with x h1 hx
      rw [h1, hx, RCLike.inner_apply, conj_trivial, mul_one]
    rw [heq, integral_const, probReal_univ, one_smul] at hone_h
    exact hone_h
  have hnorm0 : ‖h_lp‖ = 0 := by
    have hsq : ‖h_lp‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hh_ae_μ] with x hx
      change inner ℝ (h_lp x) (h_lp x) = 0
      rw [hx, hh0, inner_zero_right]
    exact sq_eq_zero_iff.1 hsq
  have hf_in_S : f_lp ∈ closure (S₀ : Set (Lp ℝ 2 μ)) := by
    have heq : f_lp = p_f := sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
    rw [heq]
    exact hp_f_mem
  obtain ⟨u, hu_S0, hdist⟩ := Metric.mem_closure_iff.1 hf_in_S ε hε
  rcases hu_S0 with ⟨g, hg, hgc, hu_eq⟩
  refine ⟨g, hg, hgc, ?_⟩
  have hdist_le : ‖u - f_lp‖ ≤ ε := by
    rw [dist_eq_norm, norm_sub_rev] at hdist
    exact hdist.le
  have hsq_eq : (∫ x : Vec n, (vt_L (vt_V V t) g x - vt_f V p t x) ^ 2 * sliceDensity V p t x) =
      ‖u - f_lp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      ← (law_int hlc.nonneg hlc.integrable (fun x => (vt_L (vt_V V t) g x - vt_f V p t x) ^ 2)).2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u f_lp, hu_eq, hf_memLp.coeFn_toLp] with x hsub hux hfx
    rw [hsub, Pi.sub_apply, hux, hfx, RCLike.inner_apply, conj_trivial, sq]
  rw [hsq_eq]
  exact sq_le_sq' (by linarith [norm_nonneg (u - f_lp)]) hdist_le

/-! ### Part 4: Differentiating `sliceMean` and centered slice integrals, Cauchy--Schwarz, and `velocity_test` -/

def vt_sliceMeanDeriv {n : ℕ} (V : Vec (n + 1) → ℝ) (p : ℝ → ℝ) (t : ℝ) : Vec n :=
  fun i => -(∫ x : Vec n, x i * vt_f V p t x * sliceDensity V p t x)

private theorem vt_coord_moments {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    (t : ℝ) (i : Fin n) :
    Integrable (fun x : Vec n => x i * sliceDensity V p t x) ∧
    Integrable (fun x : Vec n => x i ^ 2 * sliceDensity V p t x) ∧
    Integrable (fun x : Vec n => x i * vt_f V p t x * sliceDensity V p t x) := by
  obtain ⟨_, hpt, hpos, hcont_q, hlc⟩ := vt_slice_density_props hV hf hp t
  obtain ⟨B₀, a, hB₀, ha, hd⟩ := slice_dom hV
  have hβ : 0 < β := lt_of_lt_of_le hV.alpha_pos hV.alpha_le_beta
  have hdom : Integrable (fun x : Vec n => (B₀ / p t) * ((1 + eucSqNorm x) * Real.exp (-a * eucSqNorm x))) := by
    have h1 := ((gaussV n ha).add (gaussV_sq n ha)).const_mul (B₀ / p t)
    exact h1.congr (ae_of_all _ fun x => by dsimp only [Pi.add_apply]; ring)
  have hq_le : ∀ x : Vec n, (1 + β + partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2) *
      sliceDensity V p t x ≤ (B₀ / p t) * Real.exp (-a * eucSqNorm x) := fun x => by
    change (1 + β + partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2) *
      (Real.exp (-V (Jn t x)) / p t) ≤ _
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpt]
    exact hd t x
  have hq_le1 : ∀ x : Vec n, sliceDensity V p t x ≤ (B₀ / p t) * Real.exp (-a * eucSqNorm x) := fun x =>
    le_trans (le_mul_of_one_le_left (hpos x).le
      (by linarith [sq_nonneg (partialDeriv V (Fin.natAdd n 0) (Jn t x))])) (hq_le x)
  have hi1 : Integrable (fun x : Vec n => x i * sliceDensity V p t x) := by
    refine hdom.mono' ((continuous_apply i).mul hcont_q).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos x)]
    have hxi : |x i| ≤ 1 + eucSqNorm x := by
      have hsq : x i ^ 2 ≤ eucSqNorm x :=
        Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i + 1), sq_nonneg (x i - 1)]
    calc |x i| * sliceDensity V p t x
        ≤ (1 + eucSqNorm x) * ((B₀ / p t) * Real.exp (-a * eucSqNorm x)) :=
          mul_le_mul hxi (hq_le1 x) (hpos x).le (by linarith [eucSqNorm_nonneg x])
      _ = (B₀ / p t) * ((1 + eucSqNorm x) * Real.exp (-a * eucSqNorm x)) := by ring
  have hi2 : Integrable (fun x : Vec n => x i ^ 2 * sliceDensity V p t x) := by
    refine hdom.mono' (((continuous_apply i).pow 2).mul hcont_q).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpos x).le)]
    have hsq : x i ^ 2 ≤ 1 + eucSqNorm x := by
      have h1 : x i ^ 2 ≤ eucSqNorm x :=
        Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith
    calc x i ^ 2 * sliceDensity V p t x
        ≤ (1 + eucSqNorm x) * ((B₀ / p t) * Real.exp (-a * eucSqNorm x)) :=
          mul_le_mul hsq (hq_le1 x) (hpos x).le (by linarith [eucSqNorm_nonneg x])
      _ = (B₀ / p t) * ((1 + eucSqNorm x) * Real.exp (-a * eucSqNorm x)) := by ring
  have hi3 : Integrable (fun x : Vec n => x i * vt_f V p t x * sliceDensity V p t x) := by
    have hfc : Continuous (vt_f V p t) :=
      ((differentiable_partial hV.smooth (Fin.natAdd n 0)).continuous.comp
        (vt_Jn_contDiff t).continuous).sub continuous_const
    set c : ℝ := ∫ y : Vec n, partialDeriv V (Fin.natAdd n 0) (Jn t y) * sliceDensity V p t y
    have hdom3 : Integrable (fun x : Vec n =>
        (1 + |c|) * ((B₀ / p t) * ((1 + eucSqNorm x) * Real.exp (-a * eucSqNorm x)))) :=
      hdom.const_mul (1 + |c|)
    refine hdom3.mono' (((continuous_apply i).mul hfc).mul hcont_q).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hpos x)]
    have hxi : |x i| ≤ 1 + eucSqNorm x := by
      have hsq : x i ^ 2 ≤ eucSqNorm x :=
        Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i + 1), sq_nonneg (x i - 1)]
    have hfx : |vt_f V p t x| ≤ (1 + |c|) * (1 + β + partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2) := by
      have hsub : |vt_f V p t x| ≤ |partialDeriv V (Fin.natAdd n 0) (Jn t x)| + |c| :=
        abs_sub _ _
      have hvz : |partialDeriv V (Fin.natAdd n 0) (Jn t x)| ≤
          1 + β + partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2 := by
        generalize partialDeriv V (Fin.natAdd n 0) (Jn t x) = q
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q + 1), sq_nonneg (q - 1), sq_nonneg q]
      have h1le : 1 ≤ 1 + β + partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2 := by
        linarith [sq_nonneg (partialDeriv V (Fin.natAdd n 0) (Jn t x))]
      nlinarith [abs_nonneg c]
    calc |x i| * |vt_f V p t x| * sliceDensity V p t x
        ≤ (1 + eucSqNorm x) * ((1 + |c|) * (1 + β + partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2)) *
            sliceDensity V p t x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hxi hfx (abs_nonneg _) (by linarith [eucSqNorm_nonneg x])) (hpos x).le
      _ = (1 + |c|) * (1 + eucSqNorm x) *
            ((1 + β + partialDeriv V (Fin.natAdd n 0) (Jn t x) ^ 2) * sliceDensity V p t x) := by ring
      _ ≤ (1 + |c|) * (1 + eucSqNorm x) * ((B₀ / p t) * Real.exp (-a * eucSqNorm x)) :=
          mul_le_mul_of_nonneg_left (hq_le x) (mul_nonneg (by positivity) (by linarith [eucSqNorm_nonneg x]))
      _ = (1 + |c|) * ((B₀ / p t) * ((1 + eucSqNorm x) * Real.exp (-a * eucSqNorm x))) := by ring
  exact ⟨hi1, hi2, hi3⟩

private theorem vt_sliceMean_deriv {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)) :
    Continuous (vt_sliceMeanDeriv V p) ∧
    ∀ t i, HasDerivAt (fun s => sliceMean V p s i) (vt_sliceMeanDeriv V p t i) t := by
  obtain ⟨_, hp_pos, -⟩ := marg_data hV hp
  obtain ⟨hp1, hp2⟩ := vt_marg_explicit_derivs hV hp
  set p1 : ℝ → ℝ := sl V (fun w => -partialDeriv V (Fin.natAdd n 0) w)
  have hcp : Continuous p := continuous_iff_continuousAt.2 fun z => (hp1 z).continuousAt
  have hcp1 : Continuous p1 := continuous_iff_continuousAt.2 fun z => (hp2 z).continuousAt
  obtain ⟨B₀, a, hB₀, ha, hd⟩ := slice_dom hV
  have hβ : 0 < β := lt_of_lt_of_le hV.alpha_pos hV.alpha_le_beta
  have hdom : Integrable (fun x : Vec n => B₀ * ((1 + eucSqNorm x) * Real.exp (-a * eucSqNorm x))) :=
    (((gaussV n ha).add (gaussV_sq n ha)).const_mul B₀).congr
      (ae_of_all _ fun x => by dsimp only [Pi.add_apply]; ring)
  have hv1 := (differentiable_partial hV.smooth (Fin.natAdd n 0)).continuous
  have hcoord : ∀ i : Fin n,
      Continuous (fun t => vt_sliceMeanDeriv V p t i) ∧
      ∀ t, HasDerivAt (fun s => sliceMean V p s i) (vt_sliceMeanDeriv V p t i) t := by
    intro i
    let M : ℝ → ℝ := fun s => ∫ x : Vec n, x i * Real.exp (-V (Jn s x))
    let M' : ℝ → ℝ := fun s => ∫ x : Vec n,
      x i * (-partialDeriv V (Fin.natAdd n 0) (Jn s x)) * Real.exp (-V (Jn s x))
    have hc_int : Continuous (fun q : ℝ × Vec n => q.2 i * Real.exp (-V (Jn q.1 q.2))) :=
      ((continuous_apply i).comp continuous_snd).mul
        (Real.continuous_exp.comp (hV.smooth.continuous.comp continuous_Jn).neg)
    have hc_int' : Continuous (fun q : ℝ × Vec n =>
        q.2 i * (-partialDeriv V (Fin.natAdd n 0) (Jn q.1 q.2)) * Real.exp (-V (Jn q.1 q.2))) :=
      (((continuous_apply i).comp continuous_snd).mul (hv1.comp continuous_Jn).neg).mul
        (Real.continuous_exp.comp (hV.smooth.continuous.comp continuous_Jn).neg)
    have hbd1 : ∀ s x, ‖x i * Real.exp (-V (Jn s x))‖ ≤
        B₀ * ((1 + eucSqNorm x) * Real.exp (-a * eucSqNorm x)) := fun s x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hxi : |x i| ≤ 1 + eucSqNorm x := by
        have hsq : x i ^ 2 ≤ eucSqNorm x :=
          Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i + 1), sq_nonneg (x i - 1)]
      have he : Real.exp (-V (Jn s x)) ≤ B₀ * Real.exp (-a * eucSqNorm x) :=
        le_trans (le_mul_of_one_le_left (Real.exp_pos _).le
          (by linarith [sq_nonneg (partialDeriv V (Fin.natAdd n 0) (Jn s x))])) (hd s x)
      calc |x i| * Real.exp (-V (Jn s x))
          ≤ (1 + eucSqNorm x) * (B₀ * Real.exp (-a * eucSqNorm x)) :=
            mul_le_mul hxi he (Real.exp_pos _).le (by linarith [eucSqNorm_nonneg x])
        _ = B₀ * ((1 + eucSqNorm x) * Real.exp (-a * eucSqNorm x)) := by ring
    have hbd2 : ∀ s x, ‖x i * (-partialDeriv V (Fin.natAdd n 0) (Jn s x)) * Real.exp (-V (Jn s x))‖ ≤
        B₀ * ((1 + eucSqNorm x) * Real.exp (-a * eucSqNorm x)) := fun s x => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      have hxi : |x i| ≤ 1 + eucSqNorm x := by
        have hsq : x i ^ 2 ≤ eucSqNorm x :=
          Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i + 1), sq_nonneg (x i - 1)]
      have hvz : |partialDeriv V (Fin.natAdd n 0) (Jn s x)| ≤
          1 + β + partialDeriv V (Fin.natAdd n 0) (Jn s x) ^ 2 := by
        generalize partialDeriv V (Fin.natAdd n 0) (Jn s x) = q
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q + 1), sq_nonneg (q - 1), sq_nonneg q]
      calc |x i| * |partialDeriv V (Fin.natAdd n 0) (Jn s x)| * Real.exp (-V (Jn s x))
          ≤ (1 + eucSqNorm x) * ((1 + β + partialDeriv V (Fin.natAdd n 0) (Jn s x) ^ 2) *
              Real.exp (-V (Jn s x))) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hxi hvz (abs_nonneg _) (by linarith [eucSqNorm_nonneg x])) (Real.exp_pos _).le
        _ ≤ (1 + eucSqNorm x) * (B₀ * Real.exp (-a * eucSqNorm x)) :=
            mul_le_mul_of_nonneg_left (hd s x) (by linarith [eucSqNorm_nonneg x])
        _ = B₀ * ((1 + eucSqNorm x) * Real.exp (-a * eucSqNorm x)) := by ring
    have hi_M : ∀ s, Integrable (fun x : Vec n => x i * Real.exp (-V (Jn s x))) := fun s =>
      hdom.mono' (hc_int.comp (Continuous.prodMk_right s)).aestronglyMeasurable
        (ae_of_all _ fun x => hbd1 s x)
    have hM_deriv : ∀ t, HasDerivAt M (M' t) t := fun t => by
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Vec n)))
        (s := univ) (x₀ := t)
        (F := fun s x => x i * Real.exp (-V (Jn s x)))
        (F' := fun s x => x i * (-partialDeriv V (Fin.natAdd n 0) (Jn s x)) * Real.exp (-V (Jn s x)))
        (bound := fun x => B₀ * ((1 + eucSqNorm x) * Real.exp (-a * eucSqNorm x)))
        univ_mem (Eventually.of_forall fun s => (hi_M s).aestronglyMeasurable) (hi_M t)
        (hc_int'.comp (Continuous.prodMk_right t)).aestronglyMeasurable
        (ae_of_all _ fun x s _ => hbd2 s x) hdom
        (ae_of_all _ fun x s _ => by
          have d0 := (slice_deriv (hV.smooth.differentiable (by simp)) s x).fun_neg.exp
          exact (d0.const_mul (x i)).congr_deriv (by ring))
      exact h.2
    have hcM : Continuous M := continuous_iff_continuousAt.2 fun t => (hM_deriv t).continuousAt
    have hcM' : Continuous M' := MeasureTheory.continuous_of_dominated
      (fun s => (hc_int'.comp (Continuous.prodMk_right s)).aestronglyMeasurable)
      (fun s => ae_of_all _ fun x => hbd2 s x) hdom
      (ae_of_all _ fun x => hc_int'.comp (Continuous.prodMk_left x))
    have hsm_eq : (fun s => sliceMean V p s i) = fun s => M s / p s := by
      funext s
      change (∫ x : Vec n, x i * (Real.exp (-V (Jn s x)) / p s)) = _
      simp_rw [← mul_div_assoc, integral_div]; rfl
    have hderiv_eq : ∀ t, (M' t * p t - M t * p1 t) / p t ^ 2 = vt_sliceMeanDeriv V p t i := by
      intro t
      have hpt := hp_pos t
      have h1 : (M' t * p t - M t * p1 t) / p t ^ 2 = M' t / p t - (M t / p t) * (p1 t / p t) := by
        field_simp [hpt.ne']
      rw [h1]
      obtain ⟨hi_x, _, _⟩ := vt_coord_moments hV hf hp t i
      set c : ℝ := ∫ y : Vec n, partialDeriv V (Fin.natAdd n 0) (Jn t y) * sliceDensity V p t y
      have hp1_div : p1 t / p t = -c := by
        change (∫ x : Vec n, -partialDeriv V (Fin.natAdd n 0) (Jn t x) * Real.exp (-V (Jn t x))) / p t = -c
        rw [← integral_div]
        have heq : (fun x : Vec n => -partialDeriv V (Fin.natAdd n 0) (Jn t x) * Real.exp (-V (Jn t x)) / p t) =
            fun x => -(partialDeriv V (Fin.natAdd n 0) (Jn t x) * sliceDensity V p t x) := by
          funext x; simp only [sliceDensity, Jn]; ring
        rw [heq, integral_neg]
      have hM_div : M t / p t = ∫ x : Vec n, x i * sliceDensity V p t x := by
        change (∫ x : Vec n, x i * Real.exp (-V (Jn t x))) / p t = _
        rw [← integral_div]
        exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; simp only [sliceDensity, Jn]; ring)
      have hM'_div : M' t / p t =
          -(∫ x : Vec n, x i * partialDeriv V (Fin.natAdd n 0) (Jn t x) * sliceDensity V p t x) := by
        change (∫ x : Vec n, x i * (-partialDeriv V (Fin.natAdd n 0) (Jn t x)) *
          Real.exp (-V (Jn t x))) / p t = _
        rw [← integral_div]
        have heq : (fun x : Vec n => x i * (-partialDeriv V (Fin.natAdd n 0) (Jn t x)) *
            Real.exp (-V (Jn t x)) / p t) =
            fun x => -(x i * partialDeriv V (Fin.natAdd n 0) (Jn t x) * sliceDensity V p t x) := by
          funext x; simp only [sliceDensity, Jn]; ring
        rw [heq, integral_neg]
      have hi_xvz : Integrable (fun x : Vec n =>
          x i * partialDeriv V (Fin.natAdd n 0) (Jn t x) * sliceDensity V p t x) := by
        have h := (hdom.div_const (p t)).mono'
          (((continuous_apply i).mul (hv1.comp (vt_Jn_contDiff t).continuous)).mul
            (vt_slice_density_props hV hf hp t).2.2.2.1).aestronglyMeasurable
          (ae_of_all _ fun x => by
            have h2 := hbd2 t x
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)] at h2
            change ‖x i * partialDeriv V (Fin.natAdd n 0) (Jn t x) * sliceDensity V p t x‖ ≤ _
            rw [Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_pos ((vt_slice_density_props hV hf hp t).2.2.1 x)]
            change |x i| * |partialDeriv V (Fin.natAdd n 0) (Jn t x)| *
              (Real.exp (-V (Jn t x)) / p t) ≤ _
            rw [← mul_div_assoc, div_le_div_iff_of_pos_right hpt]
            exact h2)
        exact h
      rw [hp1_div, hM_div, hM'_div]
      change -(∫ x : Vec n, x i * partialDeriv V (Fin.natAdd n 0) (Jn t x) * sliceDensity V p t x) -
          (∫ x : Vec n, x i * sliceDensity V p t x) * -c =
        -(∫ x : Vec n, x i * (partialDeriv V (Fin.natAdd n 0) (Jn t x) - c) * sliceDensity V p t x)
      have hsub : (fun x : Vec n => x i * (partialDeriv V (Fin.natAdd n 0) (Jn t x) - c) *
          sliceDensity V p t x) =
          fun x => x i * partialDeriv V (Fin.natAdd n 0) (Jn t x) * sliceDensity V p t x -
            c * (x i * sliceDensity V p t x) := by
        funext x; ring
      rw [hsub, integral_sub hi_xvz (hi_x.const_mul c), integral_const_mul]
      ring
    refine ⟨?_, fun t => ?_⟩
    · have heq : (fun t => vt_sliceMeanDeriv V p t i) = fun t => (M' t * p t - M t * p1 t) / p t ^ 2 :=
        funext fun t => (hderiv_eq t).symm
      rw [heq]
      exact ((hcM'.mul hcp).sub (hcM.mul hcp1)).div (hcp.pow 2) fun t => pow_ne_zero 2 (hp_pos t).ne'
    · rw [hsm_eq]
      exact ((hM_deriv t).div (hp1 t) (hp_pos t).ne').congr_deriv (hderiv_eq t)
  exact ⟨continuous_pi fun i => (hcoord i).1, fun t i => (hcoord i).2 t⟩

private theorem vt_psi_derivs {n : ℕ} {ψ : ℝ × Vec n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    (∀ t y, deriv (fun s => ψ (s, y)) t = fderiv ℝ ψ (t, y) (1, 0)) ∧
    (∀ t y i, partialDeriv (fun u => ψ (t, u)) i y = fderiv ℝ ψ (t, y) (0, stdBasis i)) ∧
    (∀ t y w, fderiv ℝ ψ (t, y) (1, w) =
      deriv (fun s => ψ (s, y)) t + eucInner w (gradVec (fun u => ψ (t, u)) y)) := by
  have hd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have h1 : ∀ t y, deriv (fun s => ψ (s, y)) t = fderiv ℝ ψ (t, y) (1, 0) := fun t y => by
    have hp : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : Vec n)) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
    exact ((hd (t, y)).hasFDerivAt.comp_hasDerivAt t hp).deriv
  have h2 : ∀ t y i, partialDeriv (fun u => ψ (t, u)) i y = fderiv ℝ ψ (t, y) (0, stdBasis i) :=
    fun t y i => by
      have hp : HasDerivAt (fun s : ℝ => (t, y + s • stdBasis i)) ((0 : ℝ), stdBasis i) 0 :=
        (hasDerivAt_const 0 t).prodMk (by
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (stdBasis i)).const_add y)
      have hfd : HasFDerivAt ψ (fderiv ℝ ψ (t, y)) (t, y + (0 : ℝ) • stdBasis i) := by
        simp only [zero_smul, add_zero]; exact (hd (t, y)).hasFDerivAt
      have hc := hfd.comp_hasDerivAt 0 hp
      have hdu : DifferentiableAt ℝ (fun u => ψ (t, u)) y :=
        (hd (t, y)).comp y (differentiableAt_const t |>.prodMk differentiableAt_id)
      exact (vt_partial_hasDerivAt hdu i).unique hc
  refine ⟨h1, h2, fun t y w => ?_⟩
  have hsplit : ((1 : ℝ), w) = ((1 : ℝ), (0 : Vec n)) + ((0 : ℝ), w) := by ext <;> simp
  rw [hsplit, map_add, ← h1 t y]
  congr 1
  have hw : ((0 : ℝ), w) = ∑ i : Fin n, w i • ((0 : ℝ), stdBasis i) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · funext j
      simp [Prod.snd_sum, stdBasis, Finset.sum_apply, Pi.single_apply]
  rw [hw, map_sum]
  unfold eucInner gradVec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, h2 t y i]

private theorem vt_centered_deriv {n : ℕ} {V : Vec (n + 1) → ℝ} {α β : ℝ}
    (hV : SmoothStrongPotential V α β)
    (hf : IsotropicLogConcave (fun w => Real.exp (-V w)))
    {p : ℝ → ℝ} (hp : p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0))
    {ψ : ℝ × Vec n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {B : ℝ} (hB : ∀ t x, |ψ (t, x)| ≤ B ∧ |deriv (fun s => ψ (s, x)) t| ≤ B ∧
      eucSqNorm (gradVec (fun y => ψ (t, y)) x) ≤ B) :
    ∃ D : ℝ → ℝ, Continuous D ∧ ∀ t,
      HasDerivAt (fun s => ∫ x, ψ (s, x) ∂(lawOfDensity (centeredSliceDensity V p s))) (D t) t ∧
      D t = (∫ x, deriv (fun s => ψ (s, x)) t ∂(lawOfDensity (centeredSliceDensity V p t))) -
        (∫ x : Vec n, ψ (t, x - sliceMean V p t) * vt_f V p t x * sliceDensity V p t x) -
        eucInner (vt_sliceMeanDeriv V p t)
          (fun i => ∫ x : Vec n, partialDeriv (fun y => ψ (t, y)) i (x - sliceMean V p t) *
            sliceDensity V p t x) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0).1
  obtain ⟨e0, hp_pos, -⟩ := marg_data hV hp
  obtain ⟨hp1, hp2⟩ := vt_marg_explicit_derivs hV hp
  set p1 : ℝ → ℝ := sl V (fun w => -partialDeriv V (Fin.natAdd n 0) w)
  have hcp : Continuous p := continuous_iff_continuousAt.2 fun z => (hp1 z).continuousAt
  have hcp1 : Continuous p1 := continuous_iff_continuousAt.2 fun z => (hp2 z).continuousAt
  obtain ⟨hcm', hm_deriv⟩ := vt_sliceMean_deriv hV hf hp
  have hcm : Continuous (sliceMean V p) :=
    continuous_pi fun i => continuous_iff_continuousAt.2 fun t => (hm_deriv t i).continuousAt
  obtain ⟨hψ_dt, hψ_dx, hψ_lin⟩ := vt_psi_derivs hψ
  have hfd_cont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hdt_cont : Continuous (fun q : ℝ × Vec n => deriv (fun s => ψ (s, q.2)) q.1) := by
    have heq : (fun q : ℝ × Vec n => deriv (fun s => ψ (s, q.2)) q.1) =
        fun q => fderiv ℝ ψ q (1, 0) := funext fun q => hψ_dt q.1 q.2
    rw [heq]; exact hfd_cont.clm_apply continuous_const
  have hdx_cont : ∀ i : Fin n, Continuous (fun q : ℝ × Vec n =>
      partialDeriv (fun y => ψ (q.1, y)) i q.2) := fun i => by
    have heq : (fun q : ℝ × Vec n => partialDeriv (fun y => ψ (q.1, y)) i q.2) =
        fun q => fderiv ℝ ψ q (0, stdBasis i) := funext fun q => hψ_dx q.1 q.2 i
    rw [heq]; exact hfd_cont.clm_apply continuous_const
  obtain ⟨B₀, a, hB₀, ha, hd⟩ := slice_dom hV
  have hβ : 0 < β := lt_of_lt_of_le hV.alpha_pos hV.alpha_le_beta
  have hv1 := (differentiable_partial hV.smooth (Fin.natAdd n 0)).continuous
  let F : ℝ → ℝ := fun s => ∫ x : Vec n, ψ (s, x - sliceMean V p s) * Real.exp (-V (Jn s x))
  let G : ℝ → Vec n → ℝ := fun s x =>
    (deriv (fun u => ψ (u, x - sliceMean V p s)) s -
      eucInner (vt_sliceMeanDeriv V p s) (gradVec (fun y => ψ (s, y)) (x - sliceMean V p s)) -
      ψ (s, x - sliceMean V p s) * partialDeriv V (Fin.natAdd n 0) (Jn s x)) *
    Real.exp (-V (Jn s x))
  let F' : ℝ → ℝ := fun s => ∫ x : Vec n, G s x
  have hpair_cont : Continuous (fun q : ℝ × Vec n => (q.1, q.2 - sliceMean V p q.1)) :=
    continuous_fst.prodMk (continuous_snd.sub (hcm.comp continuous_fst))
  have hcF_int : Continuous (fun q : ℝ × Vec n =>
      ψ (q.1, q.2 - sliceMean V p q.1) * Real.exp (-V (Jn q.1 q.2))) :=
    (hψ.continuous.comp hpair_cont).mul
      (Real.continuous_exp.comp (hV.smooth.continuous.comp continuous_Jn).neg)
  have hcG_int : Continuous (fun q : ℝ × Vec n => G q.1 q.2) := by
    have h1 : Continuous (fun q : ℝ × Vec n => deriv (fun u => ψ (u, q.2 - sliceMean V p q.1)) q.1) :=
      hdt_cont.comp hpair_cont
    have h2 : Continuous (fun q : ℝ × Vec n =>
        eucInner (vt_sliceMeanDeriv V p q.1) (gradVec (fun y => ψ (q.1, y)) (q.2 - sliceMean V p q.1))) :=
      continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp hcm').comp continuous_fst).mul ((hdx_cont i).comp hpair_cont)
    have h3 : Continuous (fun q : ℝ × Vec n =>
        ψ (q.1, q.2 - sliceMean V p q.1) * partialDeriv V (Fin.natAdd n 0) (Jn q.1 q.2)) :=
      (hψ.continuous.comp hpair_cont).mul (hv1.comp continuous_Jn)
    exact ((h1.sub h2).sub h3).mul
      (Real.continuous_exp.comp (hV.smooth.continuous.comp continuous_Jn).neg)
  have hiF : ∀ s, Integrable (fun x : Vec n => ψ (s, x - sliceMean V p s) * Real.exp (-V (Jn s x))) :=
    fun s => ((gaussV n ha).const_mul (B * B₀)).mono'
      (hcF_int.comp (Continuous.prodMk_right s)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have he : Real.exp (-V (Jn s x)) ≤ B₀ * Real.exp (-a * eucSqNorm x) :=
          le_trans (le_mul_of_one_le_left (Real.exp_pos _).le
            (by linarith [sq_nonneg (partialDeriv V (Fin.natAdd n 0) (Jn s x))])) (hd s x)
        calc |ψ (s, x - sliceMean V p s)| * Real.exp (-V (Jn s x))
            ≤ B * (B₀ * Real.exp (-a * eucSqNorm x)) :=
              mul_le_mul (hB _ _).1 he (Real.exp_pos _).le hB0
          _ = B * B₀ * Real.exp (-a * eucSqNorm x) := by ring)
  have hloc : ∀ t : ℝ, HasDerivAt F (F' t) t ∧ ContinuousAt F' t := fun t => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_eucSqNorm.comp hcm').continuousOn (s := Icc (t - 1) (t + 1)))
    set Mt : ℝ := Real.sqrt (max M 0)
    have hMt0 : 0 ≤ Mt := Real.sqrt_nonneg _
    set K : ℝ := (2 * B + Mt * Real.sqrt B) * B₀
    have hK_dom : Integrable (fun x : Vec n => K * Real.exp (-a * eucSqNorm x)) :=
      (gaussV n ha).const_mul K
    have hG_bound : ∀ s ∈ Ioo (t - 1) (t + 1), ∀ x : Vec n,
        ‖G s x‖ ≤ K * Real.exp (-a * eucSqNorm x) := fun s hs x => by
      have hs_icc : s ∈ Icc (t - 1) (t + 1) := ⟨hs.1.le, hs.2.le⟩
      have hm_sq : eucSqNorm (vt_sliceMeanDeriv V p s) ≤ Mt ^ 2 := by
        have h1 : eucSqNorm (vt_sliceMeanDeriv V p s) ≤ M := by
          have := hM s hs_icc
          dsimp only [Function.comp_def] at this
          rwa [Real.norm_of_nonneg (eucSqNorm_nonneg _)] at this
        rw [Real.sq_sqrt (le_max_right M 0)]
        exact h1.trans (le_max_left M 0)
      have hinner_bd : |eucInner (vt_sliceMeanDeriv V p s)
          (gradVec (fun y => ψ (s, y)) (x - sliceMean V p s))| ≤ Mt * Real.sqrt B := by
        have hsq := eucInner_sq_le (vt_sliceMeanDeriv V p s)
          (gradVec (fun y => ψ (s, y)) (x - sliceMean V p s))
        have hmul : eucSqNorm (vt_sliceMeanDeriv V p s) *
            eucSqNorm (gradVec (fun y => ψ (s, y)) (x - sliceMean V p s)) ≤
            (Mt * Real.sqrt B) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hB0]
          exact mul_le_mul hm_sq (hB _ _).2.2 (eucSqNorm_nonneg _) (sq_nonneg Mt)
        have hle2 := hsq.trans hmul
        rw [← sq_abs] at hle2
        exact le_of_sq_le_sq hle2 (mul_nonneg hMt0 (Real.sqrt_nonneg B))
      have hvz_bd : |partialDeriv V (Fin.natAdd n 0) (Jn s x)| ≤
          1 + β + partialDeriv V (Fin.natAdd n 0) (Jn s x) ^ 2 := by
        generalize partialDeriv V (Fin.natAdd n 0) (Jn s x) = q
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q + 1), sq_nonneg (q - 1), sq_nonneg q]
      have h1le : 1 ≤ 1 + β + partialDeriv V (Fin.natAdd n 0) (Jn s x) ^ 2 := by
        linarith [sq_nonneg (partialDeriv V (Fin.natAdd n 0) (Jn s x))]
      rw [Real.norm_eq_abs]
      change |(deriv (fun u => ψ (u, x - sliceMean V p s)) s -
        eucInner (vt_sliceMeanDeriv V p s) (gradVec (fun y => ψ (s, y)) (x - sliceMean V p s)) -
        ψ (s, x - sliceMean V p s) * partialDeriv V (Fin.natAdd n 0) (Jn s x)) *
        Real.exp (-V (Jn s x))| ≤ _
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have htri : |deriv (fun u => ψ (u, x - sliceMean V p s)) s -
          eucInner (vt_sliceMeanDeriv V p s) (gradVec (fun y => ψ (s, y)) (x - sliceMean V p s)) -
          ψ (s, x - sliceMean V p s) * partialDeriv V (Fin.natAdd n 0) (Jn s x)| ≤
          (2 * B + Mt * Real.sqrt B) * (1 + β + partialDeriv V (Fin.natAdd n 0) (Jn s x) ^ 2) := by
        have ht1 := abs_sub (deriv (fun u => ψ (u, x - sliceMean V p s)) s -
          eucInner (vt_sliceMeanDeriv V p s) (gradVec (fun y => ψ (s, y)) (x - sliceMean V p s)))
          (ψ (s, x - sliceMean V p s) * partialDeriv V (Fin.natAdd n 0) (Jn s x))
        have ht2 := abs_sub (deriv (fun u => ψ (u, x - sliceMean V p s)) s)
          (eucInner (vt_sliceMeanDeriv V p s) (gradVec (fun y => ψ (s, y)) (x - sliceMean V p s)))
        have h3 : |ψ (s, x - sliceMean V p s) * partialDeriv V (Fin.natAdd n 0) (Jn s x)| ≤
            B * (1 + β + partialDeriv V (Fin.natAdd n 0) (Jn s x) ^ 2) := by
          rw [abs_mul]
          exact mul_le_mul (hB _ _).1 hvz_bd (abs_nonneg _) hB0
        have h4 : B + Mt * Real.sqrt B ≤
            (B + Mt * Real.sqrt B) * (1 + β + partialDeriv V (Fin.natAdd n 0) (Jn s x) ^ 2) :=
          le_mul_of_one_le_right (add_nonneg hB0 (mul_nonneg hMt0 (Real.sqrt_nonneg B))) h1le
        linarith [(hB s (x - sliceMean V p s)).2.1]
      calc _ ≤ (2 * B + Mt * Real.sqrt B) *
            ((1 + β + partialDeriv V (Fin.natAdd n 0) (Jn s x) ^ 2) * Real.exp (-V (Jn s x))) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
        _ ≤ (2 * B + Mt * Real.sqrt B) * (B₀ * Real.exp (-a * eucSqNorm x)) :=
            mul_le_mul_of_nonneg_left (hd s x) (by positivity)
        _ = K * Real.exp (-a * eucSqNorm x) := by simp only [K]; ring
    have hdiff : ∀ s x, HasDerivAt
        (fun u => ψ (u, x - sliceMean V p u) * Real.exp (-V (Jn u x))) (G s x) s := fun s x => by
      have hm_s : HasDerivAt (sliceMean V p) (vt_sliceMeanDeriv V p s) s :=
        hasDerivAt_pi.2 fun i => hm_deriv s i
      have hpair : HasDerivAt (fun u => (u, x - sliceMean V p u))
          ((1 : ℝ), -vt_sliceMeanDeriv V p s) s :=
        (hasDerivAt_id' s).prodMk (((hasDerivAt_const s x).fun_sub hm_s).congr_deriv (by simp))
      have hd1 : HasDerivAt (fun u => ψ (u, x - sliceMean V p u))
          (deriv (fun u => ψ (u, x - sliceMean V p s)) s -
            eucInner (vt_sliceMeanDeriv V p s) (gradVec (fun y => ψ (s, y)) (x - sliceMean V p s))) s := by
        have h0 := ((hψ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s hpair
        refine h0.congr_deriv ?_
        rw [hψ_lin, eucInner_neg_left]
        ring
      have hd2 : HasDerivAt (fun u => Real.exp (-V (Jn u x)))
          (Real.exp (-V (Jn s x)) * -partialDeriv V (Fin.natAdd n 0) (Jn s x)) s :=
        (slice_deriv (hV.smooth.differentiable (by simp)) s x).fun_neg.exp
      exact (hd1.mul hd2).congr_deriv (by simp only [G]; ring)
    have hnhds : Ioo (t - 1) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Vec n)))
      (s := Ioo (t - 1) (t + 1)) (x₀ := t)
      (F := fun s x => ψ (s, x - sliceMean V p s) * Real.exp (-V (Jn s x)))
      (F' := G) (bound := fun x => K * Real.exp (-a * eucSqNorm x))
      hnhds (Eventually.of_forall fun s => (hiF s).aestronglyMeasurable) (hiF t)
      (hcG_int.comp (Continuous.prodMk_right t)).aestronglyMeasurable
      (ae_of_all _ fun x s hs => hG_bound s hs x) hK_dom
      (ae_of_all _ fun x s _ => hdiff s x)
    have hC : ContinuousAt F' t := MeasureTheory.continuousAt_of_dominated
      (Eventually.of_forall fun s => (hcG_int.comp (Continuous.prodMk_right s)).aestronglyMeasurable)
      (Filter.eventually_of_mem hnhds fun s hs => ae_of_all _ fun x => hG_bound s hs x)
      hK_dom (ae_of_all _ fun x => (hcG_int.comp (Continuous.prodMk_left x)).continuousAt)
    exact ⟨hD.2, hC⟩
  have hcF : Continuous F := continuous_iff_continuousAt.2 fun t => (hloc t).1.continuousAt
  have hcF' : Continuous F' := continuous_iff_continuousAt.2 fun t => (hloc t).2
  let D : ℝ → ℝ := fun t => (F' t * p t - F t * p1 t) / p t ^ 2
  have hcD : Continuous D :=
    ((hcF'.mul hcp).sub (hcF.mul hcp1)).div (hcp.pow 2) fun t => pow_ne_zero 2 (hp_pos t).ne'
  refine ⟨D, hcD, fun t => ?_⟩
  have hI_eq : (fun s => ∫ x, ψ (s, x) ∂(lawOfDensity (centeredSliceDensity V p s))) =
      fun s => F s / p s := by
    funext s
    obtain ⟨_, hps, _, _, hlc_s⟩ := vt_slice_density_props hV hf hp s
    have hc0 : ∀ x, 0 ≤ centeredSliceDensity V p s x := fun x => hlc_s.nonneg _
    have hci : Integrable (centeredSliceDensity V p s) := hlc_s.integrable.comp_add_right _
    rw [(law_int hc0 hci (fun x => ψ (s, x))).2]
    have hshift := integral_add_right_eq_self (μ := (volume : Measure (Vec n)))
      (fun x => ψ (s, x - sliceMean V p s) * sliceDensity V p s x) (sliceMean V p s)
    have hsh2 : (∫ x : Vec n, ψ (s, x) * centeredSliceDensity V p s x) =
        ∫ x : Vec n, ψ (s, x - sliceMean V p s) * sliceDensity V p s x := by
      rw [← hshift]
      exact integral_congr_ae (ae_of_all _ fun x => by
        dsimp only; unfold centeredSliceDensity; rw [add_sub_cancel_right])
    rw [hsh2]
    change _ = (∫ x : Vec n, ψ (s, x - sliceMean V p s) * Real.exp (-V (Jn s x))) / p s
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; simp only [sliceDensity, Jn]; ring)
  refine ⟨by rw [hI_eq]; exact (hloc t).1.div (hp1 t) (hp_pos t).ne', ?_⟩
  -- Simplify D t
  obtain ⟨_, hpt, hpos, hcont_q, hlc_t⟩ := vt_slice_density_props hV hf hp t
  obtain ⟨hi_f, _, _, _⟩ := vt_f_props hV hf hp t
  have hDt1 : D t = F' t / p t - (F t / p t) * (p1 t / p t) := by
    simp only [D]; field_simp [hpt.ne']
  rw [hDt1]
  set c : ℝ := ∫ y : Vec n, partialDeriv V (Fin.natAdd n 0) (Jn t y) * sliceDensity V p t y
  have hp1_div : p1 t / p t = -c := by
    change (∫ x : Vec n, -partialDeriv V (Fin.natAdd n 0) (Jn t x) * Real.exp (-V (Jn t x))) / p t = -c
    rw [← integral_div]
    have heq : (fun x : Vec n => -partialDeriv V (Fin.natAdd n 0) (Jn t x) * Real.exp (-V (Jn t x)) / p t) =
        fun x => -(partialDeriv V (Fin.natAdd n 0) (Jn t x) * sliceDensity V p t x) := by
      funext x; simp only [sliceDensity, Jn]; ring
    rw [heq, integral_neg]
  have hF_div : F t / p t = ∫ x : Vec n, ψ (t, x - sliceMean V p t) * sliceDensity V p t x := by
    change (∫ x : Vec n, ψ (t, x - sliceMean V p t) * Real.exp (-V (Jn t x))) / p t = _
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; simp only [sliceDensity, Jn]; ring)
  have hi_dt : Integrable (fun x : Vec n =>
      deriv (fun u => ψ (u, x - sliceMean V p t)) t * sliceDensity V p t x) :=
    hlc_t.integrable.bdd_mul (c := B)
      (hdt_cont.comp (hpair_cont.comp (Continuous.prodMk_right t))).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hB _ _).2.1)
  have hi_dxi : ∀ i : Fin n, Integrable (fun x : Vec n =>
      partialDeriv (fun y => ψ (t, y)) i (x - sliceMean V p t) * sliceDensity V p t x) := fun i =>
    hlc_t.integrable.bdd_mul (c := Real.sqrt B)
      ((hdx_cont i).comp (hpair_cont.comp (Continuous.prodMk_right t))).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        have hsq : partialDeriv (fun y => ψ (t, y)) i (x - sliceMean V p t) ^ 2 ≤ B :=
          le_trans (Finset.single_le_sum (f := fun j => partialDeriv (fun y => ψ (t, y)) j
            (x - sliceMean V p t) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (hB _ _).2.2
        rw [← sq_abs] at hsq
        exact Real.le_sqrt_of_sq_le hsq)
  have hi_in : Integrable (fun x : Vec n =>
      eucInner (vt_sliceMeanDeriv V p t) (gradVec (fun y => ψ (t, y)) (x - sliceMean V p t)) *
        sliceDensity V p t x) := by
    have heq : (fun x : Vec n => eucInner (vt_sliceMeanDeriv V p t)
          (gradVec (fun y => ψ (t, y)) (x - sliceMean V p t)) * sliceDensity V p t x) =
        fun x => ∑ i : Fin n, vt_sliceMeanDeriv V p t i *
          (partialDeriv (fun y => ψ (t, y)) i (x - sliceMean V p t) * sliceDensity V p t x) := by
      funext x; unfold eucInner gradVec; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [heq]
    exact integrable_finsetSum _ fun i _ => (hi_dxi i).const_mul _
  have hi_pvz : Integrable (fun x : Vec n =>
      ψ (t, x - sliceMean V p t) * partialDeriv V (Fin.natAdd n 0) (Jn t x) *
        sliceDensity V p t x) := by
    have hvz_int : Integrable (fun x : Vec n =>
        |partialDeriv V (Fin.natAdd n 0) (Jn t x)| * sliceDensity V p t x) := by
      have h1 := (sl_int hV hv1.abs (fun w => by
        rw [abs_abs]; generalize partialDeriv V (Fin.natAdd n 0) w = q
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q + 1), sq_nonneg (q - 1), sq_nonneg q])).1 t
      exact (h1.div_const (p t)).congr (ae_of_all _ fun x => by dsimp only; simp only [sliceDensity, Jn]; ring)
    refine (hvz_int.const_mul B).mono'
      (((hψ.continuous.comp (hpair_cont.comp (Continuous.prodMk_right t))).mul
        (hv1.comp (vt_Jn_contDiff t).continuous)).mul hcont_q).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hpos x), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hB _ _).1 (abs_nonneg _)) (hpos x).le)
  have hi_p : Integrable (fun x : Vec n => ψ (t, x - sliceMean V p t) * sliceDensity V p t x) :=
    hlc_t.integrable.bdd_mul (c := B)
      (hψ.continuous.comp (hpair_cont.comp (Continuous.prodMk_right t))).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hB _ _).1)
  have hF'_div : F' t / p t =
      (∫ x : Vec n, deriv (fun u => ψ (u, x - sliceMean V p t)) t * sliceDensity V p t x) -
      eucInner (vt_sliceMeanDeriv V p t)
        (fun i => ∫ x : Vec n, partialDeriv (fun y => ψ (t, y)) i (x - sliceMean V p t) *
          sliceDensity V p t x) -
      ∫ x : Vec n, ψ (t, x - sliceMean V p t) * partialDeriv V (Fin.natAdd n 0) (Jn t x) *
        sliceDensity V p t x := by
    change (∫ x : Vec n, G t x) / p t = _
    rw [← integral_div]
    have heq : (fun x : Vec n => G t x / p t) = fun x =>
        deriv (fun u => ψ (u, x - sliceMean V p t)) t * sliceDensity V p t x +
        (-1) * (eucInner (vt_sliceMeanDeriv V p t)
          (gradVec (fun y => ψ (t, y)) (x - sliceMean V p t)) * sliceDensity V p t x) +
        (-1) * (ψ (t, x - sliceMean V p t) * partialDeriv V (Fin.natAdd n 0) (Jn t x) *
          sliceDensity V p t x) := by
      funext x; simp only [G, sliceDensity, Jn]; ring
    rw [heq, integral_add3 hi_dt (hi_in.const_mul (-1)) (hi_pvz.const_mul (-1)),
      integral_const_mul, integral_const_mul]
    have hin_eq : (∫ x : Vec n, eucInner (vt_sliceMeanDeriv V p t)
          (gradVec (fun y => ψ (t, y)) (x - sliceMean V p t)) * sliceDensity V p t x) =
        eucInner (vt_sliceMeanDeriv V p t)
          (fun i => ∫ x : Vec n, partialDeriv (fun y => ψ (t, y)) i (x - sliceMean V p t) *
            sliceDensity V p t x) := by
      have e1 : (fun x : Vec n => eucInner (vt_sliceMeanDeriv V p t)
            (gradVec (fun y => ψ (t, y)) (x - sliceMean V p t)) * sliceDensity V p t x) =
          fun x => ∑ i : Fin n, vt_sliceMeanDeriv V p t i *
            (partialDeriv (fun y => ψ (t, y)) i (x - sliceMean V p t) * sliceDensity V p t x) := by
        funext x; unfold eucInner gradVec; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [e1, integral_finsetSum _ fun i _ => (hi_dxi i).const_mul _]
      unfold eucInner
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    rw [hin_eq]; ring
  have hdt_shift : (∫ x, deriv (fun s => ψ (s, x)) t ∂(lawOfDensity (centeredSliceDensity V p t))) =
      ∫ x : Vec n, deriv (fun u => ψ (u, x - sliceMean V p t)) t * sliceDensity V p t x := by
    have hc0 : ∀ x, 0 ≤ centeredSliceDensity V p t x := fun x => hlc_t.nonneg _
    have hci : Integrable (centeredSliceDensity V p t) := hlc_t.integrable.comp_add_right _
    rw [(law_int hc0 hci (fun x => deriv (fun s => ψ (s, x)) t)).2]
    have hshift := integral_add_right_eq_self (μ := (volume : Measure (Vec n)))
      (fun x => deriv (fun u => ψ (u, x - sliceMean V p t)) t * sliceDensity V p t x) (sliceMean V p t)
    rw [← hshift]
    exact integral_congr_ae (ae_of_all _ fun x => by
      dsimp only; unfold centeredSliceDensity; rw [add_sub_cancel_right])
  have hpf_eq : (∫ x : Vec n, ψ (t, x - sliceMean V p t) * vt_f V p t x * sliceDensity V p t x) =
      (∫ x : Vec n, ψ (t, x - sliceMean V p t) * partialDeriv V (Fin.natAdd n 0) (Jn t x) *
        sliceDensity V p t x) -
      c * ∫ x : Vec n, ψ (t, x - sliceMean V p t) * sliceDensity V p t x := by
    have heq : (fun x : Vec n => ψ (t, x - sliceMean V p t) * vt_f V p t x * sliceDensity V p t x) =
        fun x => ψ (t, x - sliceMean V p t) * partialDeriv V (Fin.natAdd n 0) (Jn t x) *
          sliceDensity V p t x -
          c * (ψ (t, x - sliceMean V p t) * sliceDensity V p t x) := by
      funext x; simp only [vt_f, c]; ring
    rw [heq, integral_sub hi_pvz (hi_p.const_mul c), integral_const_mul]
  rw [hF'_div, hF_div, hp1_div, hdt_shift, hpf_eq]
  ring

private theorem vt_quad_disc {a b c : ℝ} (ha : 0 ≤ a) (_hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 ≤ s ^ 2 * a + 2 * s * b + c) :
    |b| ≤ Real.sqrt a * Real.sqrt c := by
  rw [← Real.sqrt_mul ha]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by
      by_contra hb
      have h1 := h (-(c + 1) / (2 * b))
      have h2 : (-(c + 1) / (2 * b)) ^ 2 * 0 + 2 * (-(c + 1) / (2 * b)) * b + c = -1 := by
        field_simp [hb]; ring
      linarith
    rw [hb0]; simp
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 := h (-b / a)
    have h2 : (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = (a * c - b ^ 2) / a := by
      field_simp [ha_pos.ne']; ring
    rw [h2, div_nonneg_iff] at h1
    rcases h1 with ⟨h3, _⟩ | ⟨_, h4⟩ <;> linarith

private theorem vt_cauchy_schwarz_real {n : ℕ} {u v q : Vec n → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hu : Integrable (fun x => u x ^ 2 * q x)) (hv : Integrable (fun x => v x ^ 2 * q x))
    (huv : Integrable (fun x => u x * v x * q x)) :
    |∫ x, u x * v x * q x| ≤
      Real.sqrt (∫ x, u x ^ 2 * q x) * Real.sqrt (∫ x, v x ^ 2 * q x) := by
  refine vt_quad_disc (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hq x))
    (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hq x)) fun s => ?_
  have h1 : 0 ≤ ∫ x, (s * u x + v x) ^ 2 * q x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hq x)
  have heq : (fun x => (s * u x + v x) ^ 2 * q x) =
      fun x => s ^ 2 * (u x ^ 2 * q x) + (2 * s) * (u x * v x * q x) + v x ^ 2 * q x := by
    funext x; ring
  rw [heq, integral_add3 (hu.const_mul (s ^ 2)) (huv.const_mul (2 * s)) hv,
    integral_const_mul, integral_const_mul] at h1
  linarith

private theorem vt_cauchy_schwarz_vec {n : ℕ} {U V : Vec n → Vec n} {q : Vec n → ℝ}
    (hq : ∀ x, 0 ≤ q x)
    (hU : Integrable (fun x => eucSqNorm (U x) * q x))
    (hV : Integrable (fun x => eucSqNorm (V x) * q x))
    (hUV : Integrable (fun x => eucInner (U x) (V x) * q x)) :
    |∫ x, eucInner (U x) (V x) * q x| ≤
      Real.sqrt (∫ x, eucSqNorm (U x) * q x) * Real.sqrt (∫ x, eucSqNorm (V x) * q x) := by
  refine vt_quad_disc (integral_nonneg fun x => mul_nonneg (eucSqNorm_nonneg _) (hq x))
    (integral_nonneg fun x => mul_nonneg (eucSqNorm_nonneg _) (hq x)) fun s => ?_
  have h1 : 0 ≤ ∫ x, eucSqNorm (s • U x + V x) * q x :=
    integral_nonneg fun x => mul_nonneg (eucSqNorm_nonneg _) (hq x)
  have heq : (fun x => eucSqNorm (s • U x + V x) * q x) =
      fun x => s ^ 2 * (eucSqNorm (U x) * q x) + (2 * s) * (eucInner (U x) (V x) * q x) +
        eucSqNorm (V x) * q x := by
    funext x
    rw [eucSqNorm_add, eucSqNorm_smul, eucInner_smul_left]
    ring
  rw [heq, integral_add3 (hU.const_mul (s ^ 2)) (hUV.const_mul (2 * s)) hV,
    integral_const_mul, integral_const_mul] at h1
  linarith

private theorem vt_partial_translate {n : ℕ} {g : Vec n → ℝ} (hg : Differentiable ℝ g)
    (m : Vec n) (i : Fin n) (x : Vec n) :
    partialDeriv (fun y => g (y - m)) i x = partialDeriv g i (x - m) := by
  have hd : DifferentiableAt ℝ (fun y => g (y - m)) x :=
    (hg (x - m)).comp x (differentiableAt_id.sub (differentiableAt_const m))
  have h1 := vt_partial_hasDerivAt hd i
  have heq : (fun s : ℝ => g (x + s • stdBasis i - m)) = fun s => g (x - m + s • stdBasis i) :=
    funext fun s => congrArg g (by abel)
  rw [heq] at h1
  exact h1.unique (vt_partial_hasDerivAt (hg (x - m)) i)

/-- Analytic core of Lemma 4.1: the velocity bound against one test function `ψ`. It holds the
integrated Bochner identity (4.5), the dense range of `L` and the Poincaré inequality. -/
private theorem velocity_test
    (hSZ : SongZhangThm61)
    (hVillani : VillaniSectionInputs) :
    ∃ (d₀ C : ℝ), 0 < d₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (_ : 1 ≤ n) (V : Vec (n + 1) → ℝ) (α β : ℝ),
        SmoothStrongPotential V α β →
        IsotropicLogConcave (fun w => Real.exp (-V w)) →
        ∀ p : ℝ → ℝ, p = marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0) →
        scalarDeficit p ≤ d₀ →
        ∀ ψ : ℝ × Vec n → ℝ, ContDiff ℝ ∞ ψ →
          (∃ B : ℝ, ∀ t x, |ψ (t, x)| ≤ B ∧ |deriv (fun s => ψ (s, x)) t| ≤ B ∧
            eucSqNorm (gradVec (fun y => ψ (t, y)) x) ≤ B) →
          ∃ D : ℝ → ℝ, Continuous D ∧ ∀ t,
            HasDerivAt (fun s => ∫ x, ψ (s, x) ∂(lawOfDensity (centeredSliceDensity V p s)))
              (D t) t ∧
            D t ≤ (∫ x, deriv (fun s => ψ (s, x)) t
                ∂(lawOfDensity (centeredSliceDensity V p t))) +
              C * ((1 + Real.log (densitySup p / p t)) *
                Real.sqrt (deriv (deriv (fun z => Real.log (densitySup p / p z))) t)) *
              Real.sqrt (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x)
                ∂(lawOfDensity (centeredSliceDensity V p t))) := by
  obtain ⟨C_P, hC_P, hPoinc⟩ := whitened_poincare_of_song_zhang hSZ
  obtain ⟨d₀, C_m, hd₀, hC_m, hCond⟩ := conditional_moment_bound
  refine ⟨d₀, Real.sqrt C_P * C_m, hd₀, by positivity, ?_⟩
  intro n hn V α β hV hf p hp hdp ψ hψ ⟨B, hB⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0).1
  obtain ⟨D, hDc, hDt⟩ := vt_centered_deriv hV hf hp hψ hB
  refine ⟨D, hDc, fun t => ⟨(hDt t).1, ?_⟩⟩
  rw [(hDt t).2]
  -- Shift the gradient L² integral from centeredSliceDensity to sliceDensity
  obtain ⟨_, hpt, hpos, hcont_q, hlc⟩ := vt_slice_density_props hV hf hp t
  obtain ⟨hi_f, hi_f2, _, _⟩ := vt_f_props hV hf hp t
  obtain ⟨hH0, hH, -⟩ :=
    scalar_deficit_identity (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  rw [← hp] at hH0 hH
  have hr0 : 0 ≤ Real.log (densitySup p / p t) :=
    Real.log_nonneg (by rw [le_div_iff₀ hpt, one_mul]; exact hH t)
  set r_t : ℝ := Real.log (densitySup p / p t)
  set r2_t : ℝ := deriv (deriv (fun z => Real.log (densitySup p / p z))) t
  let b : Vec n → ℝ := fun x => ψ (t, x - sliceMean V p t)
  have hb_cd : ContDiff ℝ ∞ b :=
    hψ.comp (contDiff_const.prodMk (contDiff_id.sub contDiff_const))
  have hb_grad : ∀ x i, partialDeriv b i x =
      partialDeriv (fun y => ψ (t, y)) i (x - sliceMean V p t) := fun x i =>
    vt_partial_translate ((hψ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      (sliceMean V p t) i x
  have hgrad_shift : (∫ x, eucSqNorm (gradVec (fun y => ψ (t, y)) x)
        ∂(lawOfDensity (centeredSliceDensity V p t))) =
      ∫ x : Vec n, eucSqNorm (gradVec b x) * sliceDensity V p t x := by
    have hc0 : ∀ x, 0 ≤ centeredSliceDensity V p t x := fun x => hlc.nonneg _
    have hci : Integrable (centeredSliceDensity V p t) := hlc.integrable.comp_add_right _
    rw [(law_int hc0 hci (fun x => eucSqNorm (gradVec (fun y => ψ (t, y)) x))).2]
    have hshift := integral_add_right_eq_self (μ := (volume : Measure (Vec n)))
      (fun x => eucSqNorm (gradVec b x) * sliceDensity V p t x) (sliceMean V p t)
    rw [← hshift]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; unfold centeredSliceDensity
    congr 1
    unfold eucSqNorm gradVec
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb_grad, add_sub_cancel_right]
  rw [hgrad_shift]
  -- Reduce to bounding the velocity drift term A
  set A : ℝ := -(∫ x : Vec n, b x * vt_f V p t x * sliceDensity V p t x) -
    eucInner (vt_sliceMeanDeriv V p t)
      (fun i => ∫ x : Vec n, partialDeriv b i x * sliceDensity V p t x)
  have hgoal_eq : (∫ x, deriv (fun s => ψ (s, x)) t ∂(lawOfDensity (centeredSliceDensity V p t))) -
      (∫ x : Vec n, ψ (t, x - sliceMean V p t) * vt_f V p t x * sliceDensity V p t x) -
      eucInner (vt_sliceMeanDeriv V p t)
        (fun i => ∫ x : Vec n, partialDeriv (fun y => ψ (t, y)) i (x - sliceMean V p t) *
          sliceDensity V p t x) =
      (∫ x, deriv (fun s => ψ (s, x)) t ∂(lawOfDensity (centeredSliceDensity V p t))) + A := by
    have heq_in : (fun i => ∫ x : Vec n, partialDeriv (fun y => ψ (t, y)) i (x - sliceMean V p t) *
          sliceDensity V p t x) =
        fun i => ∫ x : Vec n, partialDeriv b i x * sliceDensity V p t x := by
      funext i
      exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hb_grad])
    rw [heq_in]; simp only [A, b]; ring
  rw [hgoal_eq]
  refine add_le_add le_rfl ?_
  -- First note r2_t ≥ 0 from dense range + Bochner
  have hr2_nonneg : 0 ≤ r2_t := by
    by_contra hlt; push Not at hlt
    set ε₀ : ℝ := Real.sqrt (-r2_t / 2)
    have hε₀ : 0 < ε₀ := Real.sqrt_pos.2 (by linarith)
    obtain ⟨g, hg, hgc, hLg⟩ := vt_dense_range hVillani hV hf hp t hε₀
    have hboch := vt_bochner_ineq hV hf hp t hg hgc
    have hnn : 0 ≤ ∫ x : Vec n, (∑ j : Fin n, ∑ i : Fin n,
        (partialDeriv (partialDeriv g j) i x) ^ 2) * sliceDensity V p t x :=
      integral_nonneg fun x => mul_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (hpos x).le
    have hεsq : ε₀ ^ 2 = -r2_t / 2 := Real.sq_sqrt (by linarith)
    linarith
  -- Conditional covariance bound for whitened Poincaré
  have hcov : ∀ u : Vec n, eucSqNorm u = 1 →
      (∫ x : Vec n, (eucInner u x - ∫ y : Vec n, eucInner u y * sliceDensity V p t y) ^ 2 *
        sliceDensity V p t x) ≤ (C_m * (1 + r_t)) ^ 2 := by
    intro u hu
    have h1 := (hCond n hn V α β hV hf (by rwa [← hp]) t).2 u hu
    have hlin : (∫ y : Vec n, eucInner u y * sliceDensity V p t y) = eucInner u (sliceMean V p t) := by
      have heq : (fun y : Vec n => eucInner u y * sliceDensity V p t y) =
          fun y => ∑ i : Fin n, u i * (y i * sliceDensity V p t y) := by
        funext y; unfold eucInner; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [heq, integral_finsetSum _ fun i _ => (vt_coord_moments hV hf hp t i).1.const_mul _]
      unfold eucInner sliceMean
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    rw [hlin]
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_))) (by simpa only [← hp, r_t] using h1)
    dsimp only; congr 2
    unfold eucInner; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  -- Integrability helpers for b and coordinates
  have hi_b2 : Integrable (fun x : Vec n => b x ^ 2 * sliceDensity V p t x) :=
    hlc.integrable.bdd_mul (c := B ^ 2) (hb_cd.continuous.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (b x)]) (hB _ _).1)
  have hi_gb2 : Integrable (fun x : Vec n => eucSqNorm (gradVec b x) * sliceDensity V p t x) :=
    hlc.integrable.bdd_mul (c := B)
      (continuous_eucSqNorm.comp (continuous_pi fun i => (vt_contDiff_partial hb_cd i).continuous)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
        have heq : eucSqNorm (gradVec b x) =
            eucSqNorm (gradVec (fun y => ψ (t, y)) (x - sliceMean V p t)) := by
          unfold eucSqNorm gradVec; exact Finset.sum_congr rfl fun i _ => by rw [hb_grad]
        rw [heq]; exact (hB _ _).2.2)
  have hi_gbi : ∀ i : Fin n, Integrable (fun x : Vec n => partialDeriv b i x * sliceDensity V p t x) :=
    fun i => hlc.integrable.bdd_mul (c := Real.sqrt B)
      (vt_contDiff_partial hb_cd i).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, hb_grad]
        have hsq : partialDeriv (fun y => ψ (t, y)) i (x - sliceMean V p t) ^ 2 ≤ B :=
          le_trans (Finset.single_le_sum (f := fun j => partialDeriv (fun y => ψ (t, y)) j
            (x - sliceMean V p t) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (hB _ _).2.2
        rw [← sq_abs] at hsq
        exact Real.le_sqrt_of_sq_le hsq)
  have hi_bf : Integrable (fun x : Vec n => b x * vt_f V p t x * sliceDensity V p t x) := by
    have hfc : Continuous (vt_f V p t) :=
      ((differentiable_partial hV.smooth (Fin.natAdd n 0)).continuous.comp
        (vt_Jn_contDiff t).continuous).sub continuous_const
    have h1 := ((hlc.integrable.add hi_f2).const_mul B).mono'
      ((hb_cd.continuous.mul hfc).mul hcont_q).aestronglyMeasurable
      (ae_of_all _ fun x => by
        change ‖b x * vt_f V p t x * sliceDensity V p t x‖ ≤
          B * (sliceDensity V p t x + (vt_f V p t x) ^ 2 * sliceDensity V p t x)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hpos x)]
        have hfx : |vt_f V p t x| ≤ 1 + (vt_f V p t x) ^ 2 := by
          rw [abs_le]; constructor <;>
            nlinarith [sq_nonneg (vt_f V p t x + 1), sq_nonneg (vt_f V p t x - 1)]
        calc |b x| * |vt_f V p t x| * sliceDensity V p t x
            ≤ B * (1 + (vt_f V p t x) ^ 2) * sliceDensity V p t x :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hB _ _).1 hfx (abs_nonneg _) hB0) (hpos x).le
          _ = B * (sliceDensity V p t x + (vt_f V p t x) ^ 2 * sliceDensity V p t x) := by ring)
    exact h1
  let vb : Vec n := fun i => ∫ x : Vec n, partialDeriv b i x * sliceDensity V p t x
  set K_err : ℝ := Real.sqrt C_P * C_m * (1 + r_t) *
      Real.sqrt (∫ x : Vec n, eucSqNorm (gradVec b x) * sliceDensity V p t x) +
      Real.sqrt (∫ x : Vec n, b x ^ 2 * sliceDensity V p t x) +
      ∑ i : Fin n, |vb i| * Real.sqrt (∫ x : Vec n, x i ^ 2 * sliceDensity V p t x)
  have hK_err0 : 0 ≤ K_err := by
    have h1 : 0 ≤ ∑ i : Fin n, |vb i| * Real.sqrt (∫ x : Vec n, x i ^ 2 * sliceDensity V p t x) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have h2 : 0 ≤ Real.sqrt C_P * C_m * (1 + r_t) *
        Real.sqrt (∫ x : Vec n, eucSqNorm (gradVec b x) * sliceDensity V p t x) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC_m.le) (by linarith))
        (Real.sqrt_nonneg _)
    linarith [Real.sqrt_nonneg (∫ x : Vec n, b x ^ 2 * sliceDensity V p t x)]
  -- Prove A ≤ RHS + K_err * ε for every ε > 0
  have hmain : ∀ ε : ℝ, 0 < ε →
      A ≤ Real.sqrt C_P * C_m * ((1 + r_t) * Real.sqrt r2_t) *
        Real.sqrt (∫ x : Vec n, eucSqNorm (gradVec b x) * sliceDensity V p t x) + K_err * ε := by
    intro ε hε
    obtain ⟨g, hg, hgc, hLg⟩ := vt_dense_range hVillani hV hf hp t hε
    have hVt : ContDiff ℝ ∞ (vt_V V t) := hV.smooth.comp (vt_Jn_contDiff t)
    have hL_cd : ContDiff ℝ ∞ (vt_L (vt_V V t) g) := vt_L_contDiff hVt hg
    have hL_cs : HasCompactSupport (vt_L (vt_V V t) g) := vt_L_hasCompactSupport hgc
    let vg : Vec n := fun i => ∫ x : Vec n, partialDeriv g i x * sliceDensity V p t x
    -- IBP identities divided by p t
    have hibp_b : (∫ x : Vec n, b x * vt_L (vt_V V t) g x * sliceDensity V p t x) =
        ∫ x : Vec n, eucInner (gradVec b x) (gradVec g x) * sliceDensity V p t x := by
      have h1 := congrArg (· / p t) (vt_ibp_L hVt (hb_cd.of_le (by simp)) hg hgc)
      simp only [← integral_div] at h1
      refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans
        (h1.trans (integral_congr_ae (ae_of_all _ fun x => ?_))) <;>
        (simp only [sliceDensity, vt_V, Jn]; ring)
    have hibp_x : ∀ i : Fin n, (∫ x : Vec n, x i * vt_L (vt_V V t) g x * sliceDensity V p t x) = vg i :=
      fun i => by
        have h1 := congrArg (· / p t) (vt_L_coord hVt hg hgc i)
        simp only [← integral_div] at h1
        refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans
          (h1.trans (integral_congr_ae (ae_of_all _ fun x => ?_))) <;>
          (simp only [sliceDensity, vt_V, Jn]; ring)
    -- Integrability of L g terms
    have hi_L2 : Integrable (fun x : Vec n => (vt_L (vt_V V t) g x) ^ 2 * sliceDensity V p t x) :=
      ((hL_cd.continuous.pow 2).mul hcont_q).integrable_of_hasCompactSupport
        ((vt_hasCompactSupport_sq hL_cs).mul_right)
    have hi_Lf2 : Integrable (fun x : Vec n =>
        (vt_L (vt_V V t) g x - vt_f V p t x) ^ 2 * sliceDensity V p t x) := by
      have hfc : Continuous (vt_f V p t) :=
        ((differentiable_partial hV.smooth (Fin.natAdd n 0)).continuous.comp
          (vt_Jn_contDiff t).continuous).sub continuous_const
      have hi_fL : Integrable (fun x : Vec n => vt_f V p t x * vt_L (vt_V V t) g x * sliceDensity V p t x) :=
        ((hfc.mul hL_cd.continuous).mul hcont_q).integrable_of_hasCompactSupport
          ((hL_cs.mul_left).mul_right)
      have heq : (fun x : Vec n => (vt_L (vt_V V t) g x - vt_f V p t x) ^ 2 * sliceDensity V p t x) =
          fun x => (vt_L (vt_V V t) g x) ^ 2 * sliceDensity V p t x +
            (-2) * (vt_f V p t x * vt_L (vt_V V t) g x * sliceDensity V p t x) +
            (vt_f V p t x) ^ 2 * sliceDensity V p t x := by funext x; ring
      rw [heq]; exact (hi_L2.add (hi_fL.const_mul (-2))).add hi_f2
    have hi_bL : Integrable (fun x : Vec n => b x * vt_L (vt_V V t) g x * sliceDensity V p t x) :=
      ((hb_cd.continuous.mul hL_cd.continuous).mul hcont_q).integrable_of_hasCompactSupport
        ((hL_cs.mul_left).mul_right)
    have hi_xL : ∀ i : Fin n, Integrable (fun x : Vec n =>
        x i * vt_L (vt_V V t) g x * sliceDensity V p t x) := fun i =>
      (((continuous_apply i).mul hL_cd.continuous).mul hcont_q).integrable_of_hasCompactSupport
        ((hL_cs.mul_left).mul_right)
    have hi_gbg : Integrable (fun x : Vec n => eucInner (gradVec b x) (gradVec g x) * sliceDensity V p t x) :=
      ((continuous_finsetSum _ fun i _ =>
        (vt_contDiff_partial hb_cd i).continuous.mul (vt_contDiff_partial hg i).continuous).mul
        hcont_q).integrable_of_hasCompactSupport
        ((vt_hasCompactSupport_sum Finset.univ _ fun i _ =>
          (vt_hasCompactSupport_partial hgc i).mul_left).mul_right)
    have hi_gbvg : Integrable (fun x : Vec n => eucInner (gradVec b x) vg * sliceDensity V p t x) := by
      have heq : (fun x : Vec n => eucInner (gradVec b x) vg * sliceDensity V p t x) =
          fun x => ∑ i : Fin n, vg i * (partialDeriv b i x * sliceDensity V p t x) := by
        funext x; unfold eucInner gradVec; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [heq]; exact integrable_finsetSum _ fun i _ => (hi_gbi i).const_mul _
    -- Decompose A
    have hA_decomp : A =
        -(∫ x : Vec n, eucInner (gradVec b x) (gradVec g x - vg) * sliceDensity V p t x) +
        (∫ x : Vec n, b x * (vt_L (vt_V V t) g x - vt_f V p t x) * sliceDensity V p t x) -
        ∑ i : Fin n, (∫ x : Vec n, x i * (vt_L (vt_V V t) g x - vt_f V p t x) *
          sliceDensity V p t x) * vb i := by
      have h1 : (∫ x : Vec n, b x * (vt_L (vt_V V t) g x - vt_f V p t x) * sliceDensity V p t x) =
          (∫ x : Vec n, b x * vt_L (vt_V V t) g x * sliceDensity V p t x) -
          ∫ x : Vec n, b x * vt_f V p t x * sliceDensity V p t x := by
        have heq : (fun x : Vec n => b x * (vt_L (vt_V V t) g x - vt_f V p t x) * sliceDensity V p t x) =
            fun x => b x * vt_L (vt_V V t) g x * sliceDensity V p t x -
              b x * vt_f V p t x * sliceDensity V p t x := by funext x; ring
        rw [heq, integral_sub hi_bL hi_bf]
      have h2 : ∀ i : Fin n,
          (∫ x : Vec n, x i * (vt_L (vt_V V t) g x - vt_f V p t x) * sliceDensity V p t x) =
            vg i - ∫ x : Vec n, x i * vt_f V p t x * sliceDensity V p t x := fun i => by
        have heq : (fun x : Vec n => x i * (vt_L (vt_V V t) g x - vt_f V p t x) * sliceDensity V p t x) =
            fun x => x i * vt_L (vt_V V t) g x * sliceDensity V p t x -
              x i * vt_f V p t x * sliceDensity V p t x := by funext x; ring
        rw [heq, integral_sub (hi_xL i) (vt_coord_moments hV hf hp t i).2.2, hibp_x i]
      have h3 : (∫ x : Vec n, eucInner (gradVec b x) (gradVec g x - vg) * sliceDensity V p t x) =
          (∫ x : Vec n, eucInner (gradVec b x) (gradVec g x) * sliceDensity V p t x) -
          ∑ i : Fin n, vg i * vb i := by
        have heq : (fun x : Vec n => eucInner (gradVec b x) (gradVec g x - vg) * sliceDensity V p t x) =
            fun x => eucInner (gradVec b x) (gradVec g x) * sliceDensity V p t x -
              eucInner (gradVec b x) vg * sliceDensity V p t x := by
          funext x; unfold eucInner; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
        rw [heq, integral_sub hi_gbg hi_gbvg]
        congr 1
        have heq2 : (fun x : Vec n => eucInner (gradVec b x) vg * sliceDensity V p t x) =
            fun x => ∑ i : Fin n, vg i * (partialDeriv b i x * sliceDensity V p t x) := by
          funext x; unfold eucInner gradVec; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [heq2, integral_finsetSum _ fun i _ => (hi_gbi i).const_mul _]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
      rw [h1, hibp_b, h3]
      simp_rw [h2]
      simp only [A, vt_sliceMeanDeriv, eucInner, vb, sub_mul, Finset.sum_sub_distrib,
        neg_mul, Finset.sum_neg_distrib]
      have hcomm : ∑ i : Fin n, (∫ x : Vec n, x i * vt_f V p t x * sliceDensity V p t x) *
          (∫ x : Vec n, partialDeriv b i x * sliceDensity V p t x) =
          ∑ i : Fin n, (∫ x : Vec n, x i * vt_f V p t x * sliceDensity V p t x) * vb i := rfl
      ring
    -- Bound term 1: main term via Cauchy--Schwarz + Poincaré + Bochner
    have hi_ggv : Integrable (fun x : Vec n => eucSqNorm (gradVec g x - vg) * sliceDensity V p t x) := by
      have hi_coord : ∀ i : Fin n, Integrable (fun x : Vec n =>
          (partialDeriv g i x - vg i) ^ 2 * sliceDensity V p t x) := fun i => by
        obtain ⟨Mg, hMg⟩ := (vt_contDiff_partial hg i).continuous.bounded_above_of_compact_support
          (vt_hasCompactSupport_partial hgc i)
        refine hlc.integrable.bdd_mul (c := (max Mg 0 + |vg i|) ^ 2)
          (((vt_contDiff_partial hg i).continuous.sub continuous_const).pow 2).aestronglyMeasurable
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have h1 : |partialDeriv g i x - vg i| ≤ max Mg 0 + |vg i| :=
          (abs_sub _ _).trans (add_le_add ((hMg x).trans (le_max_left _ _)) le_rfl)
        exact sq_le_sq' (by linarith [abs_nonneg (partialDeriv g i x - vg i), le_max_right Mg 0, abs_nonneg (vg i)]) h1
      have heq : (fun x : Vec n => eucSqNorm (gradVec g x - vg) * sliceDensity V p t x) =
          fun x => ∑ i : Fin n, (partialDeriv g i x - vg i) ^ 2 * sliceDensity V p t x := by
        funext x; unfold eucSqNorm gradVec; rw [Finset.sum_mul]; rfl
      rw [heq]; exact integrable_finsetSum _ fun i _ => hi_coord i
    have hmain1 : -(∫ x : Vec n, eucInner (gradVec b x) (gradVec g x - vg) * sliceDensity V p t x) ≤
        Real.sqrt (∫ x : Vec n, eucSqNorm (gradVec b x) * sliceDensity V p t x) *
        Real.sqrt (∫ x : Vec n, eucSqNorm (gradVec g x - vg) * sliceDensity V p t x) := by
      have hi_in2 : Integrable (fun x : Vec n =>
          eucInner (gradVec b x) (gradVec g x - vg) * sliceDensity V p t x) := by
        have heq : (fun x : Vec n => eucInner (gradVec b x) (gradVec g x - vg) * sliceDensity V p t x) =
            fun x => eucInner (gradVec b x) (gradVec g x) * sliceDensity V p t x -
              eucInner (gradVec b x) vg * sliceDensity V p t x := by
          funext x; unfold eucInner; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
        rw [heq]; exact hi_gbg.sub hi_gbvg
      have hcs := vt_cauchy_schwarz_vec (fun x => (hpos x).le) hi_gb2 hi_ggv hi_in2
      exact (neg_le_abs _).trans hcs
    -- Apply whitened Poincaré to each ∂_i g and sum over i
    have hpoinc_sum : (∫ x : Vec n, eucSqNorm (gradVec g x - vg) * sliceDensity V p t x) ≤
        C_P * (C_m * (1 + r_t)) ^ 2 * (r2_t + ε ^ 2) := by
      have hi_coord : ∀ i : Fin n, Integrable (fun x : Vec n =>
          (partialDeriv g i x - vg i) ^ 2 * sliceDensity V p t x) := fun i => by
        obtain ⟨Mg, hMg⟩ := (vt_contDiff_partial hg i).continuous.bounded_above_of_compact_support
          (vt_hasCompactSupport_partial hgc i)
        refine hlc.integrable.bdd_mul (c := (max Mg 0 + |vg i|) ^ 2)
          (((vt_contDiff_partial hg i).continuous.sub continuous_const).pow 2).aestronglyMeasurable
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have h1 : |partialDeriv g i x - vg i| ≤ max Mg 0 + |vg i| :=
          (abs_sub _ _).trans (add_le_add ((hMg x).trans (le_max_left _ _)) le_rfl)
        exact sq_le_sq' (by linarith [abs_nonneg (partialDeriv g i x - vg i), le_max_right Mg 0, abs_nonneg (vg i)]) h1
      have hi_hess : ∀ i : Fin n, Integrable (fun x : Vec n =>
          eucSqNorm (gradVec (partialDeriv g i) x) * sliceDensity V p t x) := fun i => by
        have hc : Continuous (fun x : Vec n =>
            eucSqNorm (gradVec (partialDeriv g i) x) * sliceDensity V p t x) :=
          (continuous_eucSqNorm.comp (continuous_pi fun j =>
            (vt_contDiff_partial (vt_contDiff_partial hg i) j).continuous)).mul hcont_q
        have hcs : HasCompactSupport (fun x : Vec n =>
            eucSqNorm (gradVec (partialDeriv g i) x) * sliceDensity V p t x) :=
          (vt_hasCompactSupport_sum Finset.univ _ fun j _ =>
            vt_hasCompactSupport_sq (vt_hasCompactSupport_partial
              (vt_hasCompactSupport_partial hgc i) j)).mul_right
        exact hc.integrable_of_hasCompactSupport hcs
      have heq_lhs : (∫ x : Vec n, eucSqNorm (gradVec g x - vg) * sliceDensity V p t x) =
          ∑ i : Fin n, ∫ x : Vec n, (partialDeriv g i x - vg i) ^ 2 * sliceDensity V p t x := by
        have e : (fun x : Vec n => eucSqNorm (gradVec g x - vg) * sliceDensity V p t x) =
            fun x => ∑ i : Fin n, (partialDeriv g i x - vg i) ^ 2 * sliceDensity V p t x := by
          funext x; unfold eucSqNorm gradVec; rw [Finset.sum_mul]; rfl
        rw [e, integral_finsetSum _ fun i _ => hi_coord i]
      have hpoinc_i : ∀ i : Fin n,
          (∫ x : Vec n, (partialDeriv g i x - vg i) ^ 2 * sliceDensity V p t x) ≤
            C_P * (C_m * (1 + r_t)) ^ 2 *
              ∫ x : Vec n, eucSqNorm (gradVec (partialDeriv g i) x) * sliceDensity V p t x := fun i => by
        obtain ⟨M1, hM1⟩ := (vt_contDiff_partial hg i).continuous.bounded_above_of_compact_support
          (vt_hasCompactSupport_partial hgc i)
        have hc_g2 : Continuous (fun x : Vec n => eucSqNorm (gradVec (partialDeriv g i) x)) :=
          continuous_eucSqNorm.comp (continuous_pi fun j =>
            (vt_contDiff_partial (vt_contDiff_partial hg i) j).continuous)
        have hcs_g2 : HasCompactSupport (fun x : Vec n => eucSqNorm (gradVec (partialDeriv g i) x)) :=
          vt_hasCompactSupport_sum Finset.univ _ fun j _ =>
            vt_hasCompactSupport_sq (vt_hasCompactSupport_partial
              (vt_hasCompactSupport_partial hgc i) j)
        obtain ⟨M2, hM2⟩ := hc_g2.bounded_above_of_compact_support hcs_g2
        exact hPoinc n hn (sliceDensity V p t) hlc ((C_m * (1 + r_t)) ^ 2) (sq_nonneg _) hcov
          (partialDeriv g i) (vt_contDiff_partial hg i)
          ⟨max M1 M2, fun x => ⟨(hM1 x).trans (le_max_left _ _),
            (le_abs_self _).trans ((hM2 x).trans (le_max_right _ _))⟩⟩
      have hsum_le : (∫ x : Vec n, eucSqNorm (gradVec g x - vg) * sliceDensity V p t x) ≤
          C_P * (C_m * (1 + r_t)) ^ 2 *
            ∫ x : Vec n, (∑ i : Fin n, ∑ j : Fin n, (partialDeriv (partialDeriv g i) j x) ^ 2) *
              sliceDensity V p t x := by
        rw [heq_lhs]
        calc ∑ i : Fin n, ∫ x : Vec n, (partialDeriv g i x - vg i) ^ 2 * sliceDensity V p t x
            ≤ ∑ i : Fin n, C_P * (C_m * (1 + r_t)) ^ 2 *
                ∫ x : Vec n, eucSqNorm (gradVec (partialDeriv g i) x) * sliceDensity V p t x :=
              Finset.sum_le_sum fun i _ => hpoinc_i i
          _ = C_P * (C_m * (1 + r_t)) ^ 2 *
                ∑ i : Fin n, ∫ x : Vec n, eucSqNorm (gradVec (partialDeriv g i) x) *
                  sliceDensity V p t x := (Finset.mul_sum _ _ _).symm
          _ = C_P * (C_m * (1 + r_t)) ^ 2 *
                ∫ x : Vec n, (∑ i : Fin n, ∑ j : Fin n, (partialDeriv (partialDeriv g i) j x) ^ 2) *
                  sliceDensity V p t x := by
              congr 1
              rw [← integral_finsetSum _ fun i _ => hi_hess i]
              exact integral_congr_ae (ae_of_all _ fun x => by
                dsimp only; unfold eucSqNorm gradVec; rw [← Finset.sum_mul])
      have hboch := (vt_bochner_ineq hV hf hp t hg hgc).trans (add_le_add le_rfl hLg)
      exact hsum_le.trans (mul_le_mul_of_nonneg_left hboch (by positivity))
    have hsqrt_poinc : Real.sqrt (∫ x : Vec n, eucSqNorm (gradVec g x - vg) * sliceDensity V p t x) ≤
        Real.sqrt C_P * C_m * (1 + r_t) * (Real.sqrt r2_t + ε) := by
      have h1 : Real.sqrt (C_P * (C_m * (1 + r_t)) ^ 2 * (r2_t + ε ^ 2)) =
          Real.sqrt C_P * (C_m * (1 + r_t)) * Real.sqrt (r2_t + ε ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC_P.le,
          Real.sqrt_sq (mul_nonneg hC_m.le (by linarith))]
      have h2 : Real.sqrt (r2_t + ε ^ 2) ≤ Real.sqrt r2_t + ε := by
        rw [Real.sqrt_le_iff]
        refine ⟨add_nonneg (Real.sqrt_nonneg _) hε.le, ?_⟩
        nlinarith [Real.sq_sqrt hr2_nonneg, mul_nonneg (Real.sqrt_nonneg r2_t) hε.le]
      calc Real.sqrt (∫ x : Vec n, eucSqNorm (gradVec g x - vg) * sliceDensity V p t x)
          ≤ Real.sqrt (C_P * (C_m * (1 + r_t)) ^ 2 * (r2_t + ε ^ 2)) :=
            Real.sqrt_le_sqrt hpoinc_sum
        _ = Real.sqrt C_P * (C_m * (1 + r_t)) * Real.sqrt (r2_t + ε ^ 2) := h1
        _ ≤ Real.sqrt C_P * (C_m * (1 + r_t)) * (Real.sqrt r2_t + ε) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.sqrt C_P * C_m * (1 + r_t) * (Real.sqrt r2_t + ε) := by ring
    -- Bound error terms via Cauchy--Schwarz
    have hsqrt_Lf : Real.sqrt (∫ x : Vec n, (vt_L (vt_V V t) g x - vt_f V p t x) ^ 2 *
        sliceDensity V p t x) ≤ ε :=
      (Real.sqrt_le_sqrt hLg).trans (by rw [Real.sqrt_sq hε.le])
    have herr1 : (∫ x : Vec n, b x * (vt_L (vt_V V t) g x - vt_f V p t x) * sliceDensity V p t x) ≤
        Real.sqrt (∫ x : Vec n, b x ^ 2 * sliceDensity V p t x) * ε := by
      have hi_bLf : Integrable (fun x : Vec n =>
          b x * (vt_L (vt_V V t) g x - vt_f V p t x) * sliceDensity V p t x) := by
        have heq : (fun x : Vec n => b x * (vt_L (vt_V V t) g x - vt_f V p t x) * sliceDensity V p t x) =
            fun x => b x * vt_L (vt_V V t) g x * sliceDensity V p t x -
              b x * vt_f V p t x * sliceDensity V p t x := by funext x; ring
        rw [heq]; exact hi_bL.sub hi_bf
      have hcs := (le_abs_self _).trans
        (vt_cauchy_schwarz_real (fun x => (hpos x).le) hi_b2 hi_Lf2 hi_bLf)
      exact hcs.trans (mul_le_mul_of_nonneg_left hsqrt_Lf (Real.sqrt_nonneg _))
    have herr2 : -(∑ i : Fin n, (∫ x : Vec n, x i * (vt_L (vt_V V t) g x - vt_f V p t x) *
          sliceDensity V p t x) * vb i) ≤
        (∑ i : Fin n, |vb i| * Real.sqrt (∫ x : Vec n, x i ^ 2 * sliceDensity V p t x)) * ε := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi_xLf : Integrable (fun x : Vec n =>
          x i * (vt_L (vt_V V t) g x - vt_f V p t x) * sliceDensity V p t x) := by
        have heq : (fun x : Vec n => x i * (vt_L (vt_V V t) g x - vt_f V p t x) * sliceDensity V p t x) =
            fun x => x i * vt_L (vt_V V t) g x * sliceDensity V p t x -
              x i * vt_f V p t x * sliceDensity V p t x := by funext x; ring
        rw [heq]; exact (hi_xL i).sub (vt_coord_moments hV hf hp t i).2.2
      have hcs := vt_cauchy_schwarz_real (fun x => (hpos x).le)
        (vt_coord_moments hV hf hp t i).2.1 hi_Lf2 hi_xLf
      have h1 : -((∫ x : Vec n, x i * (vt_L (vt_V V t) g x - vt_f V p t x) *
            sliceDensity V p t x) * vb i) ≤
          |∫ x : Vec n, x i * (vt_L (vt_V V t) g x - vt_f V p t x) * sliceDensity V p t x| * |vb i| := by
        rw [← abs_mul]; exact neg_le_abs _
      calc _ ≤ (Real.sqrt (∫ x : Vec n, x i ^ 2 * sliceDensity V p t x) * ε) * |vb i| :=
            h1.trans (mul_le_mul_of_nonneg_right
              (hcs.trans (mul_le_mul_of_nonneg_left hsqrt_Lf (Real.sqrt_nonneg _))) (abs_nonneg _))
        _ = |vb i| * Real.sqrt (∫ x : Vec n, x i ^ 2 * sliceDensity V p t x) * ε := by ring
    -- Combine everything
    have hmain_comb : -(∫ x : Vec n, eucInner (gradVec b x) (gradVec g x - vg) * sliceDensity V p t x) ≤
        Real.sqrt C_P * C_m * ((1 + r_t) * Real.sqrt r2_t) *
          Real.sqrt (∫ x : Vec n, eucSqNorm (gradVec b x) * sliceDensity V p t x) +
        (Real.sqrt C_P * C_m * (1 + r_t) *
          Real.sqrt (∫ x : Vec n, eucSqNorm (gradVec b x) * sliceDensity V p t x)) * ε := by
      have h1 := hmain1.trans (mul_le_mul_of_nonneg_left hsqrt_poinc (Real.sqrt_nonneg _))
      linarith
    rw [hA_decomp]
    have hsum_err : K_err * ε =
        (Real.sqrt C_P * C_m * (1 + r_t) *
          Real.sqrt (∫ x : Vec n, eucSqNorm (gradVec b x) * sliceDensity V p t x)) * ε +
        Real.sqrt (∫ x : Vec n, b x ^ 2 * sliceDensity V p t x) * ε +
        (∑ i : Fin n, |vb i| * Real.sqrt (∫ x : Vec n, x i ^ 2 * sliceDensity V p t x)) * ε := by
      simp only [K_err]; ring
    linarith
  -- Conclude A ≤ RHS since K_err * ε can be made arbitrarily small
  by_contra hlt; push Not at hlt
  set gap : ℝ := A - Real.sqrt C_P * C_m * ((1 + r_t) * Real.sqrt r2_t) *
    Real.sqrt (∫ x : Vec n, eucSqNorm (gradVec b x) * sliceDensity V p t x)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  have h1 := hmain (gap / (2 * (K_err + 1))) (by positivity)
  have h2 : K_err * (gap / (2 * (K_err + 1))) ≤ gap / 2 := by
    have hK1 : 0 < K_err + 1 := by linarith
    have hle : K_err / (K_err + 1) ≤ 1 := (div_le_one hK1).2 (by linarith)
    calc K_err * (gap / (2 * (K_err + 1))) = (K_err / (K_err + 1)) * (gap / 2) := by
          field_simp [hK1.ne']
      _ ≤ 1 * (gap / 2) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = gap / 2 := one_mul _
  linarith

/-- **Lemma 4.1 (`lem:velocity`, Section 4):** Centered slice velocity bound
`W_2(bar_μ_l, bar_μ_b) ≤ C ∫_l^b (1 + r(z)) √(r''(z)) dz`, via integrated Bochner (4.5),
dense range of `L` from `elliptic_reg`, `whitened_poincare_of_song_zhang`, and `speed_bound`. -/
theorem lemma_4_1
    (hSZ : SongZhangThm61)
    (hVillani : VillaniSectionInputs) :
    ∃ (d₀ C : ℝ), 0 < d₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (V : Vec (n + 1) → ℝ) (α β : ℝ),
        SmoothStrongPotential V α β →
        IsotropicLogConcave (fun w => Real.exp (-V w)) →
        let p := marginalDensity (fun w => Real.exp (-V w)) (Fin.natAdd n 0)
        scalarDeficit p ≤ d₀ →
        let r : ℝ → ℝ := fun z => Real.log (densitySup p / p z)
        ∀ l b : ℝ, l ≤ b →
          Real.sqrt (w2Sq (lawOfDensity (centeredSliceDensity V p l))
                          (lawOfDensity (centeredSliceDensity V p b))) ≤
            C * ∫ z in l..b, (1 + r z) * Real.sqrt (deriv (deriv r) z) := by
  obtain ⟨d₀, C, hd₀, hC, hT⟩ := velocity_test hSZ hVillani
  refine ⟨d₀, C, hd₀, hC, fun n hn V α β hV hf => ?_⟩
  intro p hdp r l b hlb
  obtain ⟨hH0, hH, -⟩ :=
    scalar_deficit_identity (marginalDensity_scalarLogConcave hf (Fin.natAdd n 0)).1
  have hH0' : 0 < densitySup p := hH0
  have hH' : ∀ z, p z ≤ densitySup p := hH
  obtain ⟨e0, hp, p1, p2, h1, h2, h3⟩ := marg_data hV (p := p) rfl
  obtain ⟨cr, cr2⟩ := log_data hH0' hp h1 h2 h3
  have cr' : Continuous r := cr
  have cr2' : Continuous (deriv (deriv r)) := cr2
  have hr0 : ∀ z, 0 ≤ r z := fun z => Real.log_nonneg (by
    rw [le_div_iff₀ (hp z), one_mul]
    exact hH' z)
  have hv : Continuous (fun z : ℝ => C * ((1 + r z) * Real.sqrt (deriv (deriv r) z))) :=
    continuous_const.mul ((continuous_const.add cr').mul (Real.continuous_sqrt.comp cr2'))
  have h := hVillani.speed_bound (fun s => lawOfDensity (centeredSliceDensity V p s))
    (fun z : ℝ => C * ((1 + r z) * Real.sqrt (deriv (deriv r) z))) l b hlb hv.continuousOn
    (fun t _ => mul_nonneg hC.le
      (mul_nonneg (by linarith [hr0 t]) (Real.sqrt_nonneg _)))
    (fun t _ => slice_prob hV (e0 t) (hp t))
    (fun ψ hψ hψb => by
      obtain ⟨D, hD, hDt⟩ := hT n hn V α β hV hf p rfl hdp ψ hψ hψb
      have i1 : Integrable D (volume.restrict (Icc l b)) := hD.integrableOn_Icc
      have i2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t (_ : t ∈ uIcc l b) => (hDt t).1) (hD.intervalIntegrable l b)
      refine ⟨i1.congr (ae_of_all _ fun t => ((hDt t).1.deriv).symm), ?_,
        ae_of_all _ fun t => (le_of_eq (hDt t).1.deriv).trans (hDt t).2⟩
      exact i2.symm.trans
        (intervalIntegral.integral_congr fun t _ => ((hDt t).1.deriv).symm))
  exact h.trans (le_of_eq (intervalIntegral.integral_const_mul _ _))


end EntropyNearCube.Proofs
