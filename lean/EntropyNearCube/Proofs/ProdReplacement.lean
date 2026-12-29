-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Defs
public import EntropyNearCube.Inputs
public import EntropyNearCube.Proofs.Common

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace EntropyNearCube.Proofs

/-! ### Helper algebraic & topological lemmas on `BlockSpace d` -/

private lemma blockInner_add_left {k : ℕ} {d : Fin (k + 1) → ℕ} (x y z : BlockSpace d) :
    blockInner (x + y) z = blockInner x z + blockInner y z := by
  simp only [blockInner, eucInner, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma blockInner_add_right {k : ℕ} {d : Fin (k + 1) → ℕ} (x y z : BlockSpace d) :
    blockInner x (y + z) = blockInner x y + blockInner x z := by
  simp only [blockInner, eucInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma blockInner_sub_left {k : ℕ} {d : Fin (k + 1) → ℕ} (x y z : BlockSpace d) :
    blockInner (x - y) z = blockInner x z - blockInner y z := by
  simp only [blockInner, eucInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma blockInner_sub_right {k : ℕ} {d : Fin (k + 1) → ℕ} (x y z : BlockSpace d) :
    blockInner x (y - z) = blockInner x y - blockInner x z := by
  simp only [blockInner, eucInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma blockInner_smul_left {k : ℕ} {d : Fin (k + 1) → ℕ} (c : ℝ) (x y : BlockSpace d) :
    blockInner (c • x) y = c * blockInner x y := by
  simp only [blockInner, eucInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma blockInner_smul_right {k : ℕ} {d : Fin (k + 1) → ℕ} (c : ℝ) (x y : BlockSpace d) :
    blockInner x (c • y) = c * blockInner x y := by
  rw [blockInner_comm, blockInner_smul_left, blockInner_comm]

private lemma blockSqNorm_smul {k : ℕ} {d : Fin (k + 1) → ℕ} (c : ℝ) (x : BlockSpace d) :
    blockSqNorm (c • x) = c ^ 2 * blockSqNorm x := by
  simp only [blockSqNorm, Pi.smul_apply, eucSqNorm_smul, Finset.mul_sum]

private lemma blockInner_sq_le {k : ℕ} {d : Fin (k + 1) → ℕ} (x y : BlockSpace d) :
    (blockInner x y) ^ 2 ≤ blockSqNorm x * blockSqNorm y := by
  have h1 : |blockInner x y| ≤ ∑ j : Fin (k + 1), Real.sqrt (eucSqNorm (x j)) * Real.sqrt (eucSqNorm (y j)) := by
    calc |blockInner x y|
        ≤ ∑ j : Fin (k + 1), |eucInner (x j) (y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (k + 1), Real.sqrt (eucSqNorm (x j)) * Real.sqrt (eucSqNorm (y j)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Real.sqrt_mul (eucSqNorm_nonneg _)]
          have hsq : |eucInner (x j) (y j)| ^ 2 ≤ eucSqNorm (x j) * eucSqNorm (y j) := by
            rw [sq_abs]; exact eucInner_sq_le (x j) (y j)
          exact Real.le_sqrt_of_sq_le hsq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun j : Fin (k + 1) => Real.sqrt (eucSqNorm (x j)))
    (g := fun j : Fin (k + 1) => Real.sqrt (eucSqNorm (y j)))
  simp_rw [Real.sq_sqrt (eucSqNorm_nonneg _)] at hcs
  have hnn : 0 ≤ ∑ j : Fin (k + 1), Real.sqrt (eucSqNorm (x j)) * Real.sqrt (eucSqNorm (y j)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : |blockInner x y| ^ 2 ≤
      (∑ j : Fin (k + 1), Real.sqrt (eucSqNorm (x j)) * Real.sqrt (eucSqNorm (y j))) ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg (blockInner x y)]) h1
  rw [sq_abs] at hsq
  exact hsq.trans hcs

private lemma norm_le_sqrt_blockSqNorm {k : ℕ} {d : Fin (k + 1) → ℕ} (x : BlockSpace d) :
    ‖x‖ ≤ Real.sqrt (blockSqNorm x) := by
  have hnn : 0 ≤ Real.sqrt (blockSqNorm x) := Real.sqrt_nonneg _
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro j
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro i
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have h1 : (x j i) ^ 2 ≤ eucSqNorm (x j) :=
    Finset.single_le_sum (f := fun l => (x j l) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : eucSqNorm (x j) ≤ blockSqNorm x :=
    Finset.single_le_sum (f := fun l => eucSqNorm (x l)) (fun _ _ => eucSqNorm_nonneg _) (Finset.mem_univ j)
  exact h1.trans h2

private lemma continuous_blockInner_right {k : ℕ} {d : Fin (k + 1) → ℕ} (z : BlockSpace d) :
    Continuous (fun y : BlockSpace d => blockInner z y) :=
  continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).comp (continuous_apply j))

private lemma isCompact_blockBall {k : ℕ} {d : Fin (k + 1) → ℕ} (c : BlockSpace d) (R : ℝ)
    (hR : 0 ≤ R) :
    IsCompact {y : BlockSpace d | blockSqNorm (y - c) ≤ R ^ 2} := by
  have hclosed : IsClosed {y : BlockSpace d | blockSqNorm (y - c) ≤ R ^ 2} :=
    isClosed_le (continuous_blockSqNorm.comp (continuous_id.sub continuous_const)) continuous_const
  have hsub : {y : BlockSpace d | blockSqNorm (y - c) ≤ R ^ 2} ⊆ Metric.closedBall c R := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖y - c‖ ≤ Real.sqrt (blockSqNorm (y - c)) := norm_le_sqrt_blockSqNorm (y - c)
      _ ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hy
      _ = R := Real.sqrt_sq hR
  exact (isCompact_closedBall c R).of_isClosed_subset hclosed hsub

private lemma blockSqNorm_add_le {k : ℕ} {d : Fin (k + 1) → ℕ} (x y : BlockSpace d) :
    blockSqNorm (x + y) ≤ 2 * (blockSqNorm x + blockSqNorm y) := by
  have h := blockSqNorm_sub_le x (-y)
  rwa [sub_neg_eq_add, blockSqNorm_neg] at h

private lemma proximal_moreau_exists {k : ℕ} {d : Fin (k + 1) → ℕ}
    {φ : BlockSpace d → EReal}
    (hφbot : ∀ x, φ x ≠ ⊥)
    (hφlsc : LowerSemicontinuous φ)
    (hφconv : Convex ℝ {p : BlockSpace d × ℝ | φ p.1 ≤ (p.2 : EReal)})
    {a₀ b₀ : BlockSpace d}
    (ha₀_top : φ a₀ ≠ ⊤)
    (ha₀_sub : ∀ y : BlockSpace d, ((φ a₀).toReal + blockInner b₀ (y - a₀) : EReal) ≤ φ y)
    (z : BlockSpace d) :
    ∃ u : BlockSpace d,
      φ u ≠ ⊤ ∧ ∀ y : BlockSpace d, ((φ u).toReal + blockInner (z - u) (y - u) : EReal) ≤ φ y := by
  let qz : BlockSpace d → ℝ := fun y => (1 / 2) * blockSqNorm y - blockInner z y
  let Fz : BlockSpace d → EReal := fun y => φ y + (qz y : EReal)
  have hqz_cont : Continuous qz :=
    (continuous_const.mul continuous_blockSqNorm).sub (continuous_blockInner_right z)
  have hFz_lsc : LowerSemicontinuous Fz := by
    refine LowerSemicontinuous.add' hφlsc (EReal.continuous_coe_iff.mpr hqz_cont).lowerSemicontinuous ?_
    intro y
    exact EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  let c := z - b₀
  let R := Real.sqrt (blockSqNorm (a₀ - c)) + 1
  have hR_pos : 0 < R := by positivity
  let K : Set (BlockSpace d) := {y | blockSqNorm (y - c) ≤ R ^ 2}
  have ha₀_mem : a₀ ∈ K := by
    change blockSqNorm (a₀ - c) ≤ R ^ 2
    have h1 : Real.sqrt (blockSqNorm (a₀ - c)) ≤ R := by linarith
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
    rw [Real.mul_self_sqrt (blockSqNorm_nonneg _), ← sq] at hsq
    exact hsq
  have hK_comp : IsCompact K := isCompact_blockBall c R hR_pos.le
  obtain ⟨u, huK, hu_min⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨a₀, ha₀_mem⟩ hK_comp
    (hFz_lsc.lowerSemicontinuousOn K)
  have hFz_le_a₀ : Fz u ≤ Fz a₀ := hu_min ha₀_mem
  have hu_global : ∀ y : BlockSpace d, Fz u ≤ Fz y := by
    intro y
    by_cases hyK : y ∈ K
    · exact hu_min hyK
    · have hgt : R ^ 2 < blockSqNorm (y - c) := not_le.mp hyK
      have ha₀_lt : blockSqNorm (a₀ - c) < blockSqNorm (y - c) := by
        have h1 : blockSqNorm (a₀ - c) ≤ (Real.sqrt (blockSqNorm (a₀ - c))) ^ 2 :=
          (Real.sq_sqrt (blockSqNorm_nonneg _)).ge
        have h2 : (Real.sqrt (blockSqNorm (a₀ - c))) ^ 2 < R ^ 2 := by
          nlinarith [Real.sqrt_nonneg (blockSqNorm (a₀ - c))]
        linarith
      have hcomp_a₀ : Fz a₀ ≤ Fz y := by
        have hsub_y := ha₀_sub y
        have hident : ((φ a₀).toReal + blockInner b₀ (y - a₀)) + qz y - ((φ a₀).toReal + qz a₀) =
            (1 / 2) * (blockSqNorm (y - c) - blockSqNorm (a₀ - c)) := by
          dsimp only [qz, c]
          simp only [blockSqNorm_sub, blockInner_sub_right,
            blockInner_comm y z, blockInner_comm a₀ z, blockInner_comm y b₀, blockInner_comm a₀ b₀]
          ring
        have hreal_le : ((φ a₀).toReal + qz a₀ : ℝ) ≤ ((φ a₀).toReal + blockInner b₀ (y - a₀)) + qz y := by
          linarith
        have ha₀_eq : Fz a₀ = (((φ a₀).toReal + qz a₀ : ℝ) : EReal) := by
          dsimp only [Fz]
          rw [EReal.coe_add, EReal.coe_toReal ha₀_top (hφbot a₀)]
        calc Fz a₀
            = (((φ a₀).toReal + qz a₀ : ℝ) : EReal) := ha₀_eq
          _ ≤ ((((φ a₀).toReal + blockInner b₀ (y - a₀)) + qz y : ℝ) : EReal) :=
              EReal.coe_le_coe_iff.mpr hreal_le
          _ = (((φ a₀).toReal : EReal) + (blockInner b₀ (y - a₀) : EReal)) + (qz y : EReal) := by
              rw [EReal.coe_add, EReal.coe_add]
          _ ≤ φ y + (qz y : EReal) := add_le_add hsub_y le_rfl
      exact hFz_le_a₀.trans hcomp_a₀
  have hu_top : φ u ≠ ⊤ := by
    intro htop
    have hFz_top : Fz u = ⊤ := by dsimp only [Fz]; rw [htop, EReal.top_add_coe]
    have hFz_a₀_ne : Fz a₀ ≠ ⊤ := by
      dsimp only [Fz]; rw [← EReal.coe_toReal ha₀_top (hφbot a₀), ← EReal.coe_add]
      exact EReal.coe_ne_top _
    rw [hFz_top] at hFz_le_a₀
    exact hFz_a₀_ne (top_unique hFz_le_a₀)
  refine ⟨u, hu_top, fun y => ?_⟩
  by_cases hy_top : φ y = ⊤
  · rw [hy_top]; exact le_top
  · have hdir : ∀ t : ℝ, 0 < t → t < 1 →
        0 ≤ t * ((φ y).toReal - (φ u).toReal - blockInner (z - u) (y - u)) +
          (t ^ 2 / 2) * blockSqNorm (y - u) := by
      intro t ht0 ht1
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      let w := (1 - t) • u + t • y
      have hw_mem : (w, (1 - t) * (φ u).toReal + t * (φ y).toReal) ∈
          {p : BlockSpace d × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
        have hu_ep : (u, (φ u).toReal) ∈ {p : BlockSpace d × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
          change φ u ≤ ((φ u).toReal : EReal); rw [EReal.coe_toReal hu_top (hφbot u)]
        have hy_ep : (y, (φ y).toReal) ∈ {p : BlockSpace d × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
          change φ y ≤ ((φ y).toReal : EReal); rw [EReal.coe_toReal hy_top (hφbot y)]
        have hc := hφconv hu_ep hy_ep h1t.le ht0.le (sub_add_cancel 1 t)
        simpa [w, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hc
      have hφw : φ w ≤ (((1 - t) * (φ u).toReal + t * (φ y).toReal : ℝ) : EReal) := hw_mem
      have hmin_w : Fz u ≤ Fz w := hu_global w
      have hFzw_le : Fz w ≤ ((((1 - t) * (φ u).toReal + t * (φ y).toReal) + qz w : ℝ) : EReal) := by
        dsimp only [Fz]; rw [EReal.coe_add]; exact add_le_add hφw le_rfl
      have hFzu_eq : Fz u = (((φ u).toReal + qz u : ℝ) : EReal) := by
        dsimp only [Fz]; rw [EReal.coe_add, EReal.coe_toReal hu_top (hφbot u)]
      have hineq : (φ u).toReal + qz u ≤ (1 - t) * (φ u).toReal + t * (φ y).toReal + qz w := by
        have := hmin_w.trans hFzw_le
        rw [hFzu_eq] at this
        exact EReal.coe_le_coe_iff.mp this
      have hw_eq : w = u + t • (y - u) := by
        dsimp only [w]; ext j i; simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; ring
      have hqw : qz w - qz u = t * blockInner (u - z) (y - u) + (t ^ 2 / 2) * blockSqNorm (y - u) := by
        rw [hw_eq]; dsimp only [qz]
        rw [blockSqNorm_add, blockSqNorm_smul, blockInner_smul_right,
          blockInner_add_right, blockInner_smul_right, blockInner_sub_left]
        ring
      have hneg_in : blockInner (u - z) (y - u) = -blockInner (z - u) (y - u) := by
        rw [blockInner_sub_left, blockInner_sub_left]; ring
      have hlin : t * ((φ y).toReal - (φ u).toReal - blockInner (z - u) (y - u)) =
          ((1 - t) * (φ u).toReal + t * (φ y).toReal - (φ u).toReal) +
            t * blockInner (u - z) (y - u) := by
        rw [hneg_in]; ring
      linarith
    have hreal : (φ u).toReal + blockInner (z - u) (y - u) ≤ (φ y).toReal := by
      by_contra hlt
      push Not at hlt
      set δ := (φ u).toReal + blockInner (z - u) (y - u) - (φ y).toReal
      have hδ_pos : 0 < δ := by linarith
      let t := min (1 / 2) (δ / (blockSqNorm (y - u) + 1))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by linarith [blockSqNorm_nonneg (y - u)]))
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have h := hdir t ht0 ht1
      have htle : t ≤ δ / (blockSqNorm (y - u) + 1) := min_le_right _ _
      have h1 : t * (blockSqNorm (y - u) + 1) ≤ δ := (le_div_iff₀ (by linarith [blockSqNorm_nonneg (y - u)])).mp htle
      have h2 : t * blockSqNorm (y - u) ≤ δ := by nlinarith
      have h3 : (t ^ 2 / 2) * blockSqNorm (y - u) ≤ t * δ / 2 := by
        have : (t ^ 2 / 2) * blockSqNorm (y - u) = (t / 2) * (t * blockSqNorm (y - u)) := by ring
        rw [this]; nlinarith
      have hneg : t * ((φ y).toReal - (φ u).toReal - blockInner (z - u) (y - u)) = -(t * δ) := by
        dsimp only [δ]; ring
      nlinarith
    rw [← EReal.coe_toReal hy_top (hφbot y)]
    exact EReal.coe_le_coe_iff.mpr hreal

private lemma midpoint_potential_pointwise {k : ℕ} {d : Fin (k + 1) → ℕ}
    {φ : BlockSpace d → EReal}
    (hφbot : ∀ x, φ x ≠ ⊥)
    {J : BlockSpace d → BlockSpace d}
    (hJ_top : ∀ z, φ (J z) ≠ ⊤)
    (hJ_sub : ∀ z y, ((φ (J z)).toReal + blockInner (z - J z) (y - J z) : EReal) ≤ φ y)
    {f : BlockSpace d → ℝ} {g : BlockSpace d → BlockSpace d}
    (hg_def : ∀ x, g x = (2 : ℝ) • J ((2 : ℝ) • x) - (2 : ℝ) • x)
    (hg_lip : ∀ x y, blockSqNorm (g x - g y) ≤ 4 * blockSqNorm (x - y))
    (hg_cont : Continuous g)
    (hf_deriv : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (blockInner (g x) v) 0)
    (a b : BlockSpace d) (ha_top : φ a ≠ ⊤)
    (ha_sub : ∀ y : BlockSpace d, ((φ a).toReal + blockInner b (y - a) : EReal) ≤ φ y) :
    (1 / 2) * blockSqNorm (a - b) ≤ f a - f b ∧ blockSqNorm (g b) ≤ 4 * blockSqNorm (a - b) := by
  have hJab : J (a + b) = a := by
    have h1 := hJ_sub (a + b) a
    have h2 := ha_sub (J (a + b))
    rw [← EReal.coe_toReal ha_top (hφbot a)] at h1
    rw [← EReal.coe_toReal (hJ_top (a + b)) (hφbot (J (a + b)))] at h2
    have hr1 := EReal.coe_le_coe_iff.mp h1
    have hr2 := EReal.coe_le_coe_iff.mp h2
    have hsq0 : blockSqNorm (a - J (a + b)) ≤ 0 := by
      have hsum : blockInner (a + b - J (a + b)) (a - J (a + b)) + blockInner b (J (a + b) - a) ≤ 0 := by
        linarith
      have hid : blockInner (a + b - J (a + b)) (a - J (a + b)) + blockInner b (J (a + b) - a) =
          blockSqNorm (a - J (a + b)) := by
        have h1' : a + b - J (a + b) = (a - J (a + b)) + b := by abel
        have h2' : J (a + b) - a = -(a - J (a + b)) := by abel
        rw [h1', blockInner_add_left, h2', blockInner_self]
        have hneg : blockInner b (-(a - J (a + b))) = -blockInner b (a - J (a + b)) := by
          have : -(a - J (a + b)) = (-1 : ℝ) • (a - J (a + b)) := by simp
          rw [this, blockInner_smul_right]; ring
        linarith
      linarith
    have hzero : blockSqNorm (a - J (a + b)) = 0 := le_antisymm hsq0 (blockSqNorm_nonneg _)
    ext j i
    have h1' : ((a - J (a + b)) j i) ^ 2 ≤ blockSqNorm (a - J (a + b)) :=
      (Finset.single_le_sum (f := fun l => ((a - J (a + b)) j l) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun l => eucSqNorm ((a - J (a + b)) l)) (fun _ _ => eucSqNorm_nonneg _) (Finset.mem_univ j))
    have h2' : (a j i - J (a + b) j i) ^ 2 = 0 := le_antisymm (h1'.trans hzero.le) (sq_nonneg _)
    have h3' : a j i - J (a + b) j i = 0 := sq_eq_zero_iff.mp h2'
    linarith
  let m : BlockSpace d := (1 / 2 : ℝ) • (a + b)
  have h2m : (2 : ℝ) • m = a + b := by
    dsimp only [m]; ext j i; simp [Pi.smul_apply, Pi.add_apply]; ring
  have hgm : g m = a - b := by
    rw [hg_def m, h2m, hJab]
    ext j i; simp [Pi.sub_apply, Pi.smul_apply, Pi.add_apply]; ring
  have hgb : blockSqNorm (g b) ≤ 4 * blockSqNorm (a - b) := by
    have hgl := hg_lip b m
    have hbm : b - m = (-(1 / 2) : ℝ) • (a - b) := by
      dsimp only [m]; ext j i; simp [Pi.sub_apply, Pi.smul_apply, Pi.add_apply]; ring
    rw [hbm, blockSqNorm_smul] at hgl
    have hgl' : blockSqNorm (g b - g m) ≤ blockSqNorm (a - b) := by linarith
    have hadd : g b = (g b - g m) + g m := by abel
    rw [hadd]
    have h2 := blockSqNorm_add_le (g b - g m) (g m)
    rw [hgm] at hgl' h2 ⊢
    linarith
  let γ : ℝ → BlockSpace d := fun s => b + s • (a - b)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt (fun t => f (γ t)) (blockInner (g (γ s)) (a - b)) s := by
    intro s
    have hshift : HasDerivAt (fun t : ℝ => t - s) 1 s := by simpa using (hasDerivAt_id s).sub_const s
    have h1 : HasDerivAt (fun u : ℝ => f (γ s + u • (a - b))) (blockInner (g (γ s)) (a - b)) (s - s) := by
      simpa [sub_self] using hf_deriv (γ s) (a - b)
    have hcomp : HasDerivAt (fun t : ℝ => f (γ s + (t - s) • (a - b))) (blockInner (g (γ s)) (a - b)) s := by
      simpa [Function.comp_def, mul_one] using HasDerivAt.comp (h := fun t : ℝ => t - s) s h1 hshift
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => congrArg f ?_)
    dsimp only [γ]; ext j i; simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; ring
  have hγ_cont : Continuous (fun s : ℝ => blockInner (g (γ s)) (a - b)) :=
    ((continuous_blockInner_right (a - b)).comp
      (hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))).congr fun s =>
        blockInner_comm _ _
  have hftc : f a - f b = ∫ s in (0 : ℝ)..1, blockInner (g (γ s)) (a - b) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hγ_deriv s)
      (hγ_cont.intervalIntegrable 0 1)
    have hγ1 : γ 1 = a := by dsimp only [γ]; ext j i; simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    have hγ0 : γ 0 = b := by dsimp only [γ]; ext j i; simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    rw [hγ1, hγ0] at h; exact h.symm
  have hpt_s : ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - 2 * |s - 1 / 2|) * blockSqNorm (a - b) ≤ blockInner (g (γ s)) (a - b) := by
    intro s _
    have hγm : γ s - m = (s - 1 / 2) • (a - b) := by
      dsimp only [γ, m]; ext j i; simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; ring
    have hdiff_in : blockInner (g (γ s)) (a - b) =
        blockSqNorm (a - b) + blockInner (g (γ s) - g m) (a - b) := by
      rw [blockInner_sub_left, hgm, blockInner_self]; ring
    have hgl := hg_lip (γ s) m
    rw [hγm, blockSqNorm_smul] at hgl
    have hcs := blockInner_sq_le (g (γ s) - g m) (a - b)
    have hnn_ab : 0 ≤ blockSqNorm (a - b) := blockSqNorm_nonneg _
    have habs_le : |blockInner (g (γ s) - g m) (a - b)| ≤ 2 * |s - 1 / 2| * blockSqNorm (a - b) := by
      have hsq : |blockInner (g (γ s) - g m) (a - b)| ^ 2 ≤ (2 * |s - 1 / 2| * blockSqNorm (a - b)) ^ 2 := by
        rw [sq_abs]
        have hrhs : (2 * |s - 1 / 2| * blockSqNorm (a - b)) ^ 2 =
            4 * (s - 1 / 2) ^ 2 * blockSqNorm (a - b) * blockSqNorm (a - b) := by
          rw [mul_pow, mul_pow, sq_abs]; ring
        rw [hrhs]
        nlinarith [hcs, hgl, hnn_ab]
      exact le_of_sq_le_sq hsq (by positivity)
    have hlow := (abs_le.mp habs_le).1
    linarith
  have htri_eval : (∫ s in (0 : ℝ)..1, (1 - 2 * |s - 1 / 2|)) = 1 / 2 := by
    have hcont_t : Continuous (fun s : ℝ => 1 - 2 * |s - 1 / 2|) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      (hcont_t.intervalIntegrable 0 (1 / 2)) (hcont_t.intervalIntegrable (1 / 2) 1)]
    have h1 : (∫ s in (0 : ℝ)..(1 / 2 : ℝ), (1 - 2 * |s - 1 / 2|)) = 1 / 4 := by
      have hcongr : (∫ s in (0 : ℝ)..(1 / 2 : ℝ), (1 - 2 * |s - 1 / 2|)) =
          ∫ s in (0 : ℝ)..(1 / 2 : ℝ), 2 * s := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
        rw [abs_of_nonpos (by linarith [hs.2])]; ring
      rw [hcongr]
      have hd : ∀ s ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := fun s _ => by
        simpa using hasDerivAt_pow 2 s
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
      norm_num
    have h2 : (∫ s in (1 / 2 : ℝ)..1, (1 - 2 * |s - 1 / 2|)) = 1 / 4 := by
      have hcongr : (∫ s in (1 / 2 : ℝ)..1, (1 - 2 * |s - 1 / 2|)) =
          ∫ s in (1 / 2 : ℝ)..1, (2 - 2 * s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hs
        rw [abs_of_nonneg (by linarith [hs.1])]; ring
      rw [hcongr]
      have hd : ∀ s ∈ uIcc (1 / 2 : ℝ) 1, HasDerivAt (fun s : ℝ => 2 * s - s ^ 2) (2 - 2 * s) s := fun s _ => by
        have h1' : HasDerivAt (fun s : ℝ => 2 * s) 2 s := by simpa using (hasDerivAt_id' s).const_mul 2
        have h2' : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
        exact h1'.sub h2'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      norm_num
    linarith
  have hint_lhs : IntervalIntegrable (fun s : ℝ => (1 - 2 * |s - 1 / 2|) * blockSqNorm (a - b)) volume 0 1 :=
    (((continuous_const.sub (continuous_const.mul (continuous_abs.comp
      (continuous_id.sub continuous_const)))).mul continuous_const)).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    hint_lhs (hγ_cont.intervalIntegrable 0 1) hpt_s
  rw [intervalIntegral.integral_mul_const, htri_eval, ← hftc] at hmono
  exact ⟨hmono, hgb⟩

private lemma continuous_of_sub_ineq {k : ℕ} {d : Fin (k + 1) → ℕ}
    {f : BlockSpace d → ℝ} {g : BlockSpace d → BlockSpace d}
    (hg_lip : ∀ x y : BlockSpace d, blockSqNorm (g x - g y) ≤ 4 * blockSqNorm (x - y))
    (hf_sub_ineq : ∀ x x' : BlockSpace d,
      blockInner (g x) (x' - x) - blockSqNorm (x' - x) ≤ f x' - f x) :
    Continuous g ∧ Continuous f ∧
      (∀ x : BlockSpace d, |f x| ≤ |f 0| + blockSqNorm (g 0) + 4 * blockSqNorm x) := by
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let N : ℝ := (∑ j : Fin (k + 1), (d j : ℝ)) + 1
    have hN_pos : 0 < N := by positivity
    refine ⟨ε / (2 * Real.sqrt N), by positivity, fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hsq_xy : blockSqNorm (y - x) ≤ N * ‖y - x‖ ^ 2 := by
      unfold blockSqNorm eucSqNorm
      have h1 : ∀ j : Fin (k + 1), ∑ i : Fin (d j), ((y - x) j i) ^ 2 ≤ (d j : ℝ) * ‖y - x‖ ^ 2 := by
        intro j
        calc ∑ i : Fin (d j), ((y - x) j i) ^ 2
            ≤ ∑ _i : Fin (d j), ‖y - x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
              have hci : |(y - x) j i| ≤ ‖y - x‖ :=
                (norm_le_pi_norm ((y - x) j) i).trans (norm_le_pi_norm (y - x) j)
              rw [← sq_abs ((y - x) j i)]
              exact sq_le_sq' (by linarith [abs_nonneg ((y - x) j i), norm_nonneg (y - x)]) hci
          _ = (d j : ℝ) * ‖y - x‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      calc ∑ j : Fin (k + 1), ∑ i : Fin (d j), ((y - x) j i) ^ 2
          ≤ ∑ j : Fin (k + 1), (d j : ℝ) * ‖y - x‖ ^ 2 := Finset.sum_le_sum fun j _ => h1 j
        _ = (∑ j : Fin (k + 1), (d j : ℝ)) * ‖y - x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ N * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [N]; linarith) (sq_nonneg _)
    calc ‖g y - g x‖
        ≤ Real.sqrt (blockSqNorm (g y - g x)) := norm_le_sqrt_blockSqNorm _
      _ ≤ Real.sqrt (4 * blockSqNorm (y - x)) := Real.sqrt_le_sqrt (hg_lip y x)
      _ ≤ Real.sqrt (4 * (N * ‖y - x‖ ^ 2)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq_xy (by norm_num))
      _ = 2 * Real.sqrt N * ‖y - x‖ := by
          rw [show 4 * (N * ‖y - x‖ ^ 2) = (2 * Real.sqrt N * ‖y - x‖) ^ 2 by
            rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring,
            Real.sqrt_sq (by positivity)]
      _ < ε := by
          have h := (lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt N)).mp hy
          linarith
  have hf_quad : ∀ x : BlockSpace d, |f x| ≤ |f 0| + blockSqNorm (g 0) + 4 * blockSqNorm x := by
    intro x
    have hlo := hf_sub_ineq 0 x
    have hhi := hf_sub_ineq x 0
    rw [sub_zero] at hlo
    rw [zero_sub, blockSqNorm_neg] at hhi
    have hcs0 : |blockInner (g 0) x| ≤ (blockSqNorm (g 0) + blockSqNorm x) / 2 := by
      have h := blockInner_sq_le (g 0) x
      have hsq : |blockInner (g 0) x| ^ 2 ≤ ((blockSqNorm (g 0) + blockSqNorm x) / 2) ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg (blockSqNorm (g 0) - blockSqNorm x)]
      exact le_of_sq_le_sq hsq (by linarith [blockSqNorm_nonneg (g 0), blockSqNorm_nonneg x])
    have hgx : blockSqNorm (g x) ≤ 2 * (blockSqNorm (g 0) + 4 * blockSqNorm x) := by
      have h1 : g x = (g x - g 0) + g 0 := by abel
      have h2 := blockSqNorm_add_le (g x - g 0) (g 0)
      have h3 := hg_lip x 0
      rw [sub_zero] at h3
      rw [h1]; linarith
    have hcsx : |blockInner (g x) (-x)| ≤ blockSqNorm (g 0) + 3 * blockSqNorm x := by
      have h := blockInner_sq_le (g x) (-x)
      rw [blockSqNorm_neg] at h
      have hsq : |blockInner (g x) (-x)| ^ 2 ≤ (blockSqNorm (g 0) + 3 * blockSqNorm x) ^ 2 := by
        rw [sq_abs]
        have h1 : blockSqNorm (g x) * blockSqNorm x ≤
            (2 * blockSqNorm (g 0) + 8 * blockSqNorm x) * blockSqNorm x :=
          mul_le_mul_of_nonneg_right (by linarith) (blockSqNorm_nonneg x)
        nlinarith [sq_nonneg (blockSqNorm (g 0) - blockSqNorm x), blockSqNorm_nonneg (g 0),
          blockSqNorm_nonneg x]
      exact le_of_sq_le_sq hsq (by linarith [blockSqNorm_nonneg (g 0), blockSqNorm_nonneg x])
    have hlo' : f 0 - f x ≤ |blockInner (g 0) x| + blockSqNorm x := by
      linarith [neg_abs_le (blockInner (g 0) x)]
    have hhi' : f x - f 0 ≤ |blockInner (g x) (-x)| + blockSqNorm x := by
      linarith [neg_abs_le (blockInner (g x) (-x))]
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (f 0), blockSqNorm_nonneg (g 0), blockSqNorm_nonneg x]
    · linarith [le_abs_self (f 0), blockSqNorm_nonneg (g 0), blockSqNorm_nonneg x]
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let N : ℝ := (∑ j : Fin (k + 1), (d j : ℝ)) + 1
    have hN_pos : 0 < N := by positivity
    let Lx : ℝ := Real.sqrt (blockSqNorm (g x)) + 3 * Real.sqrt N + 1
    have hLx_pos : 0 < Lx := by positivity
    refine ⟨min 1 (ε / (Lx * Real.sqrt N)), by positivity, fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have h1 : ‖y - x‖ < 1 := lt_of_lt_of_le hy (min_le_left _ _)
    have h2 : ‖y - x‖ < ε / (Lx * Real.sqrt N) := lt_of_lt_of_le hy (min_le_right _ _)
    have hsq_xy : blockSqNorm (y - x) ≤ N * ‖y - x‖ ^ 2 := by
      unfold blockSqNorm eucSqNorm
      have hstep : ∀ j : Fin (k + 1), ∑ i : Fin (d j), ((y - x) j i) ^ 2 ≤ (d j : ℝ) * ‖y - x‖ ^ 2 := by
        intro j
        calc ∑ i : Fin (d j), ((y - x) j i) ^ 2
            ≤ ∑ _i : Fin (d j), ‖y - x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
              have hci : |(y - x) j i| ≤ ‖y - x‖ :=
                (norm_le_pi_norm ((y - x) j) i).trans (norm_le_pi_norm (y - x) j)
              rw [← sq_abs ((y - x) j i)]
              exact sq_le_sq' (by linarith [abs_nonneg ((y - x) j i), norm_nonneg (y - x)]) hci
          _ = (d j : ℝ) * ‖y - x‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      calc ∑ j : Fin (k + 1), ∑ i : Fin (d j), ((y - x) j i) ^ 2
          ≤ ∑ j : Fin (k + 1), (d j : ℝ) * ‖y - x‖ ^ 2 := Finset.sum_le_sum fun j _ => hstep j
        _ = (∑ j : Fin (k + 1), (d j : ℝ)) * ‖y - x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ N * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [N]; linarith) (sq_nonneg _)
    have hlo := hf_sub_ineq x y
    have hhi := hf_sub_ineq y x
    have hsq_neg : blockSqNorm (x - y) = blockSqNorm (y - x) := by
      have : x - y = -(y - x) := by abel
      rw [this, blockSqNorm_neg]
    rw [hsq_neg] at hhi
    have hrt_xy : Real.sqrt (blockSqNorm (y - x)) ≤ Real.sqrt N * ‖y - x‖ := by
      have h := Real.sqrt_le_sqrt hsq_xy
      rwa [Real.sqrt_mul hN_pos.le, Real.sqrt_sq (norm_nonneg _)] at h
    have hcs1 : |blockInner (g x) (y - x)| ≤ Real.sqrt (blockSqNorm (g x)) * (Real.sqrt N * ‖y - x‖) := by
      have h := blockInner_sq_le (g x) (y - x)
      have hsq : |blockInner (g x) (y - x)| ^ 2 ≤ blockSqNorm (g x) * blockSqNorm (y - x) := by
        rwa [sq_abs]
      have hle := Real.le_sqrt_of_sq_le hsq
      rw [Real.sqrt_mul (blockSqNorm_nonneg _)] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left hrt_xy (Real.sqrt_nonneg _))
    have hcs2 : |blockInner (g y) (x - y)| ≤
        (Real.sqrt (blockSqNorm (g x)) + 2 * Real.sqrt N * ‖y - x‖) * (Real.sqrt N * ‖y - x‖) := by
      have hgy : Real.sqrt (blockSqNorm (g y)) ≤ Real.sqrt (blockSqNorm (g x)) + 2 * Real.sqrt N * ‖y - x‖ := by
        have htri : Real.sqrt (blockSqNorm (g y)) ≤ Real.sqrt (blockSqNorm (g x)) + Real.sqrt (blockSqNorm (g y - g x)) := by
          have hnn1 : 0 ≤ blockSqNorm (g x) := blockSqNorm_nonneg _
          have hnn2 : 0 ≤ blockSqNorm (g y - g x) := blockSqNorm_nonneg _
          rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
          apply Real.sqrt_le_sqrt
          have hadd : g y = g x + (g y - g x) := by abel
          conv_lhs => rw [hadd, blockSqNorm_add]
          have hcs := Real.le_sqrt_of_sq_le (blockInner_sq_le (g x) (g y - g x))
          rw [Real.sqrt_mul hnn1] at hcs
          nlinarith [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
        have hgl : Real.sqrt (blockSqNorm (g y - g x)) ≤ 2 * (Real.sqrt N * ‖y - x‖) := by
          calc Real.sqrt (blockSqNorm (g y - g x))
              ≤ Real.sqrt (4 * blockSqNorm (y - x)) := Real.sqrt_le_sqrt (hg_lip y x)
            _ = 2 * Real.sqrt (blockSqNorm (y - x)) := by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            _ ≤ 2 * (Real.sqrt N * ‖y - x‖) := mul_le_mul_of_nonneg_left hrt_xy (by norm_num)
        linarith
      have hcs := blockInner_sq_le (g y) (x - y)
      have hsq : |blockInner (g y) (x - y)| ^ 2 ≤ blockSqNorm (g y) * blockSqNorm (x - y) := by
        rwa [sq_abs]
      have h := Real.le_sqrt_of_sq_le hsq
      rw [Real.sqrt_mul (blockSqNorm_nonneg _), hsq_neg] at h
      exact h.trans (mul_le_mul hgy hrt_xy (Real.sqrt_nonneg _) (by positivity))
    have hsq_bd : blockSqNorm (y - x) ≤ Real.sqrt N * (Real.sqrt N * ‖y - x‖) := by
      have : Real.sqrt N * (Real.sqrt N * ‖y - x‖) = N * ‖y - x‖ := by
        rw [← mul_assoc, Real.mul_self_sqrt hN_pos.le]
      rw [this]
      have hsq_le : ‖y - x‖ ^ 2 ≤ ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
      nlinarith
    have habs_f : |f y - f x| ≤ Lx * (Real.sqrt N * ‖y - x‖) := by
      rw [abs_le]
      have hlo1 := (abs_le.mp hcs1).1
      have hhi1 := (abs_le.mp hcs2).1
      have h1' : 2 * Real.sqrt N * ‖y - x‖ ≤ 2 * Real.sqrt N := by nlinarith [Real.sqrt_nonneg N]
      have h2' : (2 * Real.sqrt N * ‖y - x‖) * (Real.sqrt N * ‖y - x‖) ≤
          (2 * Real.sqrt N) * (Real.sqrt N * ‖y - x‖) :=
        mul_le_mul_of_nonneg_right h1' (by positivity)
      constructor
      · dsimp only [Lx]; nlinarith [Real.sqrt_nonneg N, norm_nonneg (y - x)]
      · dsimp only [Lx]; nlinarith [Real.sqrt_nonneg N, norm_nonneg (y - x)]
    have hlt := (lt_div_iff₀ (by positivity : 0 < Lx * Real.sqrt N)).mp h2
    rw [Real.norm_eq_abs]
    nlinarith
  exact ⟨hg_cont, hf_cont, hf_quad⟩

/-- **Section 2, Step 1 (Midpoint potential `f` and `eq:mid`):**
Given a proper l.s.c. convex `φ : BlockSpace d → EReal` with `b ∈ ∂φ(a)` `π`-a.e. for an
optimal coupling `π` of `P` and `M` with cost `W² = w2SqBlock P M`, there exists a `C¹`
function `f : BlockSpace d → ℝ` with gradient `g : BlockSpace d → BlockSpace d` such that:
- `g` is `2`-Lipschitz (`blockSqNorm (g x - g y) ≤ 4 * blockSqNorm (x - y)`),
- `f` is `C¹` with directional derivative `blockInner (g x) v`,
- `∫ f ∂P - ∫ f ∂M ≥ W² / 2`,
- `∫ blockSqNorm (g y) ∂M ≤ 4 * W²`. -/
theorem midpoint_potential_exists
    {k : ℕ} {d : Fin (k + 1) → ℕ}
    {P M : Measure (BlockSpace d)}
    (hP : IsProbabilityMeasure P) (hM : IsProbabilityMeasure M)
    (hP2 : Integrable (fun x => blockSqNorm x) P)
    (hM2 : Integrable (fun x => blockSqNorm x) M)
    (π : Measure (BlockSpace d × BlockSpace d)) (φ : BlockSpace d → EReal)
    (hπ : IsProbabilityMeasure π)
    (hπ1 : π.map Prod.fst = P) (hπ2 : π.map Prod.snd = M)
    (hπint : Integrable (fun z => blockSqNorm (z.1 - z.2)) π)
    (hπopt : (∫ z, blockSqNorm (z.1 - z.2) ∂π) = w2SqBlock P M)
    (hφbot : ∀ x, φ x ≠ ⊥) (_hφtop : ∃ x₀, φ x₀ ≠ ⊤)
    (hφlsc : LowerSemicontinuous φ)
    (hφconv : Convex ℝ {p : BlockSpace d × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hsub : ∀ᵐ z ∂π, φ z.1 ≠ ⊤ ∧
      ∀ y : BlockSpace d, ((φ z.1).toReal + blockInner z.2 (y - z.1) : EReal) ≤ φ y) :
    ∃ (f : BlockSpace d → ℝ) (g : BlockSpace d → BlockSpace d),
      (∀ x v : BlockSpace d,
        HasDerivAt (fun t : ℝ => f (x + t • v)) (blockInner (g x) v) 0) ∧
      (∀ x y : BlockSpace d, blockSqNorm (g x - g y) ≤ 4 * blockSqNorm (x - y)) ∧
      Integrable f P ∧ Integrable f M ∧
      Integrable (fun y => blockSqNorm (g y)) M ∧
      w2SqBlock P M / 2 ≤ (∫ x, f x ∂P) - (∫ y, f y ∂M) ∧
      (∫ y, blockSqNorm (g y) ∂M) ≤ 4 * w2SqBlock P M := by
  have : IsProbabilityMeasure π := hπ
  have : IsProbabilityMeasure P := hP
  have : IsProbabilityMeasure M := hM
  -- 1. Extract one anchor point `(a₀, b₀)` with `b₀ ∈ ∂φ(a₀)`
  have hanchor : ∃ p : BlockSpace d × BlockSpace d,
      φ p.1 ≠ ⊤ ∧ ∀ y : BlockSpace d, ((φ p.1).toReal + blockInner p.2 (y - p.1) : EReal) ≤ φ y :=
    hsub.exists
  rcases hanchor with ⟨⟨a₀, b₀⟩, ha₀_top, ha₀_sub⟩
  -- 2. Existence of proximal minimizer `J(z)` for every `z : BlockSpace d`
  have hprox_exists : ∀ z : BlockSpace d, ∃ u : BlockSpace d,
      φ u ≠ ⊤ ∧ ∀ y : BlockSpace d, ((φ u).toReal + blockInner (z - u) (y - u) : EReal) ≤ φ y :=
    proximal_moreau_exists hφbot hφlsc hφconv ha₀_top ha₀_sub
  -- Choose `J : BlockSpace d → BlockSpace d` via `Classical.choose`
  let J : BlockSpace d → BlockSpace d := fun z => Classical.choose (hprox_exists z)
  have hJ_top : ∀ z, φ (J z) ≠ ⊤ := fun z => (Classical.choose_spec (hprox_exists z)).1
  have hJ_sub : ∀ z y, ((φ (J z)).toReal + blockInner (z - J z) (y - J z) : EReal) ≤ φ y :=
    fun z => (Classical.choose_spec (hprox_exists z)).2
  -- 3. Firm nonexpansiveness of `J` and `1`-Lipschitzness of `2 J - I`
  have hJ_firm : ∀ z₁ z₂ : BlockSpace d,
      blockSqNorm (J z₁ - J z₂) ≤ blockInner (z₁ - z₂) (J z₁ - J z₂) := by
    intro z₁ z₂
    have h1 := hJ_sub z₁ (J z₂)
    have h2 := hJ_sub z₂ (J z₁)
    rw [← EReal.coe_toReal (hJ_top z₂) (hφbot (J z₂))] at h1
    rw [← EReal.coe_toReal (hJ_top z₁) (hφbot (J z₁))] at h2
    have hr1 := EReal.coe_le_coe_iff.mp h1
    have hr2 := EReal.coe_le_coe_iff.mp h2
    have hsum : blockInner (z₁ - J z₁) (J z₂ - J z₁) + blockInner (z₂ - J z₂) (J z₁ - J z₂) ≤ 0 := by
      linarith
    have hid : blockInner (z₁ - J z₁) (J z₂ - J z₁) + blockInner (z₂ - J z₂) (J z₁ - J z₂) =
        blockSqNorm (J z₁ - J z₂) - blockInner (z₁ - z₂) (J z₁ - J z₂) := by
      simp only [blockInner_sub_left, blockInner_sub_right, blockSqNorm_sub, blockInner_self,
        blockInner_comm (J z₂) (J z₁)]
      ring
    linarith
  have hJ_lip : ∀ z₁ z₂ : BlockSpace d, blockSqNorm (J z₁ - J z₂) ≤ blockSqNorm (z₁ - z₂) := by
    intro z₁ z₂
    have hf := hJ_firm z₁ z₂
    have hcs := blockInner_sq_le (z₁ - z₂) (J z₁ - J z₂)
    have hnn := blockSqNorm_nonneg (J z₁ - J z₂)
    have h1 := mul_self_le_mul_self hnn hf
    rw [← sq, ← sq] at h1
    have h2 := h1.trans hcs
    by_cases h0 : blockSqNorm (J z₁ - J z₂) = 0
    · linarith [blockSqNorm_nonneg (z₁ - z₂)]
    · exact le_of_mul_le_mul_right (by linarith [sq (blockSqNorm (J z₁ - J z₂))])
        (lt_of_le_of_ne hnn (Ne.symm h0))
  have h2J_lip : ∀ z₁ z₂ : BlockSpace d,
      blockSqNorm (((2 : ℝ) • J z₁ - z₁) - ((2 : ℝ) • J z₂ - z₂)) ≤ blockSqNorm (z₁ - z₂) := by
    intro z₁ z₂
    have heq : ((2 : ℝ) • J z₁ - z₁) - ((2 : ℝ) • J z₂ - z₂) = (2 : ℝ) • (J z₁ - J z₂) - (z₁ - z₂) := by
      ext j i; simp [Pi.sub_apply, Pi.smul_apply]; ring
    rw [heq, blockSqNorm_sub, blockSqNorm_smul, blockInner_smul_left]
    have hf := hJ_firm z₁ z₂
    rw [blockInner_comm] at hf
    linarith
  -- 4. Define `f` and `g`
  let f : BlockSpace d → ℝ := fun x =>
    blockInner ((2 : ℝ) • x) (J ((2 : ℝ) • x)) - (φ (J ((2 : ℝ) • x))).toReal -
      (1 / 2) * blockSqNorm (J ((2 : ℝ) • x)) - blockSqNorm x
  let g : BlockSpace d → BlockSpace d := fun x => (2 : ℝ) • J ((2 : ℝ) • x) - (2 : ℝ) • x
  have hg_lip : ∀ x y : BlockSpace d, blockSqNorm (g x - g y) ≤ 4 * blockSqNorm (x - y) := by
    intro x y
    have h := h2J_lip ((2 : ℝ) • x) ((2 : ℝ) • y)
    have hdiff : (2 : ℝ) • x - (2 : ℝ) • y = (2 : ℝ) • (x - y) := by
      ext j i; simp [Pi.sub_apply, Pi.smul_apply]; ring
    rw [hdiff, blockSqNorm_smul] at h
    norm_num at h
    exact h
  -- Directional derivative `HasDerivAt (fun t => f (x + t • v)) (blockInner (g x) v) 0`
  have hf_sub_ineq : ∀ x x' : BlockSpace d,
      blockInner (g x) (x' - x) - blockSqNorm (x' - x) ≤ f x' - f x := by
    intro x x'
    have hsub1 := hJ_sub ((2 : ℝ) • x') (J ((2 : ℝ) • x))
    rw [← EReal.coe_toReal (hJ_top ((2 : ℝ) • x)) (hφbot (J ((2 : ℝ) • x)))] at hsub1
    have hr := EReal.coe_le_coe_iff.mp hsub1
    -- Algebra: `f x' + |x'|² - (f x + |x|²) ≥ ⟨2 J(2x), x' - x⟩`
    have h1 : blockInner ((2 : ℝ) • J ((2 : ℝ) • x)) (x' - x) ≤
        (f x' + blockSqNorm x') - (f x + blockSqNorm x) := by
      dsimp only [f]
      have hsq : blockSqNorm (J ((2 : ℝ) • x') - J ((2 : ℝ) • x)) =
          blockSqNorm (J ((2 : ℝ) • x')) - 2 * blockInner (J ((2 : ℝ) • x')) (J ((2 : ℝ) • x)) +
            blockSqNorm (J ((2 : ℝ) • x)) := blockSqNorm_sub _ _
      have hnn : 0 ≤ blockSqNorm (J ((2 : ℝ) • x') - J ((2 : ℝ) • x)) := blockSqNorm_nonneg _
      simp only [blockInner_sub_left, blockInner_sub_right, blockInner_smul_left, blockInner_self] at hr ⊢
      rw [blockInner_comm (J ((2 : ℝ) • x')) (J ((2 : ℝ) • x))] at hr hsq
      rw [blockInner_comm (J ((2 : ℝ) • x)) x', blockInner_comm (J ((2 : ℝ) • x)) x]
      linarith
    have h2 : blockSqNorm x' - blockSqNorm x =
        blockInner ((2 : ℝ) • x) (x' - x) + blockSqNorm (x' - x) := by
      have : x' = x + (x' - x) := by abel
      conv_lhs => lhs; rw [this]
      rw [blockSqNorm_add, blockInner_smul_left]; ring
    have h3 : blockInner (g x) (x' - x) =
        blockInner ((2 : ℝ) • J ((2 : ℝ) • x)) (x' - x) - blockInner ((2 : ℝ) • x) (x' - x) := by
      dsimp only [g]; rw [blockInner_sub_left]
    linarith
  have hf_deriv : ∀ x v : BlockSpace d,
      HasDerivAt (fun t : ℝ => f (x + t • v)) (blockInner (g x) v) 0 := by
    intro x v
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ t : ℝ, t ≠ 0 →
        |t⁻¹ * (f (x + t • v) - f x) - blockInner (g x) v| ≤ 3 * |t| * blockSqNorm v := by
      intro t ht
      have hlo := hf_sub_ineq x (x + t • v)
      have hhi := hf_sub_ineq (x + t • v) x
      have hsub1 : (x + t • v) - x = t • v := by abel
      have hsub2 : x - (x + t • v) = (-t) • v := by ext j i; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      rw [hsub1, blockInner_smul_right, blockSqNorm_smul] at hlo
      rw [hsub2, blockInner_smul_right, blockSqNorm_smul] at hhi
      have hnn_v : 0 ≤ blockSqNorm v := blockSqNorm_nonneg v
      have hlip_t : |blockInner (g (x + t • v) - g x) v| ≤ 2 * |t| * blockSqNorm v := by
        have hcs := blockInner_sq_le (g (x + t • v) - g x) v
        have hgl := hg_lip (x + t • v) x
        rw [hsub1, blockSqNorm_smul] at hgl
        have hsq : |blockInner (g (x + t • v) - g x) v| ^ 2 ≤ (2 * |t| * blockSqNorm v) ^ 2 := by
          rw [sq_abs]
          have : (2 * |t| * blockSqNorm v) ^ 2 = 4 * t ^ 2 * blockSqNorm v * blockSqNorm v := by
            rw [mul_pow, mul_pow, sq_abs]; ring
          rw [this]
          nlinarith [hcs, hgl, hnn_v]
        exact le_of_sq_le_sq hsq (by positivity)
      have hdiff_in : blockInner (g (x + t • v)) v - blockInner (g x) v =
          blockInner (g (x + t • v) - g x) v := (blockInner_sub_left (g (x + t • v)) (g x) v).symm
      have h1 : -(t ^ 2 * blockSqNorm v) ≤ f (x + t • v) - f x - t * blockInner (g x) v := by linarith
      have h2 : f (x + t • v) - f x - t * blockInner (g x) v ≤
          t * blockInner (g (x + t • v) - g x) v + t ^ 2 * blockSqNorm v := by
        have hsqn : (-t) ^ 2 = t ^ 2 := by ring
        have hmuln : (-t) * blockInner (g (x + t • v)) v = -(t * blockInner (g (x + t • v)) v) := by ring
        have hmuld : t * blockInner (g (x + t • v) - g x) v =
            t * blockInner (g (x + t • v)) v - t * blockInner (g x) v := by rw [← hdiff_in]; ring
        linarith
      have habs_num : |f (x + t • v) - f x - t * blockInner (g x) v| ≤
          3 * t ^ 2 * blockSqNorm v := by
        rw [abs_le]
        have hprod : |t * blockInner (g (x + t • v) - g x) v| ≤ 2 * t ^ 2 * blockSqNorm v := by
          rw [abs_mul]
          have := mul_le_mul_of_nonneg_left hlip_t (abs_nonneg t)
          have hrhs : |t| * (2 * |t| * blockSqNorm v) = 2 * t ^ 2 * blockSqNorm v := by
            rw [show |t| * (2 * |t| * blockSqNorm v) = 2 * (|t| ^ 2) * blockSqNorm v by ring, sq_abs]
          linarith
        have hlow : -(2 * t ^ 2 * blockSqNorm v) ≤ t * blockInner (g (x + t • v) - g x) v :=
          (abs_le.mp hprod).1
        have hhigh : t * blockInner (g (x + t • v) - g x) v ≤ 2 * t ^ 2 * blockSqNorm v :=
          (abs_le.mp hprod).2
        constructor <;> nlinarith [sq_nonneg t, blockSqNorm_nonneg v]
      have hrew : t⁻¹ * (f (x + t • v) - f x) - blockInner (g x) v =
          t⁻¹ * (f (x + t • v) - f x - t * blockInner (g x) v) := by
        field_simp [ht]
      rw [hrew, abs_mul, abs_inv]
      have hmul := mul_le_mul_of_nonneg_left habs_num (inv_nonneg.mpr (abs_nonneg t))
      have hrhs : |t|⁻¹ * (3 * t ^ 2 * blockSqNorm v) = 3 * |t| * blockSqNorm v := by
        rw [← sq_abs t]; field_simp [(abs_pos.mpr ht).ne']
      linarith
    have hzero : Tendsto (fun t : ℝ => 3 * |t| * blockSqNorm v) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Continuous (fun t : ℝ => 3 * |t| * blockSqNorm v) := by fun_prop
      simpa using (h1.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, smul_eq_mul, zero_add, zero_smul, add_zero]
    exact hbd t ht
  -- 5. Quadratic growth & continuity of `f` and `g` ⇒ integrability under `P` and `M`
  obtain ⟨hg_cont, hf_cont, hf_quad⟩ := continuous_of_sub_ineq hg_lip hf_sub_ineq
  have hfP : Integrable f P :=
    ((integrable_const (|f 0| + blockSqNorm (g 0))).add (hP2.const_mul 4)).mono'
      hf_cont.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hf_quad x)
  have hfM : Integrable f M :=
    ((integrable_const (|f 0| + blockSqNorm (g 0))).add (hM2.const_mul 4)).mono'
      hf_cont.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hf_quad x)
  have hgM : Integrable (fun y => blockSqNorm (g y)) M := by
    refine ((integrable_const (2 * blockSqNorm (g 0))).add (hM2.const_mul 8)).mono'
      (continuous_blockSqNorm.comp hg_cont).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (blockSqNorm_nonneg _)]
    have h1 : g y = (g y - g 0) + g 0 := by abel
    have h2 := blockSqNorm_add_le (g y - g 0) (g 0)
    have h3 := hg_lip y 0
    rw [sub_zero] at h3
    rw [h1]; dsimp only [Pi.add_apply]; linarith
  -- 6. Midpoint identity & segment FTC on `π`-a.e. `(a, b)` with `b ∈ ∂φ(a)`
  have hmid_pt : ∀ a b : BlockSpace d,
      φ a ≠ ⊤ → (∀ y : BlockSpace d, ((φ a).toReal + blockInner b (y - a) : EReal) ≤ φ y) →
      (1 / 2) * blockSqNorm (a - b) ≤ f a - f b ∧ blockSqNorm (g b) ≤ 4 * blockSqNorm (a - b) :=
    midpoint_potential_pointwise hφbot hJ_top hJ_sub (fun _ => rfl) hg_lip hg_cont hf_deriv
  -- 7. Integrate both inequalities against `π`
  have hf1_int : Integrable (fun z : BlockSpace d × BlockSpace d => f z.1) π :=
    (integrable_map_measure hf_cont.aestronglyMeasurable measurable_fst.aemeasurable).mp (by rwa [hπ1])
  have hf2_int : Integrable (fun z : BlockSpace d × BlockSpace d => f z.2) π :=
    (integrable_map_measure hf_cont.aestronglyMeasurable measurable_snd.aemeasurable).mp (by rwa [hπ2])
  have hg2_int : Integrable (fun z : BlockSpace d × BlockSpace d => blockSqNorm (g z.2)) π :=
    (integrable_map_measure (continuous_blockSqNorm.comp hg_cont).aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rwa [hπ2])
  have h1_int : w2SqBlock P M / 2 ≤ (∫ x, f x ∂P) - (∫ y, f y ∂M) := by
    have hmono : (∫ z, (1 / 2) * blockSqNorm (z.1 - z.2) ∂π) ≤ ∫ z, (f z.1 - f z.2) ∂π := by
      refine integral_mono_ae (hπint.const_mul (1 / 2)) (hf1_int.sub hf2_int) ?_
      filter_upwards [hsub] with z hz
      exact (hmid_pt z.1 z.2 hz.1 hz.2).1
    rw [integral_const_mul, hπopt, integral_sub hf1_int hf2_int,
      ← integral_map measurable_fst.aemeasurable hf_cont.aestronglyMeasurable, hπ1,
      ← integral_map measurable_snd.aemeasurable hf_cont.aestronglyMeasurable, hπ2] at hmono
    linarith
  have h2_int : (∫ y, blockSqNorm (g y) ∂M) ≤ 4 * w2SqBlock P M := by
    have hmono : (∫ z, blockSqNorm (g z.2) ∂π) ≤ ∫ z, 4 * blockSqNorm (z.1 - z.2) ∂π := by
      refine integral_mono_ae hg2_int (hπint.const_mul 4) ?_
      filter_upwards [hsub] with z hz
      exact (hmid_pt z.1 z.2 hz.1 hz.2).2
    rw [integral_const_mul, hπopt,
      ← integral_map (f := fun y : BlockSpace d => blockSqNorm (g y)) measurable_snd.aemeasurable
        (continuous_blockSqNorm.comp hg_cont).aestronglyMeasurable,
      hπ2] at hmono
    exact hmono
  exact ⟨f, g, hf_deriv, hg_lip, hfP, hfM, hgM, h1_int, h2_int⟩

/-! ### Section 2, Steps 2–4: ANOVA / Bernoulli decomposition (`block_decomposition_bounds`) -/

private def maskVec {k : ℕ} {d : Fin (k + 1) → ℕ} (S : Finset (Fin k))
    (x y : BlockSpace d) : BlockSpace d :=
  Fin.cases (x 0) (fun i => if i ∈ S then x i.succ else y i.succ)

private def projVec {k : ℕ} {d : Fin (k + 1) → ℕ} (S : Finset (Fin k))
    (v : BlockSpace d) : BlockSpace d :=
  Fin.cases (v 0) (fun i => if i ∈ S then v i.succ else 0)

private lemma maskVec_zero {k : ℕ} {d : Fin (k + 1) → ℕ} (S : Finset (Fin k))
    (x y : BlockSpace d) : maskVec S x y 0 = x 0 := rfl

private lemma maskVec_succ {k : ℕ} {d : Fin (k + 1) → ℕ} (S : Finset (Fin k))
    (x y : BlockSpace d) (i : Fin k) :
    maskVec S x y i.succ = if i ∈ S then x i.succ else y i.succ := rfl

private lemma projVec_zero {k : ℕ} {d : Fin (k + 1) → ℕ} (S : Finset (Fin k))
    (v : BlockSpace d) : projVec S v 0 = v 0 := rfl

private lemma projVec_succ {k : ℕ} {d : Fin (k + 1) → ℕ} (S : Finset (Fin k))
    (v : BlockSpace d) (i : Fin k) :
    projVec S v i.succ = if i ∈ S then v i.succ else 0 := rfl

private lemma maskVec_univ {k : ℕ} {d : Fin (k + 1) → ℕ} (x y : BlockSpace d) :
    maskVec Finset.univ x y = x := by
  funext j; refine Fin.cases rfl (fun i => by simp [maskVec]) j

private lemma maskVec_add_smul {k : ℕ} {d : Fin (k + 1) → ℕ} (S : Finset (Fin k))
    (x v y : BlockSpace d) (t : ℝ) :
    maskVec S (x + t • v) y = maskVec S x y + t • projVec S v := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · funext l; simp [maskVec, projVec, Pi.add_apply, Pi.smul_apply]
  · funext l; by_cases hi : i ∈ S <;> simp [maskVec, projVec, hi, Pi.add_apply, Pi.smul_apply]

private lemma maskVec_sub_eq_projVec {k : ℕ} {d : Fin (k + 1) → ℕ} (S : Finset (Fin k))
    (x x' y : BlockSpace d) :
    maskVec S x y - maskVec S x' y = projVec S (x - x') := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · funext l; simp [maskVec, projVec, Pi.sub_apply]
  · funext l; by_cases hi : i ∈ S <;> simp [maskVec, projVec, hi, Pi.sub_apply]

private lemma blockInner_projVec_right {k : ℕ} {d : Fin (k + 1) → ℕ} (S : Finset (Fin k))
    (w v : BlockSpace d) :
    blockInner w (projVec S v) = blockInner (projVec S w) v := by
  unfold blockInner
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [projVec, hi, eucInner]

private lemma blockSqNorm_projVec_le {k : ℕ} {d : Fin (k + 1) → ℕ} (S : Finset (Fin k))
    (w : BlockSpace d) :
    blockSqNorm (projVec S w) ≤ blockSqNorm w := by
  unfold blockSqNorm
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : i ∈ S
  · simp [projVec, hi]
  · simp [projVec, hi, eucSqNorm_zero, eucSqNorm_nonneg]

private lemma continuous_maskVec {k : ℕ} {d : Fin (k + 1) → ℕ} (S : Finset (Fin k)) :
    Continuous (fun p : BlockSpace d × BlockSpace d => maskVec S p.1 p.2) := by
  refine continuous_pi fun j => ?_
  cases j using Fin.cases with
  | zero =>
    change Continuous (fun p : BlockSpace d × BlockSpace d => p.1 0)
    exact (continuous_apply (0 : Fin (k + 1))).comp continuous_fst
  | succ i =>
    by_cases hi : i ∈ S
    · have h : (fun p : BlockSpace d × BlockSpace d => maskVec S p.1 p.2 i.succ) = fun p => p.1 i.succ := by
        funext p; simp [maskVec, hi]
      rw [h]; exact (continuous_apply i.succ).comp continuous_fst
    · have h : (fun p : BlockSpace d × BlockSpace d => maskVec S p.1 p.2 i.succ) = fun p => p.2 i.succ := by
        funext p; simp [maskVec, hi]
      rw [h]; exact (continuous_apply i.succ).comp continuous_snd

private lemma continuous_projVec {k : ℕ} {d : Fin (k + 1) → ℕ} (S : Finset (Fin k)) :
    Continuous (projVec (d := d) S) := by
  refine continuous_pi fun j => Fin.cases ?_ (fun i => ?_) j
  · exact continuous_apply 0
  · by_cases hi : i ∈ S
    · simpa [projVec, hi] using continuous_apply i.succ
    · simpa [projVec, hi] using continuous_const

private lemma blockSqNorm_maskVec_le {k : ℕ} {d : Fin (k + 1) → ℕ} (S : Finset (Fin k))
    (x y : BlockSpace d) :
    blockSqNorm (maskVec S x y) ≤ blockSqNorm x + blockSqNorm y := by
  unfold blockSqNorm
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : eucSqNorm (maskVec S x y 0) ≤ eucSqNorm (x 0) + eucSqNorm (y 0) := by
    simp [maskVec, eucSqNorm_nonneg]
  have hs : ∑ i : Fin k, eucSqNorm (maskVec S x y i.succ) ≤
      (∑ i : Fin k, eucSqNorm (x i.succ)) + (∑ i : Fin k, eucSqNorm (y i.succ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [maskVec, hi, eucSqNorm_nonneg]
  linarith

private lemma maskVec_update_not_mem {k : ℕ} {d : Fin (k + 1) → ℕ} {S : Finset (Fin k)}
    {i : Fin k} (hi : i ∉ S) (x y : BlockSpace d) (z : Vec (d i.succ)) :
    maskVec S (Function.update x i.succ z) y = maskVec S x y := by
  funext j
  refine Fin.cases ?_ (fun m => ?_) j
  · funext l; simp [maskVec, Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · funext l
    by_cases hm : m ∈ S
    · have hne : m.succ ≠ i.succ := fun h => hi (Fin.succ_injective _ h ▸ hm)
      simp [maskVec, hm, Function.update_of_ne hne]
    · simp [maskVec, hm]

private lemma maskVec_update_mem {k : ℕ} {d : Fin (k + 1) → ℕ} {S : Finset (Fin k)}
    {i : Fin k} (hi : i ∈ S) (x y : BlockSpace d) (z : Vec (d i.succ)) :
    maskVec S (Function.update x i.succ z) y =
      maskVec (S.erase i) x (Function.update y i.succ z) := by
  funext j
  refine Fin.cases ?_ (fun m => ?_) j
  · funext l; simp [maskVec, Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · funext l
    by_cases hmi : m = i
    · subst hmi; simp [maskVec, hi]
    · have hne : m.succ ≠ i.succ := fun h => hmi (Fin.succ_injective _ h)
      by_cases hm : m ∈ S
      · simp [maskVec, hm, hmi, Function.update_of_ne hne]
      · simp [maskVec, hm, hmi, Function.update_of_ne hne]

private lemma measurable_update_block {k : ℕ} {d : Fin (k + 1) → ℕ} (i : Fin k) :
    Measurable (fun p : BlockSpace d × Vec (d i.succ) => Function.update p.1 i.succ p.2) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases hj : j = i.succ
  · subst hj; simpa using (measurable_snd : Measurable (Prod.snd : BlockSpace d × Vec (d i.succ) → Vec (d i.succ)))
  · have h : (fun p : BlockSpace d × Vec (d i.succ) => Function.update p.1 i.succ p.2 j) = fun p => p.1 j := by
      funext p; exact Function.update_of_ne hj _ _
    rw [h]; exact (measurable_pi_apply j).comp measurable_fst

/-- Replacing block `i.succ` in `M = targetProdLaw P M_fac` by an independent draw from `M_fac i`
leaves `M` invariant. -/
private lemma targetProdLaw_update_invariant {k : ℕ} {d : Fin (k + 1) → ℕ}
    {P : Measure (BlockSpace d)} {M_fac : (i : Fin k) → Measure (Vec (d i.succ))}
    (hP : IsProbabilityMeasure P) (hM : ∀ i, IsProbabilityMeasure (M_fac i)) (i : Fin k) :
    ((targetProdLaw P M_fac).prod (M_fac i)).map
      (fun p : BlockSpace d × Vec (d i.succ) => Function.update p.1 i.succ p.2) =
      targetProdLaw P M_fac := by
  have : IsProbabilityMeasure P := hP
  have hP0 : IsProbabilityMeasure (blockMargin P 0) :=
    isProbabilityMeasure_map_of_measurable P (measurable_pi_apply 0)
  have hAll : ∀ j : Fin (k + 1),
      IsProbabilityMeasure (Fin.cons (α := fun j => Measure (Vec (d j))) (blockMargin P 0) M_fac j) := fun j => by
    cases j using Fin.cases with
    | zero => exact hP0
    | succ i => exact hM i
  have : IsProbabilityMeasure (M_fac i) := hM i
  let M := targetProdLaw P M_fac
  have : IsProbabilityMeasure M := by unfold M targetProdLaw; infer_instance
  let Φ : BlockSpace d × Vec (d i.succ) → BlockSpace d := fun p => Function.update p.1 i.succ p.2
  have hΦ : Measurable Φ := measurable_update_block i
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hs)]
  have hpre : Φ ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s i.succ Set.univ)) ×ˢ (s i.succ) := by
    ext ⟨y, z⟩
    simp only [Φ, mem_preimage, mem_univ_pi, mem_prod, mem_univ]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i.succ⟩
      by_cases hj : j = i.succ
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i.succ
      · subst hj; simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [hpre, Measure.prod_prod]
  have hmeas_upd : ∀ j : Fin (k + 1), MeasurableSet (Function.update s i.succ Set.univ j) := fun j => by
    by_cases hj : j = i.succ
    · subst hj; simp
    · simpa [Function.update_of_ne hj] using hs j
  change Measure.pi (Fin.cons (blockMargin P 0) M_fac)
      (Set.univ.pi (Function.update s i.succ Set.univ)) * M_fac i (s i.succ) = _
  rw [Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i.succ),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i.succ)]
  simp only [Function.update_self, measure_univ, one_mul, Fin.cons_succ]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Pushing `P × M` through `maskVec ∅` yields `M = targetProdLaw P M_fac`. -/
private lemma prod_map_maskVec_empty {k : ℕ} {d : Fin (k + 1) → ℕ}
    {P : Measure (BlockSpace d)} {M_fac : (i : Fin k) → Measure (Vec (d i.succ))}
    (hP : IsProbabilityMeasure P) (hM : ∀ i, IsProbabilityMeasure (M_fac i)) :
    (P.prod (targetProdLaw P M_fac)).map
      (fun p : BlockSpace d × BlockSpace d => maskVec ∅ p.1 p.2) =
      targetProdLaw P M_fac := by
  have : IsProbabilityMeasure P := hP
  have hP0 : IsProbabilityMeasure (blockMargin P 0) :=
    isProbabilityMeasure_map_of_measurable P (measurable_pi_apply 0)
  have hAll : ∀ j : Fin (k + 1),
      IsProbabilityMeasure (Fin.cons (α := fun j => Measure (Vec (d j))) (blockMargin P 0) M_fac j) := fun j => by
    cases j using Fin.cases with
    | zero => exact hP0
    | succ i => exact hM i
  have : IsProbabilityMeasure (targetProdLaw P M_fac) := by unfold targetProdLaw; infer_instance
  let Φ : BlockSpace d × BlockSpace d → BlockSpace d := fun p => maskVec ∅ p.1 p.2
  have hΦ : Measurable Φ := (continuous_maskVec ∅).measurable
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hs)]
  have hpre : Φ ⁻¹' Set.univ.pi s =
      ((fun x : BlockSpace d => x 0) ⁻¹' s 0) ×ˢ
        (Set.univ.pi (Function.update s 0 Set.univ)) := by
    ext ⟨x, y⟩
    simp only [Φ, mem_preimage, mem_univ_pi, mem_prod, mem_univ]
    constructor
    · intro h
      refine ⟨by simpa [maskVec] using h 0, fun j => ?_⟩
      refine Fin.cases (by simp) (fun i => by
        simpa [maskVec, Function.update_of_ne (Fin.succ_ne_zero i)] using h i.succ) j
    · rintro ⟨h1, h2⟩ j
      refine Fin.cases (by simpa [maskVec] using h1) (fun i => by
        simpa [maskVec, Function.update_of_ne (Fin.succ_ne_zero i)] using h2 i.succ) j
  rw [hpre, Measure.prod_prod]
  change P ((fun x : BlockSpace d => x 0) ⁻¹' s 0) *
      Measure.pi (Fin.cons (blockMargin P 0) M_fac) (Set.univ.pi (Function.update s 0 Set.univ)) = _
  rw [Measure.pi_pi, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Function.update_self, measure_univ, one_mul, Fin.cons_zero, Fin.cons_succ]
  congr 1
  unfold blockMargin; rw [Measure.map_apply (measurable_pi_apply 0) (hs 0)]

/-- Bochner integral Jensen inequality for `blockSqNorm` under a probability measure `μ`. -/
private lemma blockSqNorm_integral_le {k : ℕ} {d : Fin (k + 1) → ℕ}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {w : α → BlockSpace d}
    (hw : Integrable w μ) (hw2 : Integrable (fun a => blockSqNorm (w a)) μ) :
    blockSqNorm (∫ a, w a ∂μ) ≤ ∫ a, blockSqNorm (w a) ∂μ := by
  let m : BlockSpace d := ∫ a, w a ∂μ
  have hinner_eq : blockSqNorm m = ∫ a, blockInner m (w a) ∂μ := by
    rw [← blockInner_self]
    unfold blockInner eucInner
    have hcoord : ∀ (j : Fin (k + 1)) (l : Fin (d j)),
        m j l = ∫ a, w a j l ∂μ := fun j l => by
      let L : BlockSpace d →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d j) => ℝ) l).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun j' : Fin (k + 1) => Vec (d j')) j)
      exact L.integral_comp_comm hw |>.symm
    have hi_jl : ∀ (j : Fin (k + 1)) (l : Fin (d j)),
        Integrable (fun a => m j l * w a j l) μ := fun j l => by
      let L : BlockSpace d →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d j) => ℝ) l).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun j' : Fin (k + 1) => Vec (d j')) j)
      exact (L.integrable_comp hw).const_mul (m j l)
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hi_jl j l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => hi_jl j l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, ← hcoord j l]
  have hinner_int : Integrable (fun a => blockInner m (w a)) μ := by
    unfold blockInner eucInner
    refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => ?_
    let L : BlockSpace d →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d j) => ℝ) l).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun j' : Fin (k + 1) => Vec (d j')) j)
    exact (L.integrable_comp hw).const_mul (m j l)
  have hmono : (∫ a, blockInner m (w a) ∂μ) ≤
      (1 / 2) * blockSqNorm m + (1 / 2) * ∫ a, blockSqNorm (w a) ∂μ := by
    have hpt : ∀ a : α, blockInner m (w a) ≤ (1 / 2) * blockSqNorm m + (1 / 2) * blockSqNorm (w a) := by
      intro a
      have hcs := blockInner_sq_le m (w a)
      have hnn := add_nonneg (blockSqNorm_nonneg m) (blockSqNorm_nonneg (w a))
      have hsq : (blockInner m (w a)) ^ 2 ≤ ((blockSqNorm m + blockSqNorm (w a)) / 2) ^ 2 := by
        nlinarith [sq_nonneg (blockSqNorm m - blockSqNorm (w a))]
      have hle := le_of_sq_le_sq hsq (by linarith)
      linarith
    have hm := integral_mono hinner_int
      ((integrable_const ((1 / 2) * blockSqNorm m)).add (hw2.const_mul (1 / 2))) hpt
    have ha := integral_add (integrable_const ((1 / 2) * blockSqNorm m)) (hw2.const_mul (1 / 2))
    dsimp only [Pi.add_apply] at hm ha
    rw [ha, integral_const, probReal_univ, one_smul, integral_const_mul] at hm
    exact hm
  linarith

/-- Finite-dimensional Bernoulli Bessel inequality on `Finset (Fin k)`:
for `0 < r < 1`, weights `w_r(S) = r^{|S|} (1 - r)^{k - |S|}`, and `v : Finset (Fin k) → BlockSpace d`,
`∑ i, |∑ S, w_r(S) ((1_{i ∈ S} - r)/(r (1 - r))) v(S)|² ≤ (1 / (r (1 - r))) ∑ S, w_r(S) |v(S)|²`. -/
private lemma bernoulli_bessel_block {k : ℕ} {d : Fin (k + 1) → ℕ}
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (v : Finset (Fin k) → BlockSpace d) :
    let w : Finset (Fin k) → ℝ := fun S => r ^ S.card * (1 - r) ^ (k - S.card)
    let c : Fin k → Finset (Fin k) → ℝ := fun i S => if i ∈ S then 1 / r else -1 / (1 - r)
    ∑ i : Fin k, blockSqNorm (∑ S : Finset (Fin k), (w S * c i S) • v S) ≤
      (1 / (r * (1 - r))) * ∑ S : Finset (Fin k), w S * blockSqNorm (v S) := by
  dsimp only
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hr1r : 0 < r * (1 - r) := mul_pos hr0 h1r
  let w : Finset (Fin k) → ℝ := fun S => r ^ S.card * (1 - r) ^ (k - S.card)
  let φ : Fin k → Finset (Fin k) → ℝ := fun i S =>
    if i ∈ S then Real.sqrt ((1 - r) / r) else -Real.sqrt (r / (1 - r))
  -- Helper: `∑ S : Finset (Fin k), w S * f S` via product over `Fin k`
  have hw_nn : ∀ S : Finset (Fin k), 0 ≤ w S := fun S => by positivity
  have hprod_sum : ∀ (g : Fin k → Bool → ℝ),
      ∑ S : Finset (Fin k), ∏ i : Fin k, g i (decide (i ∈ S)) =
      ∏ i : Fin k, (g i true + g i false) := by
    intro g
    have hbij : ∑ S : Finset (Fin k), ∏ i : Fin k, g i (decide (i ∈ S)) =
        ∑ b : Fin k → Bool, ∏ i : Fin k, g i (b i) := by
      refine Finset.sum_bij (fun S _ => fun i => decide (i ∈ S))
        (fun _ _ => Finset.mem_univ _)
        (fun S₁ _ S₂ _ h => by
          ext i; have hi := congrFun h i; simpa using hi)
        (fun b _ => ⟨Finset.univ.filter (fun i => b i = true), Finset.mem_univ _, by
          ext i; cases hbi : b i <;> simp [hbi]⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have hf := Fintype.prod_sum (fun (i : Fin k) (b : Bool) => g i b)
    simpa [Fintype.sum_bool] using hf.symm
  have hw_eq_prod : ∀ S : Finset (Fin k),
      w S = ∏ i : Fin k, if i ∈ S then r else (1 - r) := by
    intro S
    have hcard : S.card + (Finset.univ \ S).card = k := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    have hcompl : k - S.card = (Finset.univ \ S).card := by omega
    rw [show w S = r ^ S.card * (1 - r) ^ (k - S.card) from rfl, hcompl]
    rw [← Finset.prod_const, ← Finset.prod_const]
    have h1 : (∏ _i ∈ S, r) = ∏ i ∈ S, if i ∈ S then r else (1 - r) :=
      Finset.prod_congr rfl fun i hi => by rw [if_pos hi]
    have h2 : (∏ _i ∈ Finset.univ \ S, (1 - r)) = ∏ i ∈ Finset.univ \ S, if i ∈ S then r else (1 - r) :=
      Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.mem_sdiff.mp hi).2]
    rw [h1, h2, ← Finset.prod_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  -- Orthonormality: `∑ S, w S * φ i S * φ j S = if i = j then 1 else 0`
  have hortho : ∀ i j : Fin k, ∑ S : Finset (Fin k), w S * φ i S * φ j S = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hrew : ∀ S : Finset (Fin k), w S * φ i S * φ i S =
          ∏ m : Fin k, (if m = i then
            (if decide (m ∈ S) = true then r * ((1 - r) / r) else (1 - r) * (r / (1 - r)))
            else (if decide (m ∈ S) = true then r else 1 - r)) := by
        intro S
        rw [hw_eq_prod S, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have hrest : ∏ m ∈ Finset.univ.erase i,
            (if m = i then (if decide (m ∈ S) = true then r * ((1 - r) / r) else (1 - r) * (r / (1 - r)))
             else (if decide (m ∈ S) = true then r else 1 - r)) =
            ∏ m ∈ Finset.univ.erase i, (if m ∈ S then r else 1 - r) := by
          refine Finset.prod_congr rfl fun m hm => ?_
          rw [if_neg (Finset.mem_erase.mp hm).1]
          by_cases h : m ∈ S <;> simp [h]
        rw [hrest]
        by_cases hi : i ∈ S
        · simp only [φ, hi, ↓reduceIte, decide_true]
          have hsq : Real.sqrt ((1 - r) / r) * Real.sqrt ((1 - r) / r) = (1 - r) / r :=
            Real.mul_self_sqrt (by positivity)
          calc r * (∏ m ∈ Finset.univ.erase i, if m ∈ S then r else 1 - r) *
                Real.sqrt ((1 - r) / r) * Real.sqrt ((1 - r) / r)
              = (r * (Real.sqrt ((1 - r) / r) * Real.sqrt ((1 - r) / r))) *
                  (∏ m ∈ Finset.univ.erase i, if m ∈ S then r else 1 - r) := by ring
            _ = _ := by rw [hsq]
        · simp only [φ, hi, ↓reduceIte, decide_false, Bool.false_eq_true]
          have hsq : Real.sqrt (r / (1 - r)) * Real.sqrt (r / (1 - r)) = r / (1 - r) :=
            Real.mul_self_sqrt (by positivity)
          calc (1 - r) * (∏ m ∈ Finset.univ.erase i, if m ∈ S then r else 1 - r) *
                (-Real.sqrt (r / (1 - r))) * (-Real.sqrt (r / (1 - r)))
              = ((1 - r) * (Real.sqrt (r / (1 - r)) * Real.sqrt (r / (1 - r)))) *
                  (∏ m ∈ Finset.univ.erase i, if m ∈ S then r else 1 - r) := by ring
            _ = _ := by rw [hsq]
      simp_rw [hrew]
      rw [hprod_sum (fun m b => if m = i then
        (if b = true then r * ((1 - r) / r) else (1 - r) * (r / (1 - r)))
        else (if b = true then r else 1 - r))]
      refine Finset.prod_eq_one fun m _ => ?_
      by_cases hmi : m = i
      · subst hmi; simp only [↓reduceIte, Bool.false_eq_true]
        field_simp [hr0.ne', h1r.ne']; ring
      · simp [hmi]
    · simp only [if_neg hij]
      have hrew : ∀ S : Finset (Fin k), w S * φ i S * φ j S =
          ∏ m : Fin k, (if m = i then
            (if decide (m ∈ S) = true then r * Real.sqrt ((1 - r) / r) else -(1 - r) * Real.sqrt (r / (1 - r)))
            else if m = j then
            (if decide (m ∈ S) = true then r * Real.sqrt ((1 - r) / r) else -(1 - r) * Real.sqrt (r / (1 - r)))
            else (if decide (m ∈ S) = true then r else 1 - r)) := by
        intro S
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [hw_eq_prod S,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
        simp only [↓reduceIte, if_neg (Ne.symm hij)]
        have hrest : ∏ m ∈ (Finset.univ.erase i).erase j,
            (if m = i then (if decide (m ∈ S) = true then r * Real.sqrt ((1 - r) / r) else -(1 - r) * Real.sqrt (r / (1 - r)))
             else if m = j then (if decide (m ∈ S) = true then r * Real.sqrt ((1 - r) / r) else -(1 - r) * Real.sqrt (r / (1 - r)))
             else (if decide (m ∈ S) = true then r else 1 - r)) =
            ∏ m ∈ (Finset.univ.erase i).erase j, (if m ∈ S then r else 1 - r) := by
          refine Finset.prod_congr rfl fun m hm => ?_
          have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
          have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          rw [if_neg hmi, if_neg hmj]
          by_cases h : m ∈ S <;> simp [h]
        rw [hrest]
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [φ, hi, hj] <;> ring
      simp_rw [hrew]
      rw [hprod_sum (fun m b => if m = i then
        (if b = true then r * Real.sqrt ((1 - r) / r) else -(1 - r) * Real.sqrt (r / (1 - r)))
        else if m = j then
        (if b = true then r * Real.sqrt ((1 - r) / r) else -(1 - r) * Real.sqrt (r / (1 - r)))
        else (if b = true then r else 1 - r))]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [↓reduceIte, Bool.false_eq_true]
      have h1 : r * Real.sqrt ((1 - r) / r) = Real.sqrt (r * (1 - r)) := by
        conv_lhs => lhs; rw [← Real.sqrt_sq hr0.le]
        rw [← Real.sqrt_mul (sq_nonneg r)]
        congr 1; field_simp [hr0.ne']
      have h2 : (1 - r) * Real.sqrt (r / (1 - r)) = Real.sqrt (r * (1 - r)) := by
        conv_lhs => lhs; rw [← Real.sqrt_sq h1r.le]
        rw [← Real.sqrt_mul (sq_nonneg (1 - r))]
        congr 1; field_simp [h1r.ne']
      linarith
  -- Bessel in `ℝ` applied coordinatewise at each `(j, l)`!
  have hbessel_scalar : ∀ (a : Finset (Fin k) → ℝ),
      ∑ i : Fin k, (∑ S : Finset (Fin k), w S * φ i S * a S) ^ 2 ≤
        ∑ S : Finset (Fin k), w S * (a S) ^ 2 := by
    intro a
    let coeff : Fin k → ℝ := fun i => ∑ S : Finset (Fin k), w S * φ i S * a S
    have hnn : 0 ≤ ∑ S : Finset (Fin k), w S * (a S - ∑ i : Fin k, coeff i * φ i S) ^ 2 :=
      Finset.sum_nonneg fun S _ => mul_nonneg (hw_nn S) (sq_nonneg _)
    have hexp : ∑ S : Finset (Fin k), w S * (a S - ∑ i : Fin k, coeff i * φ i S) ^ 2 =
        (∑ S : Finset (Fin k), w S * (a S) ^ 2) - ∑ i : Fin k, (coeff i) ^ 2 := by
      have hpt : ∀ S : Finset (Fin k),
          w S * (a S - ∑ i : Fin k, coeff i * φ i S) ^ 2 =
          w S * (a S) ^ 2 - 2 * ∑ i : Fin k, coeff i * (w S * φ i S * a S) +
            ∑ i : Fin k, ∑ j : Fin k, coeff i * coeff j * (w S * φ i S * φ j S) := by
        intro S
        rw [sub_sq, sq (∑ i : Fin k, coeff i * φ i S), Finset.sum_mul_sum, mul_add, mul_sub,
          Finset.mul_sum, Finset.mul_sum]
        congr 1
        · congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hmid : ∑ i : Fin k, ∑ S : Finset (Fin k), coeff i * (w S * φ i S * a S) =
          ∑ i : Fin k, (coeff i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]; dsimp only [coeff]; ring
      have hlast : ∑ S : Finset (Fin k), ∑ i : Fin k, ∑ j : Fin k, coeff i * coeff j * (w S * φ i S * φ j S) =
          ∑ i : Fin k, (coeff i) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        have hinner : ∀ j : Fin k,
            ∑ S : Finset (Fin k), coeff i * coeff j * (w S * φ i S * φ j S) =
            if i = j then (coeff i) ^ 2 else 0 := by
          intro j
          rw [← Finset.mul_sum, hortho i j]
          split_ifs with hij
          · subst hij; ring
          · ring
        simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hmid, hlast]; ring
    linarith
  -- Relate `c i S = (1 / √(r(1-r))) * φ i S`
  have hc_eq : ∀ i S, (if i ∈ S then 1 / r else -1 / (1 - r)) =
      (1 / Real.sqrt (r * (1 - r))) * φ i S := by
    intro i S
    dsimp only [φ]
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_pos hi]
      rw [Real.sqrt_div h1r.le, Real.sqrt_mul hr0.le]
      have hsq := Real.sq_sqrt hr0.le
      field_simp [(Real.sqrt_pos.mpr hr0).ne', (Real.sqrt_pos.mpr h1r).ne', hr0.ne']
      rw [hsq]
    · rw [if_neg hi, if_neg hi]
      rw [Real.sqrt_div hr0.le, Real.sqrt_mul hr0.le]
      have hsq := Real.sq_sqrt h1r.le
      field_simp [(Real.sqrt_pos.mpr hr0).ne', (Real.sqrt_pos.mpr h1r).ne', h1r.ne']
      rw [hsq]
  -- Sum coordinatewise Bessel over `j : Fin (k + 1)` and `l : Fin (d j)`
  have hsum_coords : ∀ (j : Fin (k + 1)) (l : Fin (d j)),
      ∑ i : Fin k, (∑ S : Finset (Fin k), w S * (if i ∈ S then 1 / r else -1 / (1 - r)) * v S j l) ^ 2 ≤
        (1 / (r * (1 - r))) * ∑ S : Finset (Fin k), w S * (v S j l) ^ 2 := by
    intro j l
    have hfactor : ∀ i : Fin k,
        (∑ S : Finset (Fin k), w S * (if i ∈ S then 1 / r else -1 / (1 - r)) * v S j l) ^ 2 =
        (1 / (r * (1 - r))) * (∑ S : Finset (Fin k), w S * φ i S * v S j l) ^ 2 := by
      intro i
      have h1 : (∑ S : Finset (Fin k), w S * (if i ∈ S then 1 / r else -1 / (1 - r)) * v S j l) =
          (1 / Real.sqrt (r * (1 - r))) * ∑ S : Finset (Fin k), w S * φ i S * v S j l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by rw [hc_eq i S]; ring
      rw [h1, mul_pow, div_pow, one_pow, Real.sq_sqrt hr1r.le]
    simp_rw [hfactor, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hbessel_scalar (fun S => v S j l)) (by positivity)
  unfold blockSqNorm eucSqNorm
  have hL : ∑ i : Fin k, ∑ j : Fin (k + 1), ∑ l : Fin (d j),
        ((∑ S : Finset (Fin k), (w S * (if i ∈ S then 1 / r else -1 / (1 - r))) • v S) j l) ^ 2 =
      ∑ j : Fin (k + 1), ∑ l : Fin (d j), ∑ i : Fin k,
        (∑ S : Finset (Fin k), w S * (if i ∈ S then 1 / r else -1 / (1 - r)) * v S j l) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hR : (1 / (r * (1 - r))) * ∑ S : Finset (Fin k), w S * ∑ j : Fin (k + 1), ∑ l : Fin (d j), (v S j l) ^ 2 =
      ∑ j : Fin (k + 1), ∑ l : Fin (d j), (1 / (r * (1 - r))) * ∑ S : Finset (Fin k), w S * (v S j l) ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  rw [hL, hR]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hsum_coords j l

/-- Exact integral `∫_ε^{1-ε} 1 / √(r(1-r)) dr ≤ π` for `0 < ε < 1/2`. -/
private lemma integral_inv_sqrt_mul_le_pi {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (∫ r in ε..(1 - ε), 1 / Real.sqrt (r * (1 - r))) ≤ Real.pi := by
  have hd : ∀ r ∈ uIcc ε (1 - ε),
      HasDerivAt (fun r => Real.arcsin (2 * r - 1)) (1 / Real.sqrt (r * (1 - r))) r := by
    intro r hr
    rw [uIcc_of_le (by linarith)] at hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hr1 : r < 1 := by linarith [hr.2]
    have h1 : HasDerivAt (fun r : ℝ => 2 * r - 1) 2 r := by
      simpa using ((hasDerivAt_id r).const_mul 2).sub_const 1
    have ha := Real.hasDerivAt_arcsin (x := 2 * r - 1) (by linarith) (by linarith)
    have hcomp := HasDerivAt.comp r ha h1
    change HasDerivAt (fun r => Real.arcsin (2 * r - 1)) _ r at hcomp
    convert hcomp using 1
    have hsq : 1 - (2 * r - 1) ^ 2 = 4 * (r * (1 - r)) := by ring
    rw [hsq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp [(Real.sqrt_pos.mpr (mul_pos hr0 (sub_pos.mpr hr1))).ne']
  have hcont : ContinuousOn (fun r : ℝ => 1 / Real.sqrt (r * (1 - r))) (Icc ε (1 - ε)) :=
    continuousOn_const.div (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).continuousOn
      fun r hr => (Real.sqrt_pos.mpr (mul_pos (by linarith [hr.1]) (by linarith [hr.2]))).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hcont.intervalIntegrable_of_Icc (by linarith))
  rw [hftc]
  have hle1 : Real.arcsin (2 * (1 - ε) - 1) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hge1 : -(Real.pi / 2) ≤ Real.arcsin (2 * ε - 1) := Real.neg_pi_div_two_le_arcsin _
  linarith

private lemma anova_bessel_lipschitz {k : ℕ} {d : Fin (k + 1) → ℕ}
    (gradA : Finset (Fin k) → BlockSpace d → BlockSpace d)
    (gh : Fin k → BlockSpace d → BlockSpace d)
    (hgradA_lip : ∀ S x x', blockSqNorm (gradA S x - gradA S x') ≤ 4 * blockSqNorm (x - x'))
    (hH_grad_int : ∀ i x, gh i x = ∫ r in (0 : ℝ)..1,
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∉ S),
        (r ^ S.card * (1 - r) ^ (k - 1 - S.card)) • (gradA (insert i S) x - gradA S x))
    (x y : BlockSpace d) :
    ∑ i : Fin k, blockSqNorm (gh i x - gh i y) ≤ (2 * Real.pi) ^ 2 * blockSqNorm (x - y) := by
  let H_grad : ℝ → Fin k → BlockSpace d → BlockSpace d := fun r i z =>
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∉ S),
      (r ^ S.card * (1 - r) ^ (k - 1 - S.card)) • (gradA (insert i S) z - gradA S z)
  have hcont_H : ∀ i z, Continuous (fun r : ℝ => H_grad r i z) := fun i z =>
    continuous_finsetSum _ fun S _ =>
      ((continuous_pow S.card).mul ((continuous_const.sub continuous_id).pow (k - 1 - S.card))).smul continuous_const
  have hH_bern : ∀ {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (i : Fin k),
      H_grad r i x - H_grad r i y =
      ∑ S : Finset (Fin k),
        ((r ^ S.card * (1 - r) ^ (k - S.card)) * (if i ∈ S then 1 / r else -1 / (1 - r))) •
          (gradA S x - gradA S y) := by
    intro r hr0 hr1 i
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hpart : (Finset.univ : Finset (Finset (Fin k))) =
        Finset.univ.filter (fun S => i ∈ S) ∪ Finset.univ.filter (fun S => i ∉ S) := by
      ext S; simp; tauto
    have hdisj : Disjoint (Finset.univ.filter (fun S : Finset (Fin k) => i ∈ S))
        (Finset.univ.filter (fun S : Finset (Fin k) => i ∉ S)) := by
      rw [Finset.disjoint_left]; intro S h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hpart, Finset.sum_union hdisj]
    have hpos_part : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => i ∈ S),
          ((r ^ S.card * (1 - r) ^ (k - S.card)) * (if i ∈ S then 1 / r else -1 / (1 - r))) •
            (gradA S x - gradA S y) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => i ∉ S),
          (r ^ S.card * (1 - r) ^ (k - 1 - S.card)) • (gradA (insert i S) x - gradA (insert i S) y) := by
      refine Finset.sum_bij (fun S _ => S.erase i)
        (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩)
        (fun S₁ h₁ S₂ h₂ heq => by
          rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, heq])
        (fun S hS => ⟨insert i S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i S⟩,
          Finset.erase_insert (Finset.mem_filter.mp hS).2⟩)
        (fun S hS => by
          have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
          rw [if_pos hiS, Finset.insert_erase hiS]
          congr 1
          have hge1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i, hiS⟩
          have hce : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hiS
          have hsub : k - 1 - (S.erase i).card = k - S.card := by omega
          have hpow : r ^ S.card * (1 / r) = r ^ (S.erase i).card := by
            rw [hce, show S.card = (S.card - 1) + 1 by omega, pow_succ]; field_simp [hr0.ne']; simp
          rw [hsub]; calc r ^ S.card * (1 - r) ^ (k - S.card) * (1 / r)
              = (r ^ S.card * (1 / r)) * (1 - r) ^ (k - S.card) := by ring
            _ = r ^ (S.erase i).card * (1 - r) ^ (k - S.card) := by rw [hpow])
    have hneg_part : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => i ∉ S),
          ((r ^ S.card * (1 - r) ^ (k - S.card)) * (if i ∈ S then 1 / r else -1 / (1 - r))) •
            (gradA S x - gradA S y) =
        -(∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => i ∉ S),
          (r ^ S.card * (1 - r) ^ (k - 1 - S.card)) • (gradA S x - gradA S y)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
      rw [if_neg hiS, ← neg_smul]
      congr 1
      have hcard_lt : S.card < k := by
        have hsub : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq => hiS (heq ▸ Finset.mem_univ i)
        simpa [Fintype.card_fin] using Finset.card_lt_card hsub
      have hsub : k - S.card = (k - 1 - S.card) + 1 := by omega
      rw [hsub, pow_succ]; field_simp [h1r.ne']
    rw [hpos_part, hneg_part, ← sub_eq_add_neg]
    dsimp only [H_grad]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    ext j l; simp [Pi.sub_apply, Pi.smul_apply]; ring
  have htrunc_bound : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∑ i : Fin k, blockSqNorm (∫ r in ε..(1 - ε), (H_grad r i x - H_grad r i y)) ≤
        (2 * Real.pi) ^ 2 * blockSqNorm (x - y) := by
    intro ε hε0 hε1
    let I_ε : Fin k → BlockSpace d := fun i => ∫ r in ε..(1 - ε), (H_grad r i x - H_grad r i y)
    set S_ε := ∑ i : Fin k, blockSqNorm (I_ε i)
    have hSε_nn : 0 ≤ S_ε := Finset.sum_nonneg fun i _ => blockSqNorm_nonneg _
    by_cases hS0 : S_ε = 0
    · rw [hS0]; have := blockSqNorm_nonneg (x - y); positivity
    · have hS_pos : 0 < S_ε := lt_of_le_of_ne hSε_nn (Ne.symm hS0)
      have hpair_eq : S_ε = ∫ r in ε..(1 - ε), ∑ i : Fin k, blockInner (I_ε i) (H_grad r i x - H_grad r i y) := by
        have hi_int : ∀ i ∈ (Finset.univ : Finset (Fin k)),
            IntervalIntegrable (fun r => blockInner (I_ε i) (H_grad r i x - H_grad r i y)) volume ε (1 - ε) :=
          fun i _ => ((continuous_blockInner_right (I_ε i)).comp ((hcont_H i x).sub (hcont_H i y))).intervalIntegrable ε (1 - ε)
        rw [intervalIntegral.integral_finsetSum hi_int]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← blockInner_self]
        unfold blockInner eucInner
        have hcoord_int : ∀ (j : Fin (k + 1)) (l : Fin (d j)),
            I_ε i j l = ∫ r in ε..(1 - ε), (H_grad r i x - H_grad r i y) j l := fun j l => by
          let L : BlockSpace d →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d j) => ℝ) l).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun j' : Fin (k + 1) => Vec (d j')) j)
          exact (L.intervalIntegral_comp_comm (((hcont_H i x).sub (hcont_H i y)).intervalIntegrable ε (1 - ε))).symm
        have hi_jl : ∀ (j : Fin (k + 1)) (l : Fin (d j)),
            IntervalIntegrable (fun r => I_ε i j l * (H_grad r i x - H_grad r i y) j l) volume ε (1 - ε) := fun j l =>
          (continuous_const.mul (((continuous_apply l).comp (continuous_apply j)).comp
            ((hcont_H i x).sub (hcont_H i y)))).intervalIntegrable ε (1 - ε)
        have hj_int : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))),
            IntervalIntegrable (fun r => ∑ l : Fin (d j), I_ε i j l * (H_grad r i x - H_grad r i y) j l)
              volume ε (1 - ε) := fun j _ =>
          (continuous_finsetSum _ fun l _ => continuous_const.mul
            (((continuous_apply l).comp (continuous_apply j)).comp ((hcont_H i x).sub (hcont_H i y)))).intervalIntegrable ε (1 - ε)
        rw [intervalIntegral.integral_finsetSum hj_int]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_finsetSum fun l _ => hi_jl j l]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [intervalIntegral.integral_const_mul, ← hcoord_int j l]
      have hpt : ∀ r ∈ Icc ε (1 - ε),
          ∑ i : Fin k, blockInner (I_ε i) (H_grad r i x - H_grad r i y) ≤
            Real.sqrt S_ε * (2 * Real.sqrt (blockSqNorm (x - y))) * (1 / Real.sqrt (r * (1 - r))) := by
        intro r hr
        have hr0 : 0 < r := by linarith [hr.1]
        have hr1 : r < 1 := by linarith [hr.2]
        have hbes := bernoulli_bessel_block hr0 hr1 (fun S => gradA S x - gradA S y)
        simp_rw [← hH_bern hr0 hr1] at hbes
        have hw_sum : ∑ S : Finset (Fin k), r ^ S.card * (1 - r) ^ (k - S.card) = 1 := by
          have h1 : (r + (1 - r)) ^ (Finset.univ : Finset (Fin k)).card = 1 := by simp
          have hpa : (r + (1 - r)) ^ (Finset.univ : Finset (Fin k)).card =
              ∏ _a ∈ (Finset.univ : Finset (Fin k)), (r + (1 - r)) := by rw [Finset.prod_const]
          conv_rhs => rw [← h1, hpa, Finset.prod_add]
          have hpow : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by ext S; simp
          rw [hpow]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S),
            Finset.card_univ, Fintype.card_fin]
        have hH_sum_le : ∑ i : Fin k, blockSqNorm (H_grad r i x - H_grad r i y) ≤
            (4 / (r * (1 - r))) * blockSqNorm (x - y) := by
          have hstep : ∑ S : Finset (Fin k), (r ^ S.card * (1 - r) ^ (k - S.card)) *
              blockSqNorm (gradA S x - gradA S y) ≤ 4 * blockSqNorm (x - y) := by
            calc ∑ S : Finset (Fin k), (r ^ S.card * (1 - r) ^ (k - S.card)) *
                  blockSqNorm (gradA S x - gradA S y)
                ≤ ∑ S : Finset (Fin k), (r ^ S.card * (1 - r) ^ (k - S.card)) * (4 * blockSqNorm (x - y)) :=
                  Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hgradA_lip S x y) (by positivity)
              _ = 4 * blockSqNorm (x - y) := by rw [← Finset.sum_mul, hw_sum, one_mul]
          have h1 := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 1 / (r * (1 - r)))
          have h2 : (1 / (r * (1 - r))) * (4 * blockSqNorm (x - y)) =
              (4 / (r * (1 - r))) * blockSqNorm (x - y) := by ring
          linarith
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
          (f := fun i : Fin k => Real.sqrt (blockSqNorm (I_ε i)))
          (g := fun i : Fin k => Real.sqrt (blockSqNorm (H_grad r i x - H_grad r i y)))
        simp_rw [Real.sq_sqrt (blockSqNorm_nonneg _)] at hcs
        have hsum_le : ∑ i : Fin k, blockInner (I_ε i) (H_grad r i x - H_grad r i y) ≤
            Real.sqrt S_ε * Real.sqrt (∑ i : Fin k, blockSqNorm (H_grad r i x - H_grad r i y)) := by
          calc ∑ i : Fin k, blockInner (I_ε i) (H_grad r i x - H_grad r i y)
              ≤ ∑ i : Fin k, Real.sqrt (blockSqNorm (I_ε i)) *
                  Real.sqrt (blockSqNorm (H_grad r i x - H_grad r i y)) :=
                Finset.sum_le_sum fun i _ => by
                  rw [← Real.sqrt_mul (blockSqNorm_nonneg _)]
                  exact Real.le_sqrt_of_sq_le (blockInner_sq_le _ _)
            _ ≤ Real.sqrt (S_ε * ∑ i : Fin k, blockSqNorm (H_grad r i x - H_grad r i y)) :=
                Real.le_sqrt_of_sq_le hcs
            _ = Real.sqrt S_ε * Real.sqrt (∑ i : Fin k, blockSqNorm (H_grad r i x - H_grad r i y)) :=
                Real.sqrt_mul hSε_nn _
        have hrt_H : Real.sqrt (∑ i : Fin k, blockSqNorm (H_grad r i x - H_grad r i y)) ≤
            (2 * Real.sqrt (blockSqNorm (x - y))) * (1 / Real.sqrt (r * (1 - r))) := by
          have h1 := Real.sqrt_le_sqrt hH_sum_le
          rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
          have hrew : (2 / Real.sqrt (r * (1 - r))) * Real.sqrt (blockSqNorm (x - y)) =
              (2 * Real.sqrt (blockSqNorm (x - y))) * (1 / Real.sqrt (r * (1 - r))) := by ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hrt_H (Real.sqrt_nonneg S_ε)
        linarith
      have hcont_rhs : ContinuousOn (fun r : ℝ =>
          Real.sqrt S_ε * (2 * Real.sqrt (blockSqNorm (x - y))) * (1 / Real.sqrt (r * (1 - r))))
          (Icc ε (1 - ε)) :=
        continuousOn_const.mul (continuousOn_const.div
          (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).continuousOn
          fun r hr => (Real.sqrt_pos.mpr (mul_pos (by linarith [hr.1]) (by linarith [hr.2]))).ne')
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
        (f := fun r => ∑ i : Fin k, blockInner (I_ε i) (H_grad r i x - H_grad r i y))
        ((continuous_finsetSum _ fun i _ =>
          (continuous_blockInner_right (I_ε i)).comp ((hcont_H i x).sub (hcont_H i y))).intervalIntegrable ε (1 - ε))
        (hcont_rhs.intervalIntegrable_of_Icc (by linarith)) hpt
      rw [← hpair_eq, intervalIntegral.integral_const_mul] at hmono
      have hpi := integral_inv_sqrt_mul_le_pi hε0 hε1
      have hS_le : S_ε ≤ Real.sqrt S_ε * (2 * Real.pi * Real.sqrt (blockSqNorm (x - y))) := by
        have h1 := mul_le_mul_of_nonneg_left hpi
          (mul_nonneg (Real.sqrt_nonneg S_ε) (by positivity : 0 ≤ 2 * Real.sqrt (blockSqNorm (x - y))))
        linarith
      have hrt_le : Real.sqrt S_ε ≤ 2 * Real.pi * Real.sqrt (blockSqNorm (x - y)) := by
        have hsq := Real.mul_self_sqrt hSε_nn
        nlinarith [Real.sqrt_pos.mpr hS_pos]
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg S_ε) hrt_le
      rw [Real.mul_self_sqrt hSε_nn] at hsq
      have hrhs : (2 * Real.pi * Real.sqrt (blockSqNorm (x - y))) *
          (2 * Real.pi * Real.sqrt (blockSqNorm (x - y))) = (2 * Real.pi) ^ 2 * blockSqNorm (x - y) := by
        have := Real.mul_self_sqrt (blockSqNorm_nonneg (x - y)); nlinarith
      linarith
  have hlim : Tendsto (fun ε : ℝ => ∑ i : Fin k, blockSqNorm (∫ r in ε..(1 - ε), (H_grad r i x - H_grad r i y)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : Fin k, blockSqNorm (gh i x - gh i y))) := by
    refine tendsto_finsetSum _ fun i _ => continuous_blockSqNorm.continuousAt.tendsto.comp ?_
    have hsub_eq : gh i x - gh i y = ∫ r in (0 : ℝ)..1, (H_grad r i x - H_grad r i y) := by
      rw [hH_grad_int i x, hH_grad_int i y,
        ← intervalIntegral.integral_sub ((hcont_H i x).intervalIntegrable 0 1)
          ((hcont_H i y).intervalIntegrable 0 1)]
    rw [hsub_eq]
    let F_int : ℝ → BlockSpace d := fun t => ∫ r in (0 : ℝ)..t, (H_grad r i x - H_grad r i y)
    have hF_cont : Continuous F_int :=
      intervalIntegral.continuous_primitive (fun a b => ((hcont_H i x).sub (hcont_H i y)).intervalIntegrable a b) 0
    have hsplit : ∀ ε : ℝ, (∫ r in ε..(1 - ε), (H_grad r i x - H_grad r i y)) = F_int (1 - ε) - F_int ε := fun ε => by
      dsimp only [F_int]
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ)) (b := ε) (c := 1 - ε)
        (((hcont_H i x).sub (hcont_H i y)).intervalIntegrable 0 ε)
        (((hcont_H i x).sub (hcont_H i y)).intervalIntegrable ε (1 - ε))
      exact eq_sub_of_add_eq' h
    simp_rw [hsplit]
    have h1 : Tendsto (fun ε : ℝ => F_int (1 - ε)) (𝓝[>] 0) (𝓝 (F_int 1)) := by
      have ht : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun ε : ℝ => 1 - ε) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact hF_cont.continuousAt.tendsto.comp ht
    have h2 : Tendsto F_int (𝓝[>] 0) (𝓝 (F_int 0)) :=
      hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hdiff := h1.sub h2
    simpa [F_int] using hdiff
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  exact htrunc_bound ε hε.1 hε.2

/-- **Section 2, Step 8 (`L²(M)` ANOVA orthogonality):**
Extracted from `block_decomposition_bounds` to keep each lemma well under the default heartbeat limit. -/
private lemma anova_orthogonality_M
    {k : ℕ} {d : Fin (k + 1) → ℕ}
    {P : Measure (BlockSpace d)}
    {M_fac : (i : Fin k) → Measure (Vec (d i.succ))}
    (hP : IsProbabilityMeasure P)
    (hM : ∀ i, IsProbabilityMeasure (M_fac i))
    (hM2 : ∀ i, Integrable (fun y => eucSqNorm y) (M_fac i))
    (hM_prob : IsProbabilityMeasure (targetProdLaw P M_fac))
    (hM2_all : Integrable (fun x => blockSqNorm x) (targetProdLaw P M_fac))
    (g : BlockSpace d → BlockSpace d)
    (gradA : Finset (Fin k) → BlockSpace d → BlockSpace d)
    (gfS : Finset (Fin k) → BlockSpace d → BlockSpace d)
    (gh : Fin k → BlockSpace d → BlockSpace d)
    (hgradA_def : ∀ T x, gradA T x = ∫ y, projVec T (g (maskVec T x y)) ∂(targetProdLaw P M_fac))
    (hgradA_int_y : ∀ T x, Integrable (fun y => projVec T (g (maskVec T x y))) (targetProdLaw P M_fac))
    (hgradA_univ : gradA Finset.univ = g)
    (hgradA_lip : ∀ T x x', blockSqNorm (gradA T x - gradA T x') ≤ 4 * blockSqNorm (x - x'))
    (hgradA_upd_not_mem : ∀ {T : Finset (Fin k)} {i : Fin k}, i ∉ T → ∀ x z,
      gradA T (Function.update x i.succ z) = gradA T x)
    (hgradA_upd_mem_ne : ∀ {T : Finset (Fin k)} {i : Fin k}, i ∈ T →
      ∀ (x : BlockSpace d) (j : Fin (k + 1)), j ≠ i.succ →
        (∫ z, gradA T (Function.update x i.succ z) j ∂(M_fac i)) = gradA (T.erase i) x j)
    (hgfS_def : ∀ S x, gfS S x = ∑ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card)) • gradA T x)
    (hmob_g : ∀ U x, ∑ S ∈ U.powerset, gfS S x = gradA U x)
    (hgh_def : ∀ i x, gh i x =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∈ S),
        (1 / (S.card : ℝ)) • gfS S x) :
    (∑ i : Fin k, ∫ y, blockSqNorm (gh i y) ∂(targetProdLaw P M_fac)) ≤
      ∫ y, blockSqNorm (g y) ∂(targetProdLaw P M_fac) := by
  let M := targetProdLaw P M_fac
  haveI : IsProbabilityMeasure M := hM_prob
  have hcont_gradA : ∀ T, Continuous (gradA T) := fun T => by
    rw [Metric.continuous_iff]
    intro a δ hδ
    let N : ℝ := (∑ j : Fin (k + 1), (d j : ℝ)) + 1
    have hN_pos : 0 < N := by positivity
    refine ⟨δ / (2 * Real.sqrt N), by positivity, fun b hb => ?_⟩
    rw [dist_eq_norm] at hb ⊢
    have hsq_ab : blockSqNorm (b - a) ≤ N * ‖b - a‖ ^ 2 := by
      unfold blockSqNorm eucSqNorm
      have hstep : ∀ j : Fin (k + 1), ∑ l : Fin (d j), ((b - a) j l) ^ 2 ≤ (d j : ℝ) * ‖b - a‖ ^ 2 := by
        intro j
        calc ∑ l : Fin (d j), ((b - a) j l) ^ 2
            ≤ ∑ _l : Fin (d j), ‖b - a‖ ^ 2 := Finset.sum_le_sum fun l _ => by
              have hci : |(b - a) j l| ≤ ‖b - a‖ :=
                (norm_le_pi_norm ((b - a) j) l).trans (norm_le_pi_norm (b - a) j)
              rw [← sq_abs ((b - a) j l)]
              exact sq_le_sq' (by linarith [abs_nonneg ((b - a) j l), norm_nonneg (b - a)]) hci
          _ = (d j : ℝ) * ‖b - a‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      calc ∑ j : Fin (k + 1), ∑ l : Fin (d j), ((b - a) j l) ^ 2
          ≤ ∑ j : Fin (k + 1), (d j : ℝ) * ‖b - a‖ ^ 2 := Finset.sum_le_sum fun j _ => hstep j
        _ = (∑ j : Fin (k + 1), (d j : ℝ)) * ‖b - a‖ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ N * ‖b - a‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [N]; linarith) (sq_nonneg _)
    calc ‖gradA T b - gradA T a‖
        ≤ Real.sqrt (blockSqNorm (gradA T b - gradA T a)) := norm_le_sqrt_blockSqNorm _
      _ ≤ Real.sqrt (4 * blockSqNorm (b - a)) := Real.sqrt_le_sqrt (hgradA_lip T b a)
      _ ≤ Real.sqrt (4 * (N * ‖b - a‖ ^ 2)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq_ab (by norm_num))
      _ = 2 * Real.sqrt N * ‖b - a‖ := by
          rw [show 4 * (N * ‖b - a‖ ^ 2) = (2 * Real.sqrt N * ‖b - a‖) ^ 2 by
            rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring, Real.sqrt_sq (by positivity)]
      _ < δ := by have := (lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt N)).mp hb; linarith
  have hgradA_sq_M : ∀ T, Integrable (fun x => blockSqNorm (gradA T x)) M := fun T => by
    refine ((integrable_const (2 * blockSqNorm (gradA T 0))).add (hM2_all.const_mul 8)).mono'
      (continuous_blockSqNorm.comp (hcont_gradA T)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (blockSqNorm_nonneg _)]
    have h1 : gradA T x = (gradA T x - gradA T 0) + gradA T 0 := by abel
    have h2 := blockSqNorm_add_le (gradA T x - gradA T 0) (gradA T 0)
    have h3 := hgradA_lip T x 0; rw [sub_zero] at h3
    rw [h1]; dsimp only [Pi.add_apply]; linarith
  have hgfS_cont : ∀ S, Continuous (gfS S) := fun S => by
    have hfun : gfS S = fun x => ∑ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card)) • gradA T x :=
      funext (hgfS_def S)
    rw [hfun]
    exact continuous_finsetSum S.powerset fun T _ =>
      Continuous.smul (continuous_const (y := ((-1 : ℝ) ^ (S.card - T.card)))) (hcont_gradA T)
  have hgfS_sq_M : ∀ S, Integrable (fun x => blockSqNorm (gfS S x)) M := fun S => by
    have hsum_sq : ∀ (x : BlockSpace d),
        blockSqNorm (gfS S x) ≤ (S.powerset.card : ℝ) * ∑ T ∈ S.powerset, blockSqNorm (gradA T x) := by
      intro x
      unfold blockSqNorm eucSqNorm
      rw [Finset.mul_sum]
      calc ∑ j : Fin (k + 1), ∑ l : Fin (d j), (gfS S x j l) ^ 2
          ≤ ∑ j : Fin (k + 1), ∑ l : Fin (d j), (S.powerset.card : ℝ) * ∑ T ∈ S.powerset, (gradA T x j l) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
            have hcoord : gfS S x j l = ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * gradA T x j l := by
              rw [hgfS_def]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [hcoord]
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := S.powerset)
              (f := fun T => (-1 : ℝ) ^ (S.card - T.card)) (g := fun T => gradA T x j l)
            have h1 : ∑ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card)) ^ 2 = (S.powerset.card : ℝ) := by
              simp [← pow_mul, pow_mul_comm]
            rwa [h1] at hcs
        _ = ∑ T ∈ S.powerset, (S.powerset.card : ℝ) * ∑ j : Fin (k + 1), ∑ l : Fin (d j), (gradA T x j l) ^ 2 := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
    exact ((integrable_finsetSum _ fun T _ => hgradA_sq_M T).const_mul (S.powerset.card : ℝ)).mono'
      (continuous_blockSqNorm.comp (hgfS_cont S)).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (blockSqNorm_nonneg _)]; exact hsum_sq x)
  have hgfS_inner_M : ∀ S₁ S₂, Integrable (fun x => blockInner (gfS S₁ x) (gfS S₂ x)) M := fun S₁ S₂ => by
    refine (((hgfS_sq_M S₁).add (hgfS_sq_M S₂)).const_mul (1 / 2)).mono' ?_ (ae_of_all _ fun x => ?_)
    · unfold blockInner eucInner
      exact (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ =>
        (((continuous_apply l).comp (continuous_apply j)).comp (hgfS_cont S₁)).mul
          (((continuous_apply l).comp (continuous_apply j)).comp (hgfS_cont S₂))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      have hcs := blockInner_sq_le (gfS S₁ x) (gfS S₂ x)
      have hsq : |blockInner (gfS S₁ x) (gfS S₂ x)| ^ 2 ≤
          ((blockSqNorm (gfS S₁ x) + blockSqNorm (gfS S₂ x)) / 2) ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg (blockSqNorm (gfS S₁ x) - blockSqNorm (gfS S₂ x))]
      have hle := le_of_sq_le_sq hsq (by linarith [blockSqNorm_nonneg (gfS S₁ x), blockSqNorm_nonneg (gfS S₂ x)])
      dsimp only [Pi.add_apply]; linarith
  have hgradA_upd_int : ∀ (T : Finset (Fin k)) (i : Fin k) (x : BlockSpace d),
      Integrable (fun z => gradA T (Function.update x i.succ z)) (M_fac i) := fun T i x => by
    haveI : IsProbabilityMeasure (M_fac i) := hM i
    refine ((integrable_const (Real.sqrt (2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x) + 4)).add
      ((hM2 i).const_mul 4)).mono'
      (((hcont_gradA T).comp (continuous_pi fun m => by
        by_cases hm : m = i.succ
        · subst hm; simpa only [Function.update_self] using (continuous_id' : Continuous (fun z : Vec (d i.succ) => z))
        · simpa [Function.update, hm] using continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have h1 := norm_le_sqrt_blockSqNorm (gradA T (Function.update x i.succ z))
    have hup : blockSqNorm (Function.update x i.succ z) ≤ blockSqNorm x + eucSqNorm z := by
      unfold blockSqNorm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ)]
      simp only [Function.update_self]
      have hse : ∑ m ∈ Finset.univ.erase i.succ, eucSqNorm (Function.update x i.succ z m) =
          ∑ m ∈ Finset.univ.erase i.succ, eucSqNorm (x m) :=
        Finset.sum_congr rfl fun m hm => by rw [Function.update_of_ne (Finset.mem_erase.mp hm).1]
      rw [hse]; linarith [eucSqNorm_nonneg (x i.succ)]
    have hgr : blockSqNorm (gradA T (Function.update x i.succ z)) ≤
        2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x + 8 * eucSqNorm z := by
      have ha : gradA T (Function.update x i.succ z) =
          (gradA T (Function.update x i.succ z) - gradA T 0) + gradA T 0 := by abel
      have hb := blockSqNorm_add_le (gradA T (Function.update x i.succ z) - gradA T 0) (gradA T 0)
      have hc := hgradA_lip T (Function.update x i.succ z) 0; rw [sub_zero] at hc
      rw [ha]; linarith
    have hrt : Real.sqrt (blockSqNorm (gradA T (Function.update x i.succ z))) ≤
        Real.sqrt (2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x) + 4 + 4 * eucSqNorm z := by
      have hnn : 0 ≤ Real.sqrt (2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x) + 4 + 4 * eucSqNorm z := by
        have := eucSqNorm_nonneg z; positivity
      rw [← Real.sqrt_sq hnn]; apply Real.sqrt_le_sqrt
      have hsq := Real.sq_sqrt (show 0 ≤ 2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x by
        have := blockSqNorm_nonneg (gradA T 0); have := blockSqNorm_nonneg x; positivity)
      nlinarith [Real.sqrt_nonneg (2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x), eucSqNorm_nonneg z]
    exact h1.trans hrt
  have hortho_gfS : ∀ S₁ S₂ : Finset (Fin k), S₁ ≠ S₂ →
      (∫ x, blockInner (gfS S₁ x) (gfS S₂ x) ∂M) = 0 := by
    have hasym : ∀ S₁ S₂ : Finset (Fin k), ∀ i : Fin k, i ∈ S₁ → i ∉ S₂ →
        (∫ x, blockInner (gfS S₁ x) (gfS S₂ x) ∂M) = 0 := by
      intro S₁ S₂ i hi1 hi2
      haveI : IsProbabilityMeasure (M_fac i) := hM i
      have hupd_m := measurable_update_block (d := d) i
      have hcont_in : Continuous (fun x => blockInner (gfS S₁ x) (gfS S₂ x)) := by
        unfold blockInner eucInner
        exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ =>
          (((continuous_apply l).comp (continuous_apply j)).comp (hgfS_cont S₁)).mul
            (((continuous_apply l).comp (continuous_apply j)).comp (hgfS_cont S₂))
      dsimp only [M]
      rw [← targetProdLaw_update_invariant hP hM i,
        integral_map hupd_m.aemeasurable hcont_in.aestronglyMeasurable]
      have hprod_int : Integrable (fun p : BlockSpace d × Vec (d i.succ) =>
          blockInner (gfS S₁ (Function.update p.1 i.succ p.2)) (gfS S₂ (Function.update p.1 i.succ p.2)))
          (M.prod (M_fac i)) :=
        (integrable_map_measure hcont_in.aestronglyMeasurable hupd_m.aemeasurable).mp
          (by rw [targetProdLaw_update_invariant hP hM i]; exact hgfS_inner_M S₁ S₂)
      rw [integral_prod _ hprod_int]
      refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
      have hS2_indep : ∀ z, gfS S₂ (Function.update x i.succ z) = gfS S₂ x := fun z => by
        rw [hgfS_def, hgfS_def]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hiT : i ∉ T := fun h => hi2 ((Finset.mem_powerset.mp hT) h)
        rw [hgradA_upd_not_mem hiT]
      have hS2_zero_i : gfS S₂ x i.succ = 0 := by
        rw [hgfS_def]
        ext l; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine Finset.sum_eq_zero fun T hT => ?_
        have hiT : i ∉ T := fun h => hi2 ((Finset.mem_powerset.mp hT) h)
        have hT0 : gradA T x i.succ l = 0 := by
          let L : BlockSpace d →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d i.succ) => ℝ) l).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun j' : Fin (k + 1) => Vec (d j')) i.succ)
          have h1 := (L.integral_comp_comm (hgradA_int_y T x)).symm
          rw [hgradA_def]
          change L (∫ y, projVec T (g (maskVec T x y)) ∂(targetProdLaw P M_fac)) = 0
          rw [h1]
          refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
          simp [L, projVec, hiT]
        rw [hT0, mul_zero]
      simp_rw [hS2_indep]
      have hgf_int : Integrable (fun z => gfS S₁ (Function.update x i.succ z)) (M_fac i) := by
        have hfun : (fun z => gfS S₁ (Function.update x i.succ z)) =
            fun z => ∑ T ∈ S₁.powerset, ((-1 : ℝ) ^ (S₁.card - T.card)) • gradA T (Function.update x i.succ z) :=
          funext fun z => hgfS_def S₁ _
        rw [hfun]
        exact integrable_finsetSum _ fun T _ =>
          ((hgradA_upd_int T i x).smul ((-1 : ℝ) ^ (S₁.card - T.card)))
      have hcoord_int : ∀ (j : Fin (k + 1)) (l : Fin (d j)),
          Integrable (fun z => gfS S₁ (Function.update x i.succ z) j l * gfS S₂ x j l) (M_fac i) := fun j l => by
        let L : BlockSpace d →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d j) => ℝ) l).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun j' : Fin (k + 1) => Vec (d j')) j)
        exact (L.integrable_comp hgf_int).mul_const (gfS S₂ x j l)
      have hblock_int : ∀ j : Fin (k + 1), Integrable (fun z =>
          eucInner (gfS S₁ (Function.update x i.succ z) j) (gfS S₂ x j)) (M_fac i) := fun j =>
        integrable_finsetSum _ fun l _ => hcoord_int j l
      unfold blockInner
      rw [integral_finsetSum _ fun j _ => hblock_int j]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = i.succ
      · subst hj; simp [hS2_zero_i, eucInner]
      · let Pj : BlockSpace d →L[ℝ] Vec (d j) :=
          ContinuousLinearMap.proj (R := ℝ) (φ := fun j' : Fin (k + 1) => Vec (d j')) j
        have hT_z : ∀ T ∈ S₁.powerset, Integrable (fun z => gradA T (Function.update x i.succ z) j) (M_fac i) :=
          fun T _ => Pj.integrable_comp (hgradA_upd_int T i x)
        have hgf_j_int : Integrable (fun z => gfS S₁ (Function.update x i.succ z) j) (M_fac i) :=
          Pj.integrable_comp hgf_int
        have hzero_j : (∫ z, gfS S₁ (Function.update x i.succ z) j ∂(M_fac i)) = 0 := by
          have hcoord : (fun z => gfS S₁ (Function.update x i.succ z) j) =
              fun z => ∑ T ∈ S₁.powerset, ((-1 : ℝ) ^ (S₁.card - T.card)) • gradA T (Function.update x i.succ z) j := by
            ext z l; rw [hgfS_def]; simp [Finset.sum_apply, Pi.smul_apply]
          have hsmul_j : ∀ T ∈ S₁.powerset,
              Integrable (fun z => ((-1 : ℝ) ^ (S₁.card - T.card)) • gradA T (Function.update x i.succ z) j) (M_fac i) :=
            fun T hT => (hT_z T hT).smul ((-1 : ℝ) ^ (S₁.card - T.card))
          rw [hcoord, integral_finsetSum _ hsmul_j]
          simp_rw [integral_smul]
          have hpart : S₁.powerset = S₁.powerset.filter (fun T => i ∈ T) ∪ S₁.powerset.filter (fun T => i ∉ T) := by
            ext T; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          have hdisj : Disjoint (S₁.powerset.filter (fun T => i ∈ T)) (S₁.powerset.filter (fun T => i ∉ T)) := by
            rw [Finset.disjoint_left]; intro T h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          rw [hpart, Finset.sum_union hdisj]
          have hpair : ∑ T ∈ S₁.powerset.filter (fun T => i ∈ T),
                ((-1 : ℝ) ^ (S₁.card - T.card)) • ∫ z, gradA T (Function.update x i.succ z) j ∂(M_fac i) =
              -(∑ T ∈ S₁.powerset.filter (fun T => i ∉ T),
                ((-1 : ℝ) ^ (S₁.card - T.card)) • ∫ z, gradA T (Function.update x i.succ z) j ∂(M_fac i)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun T _ => T.erase i)
              (fun T hT => by
                simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
                exact ⟨(Finset.erase_subset i T).trans hT.1, Finset.notMem_erase i T⟩)
              (fun T₁ h₁ T₂ h₂ heq => by
                simp only [Finset.mem_filter] at h₁ h₂
                rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, heq])
              (fun T hT => ⟨insert i T, by
                simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
                exact ⟨Finset.insert_subset hi1 hT.1, Finset.mem_insert_self i T⟩,
                Finset.erase_insert (Finset.mem_filter.mp hT).2⟩)
              (fun T hT => by
                simp only [Finset.mem_filter, Finset.mem_powerset] at hT
                rw [hgradA_upd_mem_ne hT.2 x j hj,
                  show (fun z => gradA (T.erase i) (Function.update x i.succ z) j) = fun _ => gradA (T.erase i) x j by
                    ext z l; rw [hgradA_upd_not_mem (Finset.notMem_erase i T)],
                  integral_const, probReal_univ, one_smul]
                have hle : T.card ≤ S₁.card := Finset.card_le_card hT.1
                have hge1 : 1 ≤ T.card := Finset.one_le_card.mpr ⟨i, hT.2⟩
                have hce : (T.erase i).card = T.card - 1 := Finset.card_erase_of_mem hT.2
                have hsucc : S₁.card - (T.erase i).card = (S₁.card - T.card) + 1 := by omega
                rw [hsucc, pow_succ, mul_neg_one, neg_smul, neg_neg])
          rw [hpair, neg_add_cancel]
        unfold eucInner
        rw [integral_finsetSum _ fun l _ => hcoord_int j l]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [integral_mul_const]
        let Pl : Vec (d j) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d j) => ℝ) l
        have hcomm := Pl.integral_comp_comm hgf_j_int
        change (∫ z, Pl (gfS S₁ (Function.update x i.succ z) j) ∂(M_fac i)) * gfS S₂ x j l = 0
        rw [hcomm, hzero_j, map_zero, zero_mul]
    intro S₁ S₂ hne
    by_cases hsub : S₁ ⊆ S₂
    · have hne2 : ¬ S₂ ⊆ S₁ := fun h => hne (hsub.antisymm h)
      rcases Finset.not_subset.mp hne2 with ⟨i, hi2, hi1⟩
      have hcomm : (∫ x, blockInner (gfS S₁ x) (gfS S₂ x) ∂M) = ∫ x, blockInner (gfS S₂ x) (gfS S₁ x) ∂M :=
        integral_congr_ae (ae_of_all _ fun x => blockInner_comm _ _)
      rw [hcomm]; exact hasym S₂ S₁ i hi2 hi1
    · rcases Finset.not_subset.mp hsub with ⟨i, hi1, hi2⟩
      exact hasym S₁ S₂ i hi1 hi2
  have hpyth : ∀ (c : Finset (Fin k) → ℝ),
      (∫ x, blockSqNorm (∑ S : Finset (Fin k), c S • gfS S x) ∂M) =
        ∑ S : Finset (Fin k), (c S) ^ 2 * ∫ x, blockSqNorm (gfS S x) ∂M := by
    intro c
    have hexp : ∀ x : BlockSpace d,
        blockSqNorm (∑ S : Finset (Fin k), c S • gfS S x) =
          ∑ S₁ : Finset (Fin k), ∑ S₂ : Finset (Fin k), c S₁ * c S₂ * blockInner (gfS S₁ x) (gfS S₂ x) := by
      intro x
      rw [← blockInner_self]
      have hbilL : ∀ (s : Finset (Finset (Fin k))) (v : BlockSpace d),
          blockInner (∑ S ∈ s, c S • gfS S x) v = ∑ S ∈ s, c S * blockInner (gfS S x) v := by
        intro s v; classical induction s using Finset.induction_on with
        | empty => simp [blockInner, eucInner]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, blockInner_add_left, blockInner_smul_left, ih]
      have hbilR : ∀ (s : Finset (Finset (Fin k))) (u : BlockSpace d),
          blockInner u (∑ S ∈ s, c S • gfS S x) = ∑ S ∈ s, c S * blockInner u (gfS S x) := by
        intro s u; rw [blockInner_comm, hbilL]
        exact Finset.sum_congr rfl fun S _ => by rw [blockInner_comm]
      rw [hbilL]
      refine Finset.sum_congr rfl fun S₁ _ => ?_
      rw [hbilR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₂ _ => by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun S₁ _ => integrable_finsetSum _ fun S₂ _ =>
      (hgfS_inner_M S₁ S₂).const_mul (c S₁ * c S₂)]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    rw [integral_finsetSum _ fun S₂ _ => (hgfS_inner_M S₁ S₂).const_mul (c S₁ * c S₂)]
    have hterm : ∀ S₂ : Finset (Fin k),
        (∫ x, c S₁ * c S₂ * blockInner (gfS S₁ x) (gfS S₂ x) ∂M) =
          if S₂ = S₁ then (c S₁) ^ 2 * ∫ x, blockSqNorm (gfS S₁ x) ∂M else 0 := by
      intro S₂
      rw [integral_const_mul]
      by_cases hEq : S₂ = S₁
      · subst hEq; simp only [↓reduceIte, blockInner_self]; ring
      · rw [if_neg hEq, hortho_gfS S₁ S₂ (Ne.symm hEq), mul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hg_pyth : (∫ x, blockSqNorm (g x) ∂M) = ∑ S : Finset (Fin k), ∫ x, blockSqNorm (gfS S x) ∂M := by
    have hg_eq : ∀ x : BlockSpace d, g x = ∑ S : Finset (Fin k), (1 : ℝ) • gfS S x := fun x => by
      simp only [one_smul]
      have h := hmob_g Finset.univ x
      rw [hgradA_univ] at h
      have hpow : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by ext S; simp
      rw [hpow] at h; exact h.symm
    simp_rw [hg_eq, hpyth (fun _ => (1 : ℝ)), one_pow, one_mul]
  have hgh_pyth : ∀ i : Fin k, (∫ x, blockSqNorm (gh i x) ∂M) =
      ∑ S : Finset (Fin k), (if i ∈ S then 1 / (S.card : ℝ) else 0) ^ 2 * ∫ x, blockSqNorm (gfS S x) ∂M := by
    intro i
    have hghi_eq : ∀ x : BlockSpace d, gh i x =
        ∑ S : Finset (Fin k), (if i ∈ S then 1 / (S.card : ℝ) else 0) • gfS S x := fun x => by
      rw [hgh_def]
      have hterm_if : ∀ S : Finset (Fin k),
          (if i ∈ S then 1 / (S.card : ℝ) else 0) • gfS S x =
          if i ∈ S then (1 / (S.card : ℝ)) • gfS S x else 0 := fun S => by split_ifs <;> simp
      simp_rw [hterm_if, ← Finset.sum_filter]
    simp_rw [hghi_eq]
    exact hpyth (fun S => if i ∈ S then 1 / (S.card : ℝ) else 0)
  change (∑ i : Fin k, ∫ y, blockSqNorm (gh i y) ∂M) ≤ ∫ y, blockSqNorm (g y) ∂M
  simp_rw [hgh_pyth]
  rw [Finset.sum_comm, hg_pyth]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [← Finset.sum_mul]
  have hcoeff_le : ∑ i : Fin k, (if i ∈ S then 1 / (S.card : ℝ) else 0) ^ 2 ≤ 1 := by
    have hfilt : ∑ i : Fin k, (if i ∈ S then 1 / (S.card : ℝ) else 0) ^ 2 =
        ∑ _i ∈ S, (1 / (S.card : ℝ)) ^ 2 := by
      have h1 : ∀ i : Fin k, (if i ∈ S then 1 / (S.card : ℝ) else 0) ^ 2 =
          if i ∈ S then (1 / (S.card : ℝ)) ^ 2 else 0 := fun i => by split_ifs <;> simp
      simp_rw [h1, ← Finset.sum_filter]
      have hf : (Finset.univ.filter fun i : Fin k => i ∈ S) = S := by ext i; simp
      rw [hf]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    by_cases hS : S = ∅
    · subst hS; simp
    · have hpos : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      rw [div_pow, one_pow, mul_div_assoc', mul_one, div_le_one (by positivity)]
      nlinarith
  have hnn : 0 ≤ ∫ x, blockSqNorm (gfS S x) ∂M := integral_nonneg fun x => blockSqNorm_nonneg _
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoeff_le hnn

/-- **Section 2, Steps 2–4 (Decomposition `f - T₀ f = ∑ h_i`, Bessel `2π`-Lipschitz bound,
and subset `L²(M)` orthogonality):**
From a `2`-Lipschitz-gradient test function `f`, construct `h_i` and their gradients `gh_i`
satisfying `f - T_0 f = ∑ h_i`, `R_i h_i = 0`, `Lip(∇h_i) ≤ 4`, joint Lipschitz constant `2π`,
and `∑_i M|∇h_i|² ≤ M|∇f|²`. -/
theorem block_decomposition_bounds
    {k : ℕ} (hk : 1 ≤ k) {d : Fin (k + 1) → ℕ}
    {P : Measure (BlockSpace d)}
    {M_fac : (i : Fin k) → Measure (Vec (d i.succ))}
    (hP : IsProbabilityMeasure P) (hP2 : Integrable (fun x => blockSqNorm x) P)
    (hM : ∀ i, IsProbabilityMeasure (M_fac i))
    (hM2 : ∀ i, Integrable (fun y => eucSqNorm y) (M_fac i))
    (f : BlockSpace d → ℝ) (g : BlockSpace d → BlockSpace d)
    (hf_deriv : ∀ x v : BlockSpace d,
      HasDerivAt (fun t : ℝ => f (x + t • v)) (blockInner (g x) v) 0)
    (hg_lip : ∀ x y : BlockSpace d, blockSqNorm (g x - g y) ≤ 4 * blockSqNorm (x - y))
    (hfP : Integrable f P) (hfM : Integrable f (targetProdLaw P M_fac))
    (_hgM : Integrable (fun y => blockSqNorm (g y)) (targetProdLaw P M_fac)) :
    ∃ (h : Fin k → BlockSpace d → ℝ) (gh : Fin k → BlockSpace d → BlockSpace d),
      (∀ i, Integrable (h i) P ∧ Integrable (h i) (replaceBlockLaw P M_fac i)) ∧
      (∀ i, (∫ x, h i x ∂(replaceBlockLaw P M_fac i)) = 0) ∧
      (∫ x, f x ∂P) - (∫ y, f y ∂(targetProdLaw P M_fac)) =
        ∑ i : Fin k, ∫ x, h i x ∂P ∧
      (∀ (i : Fin k) (x v : BlockSpace d),
        HasDerivAt (fun t : ℝ => h i (x + t • v)) (blockInner (gh i x) v) 0) ∧
      (∀ (i : Fin k) (x y : BlockSpace d),
        blockSqNorm (gh i x - gh i y) ≤ 16 * blockSqNorm (x - y)) ∧
      (∀ x y : BlockSpace d,
        ∑ i : Fin k, blockSqNorm (gh i x - gh i y) ≤ (2 * Real.pi) ^ 2 * blockSqNorm (x - y)) ∧
      (∀ i, Integrable (fun y => blockSqNorm (gh i y)) (targetProdLaw P M_fac)) ∧
      (∑ i : Fin k, ∫ y, blockSqNorm (gh i y) ∂(targetProdLaw P M_fac)) ≤
        ∫ y, blockSqNorm (g y) ∂(targetProdLaw P M_fac) := by
  have : IsProbabilityMeasure P := hP
  have hP0_prob : IsProbabilityMeasure (blockMargin P 0) :=
    isProbabilityMeasure_map_of_measurable P (measurable_pi_apply 0)
  have hM_prob_all : ∀ j : Fin (k + 1),
      IsProbabilityMeasure (Fin.cons (α := fun j => Measure (Vec (d j))) (blockMargin P 0) M_fac j) := fun j => by
    cases j using Fin.cases with
    | zero => exact hP0_prob
    | succ i => exact hM i
  let M := targetProdLaw P M_fac
  have hM_prob : IsProbabilityMeasure M := by unfold M targetProdLaw; infer_instance
  have hM2_all : Integrable (fun x => blockSqNorm x) M := by
    unfold blockSqNorm M targetProdLaw
    refine integrable_finsetSum _ fun j _ => ?_
    have hmp := MeasureTheory.measurePreserving_eval
      (Fin.cons (α := fun j => Measure (Vec (d j))) (blockMargin P 0) M_fac) j
    refine hmp.integrable_comp_of_integrable (g := fun y : Vec (d j) => eucSqNorm y) ?_
    cases j using Fin.cases with
    | succ i => exact hM2 i
    | zero =>
      change Integrable (fun y => eucSqNorm y) (P.map fun x => x 0)
      refine (integrable_map_measure (μ := P) (f := fun x : BlockSpace d => x 0) (g := eucSqNorm)
        measurable_eucSqNorm.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable).mpr ?_
      refine hP2.mono' ((measurable_eucSqNorm (n := d 0)).comp
        (measurable_pi_apply (a := (0 : Fin (k + 1))))).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
      exact Finset.single_le_sum (f := fun l => eucSqNorm (x l)) (fun _ _ => eucSqNorm_nonneg _)
        (Finset.mem_univ 0)
  -- Continuity and growth bounds for `g` and `f`
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let N : ℝ := (∑ j : Fin (k + 1), (d j : ℝ)) + 1
    have hN_pos : 0 < N := by positivity
    refine ⟨ε / (2 * Real.sqrt N), by positivity, fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hsq_xy : blockSqNorm (y - x) ≤ N * ‖y - x‖ ^ 2 := by
      unfold blockSqNorm eucSqNorm
      have hstep : ∀ j : Fin (k + 1), ∑ l : Fin (d j), ((y - x) j l) ^ 2 ≤ (d j : ℝ) * ‖y - x‖ ^ 2 := by
        intro j
        calc ∑ l : Fin (d j), ((y - x) j l) ^ 2
            ≤ ∑ _l : Fin (d j), ‖y - x‖ ^ 2 := Finset.sum_le_sum fun l _ => by
              have hci : |(y - x) j l| ≤ ‖y - x‖ :=
                (norm_le_pi_norm ((y - x) j) l).trans (norm_le_pi_norm (y - x) j)
              rw [← sq_abs ((y - x) j l)]
              exact sq_le_sq' (by linarith [abs_nonneg ((y - x) j l), norm_nonneg (y - x)]) hci
          _ = (d j : ℝ) * ‖y - x‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      calc ∑ j : Fin (k + 1), ∑ l : Fin (d j), ((y - x) j l) ^ 2
          ≤ ∑ j : Fin (k + 1), (d j : ℝ) * ‖y - x‖ ^ 2 := Finset.sum_le_sum fun j _ => hstep j
        _ = (∑ j : Fin (k + 1), (d j : ℝ)) * ‖y - x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ N * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [N]; linarith) (sq_nonneg _)
    calc ‖g y - g x‖
        ≤ Real.sqrt (blockSqNorm (g y - g x)) := norm_le_sqrt_blockSqNorm _
      _ ≤ Real.sqrt (4 * blockSqNorm (y - x)) := Real.sqrt_le_sqrt (hg_lip y x)
      _ ≤ Real.sqrt (4 * (N * ‖y - x‖ ^ 2)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq_xy (by norm_num))
      _ = 2 * Real.sqrt N * ‖y - x‖ := by
          rw [show 4 * (N * ‖y - x‖ ^ 2) = (2 * Real.sqrt N * ‖y - x‖) ^ 2 by
            rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring, Real.sqrt_sq (by positivity)]
      _ < ε := by have := (lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt N)).mp hy; linarith
  have hg_growth : ∀ x : BlockSpace d, blockSqNorm (g x) ≤ 2 * blockSqNorm (g 0) + 8 * blockSqNorm x := by
    intro x
    have h1 : g x = (g x - g 0) + g 0 := by abel
    have h2 := blockSqNorm_add_le (g x - g 0) (g 0)
    have h3 := hg_lip x 0
    rw [sub_zero] at h3
    rw [h1]; linarith
  have hf_ftc : ∀ x v : BlockSpace d,
      f (x + v) - f x = ∫ t in (0 : ℝ)..1, blockInner (g (x + t • v)) v := by
    intro x v
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => f (x + t • v)) (blockInner (g (x + s • v)) v) s := by
      intro s _
      have h1 : HasDerivAt (fun u : ℝ => f (x + s • v + u • v)) (blockInner (g (x + s • v)) v) (s - s) := by
        simpa [sub_self] using hf_deriv (x + s • v) v
      have hshift : HasDerivAt (fun t : ℝ => t - s) 1 s := by simpa using (hasDerivAt_id s).sub_const s
      have hcomp := HasDerivAt.comp (h := fun t : ℝ => t - s) s h1 hshift
      simp only [mul_one] at hcomp
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => congrArg f ?_)
      ext j l; simp [Pi.add_apply, Pi.smul_apply]; ring
    have hc : Continuous (fun s : ℝ => blockInner (g (x + s • v)) v) :=
      ((continuous_blockInner_right v).comp
        (hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))).congr fun s =>
          blockInner_comm _ _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
    simpa [one_smul, zero_smul] using h.symm
  have hf_quad : ∀ x : BlockSpace d, |f x| ≤ |f 0| + blockSqNorm (g 0) + 5 * blockSqNorm x := by
    intro x
    have h1 := hf_ftc 0 x
    rw [zero_add] at h1
    have hpt : ∀ t ∈ uIcc (0 : ℝ) 1, |blockInner (g (t • x)) x| ≤ blockSqNorm (g 0) + 5 * blockSqNorm x := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hcs := blockInner_sq_le (g (t • x)) x
      have hgt := hg_growth (t • x)
      rw [blockSqNorm_smul] at hgt
      have hgt' : blockSqNorm (g (t • x)) ≤ 2 * blockSqNorm (g 0) + 8 * blockSqNorm x := by
        nlinarith [blockSqNorm_nonneg x]
      have hsq : |blockInner (g (t • x)) x| ^ 2 ≤ (blockSqNorm (g 0) + 5 * blockSqNorm x) ^ 2 := by
        rw [sq_abs]
        have hm := mul_le_mul_of_nonneg_right hgt' (blockSqNorm_nonneg x)
        nlinarith [sq_nonneg (blockSqNorm (g 0) - blockSqNorm x), blockSqNorm_nonneg (g 0), blockSqNorm_nonneg x]
      exact le_of_sq_le_sq hsq (by linarith [blockSqNorm_nonneg (g 0), blockSqNorm_nonneg x])
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := blockSqNorm (g 0) + 5 * blockSqNorm x)
      (f := fun t : ℝ => blockInner (g (0 + t • x)) x)
      (fun t ht => by
        rw [zero_add, Real.norm_eq_abs]
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact hpt t (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact Ioc_subset_Icc_self ht))
    simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hnorm
    rw [← h1] at hnorm
    have htri := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let N : ℝ := (∑ j : Fin (k + 1), (d j : ℝ)) + 1
    have hN_pos : 0 < N := by positivity
    let Lx : ℝ := Real.sqrt (2 * blockSqNorm (g 0) + 16 * blockSqNorm x + 16 * N) + 1
    have hLx_pos : 0 < Lx := by positivity
    refine ⟨min 1 (ε / (Lx * Real.sqrt N)), by positivity, fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have h1 : ‖y - x‖ < 1 := lt_of_lt_of_le hy (min_le_left _ _)
    have h2 : ‖y - x‖ < ε / (Lx * Real.sqrt N) := lt_of_lt_of_le hy (min_le_right _ _)
    have hsq_xy : blockSqNorm (y - x) ≤ N * ‖y - x‖ ^ 2 := by
      unfold blockSqNorm eucSqNorm
      have hstep : ∀ j : Fin (k + 1), ∑ l : Fin (d j), ((y - x) j l) ^ 2 ≤ (d j : ℝ) * ‖y - x‖ ^ 2 := by
        intro j
        calc ∑ l : Fin (d j), ((y - x) j l) ^ 2
            ≤ ∑ _l : Fin (d j), ‖y - x‖ ^ 2 := Finset.sum_le_sum fun l _ => by
              have hci : |(y - x) j l| ≤ ‖y - x‖ :=
                (norm_le_pi_norm ((y - x) j) l).trans (norm_le_pi_norm (y - x) j)
              rw [← sq_abs ((y - x) j l)]
              exact sq_le_sq' (by linarith [abs_nonneg ((y - x) j l), norm_nonneg (y - x)]) hci
          _ = (d j : ℝ) * ‖y - x‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      calc ∑ j : Fin (k + 1), ∑ l : Fin (d j), ((y - x) j l) ^ 2
          ≤ ∑ j : Fin (k + 1), (d j : ℝ) * ‖y - x‖ ^ 2 := Finset.sum_le_sum fun j _ => hstep j
        _ = (∑ j : Fin (k + 1), (d j : ℝ)) * ‖y - x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ N * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [N]; linarith) (sq_nonneg _)
    have hrt_xy : Real.sqrt (blockSqNorm (y - x)) ≤ Real.sqrt N * ‖y - x‖ := by
      have h := Real.sqrt_le_sqrt hsq_xy
      rwa [Real.sqrt_mul hN_pos.le, Real.sqrt_sq (norm_nonneg _)] at h
    have hftc_xy := hf_ftc x (y - x)
    rw [add_sub_cancel] at hftc_xy
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := Lx * (Real.sqrt N * ‖y - x‖))
      (f := fun t : ℝ => blockInner (g (x + t • (y - x))) (y - x))
      fun t ht => by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        rw [Real.norm_eq_abs]
        have hcs := blockInner_sq_le (g (x + t • (y - x))) (y - x)
        have hsq : |blockInner (g (x + t • (y - x))) (y - x)| ^ 2 ≤
            blockSqNorm (g (x + t • (y - x))) * blockSqNorm (y - x) := by rwa [sq_abs]
        have hrt := Real.le_sqrt_of_sq_le hsq
        rw [Real.sqrt_mul (blockSqNorm_nonneg _)] at hrt
        have hg_bd : blockSqNorm (g (x + t • (y - x))) ≤ 2 * blockSqNorm (g 0) + 16 * blockSqNorm x + 16 * N := by
          have ha := hg_growth (x + t • (y - x))
          have hb := blockSqNorm_add_le x (t • (y - x))
          rw [blockSqNorm_smul] at hb
          have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          have hnorm2 : ‖y - x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y - x)]
          have hxyN : blockSqNorm (y - x) ≤ N := by nlinarith [hN_pos]
          nlinarith [blockSqNorm_nonneg (y - x)]
        have h1' : Real.sqrt (blockSqNorm (g (x + t • (y - x)))) ≤ Lx :=
          (Real.sqrt_le_sqrt hg_bd).trans (by dsimp only [Lx]; linarith)
        exact hrt.trans (mul_le_mul h1' hrt_xy (Real.sqrt_nonneg _) hLx_pos.le)
    simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hnorm
    rw [← hftc_xy] at hnorm
    rw [Real.norm_eq_abs]
    have hlt := (lt_div_iff₀ (by positivity : 0 < Lx * Real.sqrt N)).mp h2
    linarith
  -- Define `A S x = ∫ y, f (maskVec S x y) ∂M` and `gradA S x = ∫ y, projVec S (g (maskVec S x y)) ∂M`
  let A : Finset (Fin k) → BlockSpace d → ℝ := fun S x => ∫ y, f (maskVec S x y) ∂M
  let gradA : Finset (Fin k) → BlockSpace d → BlockSpace d := fun S x => ∫ y, projVec S (g (maskVec S x y)) ∂M
  have hA_int_y : ∀ S x, Integrable (fun y => f (maskVec S x y)) M := fun S x => by
    refine ((integrable_const (|f 0| + blockSqNorm (g 0) + 5 * blockSqNorm x)).add
      (hM2_all.const_mul 5)).mono'
      (hf_cont.comp ((continuous_maskVec S).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    have hq := hf_quad (maskVec S x y)
    have hm := blockSqNorm_maskVec_le S x y
    dsimp only [Pi.add_apply]
    linarith
  have hgradA_int_y : ∀ S x, Integrable (fun y => projVec S (g (maskVec S x y))) M := fun S x => by
    refine ((integrable_const (Real.sqrt (2 * blockSqNorm (g 0) + 8 * blockSqNorm x) + 4)).add
      (hM2_all.const_mul 4)).mono'
      (((continuous_projVec S).comp (hg_cont.comp ((continuous_maskVec S).comp
        (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    have h1 : ‖projVec S (g (maskVec S x y))‖ ≤ Real.sqrt (blockSqNorm (g (maskVec S x y))) :=
      (norm_le_sqrt_blockSqNorm _).trans (Real.sqrt_le_sqrt (blockSqNorm_projVec_le S _))
    have h2 : blockSqNorm (g (maskVec S x y)) ≤ 2 * blockSqNorm (g 0) + 8 * blockSqNorm x + 8 * blockSqNorm y := by
      linarith [hg_growth (maskVec S x y), blockSqNorm_maskVec_le S x y]
    have h3 : Real.sqrt (blockSqNorm (g (maskVec S x y))) ≤
        Real.sqrt (2 * blockSqNorm (g 0) + 8 * blockSqNorm x) + 4 + 4 * blockSqNorm y := by
      have hnn : 0 ≤ Real.sqrt (2 * blockSqNorm (g 0) + 8 * blockSqNorm x) + 4 + 4 * blockSqNorm y := by
        have := blockSqNorm_nonneg y; positivity
      rw [← Real.sqrt_sq hnn]
      apply Real.sqrt_le_sqrt
      have hsq : (Real.sqrt (2 * blockSqNorm (g 0) + 8 * blockSqNorm x)) ^ 2 =
          2 * blockSqNorm (g 0) + 8 * blockSqNorm x := Real.sq_sqrt (by
        have := blockSqNorm_nonneg (g 0); have := blockSqNorm_nonneg x; positivity)
      nlinarith [Real.sqrt_nonneg (2 * blockSqNorm (g 0) + 8 * blockSqNorm x), blockSqNorm_nonneg y]
    dsimp only [Pi.add_apply]; exact h1.trans h3
  have hgradA_sq_int_y : ∀ S x, Integrable (fun y => blockSqNorm (projVec S (g (maskVec S x y)))) M := fun S x => by
    refine ((integrable_const (2 * blockSqNorm (g 0) + 8 * blockSqNorm x)).add
      (hM2_all.const_mul 8)).mono'
      ((continuous_blockSqNorm.comp ((continuous_projVec S).comp (hg_cont.comp
        ((continuous_maskVec S).comp (continuous_const.prodMk continuous_id))))).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (blockSqNorm_nonneg _)]
    dsimp only [Pi.add_apply]
    calc blockSqNorm (projVec S (g (maskVec S x y)))
        ≤ blockSqNorm (g (maskVec S x y)) := blockSqNorm_projVec_le S _
      _ ≤ 2 * blockSqNorm (g 0) + 8 * blockSqNorm (maskVec S x y) := hg_growth _
      _ ≤ 2 * blockSqNorm (g 0) + 8 * blockSqNorm x + 8 * blockSqNorm y := by
          linarith [blockSqNorm_maskVec_le S x y]
  -- Properties of `A` and `gradA`:
  -- (a) `A Finset.univ = f`, `gradA Finset.univ = g`
  have hA_univ : A Finset.univ = f := by
    ext x; dsimp only [A]; simp_rw [maskVec_univ]; simp [integral_const]
  have hgradA_univ : gradA Finset.univ = g := by
    ext x j l; dsimp only [gradA]
    have hproj_univ : ∀ w : BlockSpace d, projVec Finset.univ w = w := fun w => by
      funext j'; refine Fin.cases rfl (fun i => by simp [projVec]) j'
    simp_rw [maskVec_univ, hproj_univ]; simp [integral_const]
  -- (b) `gradA S` is `2`-Lipschitz (`blockSqNorm (gradA S x - gradA S x') ≤ 4 * blockSqNorm (x - x')`)
  have hgradA_lip : ∀ S x x', blockSqNorm (gradA S x - gradA S x') ≤ 4 * blockSqNorm (x - x') := by
    intro S x x'
    have hsub : gradA S x - gradA S x' =
        ∫ y, (projVec S (g (maskVec S x y)) - projVec S (g (maskVec S x' y))) ∂M :=
      (integral_sub (hgradA_int_y S x) (hgradA_int_y S x')).symm
    rw [hsub]
    have hproj_sub : ∀ w₁ w₂ : BlockSpace d, projVec S w₁ - projVec S w₂ = projVec S (w₁ - w₂) := fun w₁ w₂ => by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · funext l; simp [projVec, Pi.sub_apply]
      · funext l; by_cases hi : i ∈ S <;> simp [projVec, hi, Pi.sub_apply]
    have hdiff_sq_int : Integrable (fun y =>
        blockSqNorm (projVec S (g (maskVec S x y)) - projVec S (g (maskVec S x' y)))) M := by
      refine (integrable_const (4 * blockSqNorm (x - x'))).mono'
        ((continuous_blockSqNorm.comp (((continuous_projVec S).comp (hg_cont.comp
          ((continuous_maskVec S).comp (continuous_const.prodMk continuous_id)))).sub
          ((continuous_projVec S).comp (hg_cont.comp ((continuous_maskVec S).comp
            (continuous_const.prodMk continuous_id)))))).aestronglyMeasurable)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (blockSqNorm_nonneg _)]
      rw [hproj_sub]
      calc blockSqNorm (projVec S (g (maskVec S x y) - g (maskVec S x' y)))
          ≤ blockSqNorm (g (maskVec S x y) - g (maskVec S x' y)) := blockSqNorm_projVec_le S _
        _ ≤ 4 * blockSqNorm (maskVec S x y - maskVec S x' y) := hg_lip _ _
        _ = 4 * blockSqNorm (projVec S (x - x')) := by rw [maskVec_sub_eq_projVec]
        _ ≤ 4 * blockSqNorm (x - x') := mul_le_mul_of_nonneg_left (blockSqNorm_projVec_le S _) (by norm_num)
    calc blockSqNorm (∫ y, (projVec S (g (maskVec S x y)) - projVec S (g (maskVec S x' y))) ∂M)
        ≤ ∫ y, blockSqNorm (projVec S (g (maskVec S x y)) - projVec S (g (maskVec S x' y))) ∂M :=
          blockSqNorm_integral_le ((hgradA_int_y S x).sub (hgradA_int_y S x')) hdiff_sq_int
      _ ≤ ∫ _y, (4 * blockSqNorm (x - x')) ∂M := by
          refine integral_mono hdiff_sq_int (integrable_const _) fun y => ?_
          rw [hproj_sub]
          calc blockSqNorm (projVec S (g (maskVec S x y) - g (maskVec S x' y)))
              ≤ blockSqNorm (g (maskVec S x y) - g (maskVec S x' y)) := blockSqNorm_projVec_le S _
            _ ≤ 4 * blockSqNorm (maskVec S x y - maskVec S x' y) := hg_lip _ _
            _ = 4 * blockSqNorm (projVec S (x - x')) := by rw [maskVec_sub_eq_projVec]
            _ ≤ 4 * blockSqNorm (x - x') := mul_le_mul_of_nonneg_left (blockSqNorm_projVec_le S _) (by norm_num)
      _ = 4 * blockSqNorm (x - x') := by simp [integral_const]
  -- (c) `HasDerivAt (fun t => A S (x + t • v)) (blockInner (gradA S x) v) 0`
  have hA_deriv : ∀ S x v, HasDerivAt (fun t : ℝ => A S (x + t • v)) (blockInner (gradA S x) v) 0 := by
    intro S x v
    have hinner_grad : blockInner (gradA S x) v =
        ∫ y, blockInner (g (maskVec S x y)) (projVec S v) ∂M := by
      rw [show blockInner (gradA S x) v = ∫ y, blockInner (projVec S (g (maskVec S x y))) v ∂M by
        unfold blockInner eucInner
        have hcoord : ∀ (j : Fin (k + 1)) (l : Fin (d j)),
            gradA S x j l = ∫ y, projVec S (g (maskVec S x y)) j l ∂M := fun j l => by
          let L : BlockSpace d →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d j) => ℝ) l).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun j' : Fin (k + 1) => Vec (d j')) j)
          exact (L.integral_comp_comm (hgradA_int_y S x)).symm
        have hi_jl : ∀ (j : Fin (k + 1)) (l : Fin (d j)),
            Integrable (fun y => projVec S (g (maskVec S x y)) j l * v j l) M := fun j l => by
          let L : BlockSpace d →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d j) => ℝ) l).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun j' : Fin (k + 1) => Vec (d j')) j)
          exact (L.integrable_comp (hgradA_int_y S x)).mul_const (v j l)
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hi_jl j l]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum _ fun l _ => hi_jl j l]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_mul_const, ← hcoord j l]]
      refine integral_congr_ae (ae_of_all _ fun y => (blockInner_projVec_right S _ _).symm)
    rw [hinner_grad]
    let F : ℝ → BlockSpace d → ℝ := fun t y => f (maskVec S (x + t • v) y)
    let F' : ℝ → BlockSpace d → ℝ := fun t y => blockInner (g (maskVec S (x + t • v) y)) (projVec S v)
    let B_bound : BlockSpace d → ℝ := fun y =>
      (blockSqNorm (g 0) + 8 * blockSqNorm x + 8 * blockSqNorm v + 4 * blockSqNorm y) + blockSqNorm v
    have hB_int : Integrable B_bound M :=
      ((integrable_const (blockSqNorm (g 0) + 8 * blockSqNorm x + 8 * blockSqNorm v)).add
        (hM2_all.const_mul 4)).add (integrable_const (blockSqNorm v))
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) M :=
      Eventually.of_forall fun t => (hA_int_y S (x + t • v)).aestronglyMeasurable
    have h2 : Integrable (F 0) M := by simpa [F] using hA_int_y S x
    have h3 : AEStronglyMeasurable (F' 0) M := by
      have hc : Continuous (F' 0) :=
        ((continuous_blockInner_right (projVec S v)).comp
          (hg_cont.comp ((continuous_maskVec S).comp (continuous_const.prodMk continuous_id)))).congr fun y =>
            blockInner_comm _ _
      exact hc.aestronglyMeasurable
    have h4 : ∀ᵐ y ∂M, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t y‖ ≤ B_bound y := by
      refine ae_of_all _ fun y t ht => ?_
      have ht_abs : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      rw [Real.norm_eq_abs]
      have hcs := blockInner_sq_le (g (maskVec S (x + t • v) y)) (projVec S v)
      have h1' : blockSqNorm (g (maskVec S (x + t • v) y)) ≤
          2 * blockSqNorm (g 0) + 16 * blockSqNorm x + 16 * blockSqNorm v + 8 * blockSqNorm y := by
        have ha := hg_growth (maskVec S (x + t • v) y)
        have hb := blockSqNorm_maskVec_le S (x + t • v) y
        have hc := blockSqNorm_add_le x (t • v)
        rw [blockSqNorm_smul] at hc
        nlinarith [blockSqNorm_nonneg v]
      have h2' : blockSqNorm (projVec S v) ≤ blockSqNorm v := blockSqNorm_projVec_le S v
      have h3' : |F' t y| ≤ (blockSqNorm (g (maskVec S (x + t • v) y)) + blockSqNorm (projVec S v)) / 2 := by
        have hsq : |F' t y| ^ 2 ≤ ((blockSqNorm (g (maskVec S (x + t • v) y)) + blockSqNorm (projVec S v)) / 2) ^ 2 := by
          rw [sq_abs]; nlinarith [sq_nonneg (blockSqNorm (g (maskVec S (x + t • v) y)) - blockSqNorm (projVec S v))]
        exact le_of_sq_le_sq hsq (by linarith [blockSqNorm_nonneg (g (maskVec S (x + t • v) y)), blockSqNorm_nonneg (projVec S v)])
      dsimp only [B_bound]
      linarith [blockSqNorm_nonneg v]
    have h6 : ∀ᵐ y ∂M, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun s => F s y) (F' t y) t := by
      refine ae_of_all _ fun y t _ => ?_
      have hbase : HasDerivAt (fun u : ℝ => f (maskVec S (x + t • v) y + u • projVec S v))
          (blockInner (g (maskVec S (x + t • v) y)) (projVec S v)) (t - t) := by
        simpa [sub_self] using hf_deriv (maskVec S (x + t • v) y) (projVec S v)
      have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by simpa using (hasDerivAt_id t).sub_const t
      have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - t) t hbase hshift
      simp only [mul_one] at hcomp
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => congrArg f ?_)
      rw [maskVec_add_smul, maskVec_add_smul]
      ext j l; simp [Pi.add_apply, Pi.smul_apply]; ring
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) h1 h2 h3 h4 hB_int h6).2
    simpa [F, F'] using hd
  -- (d) Quadratic growth + continuity of `A S` ⇒ integrable under `P`, `M`, and `replaceBlockLaw P M_fac i`
  have hA_quad : ∀ S x, |A S x| ≤ |f 0| + blockSqNorm (g 0) + 5 * (∫ y, blockSqNorm y ∂M) + 5 * blockSqNorm x := by
    intro S x
    calc |A S x|
        ≤ ∫ y, |f (maskVec S x y)| ∂M := abs_integral_le_integral_abs
      _ ≤ ∫ y, (|f 0| + blockSqNorm (g 0) + 5 * blockSqNorm x + 5 * blockSqNorm y) ∂M := by
          refine integral_mono (hA_int_y S x).abs
            ((integrable_const _).add (hM2_all.const_mul 5)) fun y => by
              linarith [hf_quad (maskVec S x y), blockSqNorm_maskVec_le S x y]
      _ = |f 0| + blockSqNorm (g 0) + 5 * blockSqNorm x + 5 * ∫ y, blockSqNorm y ∂M := by
          have ha := integral_add (integrable_const (|f 0| + blockSqNorm (g 0) + 5 * blockSqNorm x))
            (hM2_all.const_mul 5)
          rw [ha, integral_const, probReal_univ, one_smul, integral_const_mul]
      _ = _ := by ring
  have hA_cont : ∀ S, Continuous (A S) := fun S => by
    -- Continuous since `f (maskVec S x y)` is continuous with `M`-integrable domination near each `x`
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    refine continuousAt_of_dominated (bound := fun y => |f 0| + blockSqNorm (g 0) +
        5 * (2 * blockSqNorm x₀ + 2 * (∑ j : Fin (k + 1), (d j : ℝ))) + 5 * blockSqNorm y) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x => (hA_int_y S x).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
      refine ae_of_all _ fun y => ?_
      rw [Real.norm_eq_abs]
      have hdist : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hsq_diff : blockSqNorm (x - x₀) ≤ ∑ j : Fin (k + 1), (d j : ℝ) := by
        unfold blockSqNorm eucSqNorm
        refine Finset.sum_le_sum fun j _ => ?_
        calc ∑ l : Fin (d j), ((x - x₀) j l) ^ 2
            ≤ ∑ _l : Fin (d j), (1 : ℝ) := Finset.sum_le_sum fun l _ => by
              have hci : |(x - x₀) j l| ≤ 1 :=
                ((norm_le_pi_norm ((x - x₀) j) l).trans (norm_le_pi_norm (x - x₀) j)).trans hdist.le
              rw [← sq_abs ((x - x₀) j l)]; nlinarith [abs_nonneg ((x - x₀) j l)]
          _ = (d j : ℝ) := by simp
      have hsq_x : blockSqNorm x ≤ 2 * blockSqNorm x₀ + 2 * ∑ j : Fin (k + 1), (d j : ℝ) := by
        have hadd : x = x₀ + (x - x₀) := by abel
        rw [hadd]; linarith [blockSqNorm_add_le x₀ (x - x₀)]
      linarith [hf_quad (maskVec S x y), blockSqNorm_maskVec_le S x y]
    · exact (integrable_const _).add (hM2_all.const_mul 5)
    · exact ae_of_all _ fun y =>
        (hf_cont.comp ((continuous_maskVec S).comp (continuous_id.prodMk continuous_const))).continuousAt
  have hRi_prob : ∀ i : Fin k, IsProbabilityMeasure (replaceBlockLaw P M_fac i) := fun i => by
    unfold replaceBlockLaw
    have : IsProbabilityMeasure (M_fac i) := hM i
    exact isProbabilityMeasure_map_of_measurable (P.prod (M_fac i)) (measurable_update_block i)
  have hRi_2 : ∀ i : Fin k, Integrable (fun x => blockSqNorm x) (replaceBlockLaw P M_fac i) := fun i => by
    unfold replaceBlockLaw
    have : IsProbabilityMeasure (M_fac i) := hM i
    have hupd := measurable_update_block (d := d) i
    refine (integrable_map_measure measurable_blockSqNorm.aestronglyMeasurable hupd.aemeasurable).mpr ?_
    refine ((hP2.comp_fst (M_fac i)).add ((hM2 i).comp_snd P)).mono'
      (measurable_blockSqNorm.comp hupd).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    dsimp only [Function.comp_apply, Pi.add_apply]
    rw [Real.norm_of_nonneg (blockSqNorm_nonneg _)]
    unfold blockSqNorm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ)]
    simp only [Function.update_self]
    have hsum_eq : ∑ j ∈ Finset.univ.erase i.succ, eucSqNorm (Function.update z.1 i.succ z.2 j) =
        ∑ j ∈ Finset.univ.erase i.succ, eucSqNorm (z.1 j) :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hsum_eq]; linarith [eucSqNorm_nonneg (z.1 i.succ)]
  have hA_int_P : ∀ S, Integrable (A S) P := fun S =>
    ((integrable_const (|f 0| + blockSqNorm (g 0) + 5 * (∫ y, blockSqNorm y ∂M))).add
      (hP2.const_mul 5)).mono' (hA_cont S).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hA_quad S x)
  have hA_int_Ri : ∀ S i, Integrable (A S) (replaceBlockLaw P M_fac i) := fun S i =>
    haveI := hRi_prob i
    ((integrable_const (|f 0| + blockSqNorm (g 0) + 5 * (∫ y, blockSqNorm y ∂M))).add
      ((hRi_2 i).const_mul 5)).mono' (hA_cont S).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hA_quad S x)
  -- (e) `∫ x, A ∅ x ∂P = ∫ y, f y ∂M`
  have hA_empty_P : (∫ x, A ∅ x ∂P) = ∫ y, f y ∂M := by
    have hf_prod : Integrable (fun p : BlockSpace d × BlockSpace d => f (maskVec ∅ p.1 p.2)) (P.prod M) := by
      refine (integrable_map_measure hf_cont.aestronglyMeasurable
        (continuous_maskVec ∅).measurable.aemeasurable).mp ?_
      rw [prod_map_maskVec_empty hP hM]; exact hfM
    calc (∫ x, A ∅ x ∂P)
        = ∫ p : BlockSpace d × BlockSpace d, f (maskVec ∅ p.1 p.2) ∂(P.prod M) :=
          (integral_prod _ hf_prod).symm
      _ = ∫ y, f y ∂((P.prod M).map (fun p => maskVec ∅ p.1 p.2)) :=
          (integral_map (continuous_maskVec ∅).measurable.aemeasurable hf_cont.aestronglyMeasurable).symm
      _ = ∫ y, f y ∂M := by rw [prod_map_maskVec_empty hP hM]
  -- (f) Updating block `i.succ` in `A S`:
  -- If `i ∉ S`: `A S (update x i.succ z) = A S x`
  -- If `i ∈ S`: `∫ z, A S (update x i.succ z) ∂(M_fac i) = A (S.erase i) x`
  have hA_upd_not_mem : ∀ {S : Finset (Fin k)} {i : Fin k}, i ∉ S →
      ∀ x z, A S (Function.update x i.succ z) = A S x := fun hi x z => by
    dsimp only [A]; simp_rw [maskVec_update_not_mem hi]
  have hA_upd_mem : ∀ {S : Finset (Fin k)} {i : Fin k}, i ∈ S →
      ∀ x, (∫ z, A S (Function.update x i.succ z) ∂(M_fac i)) = A (S.erase i) x := by
    intro S i hi x
    have : IsProbabilityMeasure (M_fac i) := hM i
    have hupd_m := measurable_update_block (d := d) i
    have hcomp_int : Integrable (fun p : BlockSpace d × Vec (d i.succ) =>
        f (maskVec (S.erase i) x (Function.update p.1 i.succ p.2))) (M.prod (M_fac i)) := by
      refine (integrable_map_measure
        (hf_cont.comp ((continuous_maskVec (S.erase i)).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        hupd_m.aemeasurable).mp ?_
      rw [targetProdLaw_update_invariant hP hM i]
      exact hA_int_y (S.erase i) x
    have hswap : (∫ z, A S (Function.update x i.succ z) ∂(M_fac i)) =
        ∫ z, ∫ y, f (maskVec (S.erase i) x (Function.update y i.succ z)) ∂M ∂(M_fac i) := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [A]; simp_rw [maskVec_update_mem hi]
    rw [hswap, ← integral_prod_symm _ hcomp_int,
      ← integral_map (f := fun y => f (maskVec (S.erase i) x y)) hupd_m.aemeasurable
        (hf_cont.comp ((continuous_maskVec (S.erase i)).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable,
      targetProdLaw_update_invariant hP hM i]
  have hgradA_upd_not_mem : ∀ {S : Finset (Fin k)} {i : Fin k}, i ∉ S →
      ∀ x z, gradA S (Function.update x i.succ z) = gradA S x := fun hi x z => by
    dsimp only [gradA]; simp_rw [maskVec_update_not_mem hi]
  have hgradA_upd_mem_ne : ∀ {S : Finset (Fin k)} {i : Fin k}, i ∈ S →
      ∀ (x : BlockSpace d) (j : Fin (k + 1)), j ≠ i.succ →
        (∫ z, gradA S (Function.update x i.succ z) j ∂(M_fac i)) = gradA (S.erase i) x j := by
    intro S i hi x j hj
    have : IsProbabilityMeasure (M_fac i) := hM i
    have hupd_m := measurable_update_block (d := d) i
    have hproj_j : ∀ w : BlockSpace d, projVec S w j = projVec (S.erase i) w j := fun w => by
      cases j using Fin.cases with
      | zero => rfl
      | succ m =>
        have hmi : m ≠ i := fun h => hj (congrArg Fin.succ h)
        simp [projVec, hmi]
    let L : BlockSpace d →L[ℝ] Vec (d j) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun j' : Fin (k + 1) => Vec (d j')) j
    have hcomp_int : Integrable (fun p : BlockSpace d × Vec (d i.succ) =>
        projVec (S.erase i) (g (maskVec (S.erase i) x (Function.update p.1 i.succ p.2))) j)
        (M.prod (M_fac i)) := by
      refine (integrable_map_measure
        ((L.continuous.comp ((continuous_projVec (S.erase i)).comp (hg_cont.comp
          ((continuous_maskVec (S.erase i)).comp (continuous_const.prodMk continuous_id)))))).aestronglyMeasurable
        hupd_m.aemeasurable).mp ?_
      rw [targetProdLaw_update_invariant hP hM i]
      exact L.integrable_comp (hgradA_int_y (S.erase i) x)
    have hinner_eq : ∀ z, gradA S (Function.update x i.succ z) j =
        ∫ y, projVec (S.erase i) (g (maskVec (S.erase i) x (Function.update y i.succ z))) j ∂M := by
      intro z
      have h1 := (L.integral_comp_comm (hgradA_int_y S (Function.update x i.succ z))).symm
      dsimp only [L, ContinuousLinearMap.proj_apply] at h1
      dsimp only [gradA]
      rw [h1]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [maskVec_update_mem hi, hproj_j]
    simp_rw [hinner_eq]
    rw [← integral_prod_symm _ hcomp_int,
      ← integral_map (f := fun y => projVec (S.erase i) (g (maskVec (S.erase i) x y)) j)
        hupd_m.aemeasurable
        ((L.continuous.comp ((continuous_projVec (S.erase i)).comp (hg_cont.comp
          ((continuous_maskVec (S.erase i)).comp (continuous_const.prodMk continuous_id)))))).aestronglyMeasurable,
      targetProdLaw_update_invariant hP hM i]
    exact L.integral_comp_comm (hgradA_int_y (S.erase i) x)
  -- Define Möbius ANOVA components `f_S` and `gf_S`
  let fS : Finset (Fin k) → BlockSpace d → ℝ := fun S x =>
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * A T x
  let gfS : Finset (Fin k) → BlockSpace d → BlockSpace d := fun S x =>
    ∑ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card)) • gradA T x
  -- Möbius inversion: `∑ S ∈ U.powerset, fS S x = A U x` and `∑ S ∈ U.powerset, gfS S x = gradA U x`
  have hmob_f : ∀ U x, ∑ S ∈ U.powerset, fS S x = A U x := by
    intro U x
    dsimp only [fS]
    have hswap : ∑ S ∈ U.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * A T x =
        ∑ T ∈ U.powerset, (∑ S ∈ U.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (S.card - T.card)) * A T x := by
      simp_rw [Finset.sum_mul]
      have h1 : ∀ S ∈ U.powerset,
          ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * A T x =
          ∑ T ∈ U.powerset, if T ⊆ S then (-1 : ℝ) ^ (S.card - T.card) * A T x else 0 := by
        intro S hSU
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun hTS => ⟨hTS.trans (Finset.mem_powerset.mp hSU), hTS⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.sum_filter]
    rw [hswap]
    have hcoeff : ∀ T ∈ U.powerset,
        ∑ S ∈ U.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (S.card - T.card) =
        if T = U then 1 else 0 := by
      intro T hTU
      have hsub : T ⊆ U := Finset.mem_powerset.mp hTU
      have hbij : ∑ S ∈ U.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (S.card - T.card) =
          ∑ R ∈ (U \ T).powerset, (-1 : ℝ) ^ R.card := by
        refine Finset.sum_bij (fun S _ => S \ T)
          (fun S hS => by
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
            exact Finset.sdiff_subset_sdiff hS.1 subset_rfl)
          (fun S₁ h₁ S₂ h₂ heq => by
            simp only [Finset.mem_filter, Finset.mem_powerset] at h₁ h₂
            rw [← Finset.sdiff_union_of_subset h₁.2, ← Finset.sdiff_union_of_subset h₂.2, heq])
          (fun R hR => ⟨R ∪ T, by
            simp only [Finset.mem_filter, Finset.mem_powerset] at hR ⊢
            exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hsub, Finset.subset_union_right⟩,
            Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hR) disjoint_sdiff_self_left)⟩)
          (fun S hS => by
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS
            rw [Finset.card_sdiff_of_subset hS.2])
      rw [hbij]
      have hbin : ∑ R ∈ (U \ T).powerset, (-1 : ℝ) ^ R.card = ((-1 : ℝ) + 1) ^ (U \ T).card := by
        have hpa : ((-1 : ℝ) + 1) ^ (U \ T).card = ∏ _a ∈ U \ T, ((-1 : ℝ) + (1 : ℝ)) := by
          rw [Finset.prod_const]
        rw [hpa, Finset.prod_add]
        refine Finset.sum_congr rfl fun R _ => ?_
        simp [Finset.prod_const]
      rw [hbin, neg_add_cancel]
      by_cases hTU_eq : T = U
      · subst hTU_eq; simp
      · rw [if_neg hTU_eq]
        have hne : (U \ T).card ≠ 0 := by
          rw [Finset.card_ne_zero]; exact Finset.sdiff_nonempty.mpr (fun h => hTU_eq (hsub.antisymm h))
        exact zero_pow hne
    have hfin : ∑ T ∈ U.powerset,
        (∑ S ∈ U.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (S.card - T.card)) * A T x =
        ∑ T ∈ U.powerset, (if T = U then 1 else 0) * A T x :=
      Finset.sum_congr rfl fun T hT => by rw [hcoeff T hT]
    rw [hfin]
    simp [Finset.mem_powerset]
  have hmob_g : ∀ U x, ∑ S ∈ U.powerset, gfS S x = gradA U x := by
    intro U x
    ext j l
    have hcoord : ∀ S, gfS S x j l = ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * gradA T x j l := fun S => by
      dsimp only [gfS]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.sum_apply, hcoord]
    -- Exact same Möbius inversion for scalar `T ↦ gradA T x j l`
    have h1 : ∀ S ∈ U.powerset,
        ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * gradA T x j l =
        ∑ T ∈ U.powerset, if T ⊆ S then (-1 : ℝ) ^ (S.card - T.card) * gradA T x j l else 0 := by
      intro S hSU
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hTS => ⟨hTS.trans (Finset.mem_powerset.mp hSU), hTS⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hcoeff : ∀ T ∈ U.powerset,
        ∑ S ∈ U.powerset, (if T ⊆ S then (-1 : ℝ) ^ (S.card - T.card) * gradA T x j l else 0) =
        (if T = U then 1 else 0) * gradA T x j l := by
      intro T hTU
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      congr 1
      have hsub : T ⊆ U := Finset.mem_powerset.mp hTU
      have hbij : ∑ S ∈ U.powerset.filter (fun S => T ⊆ S), (-1 : ℝ) ^ (S.card - T.card) =
          ∑ R ∈ (U \ T).powerset, (-1 : ℝ) ^ R.card := by
        refine Finset.sum_bij (fun S _ => S \ T)
          (fun S hS => by
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
            exact Finset.sdiff_subset_sdiff hS.1 subset_rfl)
          (fun S₁ h₁ S₂ h₂ heq => by
            simp only [Finset.mem_filter, Finset.mem_powerset] at h₁ h₂
            rw [← Finset.sdiff_union_of_subset h₁.2, ← Finset.sdiff_union_of_subset h₂.2, heq])
          (fun R hR => ⟨R ∪ T, by
            simp only [Finset.mem_filter, Finset.mem_powerset] at hR ⊢
            exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hsub, Finset.subset_union_right⟩,
            Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hR) disjoint_sdiff_self_left)⟩)
          (fun S hS => by
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS
            rw [Finset.card_sdiff_of_subset hS.2])
      rw [hbij]
      have hpa : ((-1 : ℝ) + 1) ^ (U \ T).card = ∏ _a ∈ U \ T, ((-1 : ℝ) + (1 : ℝ)) := by
        rw [Finset.prod_const]
      have hbin : ∑ R ∈ (U \ T).powerset, (-1 : ℝ) ^ R.card = ((-1 : ℝ) + 1) ^ (U \ T).card := by
        rw [hpa, Finset.prod_add]; refine Finset.sum_congr rfl fun R _ => by simp [Finset.prod_const]
      rw [hbin, neg_add_cancel]
      by_cases hTU_eq : T = U
      · subst hTU_eq; simp
      · rw [if_neg hTU_eq]
        exact zero_pow (by rw [Finset.card_ne_zero]; exact Finset.sdiff_nonempty.mpr (fun h => hTU_eq (hsub.antisymm h)))
    rw [Finset.sum_congr rfl hcoeff]
    simp [Finset.mem_powerset]
  -- Define `h i x` and `gh i x`
  let h : Fin k → BlockSpace d → ℝ := fun i x =>
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∈ S),
      (1 / (S.card : ℝ)) * fS S x
  let gh : Fin k → BlockSpace d → BlockSpace d := fun i x =>
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∈ S),
      (1 / (S.card : ℝ)) • gfS S x
  -- Integral representation of `gh i x` as `∫ r in 0..1, H_r i x` (and `h i x` similarly):
  let H_grad : ℝ → Fin k → BlockSpace d → BlockSpace d := fun r i x =>
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∉ S),
      (r ^ S.card * (1 - r) ^ (k - 1 - S.card)) • (gradA (insert i S) x - gradA S x)
  have hH_grad_int : ∀ i x, gh i x = ∫ r in (0 : ℝ)..1, H_grad r i x := by
    intro i x
    -- Expand `gradA (insert i S) x - gradA S x = ∑ U ⊆ insert i S, i ∈ U, gfS U x`
    have hdiff_mob : ∀ S : Finset (Fin k), i ∉ S →
        gradA (insert i S) x - gradA S x =
        ∑ U ∈ (insert i S).powerset.filter (fun U => i ∈ U), gfS U x := by
      intro S hiS
      rw [← hmob_g (insert i S) x, ← hmob_g S x]
      have hpart : (insert i S).powerset =
          (insert i S).powerset.filter (fun U => i ∈ U) ∪ S.powerset := by
        ext U; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hU
          by_cases hiU : i ∈ U
          · exact Or.inl ⟨hU, hiU⟩
          · exact Or.inr (fun m hm => (Finset.mem_insert.mp (hU hm)).resolve_left (fun heq => hiU (heq ▸ hm)))
        · rintro (⟨hU, _⟩ | hU)
          · exact hU
          · exact hU.trans (Finset.subset_insert i S)
      have hdisj : Disjoint ((insert i S).powerset.filter (fun U => i ∈ U)) S.powerset := by
        rw [Finset.disjoint_left]
        intro U h1 h2
        exact hiS ((Finset.mem_powerset.mp h2) (Finset.mem_filter.mp h1).2)
      have hsum_ins : ∑ U ∈ (insert i S).powerset, gfS U x =
          (∑ U ∈ (insert i S).powerset.filter (fun U => i ∈ U), gfS U x) + ∑ U ∈ S.powerset, gfS U x := by
        rw [← Finset.sum_union hdisj, ← hpart]
      rw [hsum_ins, add_sub_cancel_right]
    -- Show `H_grad r i x = ∑ U ∋ i, r ^ (U.card - 1) • gfS U x`!
    have hH_eq : ∀ r : ℝ, H_grad r i x =
        ∑ U ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun U => i ∈ U),
          (r ^ (U.card - 1)) • gfS U x := by
      intro r
      dsimp only [H_grad]
      have h1 : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∉ S),
          (r ^ S.card * (1 - r) ^ (k - 1 - S.card)) • (gradA (insert i S) x - gradA S x) =
          ∑ U ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun U => i ∈ U),
            if U ⊆ insert i S then (r ^ S.card * (1 - r) ^ (k - 1 - S.card)) • gfS U x else 0 := by
        intro S hS
        rw [hdiff_mob S (Finset.mem_filter.mp hS).2, Finset.smul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext U; simp [Finset.mem_filter, Finset.mem_powerset, and_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hiU : i ∈ U := (Finset.mem_filter.mp hU).2
      rw [← Finset.sum_filter, ← Finset.sum_smul]
      congr 1
      -- `∑ S ∌ i with U ⊆ insert i S, r^|S| (1-r)^{k-1-|S|} = r^{|U|-1}` by binomial expansion on `univ \ U`!
      have hbij : ∑ S ∈ ((Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∉ S)).filter (fun S => U ⊆ insert i S),
            r ^ S.card * (1 - r) ^ (k - 1 - S.card) =
          ∑ R ∈ (Finset.univ \ U).powerset, r ^ (U.card - 1 + R.card) * (1 - r) ^ ((Finset.univ \ U).card - R.card) := by
        refine Finset.sum_bij (fun S _ => S \ U)
          (fun S _ => by simp only [Finset.mem_powerset]; exact Finset.sdiff_subset_sdiff (Finset.subset_univ S) subset_rfl)
          (fun S₁ h₁ S₂ h₂ heq => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            have hs1 : U.erase i ⊆ S₁ := fun m hm =>
              (Finset.mem_insert.mp (h₁.2 (Finset.mem_erase.mp hm).2)).resolve_left (Finset.mem_erase.mp hm).1
            have hs2 : U.erase i ⊆ S₂ := fun m hm =>
              (Finset.mem_insert.mp (h₂.2 (Finset.mem_erase.mp hm).2)).resolve_left (Finset.mem_erase.mp hm).1
            have hsu1 : S₁ = (S₁ \ U) ∪ U.erase i := by
              ext m; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
              constructor
              · intro hm; by_cases hmU : m ∈ U
                · exact Or.inr ⟨fun h => h₁.1 (h ▸ hm), hmU⟩
                · exact Or.inl ⟨hm, hmU⟩
              · rintro (⟨hm, _⟩ | hm); exact hm; exact hs1 (Finset.mem_erase.mpr hm)
            have hsu2 : S₂ = (S₂ \ U) ∪ U.erase i := by
              ext m; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
              constructor
              · intro hm; by_cases hmU : m ∈ U
                · exact Or.inr ⟨fun h => h₂.1 (h ▸ hm), hmU⟩
                · exact Or.inl ⟨hm, hmU⟩
              · rintro (⟨hm, _⟩ | hm); exact hm; exact hs2 (Finset.mem_erase.mpr hm)
            rw [hsu1, hsu2, heq])
          (fun R hR => ⟨R ∪ U.erase i, by
            simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
            refine ⟨fun hi' => ?_, fun m hm => ?_⟩
            · rcases Finset.mem_union.mp hi' with h1 | h2
              · exact (Finset.mem_sdiff.mp (hR h1)).2 hiU
              · exact (Finset.mem_erase.mp h2).1 rfl
            · by_cases hmi : m = i
              · subst hmi; exact Finset.mem_insert_self m _
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right R (Finset.mem_erase.mpr ⟨hmi, hm⟩)),
            by
              ext m; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
              have hRU : Disjoint R U := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hR) disjoint_sdiff_self_left
              constructor
              · rintro ⟨h1 | h2, hmU⟩; exact h1; exact False.elim (hmU h2.2)
              · intro hmR; exact ⟨Or.inl hmR, Finset.disjoint_left.mp hRU hmR⟩⟩)
          (fun S hS => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            have hsU : U.erase i ⊆ S := fun m hm =>
              (Finset.mem_insert.mp (hS.2 (Finset.mem_erase.mp hm).2)).resolve_left (Finset.mem_erase.mp hm).1
            have hdisj : Disjoint (S \ U) (U.erase i) :=
              Finset.disjoint_of_subset_right (Finset.erase_subset i U) disjoint_sdiff_self_left
            have hS_eq : S = (S \ U) ∪ U.erase i := by
              ext m; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
              constructor
              · intro hm; by_cases hmU : m ∈ U
                · exact Or.inr ⟨fun h => hS.1 (h ▸ hm), hmU⟩
                · exact Or.inl ⟨hm, hmU⟩
              · rintro (⟨hm, _⟩ | hm); exact hm; exact hsU (Finset.mem_erase.mpr hm)
            have hcardS : S.card = U.card - 1 + (S \ U).card := by
              conv_lhs => rw [hS_eq]
              rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hiU, add_comm]
            have hcardC : (Finset.univ \ U).card = k - U.card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
            have hU_ge1 : 1 ≤ U.card := Finset.one_le_card.mpr ⟨i, hiU⟩
            have hU_le : U.card ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ U
            have hsub_eq : k - 1 - S.card = (Finset.univ \ U).card - (S \ U).card := by omega
            rw [hsub_eq, hcardS])
      rw [hbij]
      have hfac : ∀ R ∈ (Finset.univ \ U).powerset,
          r ^ (U.card - 1 + R.card) * (1 - r) ^ ((Finset.univ \ U).card - R.card) =
          r ^ (U.card - 1) * (r ^ R.card * (1 - r) ^ ((Finset.univ \ U).card - R.card)) := fun R _ => by
        rw [pow_add]; ring
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
      have hbin : ∑ R ∈ (Finset.univ \ U).powerset, r ^ R.card * (1 - r) ^ ((Finset.univ \ U).card - R.card) = 1 := by
        have hpa : (r + (1 - r)) ^ (Finset.univ \ U).card = ∏ _a ∈ Finset.univ \ U, (r + (1 - r)) := by
          rw [Finset.prod_const]
        have h1 : (r + (1 - r)) ^ (Finset.univ \ U).card = 1 := by simp
        conv_rhs => rw [← h1, hpa, Finset.prod_add]
        refine Finset.sum_congr rfl fun R hR => ?_
        rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hR)]
      rw [hbin, mul_one]
    simp_rw [hH_eq]
    have hcont_U : ∀ U ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun U => i ∈ U),
        IntervalIntegrable (fun r : ℝ => (r ^ (U.card - 1)) • gfS U x) volume 0 1 := fun U _ =>
      ((continuous_pow (U.card - 1)).smul continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum hcont_U]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [intervalIntegral.integral_smul_const, integral_pow]
    have hU_ge1 : 1 ≤ U.card := Finset.one_le_card.mpr ⟨i, (Finset.mem_filter.mp hU).2⟩
    have hsub : U.card - 1 + 1 = U.card := Nat.sub_add_cancel hU_ge1
    rw [hsub, one_pow, zero_pow (by omega), sub_zero, ← Nat.cast_add_one, hsub, one_div]
  -- Now verify all 8 conjuncts of `block_decomposition_bounds`!
  refine ⟨h, gh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Integrability of `h i` under `P` and `replaceBlockLaw P M_fac i`
    intro i
    have h1 : Integrable (h i) P :=
      integrable_finsetSum _ fun S _ =>
        (integrable_finsetSum _ fun T _ => (hA_int_P T).const_mul _).const_mul _
    have h2 : Integrable (h i) (replaceBlockLaw P M_fac i) :=
      integrable_finsetSum _ fun S _ =>
        (integrable_finsetSum _ fun T _ => (hA_int_Ri T i).const_mul _).const_mul _
    exact ⟨h1, h2⟩
  · -- 2. `∫ x, h i x ∂(replaceBlockLaw P M_fac i) = 0`
    intro i
    have : IsProbabilityMeasure (M_fac i) := hM i
    have hupd_m := measurable_update_block (d := d) i
    have hfs_zero : ∀ S : Finset (Fin k), i ∈ S →
        (∫ x, fS S x ∂(replaceBlockLaw P M_fac i)) = 0 := by
      intro S hiS
      have hfs_cont : Continuous (fS S) :=
        continuous_finsetSum S.powerset fun T _ => Continuous.mul (continuous_const (y := (-1 : ℝ) ^ (S.card - T.card))) (hA_cont T)
      have hfs_int_Ri : Integrable (fS S) (replaceBlockLaw P M_fac i) :=
        integrable_finsetSum _ fun T _ => (hA_int_Ri T i).const_mul _
      unfold replaceBlockLaw at hfs_int_Ri ⊢
      rw [integral_map hupd_m.aemeasurable hfs_cont.aestronglyMeasurable]
      have hprod_int : Integrable (fun p : BlockSpace d × Vec (d i.succ) =>
          fS S (Function.update p.1 i.succ p.2)) (P.prod (M_fac i)) :=
        (integrable_map_measure hfs_cont.aestronglyMeasurable hupd_m.aemeasurable).mp hfs_int_Ri
      rw [integral_prod _ hprod_int]
      refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
      have hT_int : ∀ T ∈ S.powerset, Integrable (fun z => (-1 : ℝ) ^ (S.card - T.card) *
          A T (Function.update x i.succ z)) (M_fac i) := fun T _ => by
        refine ((integrable_const (|f 0| + blockSqNorm (g 0) + 5 * (∫ y, blockSqNorm y ∂M) +
            5 * blockSqNorm x)).add ((hM2 i).const_mul 5)).const_mul |(-1 : ℝ) ^ (S.card - T.card)|
          |>.mono' ?_ (ae_of_all _ fun z => ?_)
        · exact (continuous_const.mul ((hA_cont T).comp (continuous_pi fun j => by
            by_cases hj : j = i.succ
            · subst hj; change Continuous (fun z : Vec (d i.succ) => Function.update x i.succ z i.succ)
              simp only [Function.update_self]; exact continuous_id
            · have h : (fun z : Vec (d i.succ) => Function.update x i.succ z j) = fun _ => x j := by
                funext z; exact Function.update_of_ne hj _ _
              rw [h]; exact continuous_const))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hq := hA_quad T (Function.update x i.succ z)
          have hup : blockSqNorm (Function.update x i.succ z) ≤ blockSqNorm x + eucSqNorm z := by
            unfold blockSqNorm
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ)]
            simp only [Function.update_self]
            have hse : ∑ j ∈ Finset.univ.erase i.succ, eucSqNorm (Function.update x i.succ z j) =
                ∑ j ∈ Finset.univ.erase i.succ, eucSqNorm (x j) :=
              Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
            rw [hse]; linarith [eucSqNorm_nonneg (x i.succ)]
          dsimp only [Pi.add_apply]; linarith
      dsimp only [fS]
      rw [integral_finsetSum _ hT_int]
      simp_rw [integral_const_mul]
      have hpart : S.powerset = S.powerset.filter (fun T => i ∈ T) ∪ S.powerset.filter (fun T => i ∉ T) := by
        ext T; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (S.powerset.filter (fun T => i ∈ T)) (S.powerset.filter (fun T => i ∉ T)) := by
        rw [Finset.disjoint_left]; intro T h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hpart, Finset.sum_union hdisj]
      have hpair : ∑ T ∈ S.powerset.filter (fun T => i ∈ T),
            (-1 : ℝ) ^ (S.card - T.card) * ∫ z, A T (Function.update x i.succ z) ∂(M_fac i) =
          -(∑ T ∈ S.powerset.filter (fun T => i ∉ T),
            (-1 : ℝ) ^ (S.card - T.card) * ∫ z, A T (Function.update x i.succ z) ∂(M_fac i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun T _ => T.erase i)
          (fun T hT => by
            simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
            exact ⟨(Finset.erase_subset i T).trans hT.1, Finset.notMem_erase i T⟩)
          (fun T₁ h₁ T₂ h₂ heq => by
            simp only [Finset.mem_filter] at h₁ h₂
            rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, heq])
          (fun T hT => ⟨insert i T, by
            simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
            exact ⟨Finset.insert_subset hiS hT.1, Finset.mem_insert_self i T⟩,
            Finset.erase_insert (Finset.mem_filter.mp hT).2⟩)
          (fun T hT => by
            simp only [Finset.mem_filter, Finset.mem_powerset] at hT
            rw [hA_upd_mem hT.2]
            simp_rw [hA_upd_not_mem (Finset.notMem_erase i T)]
            rw [integral_const, probReal_univ, one_smul]
            have hle : T.card ≤ S.card := Finset.card_le_card hT.1
            have hge1 : 1 ≤ T.card := Finset.one_le_card.mpr ⟨i, hT.2⟩
            have hce : (T.erase i).card = T.card - 1 := Finset.card_erase_of_mem hT.2
            have hsucc : S.card - (T.erase i).card = (S.card - T.card) + 1 := by omega
            rw [hsucc, pow_succ]; ring)
      rw [hpair, neg_add_cancel]; rfl
    dsimp only [h]
    rw [integral_finsetSum _ fun S _ => (integrable_finsetSum _ fun T _ => (hA_int_Ri T i).const_mul _).const_mul _]
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [integral_const_mul, hfs_zero S (Finset.mem_filter.mp hS).2, mul_zero]
  · -- 3. `∫ f ∂P - ∫ f ∂M = ∑ i, ∫ h i ∂P`
    have hsum_h : ∀ x : BlockSpace d, ∑ i : Fin k, h i x = f x - A ∅ x := by
      intro x
      dsimp only [h]
      have h1 : ∀ i : Fin k,
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∈ S),
            (1 / (S.card : ℝ)) * fS S x =
          ∑ S : Finset (Fin k), if i ∈ S then (1 / (S.card : ℝ)) * fS S x else 0 := fun i => by
        rw [← Finset.sum_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ S : Finset (Fin k),
          (∑ i : Fin k, if i ∈ S then (1 / (S.card : ℝ)) * fS S x else 0) =
          if S = ∅ then 0 else fS S x := by
        intro S
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun i : Fin k => i ∈ S) = S := by ext i; simp
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        by_cases hS : S = ∅
        · subst hS; simp
        · rw [if_neg hS]
          have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
          field_simp [hpos]
      simp_rw [h2]
      have htot := hmob_f Finset.univ x
      rw [hA_univ] at htot
      have hpow_univ : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by ext S; simp
      rw [hpow_univ] at htot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin k)))] at htot ⊢
      have hzero_f : fS ∅ x = A ∅ x := by simp [fS]
      simp only [↓reduceIte, zero_add]
      have hrest : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)), (if S = ∅ then 0 else fS S x) =
          ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin k)), fS S x :=
        Finset.sum_congr rfl fun S hS => if_neg (Finset.mem_erase.mp hS).1
      rw [hrest]; linarith
    rw [← hA_empty_P, ← integral_sub hfP (hA_int_P ∅),
      ← integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun S _ => (integrable_finsetSum _ fun T _ => (hA_int_P T).const_mul _).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun x => (hsum_h x).symm)
  · -- 4. Directional derivative `HasDerivAt (fun t => h i (x + t • v)) (blockInner (gh i x) v) 0`
    intro i x v
    have hinner_sum : blockInner (gh i x) v =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∈ S),
          (1 / (S.card : ℝ)) * ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * blockInner (gradA T x) v := by
      dsimp only [gh, gfS]
      have hbil : ∀ (s : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℝ) (w : Finset (Fin k) → BlockSpace d),
          blockInner (∑ S ∈ s, c S • w S) v = ∑ S ∈ s, c S * blockInner (w S) v := by
        intro s c w
        classical
        induction s using Finset.induction_on with
        | empty => simp [blockInner, eucInner]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, blockInner_add_left, blockInner_smul_left, ih]
      rw [hbil]
      refine Finset.sum_congr rfl fun S _ => by rw [hbil]
    rw [hinner_sum]
    dsimp only [h, fS]
    refine HasDerivAt.fun_sum fun S _ => (HasDerivAt.fun_sum fun T _ => (hA_deriv T x v).const_mul _).const_mul _
  · -- 5. Individual `4`-Lipschitzness: `blockSqNorm (gh i x - gh i y) ≤ 16 * blockSqNorm (x - y)`
    intro i x y
    rw [hH_grad_int i x, hH_grad_int i y]
    have hcont_H : ∀ z, Continuous (fun r : ℝ => H_grad r i z) := fun z =>
      continuous_finsetSum _ fun S _ =>
        ((continuous_pow S.card).mul ((continuous_const.sub continuous_id).pow (k - 1 - S.card))).smul continuous_const
    have hsub : (∫ r in (0 : ℝ)..1, H_grad r i x) - (∫ r in (0 : ℝ)..1, H_grad r i y) =
        ∫ r in (0 : ℝ)..1, (H_grad r i x - H_grad r i y) :=
      (intervalIntegral.integral_sub ((hcont_H x).intervalIntegrable 0 1)
        ((hcont_H y).intervalIntegrable 0 1)).symm
    rw [hsub]
    -- Pointwise `blockSqNorm (H_grad r i x - H_grad r i y) ≤ 16 * blockSqNorm (x - y)` on `[0, 1]`
    have hH_lip : ∀ r ∈ Icc (0 : ℝ) 1,
        blockSqNorm (H_grad r i x - H_grad r i y) ≤ 16 * blockSqNorm (x - y) := by
      intro r hr
      let s0 := (Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∉ S)
      let p : Finset (Fin k) → ℝ := fun S => r ^ S.card * (1 - r) ^ (k - 1 - S.card)
      have hp_nn : ∀ S ∈ s0, 0 ≤ p S := fun S _ => mul_nonneg (pow_nonneg hr.1 _) (pow_nonneg (sub_nonneg.mpr hr.2) _)
      have hp_sum : ∑ S ∈ s0, p S = 1 := by
        have hbij : ∑ S ∈ s0, p S = ∑ S ∈ (Finset.univ.erase i).powerset,
            r ^ S.card * (1 - r) ^ ((Finset.univ.erase i).card - S.card) := by
          refine Finset.sum_congr ?_ fun S hS => ?_
          · ext S; simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
            exact ⟨fun hiS m hm => Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hm), Finset.mem_univ m⟩,
              fun h hiS => (Finset.mem_erase.mp (h hiS)).1 rfl⟩
          · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [hbij]
        have hpa : (r + (1 - r)) ^ (Finset.univ.erase i).card = ∏ _a ∈ Finset.univ.erase i, (r + (1 - r)) := by
          rw [Finset.prod_const]
        have h1 : (r + (1 - r)) ^ (Finset.univ.erase i).card = 1 := by simp
        conv_rhs => rw [← h1, hpa, Finset.prod_add]
        refine Finset.sum_congr rfl fun R hR => ?_
        rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hR)]
      have hdiff_eq : H_grad r i x - H_grad r i y =
          ∑ S ∈ s0, p S • ((gradA (insert i S) x - gradA (insert i S) y) - (gradA S x - gradA S y)) := by
        dsimp only [H_grad, s0, p]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        ext j l; simp [Pi.sub_apply, Pi.smul_apply]; ring
      rw [hdiff_eq]
      -- Convexity of `blockSqNorm`: `|∑ p_S v_S|² ≤ (∑ p_S) ∑ p_S |v_S|²`
      have hconv : ∀ (v : Finset (Fin k) → BlockSpace d),
          blockSqNorm (∑ S ∈ s0, p S • v S) ≤ ∑ S ∈ s0, p S * blockSqNorm (v S) := by
        intro v
        unfold blockSqNorm eucSqNorm
        have h1 : ∀ (j : Fin (k + 1)) (l : Fin (d j)),
            ((∑ S ∈ s0, p S • v S) j l) ^ 2 ≤ ∑ S ∈ s0, p S * (v S j l) ^ 2 := by
          intro j l
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := s0)
            (f := fun S => Real.sqrt (p S)) (g := fun S => Real.sqrt (p S) * v S j l)
          have hsq1 : ∑ S ∈ s0, (Real.sqrt (p S)) ^ 2 = 1 := by
            rw [Finset.sum_congr rfl fun S hS => Real.sq_sqrt (hp_nn S hS), hp_sum]
          have hsq2 : ∑ S ∈ s0, (Real.sqrt (p S) * v S j l) ^ 2 = ∑ S ∈ s0, p S * (v S j l) ^ 2 :=
            Finset.sum_congr rfl fun S hS => by rw [mul_pow, Real.sq_sqrt (hp_nn S hS)]
          have hlhs : ∑ S ∈ s0, Real.sqrt (p S) * (Real.sqrt (p S) * v S j l) = (∑ S ∈ s0, p S • v S) j l := by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun S hS => by rw [← mul_assoc, Real.mul_self_sqrt (hp_nn S hS)]
          rw [hlhs, hsq1, hsq2, one_mul] at hcs; exact hcs
        calc ∑ j : Fin (k + 1), ∑ l : Fin (d j), ((∑ S ∈ s0, p S • v S) j l) ^ 2
            ≤ ∑ j : Fin (k + 1), ∑ l : Fin (d j), ∑ S ∈ s0, p S * (v S j l) ^ 2 :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => h1 j l
          _ = ∑ j : Fin (k + 1), ∑ S ∈ s0, ∑ l : Fin (d j), p S * (v S j l) ^ 2 :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ S ∈ s0, ∑ j : Fin (k + 1), ∑ l : Fin (d j), p S * (v S j l) ^ 2 := Finset.sum_comm
          _ = ∑ S ∈ s0, p S * ∑ j : Fin (k + 1), ∑ l : Fin (d j), (v S j l) ^ 2 :=
              Finset.sum_congr rfl fun S _ => by simp only [Finset.mul_sum]
      calc blockSqNorm (∑ S ∈ s0, p S • ((gradA (insert i S) x - gradA (insert i S) y) - (gradA S x - gradA S y)))
          ≤ ∑ S ∈ s0, p S * blockSqNorm ((gradA (insert i S) x - gradA (insert i S) y) - (gradA S x - gradA S y)) := hconv _
        _ ≤ ∑ S ∈ s0, p S * (16 * blockSqNorm (x - y)) := by
            refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (hp_nn S hS)
            have h2 := blockSqNorm_sub_le (gradA (insert i S) x - gradA (insert i S) y) (gradA S x - gradA S y)
            linarith [hgradA_lip (insert i S) x y, hgradA_lip S x y]
        _ = 16 * blockSqNorm (x - y) := by rw [← Finset.sum_mul, hp_sum, one_mul]
    -- Apply Jensen on `[0, 1]` (viewed as probability measure `volume.restrict (Ioc 0 1)`)
    let μ01 : Measure ℝ := volume.restrict (Ioc 0 1)
    have hμ01_prob : IsProbabilityMeasure μ01 :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
    have heq_int : (∫ r in (0 : ℝ)..1, (H_grad r i x - H_grad r i y)) =
        ∫ r, (H_grad r i x - H_grad r i y) ∂μ01 :=
      intervalIntegral.integral_of_le (by norm_num)
    rw [heq_int]
    have hcont_d : Continuous (fun r => H_grad r i x - H_grad r i y) := (hcont_H x).sub (hcont_H y)
    have hjen := blockSqNorm_integral_le (μ := μ01)
      (hcont_d.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((continuous_blockSqNorm.comp hcont_d).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    calc blockSqNorm (∫ r, (H_grad r i x - H_grad r i y) ∂μ01)
        ≤ ∫ r, blockSqNorm (H_grad r i x - H_grad r i y) ∂μ01 := hjen
      _ ≤ ∫ _r, (16 * blockSqNorm (x - y)) ∂μ01 := by
          refine integral_mono_ae
            ((continuous_blockSqNorm.comp hcont_d).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (integrable_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact hH_lip r (Ioc_subset_Icc_self hr)
      _ = 16 * blockSqNorm (x - y) := by simp [integral_const]
  · -- 6. Joint Bessel `2π`-Lipschitz bound: `∑ i, blockSqNorm (gh i x - gh i y) ≤ (2π)² blockSqNorm (x - y)`
    exact fun x y => anova_bessel_lipschitz gradA gh hgradA_lip hH_grad_int x y
  · -- 7. Integrability of `blockSqNorm (gh i y)` under `M`
    intro i
    have hcont_gradA : ∀ T, Continuous (gradA T) := fun T => by
      rw [Metric.continuous_iff]
      intro a δ hδ
      let N : ℝ := (∑ j : Fin (k + 1), (d j : ℝ)) + 1
      have hN_pos : 0 < N := by positivity
      refine ⟨δ / (2 * Real.sqrt N), by positivity, fun b hb => ?_⟩
      rw [dist_eq_norm] at hb ⊢
      have hsq_ab : blockSqNorm (b - a) ≤ N * ‖b - a‖ ^ 2 := by
        unfold blockSqNorm eucSqNorm
        have hstep : ∀ j : Fin (k + 1), ∑ l : Fin (d j), ((b - a) j l) ^ 2 ≤ (d j : ℝ) * ‖b - a‖ ^ 2 := by
          intro j
          calc ∑ l : Fin (d j), ((b - a) j l) ^ 2
              ≤ ∑ _l : Fin (d j), ‖b - a‖ ^ 2 := Finset.sum_le_sum fun l _ => by
                have hci : |(b - a) j l| ≤ ‖b - a‖ :=
                  (norm_le_pi_norm ((b - a) j) l).trans (norm_le_pi_norm (b - a) j)
                rw [← sq_abs ((b - a) j l)]
                exact sq_le_sq' (by linarith [abs_nonneg ((b - a) j l), norm_nonneg (b - a)]) hci
            _ = (d j : ℝ) * ‖b - a‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        calc ∑ j : Fin (k + 1), ∑ l : Fin (d j), ((b - a) j l) ^ 2
            ≤ ∑ j : Fin (k + 1), (d j : ℝ) * ‖b - a‖ ^ 2 := Finset.sum_le_sum fun j _ => hstep j
          _ = (∑ j : Fin (k + 1), (d j : ℝ)) * ‖b - a‖ ^ 2 := (Finset.sum_mul _ _ _).symm
          _ ≤ N * ‖b - a‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [N]; linarith) (sq_nonneg _)
      calc ‖gradA T b - gradA T a‖
          ≤ Real.sqrt (blockSqNorm (gradA T b - gradA T a)) := norm_le_sqrt_blockSqNorm _
        _ ≤ Real.sqrt (4 * blockSqNorm (b - a)) := Real.sqrt_le_sqrt (hgradA_lip T b a)
        _ ≤ Real.sqrt (4 * (N * ‖b - a‖ ^ 2)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq_ab (by norm_num))
        _ = 2 * Real.sqrt N * ‖b - a‖ := by
            rw [show 4 * (N * ‖b - a‖ ^ 2) = (2 * Real.sqrt N * ‖b - a‖) ^ 2 by
              rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring, Real.sqrt_sq (by positivity)]
        _ < δ := by have := (lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt N)).mp hb; linarith
    have hcont_i : Continuous (gh i) :=
      continuous_finsetSum _ fun S _ => by
        have hS : Continuous (gfS S) := continuous_finsetSum S.powerset fun T _ =>
          Continuous.smul (continuous_const (y := ((-1 : ℝ) ^ (S.card - T.card)))) (hcont_gradA T)
        exact Continuous.smul (continuous_const (y := (1 / (S.card : ℝ)))) hS
    -- Linear growth of `gh i` from linear growth of each `gradA T`
    have hgradA_growth : ∀ T x, blockSqNorm (gradA T x) ≤ 2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x := by
      intro T x
      have h1 : gradA T x = (gradA T x - gradA T 0) + gradA T 0 := by abel
      have h2 := blockSqNorm_add_le (gradA T x - gradA T 0) (gradA T 0)
      have h3 := hgradA_lip T x 0; rw [sub_zero] at h3
      rw [h1]; linarith
    have hgh_growth : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ x, blockSqNorm (gh i x) ≤ C₀ + C₁ * blockSqNorm x := by
      -- Since `gh i` is a finite linear combination of `gradA T` (each of linear growth), use `Cauchy-Schwarz` on the finite sum
      let B0 : ℝ := ∑ S : Finset (Fin k), ∑ T : Finset (Fin k), blockSqNorm (gradA T 0) + 1
      have hB0_nn : 0 ≤ B0 := by
        dsimp only [B0]
        have : 0 ≤ ∑ _S : Finset (Fin k), ∑ T : Finset (Fin k), blockSqNorm (gradA T 0) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => blockSqNorm_nonneg _
        linarith
      let K : ℝ := ((Finset.univ : Finset (Finset (Fin k))).card : ℝ) ^ 2
      refine ⟨2 * K * B0 * K, 8 * K * K, by positivity, by positivity, fun x => ?_⟩
      -- Simpler: use `gh i x = ∫_0^1 H_grad r i x dr` or just `Lip(gh i) ≤ 4` from above?
      -- Even simpler: bound `blockSqNorm (∑ S ∈ s, c S • w S) ≤ s.card * ∑ S ∈ s, (c S)^2 * blockSqNorm (w S)`!
      have hsum_sq : ∀ (s : Finset (Finset (Fin k))) (w : Finset (Fin k) → BlockSpace d),
          blockSqNorm (∑ a ∈ s, w a) ≤ (s.card : ℝ) * ∑ a ∈ s, blockSqNorm (w a) := by
        intro s w
        unfold blockSqNorm eucSqNorm
        rw [Finset.mul_sum]
        calc ∑ j : Fin (k + 1), ∑ l : Fin (d j), ((∑ a ∈ s, w a) j l) ^ 2
            ≤ ∑ j : Fin (k + 1), ∑ l : Fin (d j), (s.card : ℝ) * ∑ a ∈ s, (w a j l) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
              simp only [Finset.sum_apply]
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := s) (f := fun _ => (1 : ℝ)) (g := fun a => w a j l)
              simpa [Finset.sum_const, nsmul_eq_mul] using hcs
          _ = ∑ a ∈ s, (s.card : ℝ) * ∑ j : Fin (k + 1), ∑ l : Fin (d j), (w a j l) ^ 2 := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
      -- Apply `hsum_sq` twice (outer over `S ∋ i`, inner over `T ⊆ S`)
      have hcard_le : ∀ s : Finset (Finset (Fin k)), (s.card : ℝ) ≤ (Finset.univ : Finset (Finset (Fin k))).card :=
        fun s => Nat.cast_le.mpr (Finset.card_le_univ s)
      have h1 := hsum_sq ((Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∈ S))
        (fun S : Finset (Fin k) => (1 / (S.card : ℝ)) • gfS S x)
      have h2 : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∈ S),
          blockSqNorm ((1 / (S.card : ℝ)) • gfS S x) ≤
            (Finset.univ : Finset (Finset (Fin k))).card *
              ∑ T : Finset (Fin k), (2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x) := by
        intro S hS
        rw [blockSqNorm_smul]
        have hSc : (1 : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr ⟨i, (Finset.mem_filter.mp hS).2⟩
        have hinv : (1 / (S.card : ℝ)) ^ 2 ≤ 1 := by
          rw [div_pow, one_pow, div_le_one (by positivity)]; nlinarith
        have hinner := hsum_sq S.powerset (fun T => ((-1 : ℝ) ^ (S.card - T.card)) • gradA T x)
        have hterm : ∑ T ∈ S.powerset, blockSqNorm (((-1 : ℝ) ^ (S.card - T.card)) • gradA T x) ≤
            ∑ T : Finset (Fin k), (2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x) := by
          calc ∑ T ∈ S.powerset, blockSqNorm (((-1 : ℝ) ^ (S.card - T.card)) • gradA T x)
              = ∑ T ∈ S.powerset, blockSqNorm (gradA T x) := Finset.sum_congr rfl fun T _ => by
                  rw [blockSqNorm_smul]; simp [← pow_mul, pow_mul_comm]
            _ ≤ ∑ T ∈ S.powerset, (2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x) :=
                Finset.sum_le_sum fun T _ => hgradA_growth T x
            _ ≤ ∑ T : Finset (Fin k), (2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x) :=
                Finset.sum_le_univ_sum_of_nonneg fun T => by
                  have := blockSqNorm_nonneg (gradA T 0); have := blockSqNorm_nonneg x; positivity
        have hcl := hcard_le S.powerset
        have hnn := Finset.sum_nonneg fun T (_ : T ∈ Finset.univ) =>
          (show 0 ≤ 2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x by
            have := blockSqNorm_nonneg (gradA T 0); have := blockSqNorm_nonneg x; positivity)
        have hstep : blockSqNorm (gfS S x) ≤ ((Finset.univ : Finset (Finset (Fin k))).card : ℝ) *
            ∑ T : Finset (Fin k), (2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x) :=
          hinner.trans (mul_le_mul hcl hterm (Finset.sum_nonneg fun _ _ => blockSqNorm_nonneg _) (by positivity))
        have hstep2 := mul_le_mul_of_nonneg_right hinv (blockSqNorm_nonneg (gfS S x))
        linarith
      have htot := h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) (by positivity))
      rw [Finset.sum_const, nsmul_eq_mul] at htot
      have hcard_f := hcard_le ((Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∈ S))
      set U : ℝ := ((Finset.univ : Finset (Finset (Fin k))).card : ℝ)
      have hU_ge1 : 1 ≤ U := by
        dsimp only [U]
        exact_mod_cast Finset.one_le_card.mpr ⟨∅, Finset.mem_univ _⟩
      have hsum_split : ∑ T : Finset (Fin k), (2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x) =
          2 * (∑ T : Finset (Fin k), blockSqNorm (gradA T 0)) + 8 * U * blockSqNorm x := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      have hB0_ge : ∑ T : Finset (Fin k), blockSqNorm (gradA T 0) ≤ B0 := by
        dsimp only [B0]
        have hle : ∑ T : Finset (Fin k), blockSqNorm (gradA T 0) ≤
            ∑ _S : Finset (Fin k), ∑ T : Finset (Fin k), blockSqNorm (gradA T 0) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hnn := Finset.sum_nonneg fun T (_ : T ∈ Finset.univ) => blockSqNorm_nonneg (gradA T 0)
          nlinarith
        linarith
      have hfin_le : blockSqNorm (gh i x) ≤ U * (U * (U * (2 * B0 + 8 * U * blockSqNorm x))) := by
        have hnn_x : 0 ≤ blockSqNorm x := blockSqNorm_nonneg x
        have hnn_sum : 0 ≤ ∑ T : Finset (Fin k), blockSqNorm (gradA T 0) :=
          Finset.sum_nonneg fun _ _ => blockSqNorm_nonneg _
        have hnn_inner : 0 ≤ U * (2 * B0 + 8 * U * blockSqNorm x) := by positivity
        have hnn_inner2 : 0 ≤ U * (2 * ∑ T : Finset (Fin k), blockSqNorm (gradA T 0) + 8 * U * blockSqNorm x) := by
          positivity
        have h1' : ((Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∈ S)).card *
            (U * ∑ T : Finset (Fin k), (2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x)) ≤
            U * (U * (2 * B0 + 8 * U * blockSqNorm x)) := by
          rw [hsum_split]
          have ha : U * (2 * ∑ T : Finset (Fin k), blockSqNorm (gradA T 0) + 8 * U * blockSqNorm x) ≤
              U * (2 * B0 + 8 * U * blockSqNorm x) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact mul_le_mul hcard_f ha hnn_inner2 (by positivity)
        have hnn_l : 0 ≤ ((Finset.univ : Finset (Finset (Fin k))).filter (fun S => i ∈ S)).card *
            (U * ∑ T : Finset (Fin k), (2 * blockSqNorm (gradA T 0) + 8 * blockSqNorm x)) := by
          rw [hsum_split]; positivity
        exact htot.trans (mul_le_mul hcard_f h1' hnn_l (by positivity))
      have hK_eq : K = U ^ 2 := rfl
      have hU3 : U * (U * U) ≤ K * K := by rw [hK_eq]; nlinarith
      have hU4 : U * (U * (U * U)) = K * K := by rw [hK_eq]; ring
      nlinarith [blockSqNorm_nonneg x]
    rcases hgh_growth with ⟨C₀, C₁, _, _, hgr⟩
    exact ((integrable_const C₀).add (hM2_all.const_mul C₁)).mono'
      (continuous_blockSqNorm.comp hcont_i).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (blockSqNorm_nonneg _)]; exact hgr y)
  · -- 8. `L²(M)` orthogonality: `∑ i, ∫ |gh i|² ∂M ≤ ∫ |g|² ∂M`
    exact anova_orthogonality_M hP hM hM2 hM_prob hM2_all g gradA gfS gh
      (fun _ _ => rfl) hgradA_int_y hgradA_univ hgradA_lip
      (fun h => hgradA_upd_not_mem h) (fun h => hgradA_upd_mem_ne h)
      (fun _ _ => rfl) hmob_g (fun _ _ => rfl)

/-- **Theorem 1.3 (`th:prod`, Section 2):**
Combines `midpoint_potential_exists`, `block_decomposition_bounds`, Taylor's inequality,
Cauchy–Schwarz, and the quadratic inequality `W²/2 ≤ (2 + 2π) W √b + 2b → W² ≤ 289 b`. -/
theorem theorem_1_3_proof
    (hBrenier : VillaniBrenier)
    {k : ℕ} (hk : 1 ≤ k) (d : Fin (k + 1) → ℕ)
    (P : Measure (BlockSpace d))
    (M_fac : (i : Fin k) → Measure (Vec (d i.succ)))
    (hP : IsProbabilityMeasure P)
    (hP2 : Integrable (fun x => blockSqNorm x) P)
    (hM : ∀ i, IsProbabilityMeasure (M_fac i))
    (hM2 : ∀ i, Integrable (fun y => eucSqNorm y) (M_fac i)) :
    w2SqBlock P (targetProdLaw P M_fac) ≤
      289 * ∑ i : Fin k, w2SqBlock P (replaceBlockLaw P M_fac i) := by
  have : IsProbabilityMeasure P := hP
  have hP0_prob : IsProbabilityMeasure (blockMargin P 0) :=
    isProbabilityMeasure_map_of_measurable P (measurable_pi_apply 0)
  have hM_prob_all : ∀ j : Fin (k + 1),
      IsProbabilityMeasure (Fin.cons (α := fun j => Measure (Vec (d j))) (blockMargin P 0) M_fac j) := fun j => by
    cases j using Fin.cases with
    | zero => exact hP0_prob
    | succ i => exact hM i
  have hTarget_prob : IsProbabilityMeasure (targetProdLaw P M_fac) := by
    unfold targetProdLaw; infer_instance
  have hTarget_2 : Integrable (fun x => blockSqNorm x) (targetProdLaw P M_fac) := by
    unfold blockSqNorm targetProdLaw
    refine integrable_finsetSum _ fun j _ => ?_
    have hmp := MeasureTheory.measurePreserving_eval
      (Fin.cons (α := fun j => Measure (Vec (d j))) (blockMargin P 0) M_fac) j
    refine hmp.integrable_comp_of_integrable (g := fun y : Vec (d j) => eucSqNorm y) ?_
    cases j using Fin.cases with
    | succ i => exact hM2 i
    | zero =>
      change Integrable (fun y => eucSqNorm y) (P.map fun x => x 0)
      refine (integrable_map_measure (μ := P) (f := fun x : BlockSpace d => x 0) (g := eucSqNorm)
        measurable_eucSqNorm.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable).mpr ?_
      refine hP2.mono' ((measurable_eucSqNorm (n := d 0)).comp
        (measurable_pi_apply (a := (0 : Fin (k + 1))))).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (eucSqNorm_nonneg _)]
      exact Finset.single_le_sum (f := fun l => eucSqNorm (x l)) (fun _ _ => eucSqNorm_nonneg _)
        (Finset.mem_univ 0)
  -- 1. Apply Villani–Brenier to `P` and `M = targetProdLaw P M_fac`
  let M := targetProdLaw P M_fac
  rcases hBrenier k d P M hP hTarget_prob hP2 hTarget_2 with
    ⟨π, φ, hπ, hπ1, hπ2, hπint, hπopt, hφbot, hφtop, hφlsc, hφconv, hsub⟩
  -- 2. Apply `midpoint_potential_exists`
  rcases midpoint_potential_exists hP hTarget_prob hP2 hTarget_2 π φ hπ hπ1 hπ2 hπint hπopt
      hφbot hφtop hφlsc hφconv hsub with
    ⟨f, g, hf_deriv, hg_lip, hfP, hfM, hgM, hgap, hgM_le⟩
  -- 3. Apply `block_decomposition_bounds`
  rcases block_decomposition_bounds hk hP hP2 hM hM2 f g hf_deriv hg_lip hfP hfM hgM with
    ⟨h, gh, hh_int, hh_zero, hdecomp, hgh_deriv, hgh_lip1, hgh_lip_all, hghM_int, hghM_sum⟩
  set Wsq := w2SqBlock P M
  set W := Real.sqrt Wsq
  have hWsq_nn : 0 ≤ Wsq := w2SqBlock_nonneg P M
  have hW_nn : 0 ≤ W := Real.sqrt_nonneg Wsq
  have hW_sq : W ^ 2 = Wsq := Real.sq_sqrt hWsq_nn
  -- 4. L²(π) triangle inequality: `√(∑_i ∫ |gh i|² ∂P) ≤ (2 + 2π) W`
  have hghP_int : ∀ i : Fin k, Integrable (fun x => blockSqNorm (gh i x)) P := fun i => by
    have hcont_i : Continuous (gh i) := by
      rw [Metric.continuous_iff]
      intro x ε hε
      let N : ℝ := (∑ j : Fin (k + 1), (d j : ℝ)) + 1
      have hN_pos : 0 < N := by positivity
      refine ⟨ε / (4 * Real.sqrt N), by positivity, fun y hy => ?_⟩
      rw [dist_eq_norm] at hy ⊢
      have hsq_xy : blockSqNorm (y - x) ≤ N * ‖y - x‖ ^ 2 := by
        unfold blockSqNorm eucSqNorm
        have hstep : ∀ j : Fin (k + 1), ∑ l : Fin (d j), ((y - x) j l) ^ 2 ≤ (d j : ℝ) * ‖y - x‖ ^ 2 := by
          intro j
          calc ∑ l : Fin (d j), ((y - x) j l) ^ 2
              ≤ ∑ _l : Fin (d j), ‖y - x‖ ^ 2 := Finset.sum_le_sum fun l _ => by
                have hci : |(y - x) j l| ≤ ‖y - x‖ :=
                  (norm_le_pi_norm ((y - x) j) l).trans (norm_le_pi_norm (y - x) j)
                rw [← sq_abs ((y - x) j l)]
                exact sq_le_sq' (by linarith [abs_nonneg ((y - x) j l), norm_nonneg (y - x)]) hci
            _ = (d j : ℝ) * ‖y - x‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        calc ∑ j : Fin (k + 1), ∑ l : Fin (d j), ((y - x) j l) ^ 2
            ≤ ∑ j : Fin (k + 1), (d j : ℝ) * ‖y - x‖ ^ 2 := Finset.sum_le_sum fun j _ => hstep j
          _ = (∑ j : Fin (k + 1), (d j : ℝ)) * ‖y - x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
          _ ≤ N * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [N]; linarith) (sq_nonneg _)
      calc ‖gh i y - gh i x‖
          ≤ Real.sqrt (blockSqNorm (gh i y - gh i x)) := norm_le_sqrt_blockSqNorm _
        _ ≤ Real.sqrt (16 * blockSqNorm (y - x)) := Real.sqrt_le_sqrt (hgh_lip1 i y x)
        _ ≤ Real.sqrt (16 * (N * ‖y - x‖ ^ 2)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq_xy (by norm_num))
        _ = 4 * Real.sqrt N * ‖y - x‖ := by
            rw [show 16 * (N * ‖y - x‖ ^ 2) = (4 * Real.sqrt N * ‖y - x‖) ^ 2 by
              rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring,
              Real.sqrt_sq (by positivity)]
        _ < ε := by
            have := (lt_div_iff₀ (by positivity : 0 < 4 * Real.sqrt N)).mp hy; linarith
    refine ((integrable_const (2 * blockSqNorm (gh i 0))).add (hP2.const_mul 32)).mono'
      (continuous_blockSqNorm.comp hcont_i).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (blockSqNorm_nonneg _)]
    have h1 : gh i x = (gh i x - gh i 0) + gh i 0 := by abel
    have h2 := blockSqNorm_add_le (gh i x - gh i 0) (gh i 0)
    have h3 := hgh_lip1 i x 0
    rw [sub_zero] at h3
    rw [h1]; dsimp only [Pi.add_apply]; linarith
  have hghP_sum_le : Real.sqrt (∑ i : Fin k, ∫ x, blockSqNorm (gh i x) ∂P) ≤ (2 + 2 * Real.pi) * W := by
    -- Triangle inequality via `a² ≤ (1 + t⁻¹) b² + (1 + t) c²` for all `t > 0`
    set S_P := ∑ i : Fin k, ∫ x, blockSqNorm (gh i x) ∂P
    set S_M := ∑ i : Fin k, ∫ y, blockSqNorm (gh i y) ∂M
    have hSM_le : S_M ≤ 4 * Wsq := hghM_sum.trans hgM_le
    have hSP_nn : 0 ≤ S_P := Finset.sum_nonneg fun i _ => integral_nonneg fun x => blockSqNorm_nonneg _
    have hSM_nn : 0 ≤ S_M := Finset.sum_nonneg fun i _ => integral_nonneg fun y => blockSqNorm_nonneg _
    have hquad_t : ∀ t : ℝ, 0 < t → S_P ≤ (1 + t) * S_M + (1 + 1 / t) * ((2 * Real.pi) ^ 2 * Wsq) := by
      intro t ht
      have hsum_P : S_P = ∫ z, (∑ i : Fin k, blockSqNorm (gh i z.1)) ∂π := by
        have hi : ∀ i : Fin k, Integrable (fun z : BlockSpace d × BlockSpace d => blockSqNorm (gh i z.1)) π :=
          fun i => (integrable_map_measure (hπ1 ▸ (hghP_int i).aestronglyMeasurable)
            measurable_fst.aemeasurable).mp (by rw [hπ1]; exact hghP_int i)
        rw [integral_finsetSum _ fun i _ => hi i]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hπ1, integral_map measurable_fst.aemeasurable (hπ1 ▸ (hghP_int i).aestronglyMeasurable)]
      have hsum_M : S_M = ∫ z, (∑ i : Fin k, blockSqNorm (gh i z.2)) ∂π := by
        have hi : ∀ i : Fin k, Integrable (fun z : BlockSpace d × BlockSpace d => blockSqNorm (gh i z.2)) π :=
          fun i => (integrable_map_measure (by rw [hπ2]; exact (hghM_int i).aestronglyMeasurable)
            measurable_snd.aemeasurable).mp (by rw [hπ2]; exact hghM_int i)
        rw [integral_finsetSum _ fun i _ => hi i]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hπ2, integral_map measurable_snd.aemeasurable (by rw [hπ2]; exact (hghM_int i).aestronglyMeasurable)]
      have hpt : ∀ z : BlockSpace d × BlockSpace d,
          ∑ i : Fin k, blockSqNorm (gh i z.1) ≤
            (1 + t) * (∑ i : Fin k, blockSqNorm (gh i z.2)) +
              (1 + 1 / t) * ((2 * Real.pi) ^ 2 * blockSqNorm (z.1 - z.2)) := by
        intro z
        have hstep : ∑ i : Fin k, blockSqNorm (gh i z.1) ≤
            (1 + t) * (∑ i : Fin k, blockSqNorm (gh i z.2)) +
              (1 + 1 / t) * (∑ i : Fin k, blockSqNorm (gh i z.1 - gh i z.2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          have hadd : gh i z.1 = gh i z.2 + (gh i z.1 - gh i z.2) := by abel
          conv_lhs => rw [hadd, blockSqNorm_add]
          have hcs := blockInner_sq_le (gh i z.2) (gh i z.1 - gh i z.2)
          have h2 : 2 * blockInner (gh i z.2) (gh i z.1 - gh i z.2) ≤
              t * blockSqNorm (gh i z.2) + (1 / t) * blockSqNorm (gh i z.1 - gh i z.2) := by
            have hsq : 0 ≤ (Real.sqrt t * Real.sqrt (blockSqNorm (gh i z.2)) -
                (1 / Real.sqrt t) * Real.sqrt (blockSqNorm (gh i z.1 - gh i z.2))) ^ 2 := sq_nonneg _
            have hrt := Real.le_sqrt_of_sq_le hcs
            rw [Real.sqrt_mul (blockSqNorm_nonneg _)] at hrt
            have hsq1 := Real.sq_sqrt ht.le
            have hsq2 := Real.sq_sqrt (blockSqNorm_nonneg (gh i z.2))
            have hsq3 := Real.sq_sqrt (blockSqNorm_nonneg (gh i z.1 - gh i z.2))
            have hinv : Real.sqrt t * (1 / Real.sqrt t) = 1 := by field_simp [(Real.sqrt_pos.mpr ht).ne']
            have hinv2 : (1 / Real.sqrt t) ^ 2 = 1 / t := by rw [div_pow, one_pow, hsq1]
            have hexp : (Real.sqrt t * Real.sqrt (blockSqNorm (gh i z.2)) -
                (1 / Real.sqrt t) * Real.sqrt (blockSqNorm (gh i z.1 - gh i z.2))) ^ 2 =
                t * blockSqNorm (gh i z.2) -
                  2 * (Real.sqrt (blockSqNorm (gh i z.2)) * Real.sqrt (blockSqNorm (gh i z.1 - gh i z.2))) +
                  (1 / t) * blockSqNorm (gh i z.1 - gh i z.2) := by
              calc _ = (Real.sqrt t) ^ 2 * (Real.sqrt (blockSqNorm (gh i z.2))) ^ 2 -
                    2 * ((Real.sqrt t * (1 / Real.sqrt t)) *
                      (Real.sqrt (blockSqNorm (gh i z.2)) * Real.sqrt (blockSqNorm (gh i z.1 - gh i z.2)))) +
                    (1 / Real.sqrt t) ^ 2 * (Real.sqrt (blockSqNorm (gh i z.1 - gh i z.2))) ^ 2 := by ring
                _ = _ := by rw [hsq1, hsq2, hsq3, hinv, hinv2, one_mul]
            linarith
          linarith
        have hlip := hgh_lip_all z.1 z.2
        have hpos_t : 0 ≤ 1 + 1 / t := by positivity
        nlinarith
      have hi1 : Integrable (fun z : BlockSpace d × BlockSpace d => ∑ i : Fin k, blockSqNorm (gh i z.1)) π :=
        integrable_finsetSum _ fun i _ =>
          (integrable_map_measure (hπ1 ▸ (hghP_int i).aestronglyMeasurable) measurable_fst.aemeasurable).mp
            (by rw [hπ1]; exact hghP_int i)
      have hi2 : Integrable (fun z : BlockSpace d × BlockSpace d => ∑ i : Fin k, blockSqNorm (gh i z.2)) π :=
        integrable_finsetSum _ fun i _ =>
          (integrable_map_measure (by rw [hπ2]; exact (hghM_int i).aestronglyMeasurable) measurable_snd.aemeasurable).mp
            (by rw [hπ2]; exact hghM_int i)
      have hmono := integral_mono hi1
        ((hi2.const_mul (1 + t)).add ((hπint.const_mul ((2 * Real.pi) ^ 2)).const_mul (1 + 1 / t))) hpt
      have hadd := integral_add (hi2.const_mul (1 + t)) ((hπint.const_mul ((2 * Real.pi) ^ 2)).const_mul (1 + 1 / t))
      dsimp only [Pi.add_apply] at hmono hadd
      rw [hadd, integral_const_mul, integral_const_mul, integral_const_mul, hπopt, ← hsum_P, ← hsum_M] at hmono
      exact hmono
    -- Plug in `t = π`! `(1 + π) * 4 W² + (1 + 1/π) * 4 π² W² = 4 (1 + 2π + π²) W² = (2 + 2π)² W²`!
    have hpi := hquad_t Real.pi Real.pi_pos
    have hbound_sq : S_P ≤ ((2 + 2 * Real.pi) * W) ^ 2 := by
      have hcalc : (1 + Real.pi) * (4 * Wsq) + (1 + 1 / Real.pi) * ((2 * Real.pi) ^ 2 * Wsq) =
          ((2 + 2 * Real.pi) * W) ^ 2 := by
        conv_rhs => rw [mul_pow, hW_sq]
        field_simp [Real.pi_pos.ne']; ring
      have h1 : (1 + Real.pi) * S_M ≤ (1 + Real.pi) * (4 * Wsq) :=
        mul_le_mul_of_nonneg_left hSM_le (by positivity)
      linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 + 2 * Real.pi) * W)]
    exact Real.sqrt_le_sqrt hbound_sq
  -- 5. Per-block Taylor inequality: `∫ h i ∂P ≤ √(∫ |gh i|² ∂P) * √(b_i) + 2 b_i`
  let b_vec : Fin k → ℝ := fun i => w2SqBlock P (replaceBlockLaw P M_fac i)
  have hb_nn : ∀ i : Fin k, 0 ≤ b_vec i := fun i => w2SqBlock_nonneg P _
  have hhi_bound : ∀ i : Fin k,
      (∫ x, h i x ∂P) ≤ Real.sqrt (∫ x, blockSqNorm (gh i x) ∂P) * Real.sqrt (b_vec i) + 2 * b_vec i := by
    intro i
    -- Pointwise Taylor bound `h i a - h i b ≤ blockInner (gh i a) (a - b) + 2 blockSqNorm (a - b)`
    have htaylor : ∀ a b : BlockSpace d,
        h i a - h i b ≤ blockInner (gh i a) (a - b) + 2 * blockSqNorm (a - b) := by
      intro a b
      let γ : ℝ → BlockSpace d := fun s => b + s • (a - b)
      have hγ_d : ∀ s : ℝ, HasDerivAt (fun t => h i (γ t)) (blockInner (gh i (γ s)) (a - b)) s := by
        intro s
        have h1 : HasDerivAt (fun u : ℝ => h i (γ s + u • (a - b))) (blockInner (gh i (γ s)) (a - b)) (s - s) := by
          simpa [sub_self] using hgh_deriv i (γ s) (a - b)
        have hshift : HasDerivAt (fun t : ℝ => t - s) 1 s := by simpa using (hasDerivAt_id s).sub_const s
        have hcomp := HasDerivAt.comp (h := fun t : ℝ => t - s) s h1 hshift
        simp only [mul_one] at hcomp
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => congrArg (h i) ?_)
        dsimp only [γ]; ext j l; simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; ring
      have hcont_i : Continuous (gh i) := by
        rw [Metric.continuous_iff]
        intro x ε hε
        let N : ℝ := (∑ j : Fin (k + 1), (d j : ℝ)) + 1
        have hN_pos : 0 < N := by positivity
        refine ⟨ε / (4 * Real.sqrt N), by positivity, fun y hy => ?_⟩
        rw [dist_eq_norm] at hy ⊢
        have hsq_xy : blockSqNorm (y - x) ≤ N * ‖y - x‖ ^ 2 := by
          unfold blockSqNorm eucSqNorm
          have hstep : ∀ j : Fin (k + 1), ∑ l : Fin (d j), ((y - x) j l) ^ 2 ≤ (d j : ℝ) * ‖y - x‖ ^ 2 := by
            intro j
            calc ∑ l : Fin (d j), ((y - x) j l) ^ 2
                ≤ ∑ _l : Fin (d j), ‖y - x‖ ^ 2 := Finset.sum_le_sum fun l _ => by
                  have hci : |(y - x) j l| ≤ ‖y - x‖ :=
                    (norm_le_pi_norm ((y - x) j) l).trans (norm_le_pi_norm (y - x) j)
                  rw [← sq_abs ((y - x) j l)]
                  exact sq_le_sq' (by linarith [abs_nonneg ((y - x) j l), norm_nonneg (y - x)]) hci
              _ = (d j : ℝ) * ‖y - x‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          calc ∑ j : Fin (k + 1), ∑ l : Fin (d j), ((y - x) j l) ^ 2
              ≤ ∑ j : Fin (k + 1), (d j : ℝ) * ‖y - x‖ ^ 2 := Finset.sum_le_sum fun j _ => hstep j
            _ = (∑ j : Fin (k + 1), (d j : ℝ)) * ‖y - x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
            _ ≤ N * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [N]; linarith) (sq_nonneg _)
        calc ‖gh i y - gh i x‖
            ≤ Real.sqrt (blockSqNorm (gh i y - gh i x)) := norm_le_sqrt_blockSqNorm _
          _ ≤ Real.sqrt (16 * blockSqNorm (y - x)) := Real.sqrt_le_sqrt (hgh_lip1 i y x)
          _ ≤ Real.sqrt (16 * (N * ‖y - x‖ ^ 2)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq_xy (by norm_num))
          _ = 4 * Real.sqrt N * ‖y - x‖ := by
              rw [show 16 * (N * ‖y - x‖ ^ 2) = (4 * Real.sqrt N * ‖y - x‖) ^ 2 by
                rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring, Real.sqrt_sq (by positivity)]
          _ < ε := by have := (lt_div_iff₀ (by positivity : 0 < 4 * Real.sqrt N)).mp hy; linarith
      have hγ_cont : Continuous (fun s : ℝ => blockInner (gh i (γ s)) (a - b)) :=
        ((continuous_blockInner_right (a - b)).comp
          (hcont_i.comp (continuous_const.add (continuous_id.smul continuous_const)))).congr fun s =>
            blockInner_comm _ _
      have hftc : h i a - h i b = ∫ s in (0 : ℝ)..1, blockInner (gh i (γ s)) (a - b) := by
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hγ_d s)
          (hγ_cont.intervalIntegrable 0 1)
        have hγ1 : γ 1 = a := by dsimp only [γ]; ext j l; simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
        have hγ0 : γ 0 = b := by dsimp only [γ]; ext j l; simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
        rw [hγ1, hγ0] at h1; exact h1.symm
      have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
          blockInner (gh i (γ s)) (a - b) ≤
            blockInner (gh i a) (a - b) + 4 * (1 - s) * blockSqNorm (a - b) := by
        intro s hs
        have h1 : blockInner (gh i (γ s)) (a - b) =
            blockInner (gh i a) (a - b) + blockInner (gh i (γ s) - gh i a) (a - b) := by
          rw [blockInner_sub_left]; ring
        have hγa : γ s - a = (-(1 - s)) • (a - b) := by
          dsimp only [γ]; ext j l; simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; ring
        have hlip := hgh_lip1 i (γ s) a
        rw [hγa, blockSqNorm_smul] at hlip
        have hcs := blockInner_sq_le (gh i (γ s) - gh i a) (a - b)
        have hub : blockInner (gh i (γ s) - gh i a) (a - b) ≤ 4 * (1 - s) * blockSqNorm (a - b) := by
          have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
          have hnn_ab : 0 ≤ blockSqNorm (a - b) := blockSqNorm_nonneg _
          have hsq : (blockInner (gh i (γ s) - gh i a) (a - b)) ^ 2 ≤
              (4 * (1 - s) * blockSqNorm (a - b)) ^ 2 := by
            have hrhs : (4 * (1 - s) * blockSqNorm (a - b)) ^ 2 =
                16 * (-(1 - s)) ^ 2 * blockSqNorm (a - b) * blockSqNorm (a - b) := by ring
            rw [hrhs]
            nlinarith [hcs, hlip, hnn_ab]
          exact le_of_sq_le_sq hsq (by positivity)
        linarith
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
        (hγ_cont.intervalIntegrable (μ := volume) 0 1)
        ((continuous_const.add ((continuous_const.mul (continuous_const.sub continuous_id)).mul
          continuous_const)).intervalIntegrable (μ := volume) 0 1) hpt
      have heval : (∫ s in (0 : ℝ)..1, (blockInner (gh i a) (a - b) + 4 * (1 - s) * blockSqNorm (a - b))) =
          blockInner (gh i a) (a - b) + 2 * blockSqNorm (a - b) := by
        have hadd := intervalIntegral.integral_add (a := (0 : ℝ)) (b := 1) (μ := volume)
          (f := fun _ => blockInner (gh i a) (a - b))
          (g := fun s => 4 * (1 - s) * blockSqNorm (a - b))
          intervalIntegrable_const
          (((continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_const).intervalIntegrable 0 1)
        have h1x : (∫ s in (0 : ℝ)..1, (1 - s)) = 1 / 2 := by
          have hsub := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := 1) (μ := volume)
            (f := fun _ => (1 : ℝ)) (g := fun s => s)
            intervalIntegrable_const (continuous_id.intervalIntegrable (μ := volume) 0 1)
          rw [hsub, intervalIntegral.integral_const, integral_id]
          simp only [smul_eq_mul]; norm_num
        rw [hadd, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
          intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, h1x]
        ring
      dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id] at hmono
      linarith
    -- For every coupling `π_i` of `P` and `R_i P` with cost `c_i`, get `∫ h i ∂P ≤ √(∫ |gh i|² ∂P) √c_i + 2 c_i`
    have hci_bound : ∀ c_i : ℝ,
        (∃ π_i : Measure (BlockSpace d × BlockSpace d),
          IsProbabilityMeasure π_i ∧ π_i.map Prod.fst = P ∧
          π_i.map Prod.snd = replaceBlockLaw P M_fac i ∧
          Integrable (fun z => blockSqNorm (z.1 - z.2)) π_i ∧
          c_i = ∫ z, blockSqNorm (z.1 - z.2) ∂π_i) →
        (∫ x, h i x ∂P) ≤ Real.sqrt (∫ x, blockSqNorm (gh i x) ∂P) * Real.sqrt c_i + 2 * c_i := by
      rintro c_i ⟨π_i, hπi, hπi1, hπi2, hπi_int, rfl⟩
      have : IsProbabilityMeasure π_i := hπi
      have hh1_i : Integrable (fun z : BlockSpace d × BlockSpace d => h i z.1) π_i :=
        (integrable_map_measure (hπi1 ▸ (hh_int i).1.aestronglyMeasurable) measurable_fst.aemeasurable).mp
          (by rw [hπi1]; exact (hh_int i).1)
      have hh2_i : Integrable (fun z : BlockSpace d × BlockSpace d => h i z.2) π_i :=
        (integrable_map_measure (hπi2 ▸ (hh_int i).2.aestronglyMeasurable) measurable_snd.aemeasurable).mp
          (by rw [hπi2]; exact (hh_int i).2)
      have hgh1_i : Integrable (fun z : BlockSpace d × BlockSpace d => blockSqNorm (gh i z.1)) π_i :=
        (integrable_map_measure (hπi1 ▸ (hghP_int i).aestronglyMeasurable) measurable_fst.aemeasurable).mp
          (by rw [hπi1]; exact hghP_int i)
      have hinner_i : Integrable (fun z : BlockSpace d × BlockSpace d => blockInner (gh i z.1) (z.1 - z.2)) π_i := by
        refine ((hgh1_i.add hπi_int).const_mul (1 / 2)).mono' ?_ (ae_of_all _ fun z => ?_)
        · have hmeas_gh : AEStronglyMeasurable (fun z : BlockSpace d × BlockSpace d => gh i z.1) π_i := by
            have hcont_i : Continuous (gh i) := by
              rw [Metric.continuous_iff]
              intro x ε hε
              let N : ℝ := (∑ j : Fin (k + 1), (d j : ℝ)) + 1
              have hN_pos : 0 < N := by positivity
              refine ⟨ε / (4 * Real.sqrt N), by positivity, fun y hy => ?_⟩
              rw [dist_eq_norm] at hy ⊢
              have hsq_xy : blockSqNorm (y - x) ≤ N * ‖y - x‖ ^ 2 := by
                unfold blockSqNorm eucSqNorm
                have hstep : ∀ j : Fin (k + 1), ∑ l : Fin (d j), ((y - x) j l) ^ 2 ≤ (d j : ℝ) * ‖y - x‖ ^ 2 := by
                  intro j
                  calc ∑ l : Fin (d j), ((y - x) j l) ^ 2
                      ≤ ∑ _l : Fin (d j), ‖y - x‖ ^ 2 := Finset.sum_le_sum fun l _ => by
                        have hci : |(y - x) j l| ≤ ‖y - x‖ :=
                          (norm_le_pi_norm ((y - x) j) l).trans (norm_le_pi_norm (y - x) j)
                        rw [← sq_abs ((y - x) j l)]
                        exact sq_le_sq' (by linarith [abs_nonneg ((y - x) j l), norm_nonneg (y - x)]) hci
                    _ = (d j : ℝ) * ‖y - x‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
                calc ∑ j : Fin (k + 1), ∑ l : Fin (d j), ((y - x) j l) ^ 2
                    ≤ ∑ j : Fin (k + 1), (d j : ℝ) * ‖y - x‖ ^ 2 := Finset.sum_le_sum fun j _ => hstep j
                  _ = (∑ j : Fin (k + 1), (d j : ℝ)) * ‖y - x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
                  _ ≤ N * ‖y - x‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [N]; linarith) (sq_nonneg _)
              calc ‖gh i y - gh i x‖
                  ≤ Real.sqrt (blockSqNorm (gh i y - gh i x)) := norm_le_sqrt_blockSqNorm _
                _ ≤ Real.sqrt (16 * blockSqNorm (y - x)) := Real.sqrt_le_sqrt (hgh_lip1 i y x)
                _ ≤ Real.sqrt (16 * (N * ‖y - x‖ ^ 2)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq_xy (by norm_num))
                _ = 4 * Real.sqrt N * ‖y - x‖ := by
                    rw [show 16 * (N * ‖y - x‖ ^ 2) = (4 * Real.sqrt N * ‖y - x‖) ^ 2 by
                      rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring, Real.sqrt_sq (by positivity)]
                _ < ε := by have := (lt_div_iff₀ (by positivity : 0 < 4 * Real.sqrt N)).mp hy; linarith
            exact (hcont_i.comp continuous_fst).aestronglyMeasurable
          unfold blockInner eucInner
          exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
            Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
              ((continuous_apply l).comp (continuous_apply j) |>.comp_aestronglyMeasurable hmeas_gh).mul
                (((continuous_apply l).comp (continuous_apply j) |>.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
        · rw [Real.norm_eq_abs]
          have hcs := blockInner_sq_le (gh i z.1) (z.1 - z.2)
          have hsq : |blockInner (gh i z.1) (z.1 - z.2)| ^ 2 ≤
              ((blockSqNorm (gh i z.1) + blockSqNorm (z.1 - z.2)) / 2) ^ 2 := by
            rw [sq_abs]; nlinarith [sq_nonneg (blockSqNorm (gh i z.1) - blockSqNorm (z.1 - z.2))]
          have hle := le_of_sq_le_sq hsq (by linarith [blockSqNorm_nonneg (gh i z.1), blockSqNorm_nonneg (z.1 - z.2)])
          dsimp only [Pi.add_apply]; linarith
      have hmono := integral_mono (hh1_i.sub hh2_i) (hinner_i.add (hπi_int.const_mul 2))
        (fun z => htaylor z.1 z.2)
      dsimp only [Pi.sub_apply, Pi.add_apply] at hmono
      rw [integral_sub hh1_i hh2_i,
        ← integral_map measurable_fst.aemeasurable (by rw [hπi1]; exact (hh_int i).1.aestronglyMeasurable), hπi1,
        ← integral_map measurable_snd.aemeasurable (by rw [hπi2]; exact (hh_int i).2.aestronglyMeasurable), hπi2,
        hh_zero i, sub_zero, integral_add hinner_i (hπi_int.const_mul 2), integral_const_mul] at hmono
      -- Cauchy–Schwarz on `∫ blockInner (gh i z.1) (z.1 - z.2) ∂π_i`
      have hcs_i : (∫ z, blockInner (gh i z.1) (z.1 - z.2) ∂π_i) ≤
          Real.sqrt (∫ x, blockSqNorm (gh i x) ∂P) * Real.sqrt (∫ z, blockSqNorm (z.1 - z.2) ∂π_i) := by
        set A := ∫ x, blockSqNorm (gh i x) ∂P
        set B := ∫ z, blockSqNorm (z.1 - z.2) ∂π_i
        have hA_eq : A = ∫ z, blockSqNorm (gh i z.1) ∂π_i := by
          dsimp only [A]
          rw [← hπi1, integral_map measurable_fst.aemeasurable (by rw [hπi1]; exact (hghP_int i).aestronglyMeasurable)]
        have hA_nn : 0 ≤ A := integral_nonneg fun x => blockSqNorm_nonneg _
        have hB_nn : 0 ≤ B := integral_nonneg fun z => blockSqNorm_nonneg _
        have hpoly : ∀ lam : ℝ, 0 < lam →
            (∫ z, blockInner (gh i z.1) (z.1 - z.2) ∂π_i) ≤ (lam / 2) * A + (1 / (2 * lam)) * B := by
          intro lam hlam
          have hpt : ∀ z : BlockSpace d × BlockSpace d,
              blockInner (gh i z.1) (z.1 - z.2) ≤
                (lam / 2) * blockSqNorm (gh i z.1) + (1 / (2 * lam)) * blockSqNorm (z.1 - z.2) := by
            intro z
            have h1 := blockInner_sq_le (gh i z.1) (z.1 - z.2)
            have h2 : 0 ≤ (Real.sqrt lam * Real.sqrt (blockSqNorm (gh i z.1)) -
                (1 / Real.sqrt lam) * Real.sqrt (blockSqNorm (z.1 - z.2))) ^ 2 := sq_nonneg _
            have hsq1 := Real.sq_sqrt hlam.le
            have hsq2 := Real.sq_sqrt (blockSqNorm_nonneg (gh i z.1))
            have hsq3 := Real.sq_sqrt (blockSqNorm_nonneg (z.1 - z.2))
            have hinv : Real.sqrt lam * (1 / Real.sqrt lam) = 1 := by field_simp [(Real.sqrt_pos.mpr hlam).ne']
            have hinv2 : (1 / Real.sqrt lam) ^ 2 = 1 / lam := by rw [div_pow, one_pow, hsq1]
            have hrt := Real.le_sqrt_of_sq_le h1
            rw [Real.sqrt_mul (blockSqNorm_nonneg _)] at hrt
            have hexp : (Real.sqrt lam * Real.sqrt (blockSqNorm (gh i z.1)) -
                (1 / Real.sqrt lam) * Real.sqrt (blockSqNorm (z.1 - z.2))) ^ 2 =
                lam * blockSqNorm (gh i z.1) -
                  2 * (Real.sqrt (blockSqNorm (gh i z.1)) * Real.sqrt (blockSqNorm (z.1 - z.2))) +
                  (1 / lam) * blockSqNorm (z.1 - z.2) := by
              calc _ = (Real.sqrt lam) ^ 2 * (Real.sqrt (blockSqNorm (gh i z.1))) ^ 2 -
                    2 * ((Real.sqrt lam * (1 / Real.sqrt lam)) *
                      (Real.sqrt (blockSqNorm (gh i z.1)) * Real.sqrt (blockSqNorm (z.1 - z.2)))) +
                    (1 / Real.sqrt lam) ^ 2 * (Real.sqrt (blockSqNorm (z.1 - z.2))) ^ 2 := by ring
                _ = _ := by rw [hsq1, hsq2, hsq3, hinv, hinv2, one_mul]
            have hdiv_lam : (1 / (2 * lam)) * blockSqNorm (z.1 - z.2) =
                ((1 / lam) * blockSqNorm (z.1 - z.2)) / 2 := by ring
            have hdiv_lam1 : (lam / 2) * blockSqNorm (gh i z.1) =
                (lam * blockSqNorm (gh i z.1)) / 2 := by ring
            linarith
          have hm := integral_mono hinner_i ((hgh1_i.const_mul (lam / 2)).add (hπi_int.const_mul (1 / (2 * lam)))) hpt
          have ha := integral_add (hgh1_i.const_mul (lam / 2)) (hπi_int.const_mul (1 / (2 * lam)))
          dsimp only [Pi.add_apply] at hm ha
          rw [ha, integral_const_mul, integral_const_mul, ← hA_eq] at hm
          exact hm
        by_cases hA0 : A = 0
        · rw [hA0, Real.sqrt_zero, zero_mul]
          by_contra hpos; push Not at hpos
          set δ := ∫ z, blockInner (gh i z.1) (z.1 - z.2) ∂π_i
          have h1 := hpoly (max 1 (B / δ)) (by positivity)
          rw [hA0, mul_zero, zero_add] at h1
          have h2 : 1 / (2 * max 1 (B / δ)) * B ≤ δ / 2 := by
            have hle := (div_le_iff₀ hpos).mp (le_max_right 1 (B / δ))
            have hpm : 0 < max 1 (B / δ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
            rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith
        · by_cases hB0 : B = 0
          · rw [hB0, Real.sqrt_zero, mul_zero]
            by_contra hpos; push Not at hpos
            set δ := ∫ z, blockInner (gh i z.1) (z.1 - z.2) ∂π_i
            have h1 := hpoly (δ / A) (div_pos hpos (lt_of_le_of_ne hA_nn (Ne.symm hA0)))
            rw [hB0, mul_zero, add_zero] at h1
            have h2 : δ / A / 2 * A = δ / 2 := by field_simp [hA0]
            linarith
          · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
            have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
            have h1 := hpoly (Real.sqrt B / Real.sqrt A) (by positivity)
            have h2 : (Real.sqrt B / Real.sqrt A / 2) * A +
                (1 / (2 * (Real.sqrt B / Real.sqrt A))) * B = Real.sqrt A * Real.sqrt B := by
              have := Real.mul_self_sqrt hA_nn; have := Real.mul_self_sqrt hB_nn
              field_simp [(Real.sqrt_pos.mpr hA_pos).ne', (Real.sqrt_pos.mpr hB_pos).ne']; nlinarith
            linarith
      linarith
    -- Pass to `sInf` (`b_vec i = w2SqBlock P (replaceBlockLaw P M_fac i)`)
    let S_i : Set ℝ := { c_i : ℝ | ∃ π_i : Measure (BlockSpace d × BlockSpace d),
      IsProbabilityMeasure π_i ∧ π_i.map Prod.fst = P ∧
      π_i.map Prod.snd = replaceBlockLaw P M_fac i ∧
      Integrable (fun z => blockSqNorm (z.1 - z.2)) π_i ∧
      c_i = ∫ z, blockSqNorm (z.1 - z.2) ∂π_i }
    have hRi_prob : IsProbabilityMeasure (replaceBlockLaw P M_fac i) := by
      unfold replaceBlockLaw
      have : IsProbabilityMeasure (M_fac i) := hM i
      exact isProbabilityMeasure_map_of_measurable (P.prod (M_fac i)) (measurable_update_block i)
    have hRi_2 : Integrable (fun x => blockSqNorm x) (replaceBlockLaw P M_fac i) := by
      unfold replaceBlockLaw
      have : IsProbabilityMeasure (M_fac i) := hM i
      have hupd := measurable_update_block (d := d) i
      refine (integrable_map_measure measurable_blockSqNorm.aestronglyMeasurable hupd.aemeasurable).mpr ?_
      refine ((hP2.comp_fst (M_fac i)).add ((hM2 i).comp_snd P)).mono'
        (measurable_blockSqNorm.comp hupd).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      dsimp only [Function.comp_apply, Pi.add_apply]
      rw [Real.norm_of_nonneg (blockSqNorm_nonneg _)]
      unfold blockSqNorm
      have hle : ∑ j : Fin (k + 1), eucSqNorm (Function.update z.1 i.succ z.2 j) ≤
          (∑ j : Fin (k + 1), eucSqNorm (z.1 j)) + eucSqNorm z.2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ)]
        simp only [Function.update_self]
        have hsum_eq : ∑ j ∈ Finset.univ.erase i.succ, eucSqNorm (Function.update z.1 i.succ z.2 j) =
            ∑ j ∈ Finset.univ.erase i.succ, eucSqNorm (z.1 j) :=
          Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hsum_eq]; linarith [eucSqNorm_nonneg (z.1 i.succ)]
      exact hle
    have hSi_ne : S_i.Nonempty := by
      let π₀ := P.prod (replaceBlockLaw P M_fac i)
      have hint0 : Integrable (fun z : BlockSpace d × BlockSpace d => blockSqNorm (z.1 - z.2)) π₀ := by
        refine ((hP2.comp_fst (replaceBlockLaw P M_fac i)).add (hRi_2.comp_snd P) |>.const_mul 2).mono'
          (measurable_blockSqNorm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
          (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (blockSqNorm_nonneg _)]; exact blockSqNorm_sub_le _ _)
      exact ⟨∫ z, blockSqNorm (z.1 - z.2) ∂π₀, π₀, inferInstance,
        by simp [π₀, Measure.map_fst_prod], by simp [π₀, Measure.map_snd_prod], hint0, rfl⟩
    by_contra hgt; push Not at hgt
    let f_bd : ℝ → ℝ := fun c => Real.sqrt (∫ x, blockSqNorm (gh i x) ∂P) * Real.sqrt c + 2 * c
    have hf_c : Continuous f_bd := by unfold f_bd; fun_prop
    have hopen : ∀ᶠ c in 𝓝 (b_vec i), f_bd c < ∫ x, h i x ∂P :=
      hf_c.continuousAt.eventually (gt_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hopen
    rcases hopen with ⟨ε, hε_pos, hε⟩
    rcases exists_lt_of_csInf_lt hSi_ne (show b_vec i < b_vec i + ε by linarith) with ⟨c_i, hci_mem, hci_lt⟩
    have hci_ge : b_vec i ≤ c_i :=
      csInf_le ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; exact integral_nonneg fun z => blockSqNorm_nonneg _⟩ hci_mem
    have hdist : dist c_i (b_vec i) < ε := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have h1 := hε hdist
    have h2 := hci_bound c_i hci_mem
    linarith
  -- 6. Sum over `i`, apply Cauchy–Schwarz, and solve `W² / 2 ≤ (2 + 2π) W √b + 2 b ⇒ W² ≤ 289 b`
  set b_tot := ∑ i : Fin k, b_vec i
  have hbtot_nn : 0 ≤ b_tot := Finset.sum_nonneg fun i _ => hb_nn i
  have hsum_le : Wsq / 2 ≤ (2 + 2 * Real.pi) * W * Real.sqrt b_tot + 2 * b_tot := by
    have h1 : Wsq / 2 ≤ ∑ i : Fin k, (Real.sqrt (∫ x, blockSqNorm (gh i x) ∂P) * Real.sqrt (b_vec i) + 2 * b_vec i) := by
      have := hgap.trans_eq hdecomp
      exact this.trans (Finset.sum_le_sum fun i _ => hhi_bound i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun i : Fin k => Real.sqrt (∫ x, blockSqNorm (gh i x) ∂P))
      (g := fun i : Fin k => Real.sqrt (b_vec i))
    simp_rw [Real.sq_sqrt (integral_nonneg fun x => blockSqNorm_nonneg _), Real.sq_sqrt (hb_nn _)] at hcs
    have hsum_cs : ∑ i : Fin k, Real.sqrt (∫ x, blockSqNorm (gh i x) ∂P) * Real.sqrt (b_vec i) ≤
        Real.sqrt (∑ i : Fin k, ∫ x, blockSqNorm (gh i x) ∂P) * Real.sqrt b_tot := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => integral_nonneg fun x => blockSqNorm_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs
    have hmul_le : Real.sqrt (∑ i : Fin k, ∫ x, blockSqNorm (gh i x) ∂P) * Real.sqrt b_tot ≤
        ((2 + 2 * Real.pi) * W) * Real.sqrt b_tot :=
      mul_le_mul_of_nonneg_right hghP_sum_le (Real.sqrt_nonneg _)
    linarith
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hW_quad : W ^ 2 ≤ (4 + 4 * Real.pi) * W * Real.sqrt b_tot + 4 * b_tot := by
    rw [hW_sq]; linarith
  have h166 : (4 + 4 * Real.pi) * W * Real.sqrt b_tot ≤ (16.6 : ℝ) * W * Real.sqrt b_tot :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hW_nn) (Real.sqrt_nonneg b_tot)
  have hW_le_17 : W ≤ 17 * Real.sqrt b_tot := by
    by_contra hgt; push Not at hgt
    have h1 : W ^ 2 ≤ 16.6 * W * Real.sqrt b_tot + 4 * b_tot := by linarith
    have hsq_b : (Real.sqrt b_tot) ^ 2 = b_tot := Real.sq_sqrt hbtot_nn
    nlinarith [Real.sqrt_nonneg b_tot]
  have hsq := mul_self_le_mul_self hW_nn hW_le_17
  rw [← sq, hW_sq] at hsq
  have hrhs : (17 * Real.sqrt b_tot) * (17 * Real.sqrt b_tot) = 289 * b_tot := by
    have := Real.mul_self_sqrt hbtot_nn; nlinarith
  linarith

end EntropyNearCube.Proofs
