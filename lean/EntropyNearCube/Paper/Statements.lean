-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import EntropyNearCube.Defs
public import EntropyNearCube.Inputs
public import EntropyNearCube.Proofs.Shortfall

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace EntropyNearCube.Paper

/-- **Theorem 1.3 (`th:prod`, Section 2): General product replacement inequality.**
For `k ≥ 1`, any probability law `P` on `E_0 ⊕ ⋯ ⊕ E_k` (`E_0` possibly zero-dimensional)
and probability laws `M_i` on `E_i` (`1 ≤ i ≤ k`), all with finite second moments,
`W_2²(P, P_0 ⊗ ⨂ M_i) ≤ 289 ∑_{i=1}^k W_2²(P, P_{-i} ⊗ M_i)`.
Depends only on `VillaniBrenier` (no symmetry, log-concavity, or Poincaré assumption). -/
theorem theorem_1_3
    (hBrenier : VillaniBrenier)
    {k : ℕ} (hk : 1 ≤ k) (d : Fin (k + 1) → ℕ)
    (P : Measure (BlockSpace d))
    (M_fac : (i : Fin k) → Measure (Vec (d i.succ)))
    (hP : IsProbabilityMeasure P)
    (hP2 : Integrable (fun x => blockSqNorm x) P)
    (hM : ∀ i, IsProbabilityMeasure (M_fac i))
    (hM2 : ∀ i, Integrable (fun y => eucSqNorm y) (M_fac i)) :
    w2SqBlock P (targetProdLaw P M_fac) ≤
      289 * ∑ i : Fin k, w2SqBlock P (replaceBlockLaw P M_fac i) :=
  Proofs.theorem_1_3_proof hBrenier hk d P M_fac hP hP2 hM hM2

/-- **Theorem 1.2 (`th:split`, Sections 3–5): Quantitative approximate cube-factor splitting.**
For an isotropic log-concave density `f` on `ℝⁿ × ℝᵏ` (`n ≥ 0`, `k ≥ 1`):
(1) `W_2²(Law(Y), Law(X) ⊗ U^{⊗ k}) ≤ C ∑_{i=1}^k d(Z_i)` with no symmetry requirement;
(2) if each selected marginal `Z_i` has an even density,
    `W_2²(Law(Y), Law(X) ⊗ U^{⊗ k}) ≤ C ∑_{i=1}^k (E[Z_i⁴] - 9/5)`. -/
theorem theorem_1_2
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
            C * ∑ i : Fin k, fourthGap f (Fin.natAdd n i)) :=
  Proofs.theorem_1_2_proof hBrenier hSZ hW2Conv hVillani

/-- **Theorem 1.1 (Part: Upper bounds, Section 7): Zero-external-input upper entropy modulus.**
For every even isotropic log-concave density `f` on `ℝⁿ` (`n ≥ 1`),
`ε ≥ 0`, `η ≥ 0`, and `h(μ)/n - (1/2) log 12 ≤ C min(q^{1/3}, √ε, √η)`.
Uses no external inputs beyond Lean's standard library. -/
theorem theorem_1_1_upper :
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
          C * Real.sqrt (avgFourthGap f) :=
  Proofs.theorem_1_1_upper_proof

/-- **Theorem 1.1 (Part: Optimality of both exponents, Section 11).**
For every `n ≥ 1` (in particular `n = 1`), the exponent `1/3` on `q` and the exponent `1/2`
on `ε` and `η` cannot be replaced by any strictly larger exponents for `|h(μ)/n - (1/2) log 12|`,
with witnesses having entropy strictly above that of the cube.
Uses no external inputs beyond Lean's standard library. -/
theorem theorem_1_1_optimality :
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
            |diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12|) :=
  Proofs.theorem_1_1_optimality_proof

/-- **Theorem 1.1 (Part: Stronger one-sided shortfall, eq. (1.2), Sections 7–10).**
For every even isotropic log-concave density `f` on `ℝⁿ` (`n ≥ 1`),
`(1/2) log 12 - h(μ)/n ≤ C q^{2/3} log^{3/2}(e + 1/q)` (defined as `0` at `q = 0`).
Independent of Song–Zhang Theorem 6.1 and of Theorem 1.2–1.3. -/
theorem theorem_1_1_shortfall
    (hKM : KippMilmanInputs)
    (hGauss : GaussianSobolevInputs)
    (hW2Conv : VillaniW2Convergence) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (f : Vec n → ℝ),
        EvenIsotropicLogConcave f →
        (1 / 2) * Real.log 12 - diffEntropy f / (n : ℝ) ≤
          C * shortfallRate (w2Sq (lawOfDensity f) (uniformCubeMeasure n) / (n : ℝ)) :=
  Proofs.theorem_1_1_shortfall_proof hKM hGauss hW2Conv

/-- **Theorem 1.1 (`th:main`, Section 1): Full sharp entropy modulus at the cube.**
Combines nonnegativity of `ε, η`, the two-sided modulus `|h(μ)/n - (1/2) log 12| ≤ C min(q^{1/3}, √ε)`
and `≤ C min(q^{1/3}, √η)`, optimality of both exponents in every dimension `n ≥ 1` (including `n = 1`),
and the stronger one-sided shortfall bound `(1/2) log 12 - h(μ)/n ≤ C q^{2/3} log^{3/2}(e + 1/q)`. -/
theorem theorem_1_1
    (hBrenier : VillaniBrenier)
    (hSZ : SongZhangThm61)
    (hW2Conv : VillaniW2Convergence)
    (hVillani : VillaniSectionInputs)
    (hKM : KippMilmanInputs)
    (hGauss : GaussianSobolevInputs) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ) (hn : 1 ≤ n) (f : Vec n → ℝ),
        EvenIsotropicLogConcave f →
        let q := w2Sq (lawOfDensity f) (uniformCubeMeasure n) / (n : ℝ)
        0 ≤ avgFourthGap f ∧
        0 ≤ avgZeroDeficit f ∧
        |diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12| ≤
          C * min (q ^ ((1 : ℝ) / 3)) (Real.sqrt (avgFourthGap f)) ∧
        |diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12| ≤
          C * min (q ^ ((1 : ℝ) / 3)) (Real.sqrt (avgZeroDeficit f)) ∧
        (1 / 2) * Real.log 12 - diffEntropy f / (n : ℝ) ≤ C * shortfallRate q) ∧
      (∀ (n : ℕ) (hn : 1 ≤ n),
        (∀ (α C' : ℝ), (1 : ℝ) / 3 < α → 0 < C' →
          ∃ f : Vec n → ℝ, EvenIsotropicLogConcave f ∧
            0 < diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12 ∧
            C' * (w2Sq (lawOfDensity f) (uniformCubeMeasure n) / (n : ℝ)) ^ α <
              |diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12|) ∧
        (∀ (β C' : ℝ), (1 : ℝ) / 2 < β → 0 < C' →
          ∃ f : Vec n → ℝ, EvenIsotropicLogConcave f ∧
            0 < diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12 ∧
            C' * (avgFourthGap f) ^ β <
              |diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12| ∧
            C' * (avgZeroDeficit f) ^ β <
              |diffEntropy f / (n : ℝ) - (1 / 2) * Real.log 12|)) :=
  Proofs.theorem_1_1_proof hBrenier hSZ hW2Conv hVillani hKM hGauss

end EntropyNearCube.Paper
