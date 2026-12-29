import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P46

noncomputable section

open MeasureTheory Filter

open scoped ENNReal NNReal Topology BigOperators Matrix.Norms.L2Operator

namespace QAlgorithms.Papers.Independent.Advance50.P46

open QAlgorithms.RealRegisters (Hilbert)

open QAlgorithms.Papers.Independent.Bridge50.P23 (energyMagnitude numberEnergy)

open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsDensity IsTraceClass traceSize rankOne tensorApply productCoeff IsBarycenter)

attribute [local instance] Classical.propDecidable Classical.decEq

export QAlgorithms.Papers.Independent.Claimed50.P39 (g)

/-- Remark 2 with its defining equation (7.3), PDF p.36: high energy and high
temperature are equivalent, for every sequence of admissible energies. -/
theorem gibbs_high_temperature {I : Type} [Countable I] [Infinite I]
    (H : Spectral.Hamiltonian I) (hG : H.gibbs) :
    (∀ E : ℝ, semiboundedGroundEnergy H < E →
      IsEquilibrium H E (betaAtEnergy H E) ∧
      (∀ beta, IsEquilibrium H E beta → beta = betaAtEnergy H E) ∧
      IsDensity (gibbsCoefficients H E) ∧
      Spectral.homogeneousEntropy (gibbsCoefficients H E) < ⊤) ∧
    (∀ energies : ℕ → ℝ, (∀ n, semiboundedGroundEnergy H < energies n) →
      (Tendsto energies atTop atTop ↔
        Tendsto (fun n => betaAtEnergy H (energies n)) atTop (𝓝 (0 : ℝ)))) := by sorry

end QAlgorithms.Papers.Independent.Advance50.P46

end

