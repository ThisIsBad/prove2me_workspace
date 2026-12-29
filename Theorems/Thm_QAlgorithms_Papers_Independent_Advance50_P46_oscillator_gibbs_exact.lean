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

/-- Example 10, PDF p.37: exact oscillator Gibbs formulas, cubic-order beta
remainder, and logarithmic entropy asymptotic. The exact entropy's radical has
sqrt(4E^2-1)/2, as verified against the printed PDF. -/
theorem oscillator_gibbs_exact :
    (∀ E : ℝ, 1 / 2 < E →
      IsEquilibrium oscillatorHamiltonian E (betaAtEnergy oscillatorHamiltonian E) ∧
      IsDensity (gibbsCoefficients oscillatorHamiltonian E) ∧
      betaAtEnergy oscillatorHamiltonian E = -Real.log ((2 * E - 1) / (2 * E + 1)) ∧
      equilibriumEntropyNats oscillatorHamiltonian E =
        Real.log (Real.sqrt (4 * E ^ 2 - 1) / 2) -
          E * Real.log ((2 * E - 1) / (2 * E + 1))) ∧
    Asymptotics.IsBigO atTop
      (fun E : ℝ => betaAtEnergy oscillatorHamiltonian E - 1 / E)
      (fun E : ℝ => 1 / E ^ 3) ∧
    Tendsto (fun E => equilibriumEntropyNats oscillatorHamiltonian E / Real.log E)
      atTop (𝓝 (1 : ℝ)) := by sorry

end QAlgorithms.Papers.Independent.Advance50.P46

end

