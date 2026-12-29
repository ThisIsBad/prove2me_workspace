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

/-- Example 11, PDF pp.39--40, (7.12): the independently inventoried oscillator
application retains eta=1 but omits the faulty finite-cutoff identities. -/
theorem oscillator_entropy_specialization :
    HasPairRatio oscillatorHamiltonian 2 ∧ entropyExponent 2 = 1 ∧
    Tendsto (fun E => equilibriumEntropyNats oscillatorHamiltonian E / Real.log E)
      atTop (𝓝 (1 : ℝ)) := by sorry

end QAlgorithms.Papers.Independent.Advance50.P46

end

