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

/-- Theorem 3, PDF pp.38--39, (7.6) and entropy conclusion only. Signed
semibounded spectra and multiplicities are retained. No existence of the
partition-function prefactor kappa is assumed or concluded here. -/
theorem gibbs_temperature_entropy_asymptotics {I : Type} [Countable I] [Infinite I]
    (H : Spectral.Hamiltonian I) (hG : H.gibbs) (xi : ℝ) (hxi : HasPairRatio H xi) :
    Tendsto (fun E => E * betaAtEnergy H E / entropyExponent xi) atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun E => equilibriumEntropyNats H E / (entropyExponent xi * Real.log E))
      atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (entropyRemainder H xi) atTop (𝓝 (0 : ℝ)) := by sorry

end QAlgorithms.Papers.Independent.Advance50.P46

end

