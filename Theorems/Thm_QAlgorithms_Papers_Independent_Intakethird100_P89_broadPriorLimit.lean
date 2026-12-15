import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P89

noncomputable section

open MeasureTheory Filter

open scoped BigOperators ENNReal Topology ComplexOrder

attribute [local instance] Classical.propDecidable Classical.decEq

namespace QAlgorithms.Papers.Independent.Intakethird100.P89

open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsDensity IsTraceClassChannel tensorApply traceSize)

open QAlgorithms.Papers.Independent.Dependency50.P39
  (coherentKet coherentCoefficient operatorOfMatrix husimiQ HasFockMatrix CoherentRealized)

open QAlgorithms.Papers.Independent.Frontier30.P14 (weylCharacteristic)

open QAlgorithms.Papers.Independent.Claimed50.P19
  (Cov FockIndex DensityKernel PhysicalCovariance CharacteristicSummable
   multimodeWeylTrace covarianceCharacteristicValue standardFormCovariance)

open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)

open QAlgorithms.Papers.Independent.Gap48.P26 (PhaseInsensitive coherentKernel)

open QAlgorithms.Entanglement (partialTransposeFirst)

/-- PDF p.4, (15): one-sided broad-prior limit of normalized lambda>0
ensembles and minimum-family covariances, not a uniform probability on C.
This recovers the cited earlier results [17,29] and unit-gain BK [9]. -/
theorem broadPriorLimit (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun lambda => optimalTau lambda r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) ∧
    Tendsto (fun lambda => optimalNoise lambda r) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (2 * Real.exp (-2 * r))) ∧
    Tendsto (fun lambda => scalarOptimum lambda r) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (1 / (1 + Real.exp (-2 * r)))) ∧
    Tendsto (fun lambda => familyMinA r (optimalTau lambda r)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (Real.cosh (2 * r))) ∧
    Tendsto (fun lambda => familyMinB r (optimalTau lambda r)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (Real.cosh (2 * r))) ∧
    Tendsto (fun lambda => familyMinC r (optimalTau lambda r)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (Real.sinh (2 * r))) ∧
    Tendsto (fun lambda => Real.sqrt (optimalTau lambda r)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P89

end

