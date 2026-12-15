import Definitions.Def_QAlgorithms_Papers_Independent_Bridge50_P28

noncomputable section

namespace QAlgorithms.Papers.Independent.Bridge50.P28

open Filter

open scoped BigOperators NNReal ENNReal Topology

open QAlgorithms.RealRegisters (Hilbert)

open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsTraceClass IsTraceClassChannel)

open QAlgorithms.Papers.Independent.Frontier18.P18
  (operatorCoeff boundedOperator)

open QAlgorithms.Papers.Independent.Claimed50.P35
  (traceClassChannelPower tracePair)

open QAlgorithms.Papers.Independent.Gap48.P26 (weightedPhotonExpectation)

open QAlgorithms.Papers.Independent.Claimed50.P39 (g)

/-- Unnumbered refinement after Theorem 1, PDF p.2: difference of the two
NUMERICAL bounds, not an equality for unknown capacity. The inverse-noise
formula is asserted only for positive noise; zero noise has exactly zero gap. -/
theorem thermalNoiseDependentBoundGap
    (lam NE N : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hNE : 0 ≤ NE) (hN : 0 ≤ N) :
    (0 < (1 - lam) * NE →
      thermalUpperBoundBits lam NE N - coherentSignalRateBits lam NE N ≤
        ((1 - lam) * NE * Real.log (1 + ((1 - lam) * NE)⁻¹)) / Real.log 2) ∧
    ((1 - lam) * NE = 0 →
      thermalUpperBoundBits lam NE N - coherentSignalRateBits lam NE N = 0) := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P28

end

