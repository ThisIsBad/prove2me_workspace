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

/-- Lemma 1, PDF p.2: clauses (i), (ii), and the full strict chain (4).
A real Tendsto states the limit; HasDerivAt excludes a default-zero derivative
at nondifferentiable points. No proof derivative or asymptotic is a hypothesis. -/
theorem thermalGapLemma (Y : ℝ) (hY : 0 < Y) :
    Tendsto (thermalBoundGapNats Y) atTop (𝓝 (Y * Real.log (1 + Y⁻¹))) ∧
    Y * Real.log (1 + Y⁻¹) < 1 ∧
    (∀ X : ℝ, 0 < X → ∃ d : ℝ,
      HasDerivAt (thermalBoundGapNats Y) d X ∧ 0 < d) ∧
    (∀ X : ℝ, 0 < X →
      thermalBoundGapNats Y X < Y * Real.log (1 + Y⁻¹)) := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P28

end

