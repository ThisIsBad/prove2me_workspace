import Definitions.Def_QAlgorithms_Papers_Independent_Frontier18_P04

noncomputable section

open MeasureTheory ProbabilityTheory Filter

open scoped BigOperators Topology NNReal

namespace QAlgorithms.Papers.Independent.Frontier18.P04

open QAlgorithms.Papers.Independent.Information100.P49 (thermalEntropy)

/-- arXiv:quant-ph/0506171v2, PDF p.9, paragraph after (80): heterodyne has
asymptotically optimal sum rate in the ratio sense. The maximum in the measured
region is attained, and its ratio to the source's ultimate sum bound g(x) tends
to one as received power x tends to infinity. No vanishing additive gap is claimed. -/
theorem heterodyneSumRatio :
    (∀ eta nA nB : ℝ, 0 ≤ eta → eta ≤ 1 → 0 ≤ nA → 0 ≤ nB →
      IsGreatest (heterodyneSums eta nA nB) (Real.log (1 + eta * nA + (1 - eta) * nB))) ∧
    Tendsto (fun x : ℝ => Real.log (1 + x) / thermalEntropy x) atTop (𝓝 1) := by sorry

end QAlgorithms.Papers.Independent.Frontier18.P04

end

