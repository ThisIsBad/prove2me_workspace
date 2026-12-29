import Definitions.Def_QAlgorithms_Papers_Independent_Frontier18_P04

noncomputable section

open MeasureTheory ProbabilityTheory Filter

open scoped BigOperators Topology NNReal

namespace QAlgorithms.Papers.Independent.Frontier18.P04

open QAlgorithms.Papers.Independent.Information100.P49 (thermalEntropy)

/-- arXiv:quant-ph/0506171v2, PDF p.10,(82)–(84): ordered individual-rate
saturation by the selected feasible squeezed-helper code. Bob's photon budget tends
to infinity first, at each fixed positive Alice budget. Only then does Alice's budget
tend to infinity. This is neither a simultaneous two-user rate assertion nor a joint
limit along arbitrary paths, and the selected squeeze is not a finite-nB optimum. -/
theorem orderedIndividualSaturation (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1) :
    (∀ nA nB : ℝ, 0 < nA → 0 ≤ nB →
      0 ≤ selectedSqueeze nA ∧ (Real.sinh (selectedSqueeze nA)) ^ 2 ≤ nA ∧
      (fun _ : Fin 1 => helperRate eta nA nB (selectedSqueeze nA))
        ∈ helperCapacity eta nA nB (selectedSqueeze nA)) ∧
    (∀ nA : ℝ, 0 < nA →
      Tendsto (fun nB : ℝ => helperRate eta nA nB (selectedSqueeze nA) / thermalEntropy nA)
        atTop (𝓝 (Real.log (1 + 2 * nA) / thermalEntropy nA))) ∧
    Tendsto (fun nA : ℝ => Real.log (1 + 2 * nA) / thermalEntropy nA)
      atTop (𝓝 1) := by sorry

end QAlgorithms.Papers.Independent.Frontier18.P04

end

