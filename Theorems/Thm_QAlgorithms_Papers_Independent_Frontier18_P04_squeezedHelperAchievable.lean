import Definitions.Def_QAlgorithms_Papers_Independent_Frontier18_P04

noncomputable section

open MeasureTheory ProbabilityTheory Filter

open scoped BigOperators Topology NNReal

namespace QAlgorithms.Papers.Independent.Frontier18.P04

open QAlgorithms.Papers.Independent.Information100.P49 (thermalEntropy)

/-- arXiv:quant-ph/0506171v2, PDF p.10,(81): Alice's squeezed-state real-displacement
code with a zero-message squeezed Bob helper achieves the displayed homodyne rate.
The zero-squeeze boundary is included by closure. Setting nA=z=0 gives rate zero.
The same universal statement, with sender names exchanged and eta replaced by 1-eta,
gives Bob's symmetric achievable rate whenever Bob's transmissivity is positive. -/
theorem squeezedHelperAchievable (eta nA nB z : ℝ)
    (heta0 : 0 < eta) (heta1 : eta ≤ 1) (hnA : 0 ≤ nA) (hnB : 0 ≤ nB)
    (hz : 0 ≤ z) (hbudget : (Real.sinh z) ^ 2 ≤ nA) :
    0 < helperNoise eta nB z ∧
    (Real.sinh (helperSqueeze nB)) ^ 2 = nB ∧
    0 ≤ helperRate eta nA nB z ∧
    (fun _ : Fin 1 => helperRate eta nA nB z) ∈ helperCapacity eta nA nB z := by sorry

end QAlgorithms.Papers.Independent.Frontier18.P04

end

