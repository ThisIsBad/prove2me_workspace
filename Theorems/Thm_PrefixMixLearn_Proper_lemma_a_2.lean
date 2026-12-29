import Mathlib
import Definitions.Def_PrefixMixLearn_Proper_Laws
import Definitions.Def_PrefixMixLearn_Proper_Geometry

namespace PrefixMixLearn.Proper

/-- Lemma A.2 (quadratic collapse to the mean product): for `M = (1 − w)Q_ν + wQ_μ ∈ M_{2,α,T}`
and its mean `m = (1 − w)ν + wμ`,
`d_TV(M, Q_m) ≤ w(1 − w)ρ(μ − ν)/(2√2 u) ≤ (w(1 − w)/(2√2 u)) ‖μ − ν‖₂²`. -/
theorem lemma_a_2 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) (T : ℕ) (w : ℝ) (ν μ : Fin T → ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hν : InBox α ν) (hμ : InBox α μ) :
    tv (mixLaw w ν μ) (prodLaw (fun i => (1 - w) * ν i + w * μ i)) ≤
        w * (1 - w) * rhoQuad (fun i => μ i - ν i) / (2 * Real.sqrt 2 * uOf α) ∧
      w * (1 - w) * rhoQuad (fun i => μ i - ν i) / (2 * Real.sqrt 2 * uOf α) ≤
        w * (1 - w) / (2 * Real.sqrt 2 * uOf α) * l2 (fun i => μ i - ν i) ^ 2 := by sorry

end PrefixMixLearn.Proper

