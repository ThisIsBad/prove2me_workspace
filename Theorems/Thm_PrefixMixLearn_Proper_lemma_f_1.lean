import Mathlib
import Definitions.Def_PrefixMixLearn_Proper_Laws
import Definitions.Def_PrefixMixLearn_Proper_Geometry

namespace PrefixMixLearn.Proper

/-- Lemma F.1 (global mean–direction restoration): for `M = (1 − w)Q_ν + wQ_μ` with `0 < w < 1`
and balanced `μ, ν`, and arbitrary raw vectors `ν̃, μ̃`, clipping `m̃ = (1 − w)ν̃ + wμ̃` to `m̂` and
projecting `d̃ = μ̃ − ν̃` onto `I(m̂, w)` gives a proper balanced mixture `M̂ = M(m̂, d̂, w)` with
`d_TV(M, M̂) ≤ E_mean/√(2u) + (q/(2√2 u))(2r + D_dir) D_dir` (F.1). -/
theorem lemma_f_1 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) (T : ℕ) (w : ℝ) (hw0 : 0 < w)
    (hw1 : w < 1) (ν μ : Fin T → ℝ) (hν : InBox α ν) (hμ : InBox α μ) (νt μt : Fin T → ℝ) :
    restore α w νt μt ∈ M2Class α T ∧
      tv (mixLaw w ν μ) (restore α w νt μt) ≤
        l2 (fun i => ((1 - w) * νt i + w * μt i) - ((1 - w) * ν i + w * μ i)) /
            Real.sqrt (2 * uOf α) +
          w * (1 - w) / (2 * Real.sqrt 2 * uOf α) *
            (2 * l2 (fun i => μ i - ν i) + l2 (fun i => (μt i - νt i) - (μ i - ν i))) *
            l2 (fun i => (μt i - νt i) - (μ i - ν i)) := by sorry

end PrefixMixLearn.Proper

