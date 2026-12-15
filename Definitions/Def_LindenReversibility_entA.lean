import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Measurement
import Definitions.Def_QAlgorithms_Papers_Independent_Information100_P56

open scoped ENNReal

namespace LindenReversibility

/-- Linden, Popescu, Schumacher, Westmoreland, arXiv:quant-ph/9912039v1, eqs. (13), (22),
pp.3–4: `S(A)`, the von Neumann entropy of Alice's reduced state `ρ^A = Tr_{BC} |ψ⟩⟨ψ|` of a
(normalized) joint pure state `ψ` — Alice's entanglement with the joint Bob-Claire system.

**Formalization Note.** Alice is the first factor `A` of `A × (B × C)`; `QAlgorithms.traceRight`
traces out the second factor `B × C`. The entropy is the published
`QAlgorithms.Papers.Independent.Information100.P56.entropy`, `−Tr ρ ln ρ` with natural logarithms
(the same unit as the relative entropy (9)). It is `≥ 0` on density matrices, so the cast to
`ℝ≥0∞` loses nothing on unit vectors. -/
noncomputable def entA {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [Fintype C]
    (ψ : EuclideanSpace ℂ (A × (B × C))) : ℝ≥0∞ :=
  ENNReal.ofReal (QAlgorithms.Papers.Independent.Information100.P56.entropy
    (QAlgorithms.traceRight (QAlgorithms.pureDensity ψ)))

end LindenReversibility
