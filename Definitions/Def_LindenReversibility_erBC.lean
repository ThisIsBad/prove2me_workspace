import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_LindenReversibility_relEntEnt

open scoped ENNReal

namespace LindenReversibility

/-- Linden, Popescu, Schumacher, Westmoreland, arXiv:quant-ph/9912039v1, eqs. (11), (22),
pp.3–4: `E_r(BC)`, the relative entropy of entanglement of Bob and Claire's joint state
`ρ^{BC} = Tr_A |ψ⟩⟨ψ|` of a (normalized) joint pure state `ψ`.

**Formalization Note.** Alice is the first factor `A` of `A × (B × C)`;
`QAlgorithms.traceLeft` traces out the first factor. -/
noncomputable def erBC {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype C] [DecidableEq C] [Nonempty C] (ψ : EuclideanSpace ℂ (A × (B × C))) : ℝ≥0∞ :=
  relEntEnt (QAlgorithms.traceLeft (QAlgorithms.pureDensity ψ))

end LindenReversibility
