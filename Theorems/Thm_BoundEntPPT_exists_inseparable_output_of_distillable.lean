import Mathlib
import Definitions.Def_QAlgorithms_Defs_BipartiteSeparability
import Definitions.Def_BoundEntPPT_IsDistillable
open scoped Matrix ComplexOrder

namespace BoundEntPPT

/-- M. Horodecki, P. Horodecki, R. Horodecki, *Mixed-state entanglement and distillation: is there
a "bound" entanglement in nature?*, arXiv:quant-ph/9801069v1, p.2 (unnumbered): "Suppose now that the state ϱ is distillable. This means, that
Alice and Bob are able to obtain pure singlet two-qubit pairs for N tending to infinity. This
however implies, that for some finite N, they are able to obtain an inseparable two-qubit state
ϱ̃_{2q}."

If `ρ` is distillable, then for some finite `N` some operation of type (4)–(5) produces a
two-qubit output that is not separable (not in the cone of Eq. (2)).

**Formalization Note.** Separability is the published cone `Entanglement.IsSeparablePositive`
(Eq. (2) without `Σ p_i = 1`, as p.2 prescribes for unnormalized states). No hypothesis on `ρ`
is needed: the implication holds for every complex matrix (a generalization). Reading of
"distillable": `IsDistillable` (one output pair, Eq. (4) operations, positive success
probability). -/
theorem exists_inseparable_output_of_distillable {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (ρ : Matrix (I × J) (I × J) ℂ) (hD : IsDistillable ρ) :
    ∃ N m : ℕ, ∃ A : Fin m → Matrix (Fin 2) (Fin N → I) ℂ,
      ∃ B : Fin m → Matrix (Fin 2) (Fin N → J) ℂ,
        ¬ QAlgorithms.Entanglement.IsSeparablePositive (localOutput ρ N A B) := by sorry

end BoundEntPPT

