import Mathlib
import Definitions.Def_OptimalSignalEnsembles_IsEnsemble
import Definitions.Def_OptimalSignalEnsembles_holevoChi

namespace OptimalSignalEnsembles

/-- `χ*(A)`, the **maximal Holevo quantity** over finite ensembles of `A`-states:
the supremum of `χ` over all `n`, all probability vectors `p : Fin n → ℝ` and all
`ρ : Fin n → A`.

Schumacher–Westmoreland, *Optimal signal ensembles*, arXiv:quant-ph/9912122v1, Sec. 3, p.3
("We will denote the maximum of χ for a given set A of available states by χ∗") and Sec. 5,
p.7 ("Denote max χ by χ∗").

**Formalization Note.** The paper writes "maximum"; it is defined here as the supremum in
`EReal`, so that it is meaningful before attainment is known (attainment is a separate
statement). For empty `A` there is no ensemble and the value is `⊥`. -/
noncomputable def chiStar {d : Type} [Fintype d] [DecidableEq d] (A : Set (Matrix d d ℂ)) :
    EReal :=
  ⨆ (n : ℕ) (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) (_ : IsEnsemble A p ρ),
    (holevoChi p ρ : EReal)

end OptimalSignalEnsembles
