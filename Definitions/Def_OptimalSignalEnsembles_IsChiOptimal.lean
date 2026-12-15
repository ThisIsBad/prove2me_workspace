import Mathlib
import Definitions.Def_OptimalSignalEnsembles_chiStar

namespace OptimalSignalEnsembles

/-- `IsChiOptimal A p ρ`: `(p, ρ)` is a **χ-optimal ensemble** for `A` — a finite ensemble of
`A`-states whose Holevo quantity equals `χ*(A)`.

Schumacher–Westmoreland, *Optimal signal ensembles*, arXiv:quant-ph/9912122v1, Sec. 3, p.3
("Any ensemble of signal states that achieves this value of the Holevo bound will be called an
optimal signal ensemble") and Sec. 5, p.7 ("the ensemble of A-states for which χ takes on its
maximum value. Call this the “χ-optimal ensemble”").

**Formalization Note.** The equality is in `EReal`; it forces `χ*(A)` to be a finite real number
that is attained. -/
def IsChiOptimal {d : Type} [Fintype d] [DecidableEq d] (A : Set (Matrix d d ℂ)) {n : ℕ}
    (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) : Prop :=
  IsEnsemble A p ρ ∧ (holevoChi p ρ : EReal) = chiStar A

end OptimalSignalEnsembles
