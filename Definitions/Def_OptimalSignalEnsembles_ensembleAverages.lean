import Mathlib
import Definitions.Def_OptimalSignalEnsembles_avgState
import Definitions.Def_OptimalSignalEnsembles_IsEnsemble

namespace OptimalSignalEnsembles

/-- The set of **average states of ensembles of `A`-states**:
`{σ | σ = ∑ₖ pₖ ρₖ for some finite ensemble (p, ρ) of A-states}`
(the convex hull of `A`).

Schumacher–Westmoreland, *Optimal signal ensembles*, arXiv:quant-ph/9912122v1, Min-max formula
for χ∗, eq. (19), p.9 ("the minimum is taken over all average states ρ of ensembles of
A-states").

**Formalization Note.** Ensembles are finite and indexed by `Fin n`, as in
`OptimalSignalEnsembles.IsEnsemble`. -/
def ensembleAverages {d : Type} [Fintype d] (A : Set (Matrix d d ℂ)) : Set (Matrix d d ℂ) :=
  {σ | ∃ (n : ℕ) (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ), IsEnsemble A p ρ ∧ avgState p ρ = σ}

end OptimalSignalEnsembles
