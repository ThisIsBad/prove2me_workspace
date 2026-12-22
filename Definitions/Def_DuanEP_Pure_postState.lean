import Mathlib
import Definitions.Def_DuanEP_Pure_bornProb

namespace DuanEP.Pure

/-- The normalized post-measurement state `(P_j ⊗ 1_B) ψ / ‖(P_j ⊗ 1_B) ψ‖` after outcome `j` of the
QND measurement of the total excitation number on the `A` side (Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, p. 2: "the QND measurement
projects the state onto …").

**Formalization Note** The norm is `√(bornProb ψ j)`. The state is meaningful only where
`bornProb ψ j ≠ 0`; elsewhere Lean's `x / 0 = 0` makes it the zero function, and every statement
of the mission weights it by `bornProb ψ j`. It is the actual post-measurement state, not the
paper's `|j⟩` (that identity is the milestone `qnd_outcome_law`). -/
noncomputable def postState {m : ℕ} (ψ : (Fin m → ℕ) × (Fin m → ℕ) → ℂ) (j : ℕ) :
    (Fin m → ℕ) × (Fin m → ℕ) → ℂ :=
  fun p => numberProj j ψ p / ((Real.sqrt (bornProb ψ j).toReal : ℝ) : ℂ)

end DuanEP.Pure
