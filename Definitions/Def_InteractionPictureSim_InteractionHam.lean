import Mathlib
import Definitions.Def_InteractionPictureSim_Dyson

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace InteractionPictureSim

/-- The interaction-picture Hamiltonian of Section IV (p. 7, Eq. (17)): for a time-independent
`H = A + B`, `H_I(s) = e^{iAs} B e^{−iAs}` (matrix exponentials). -/
def interactionHam {N : ℕ} (A B : Mat N) (s : ℝ) : Mat N :=
  NormedSpace.exp ((Complex.I * (s : ℂ)) • A) * B * NormedSpace.exp ((-(Complex.I * (s : ℂ))) • A)

end InteractionPictureSim
