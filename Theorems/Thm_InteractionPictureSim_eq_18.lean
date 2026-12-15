import Mathlib
import Definitions.Def_InteractionPictureSim_Dyson
import Definitions.Def_InteractionPictureSim_InteractionHam

open scoped Matrix.Norms.L2Operator

namespace InteractionPictureSim

/-- **Eq. (18)** (Section IV, p. 7). Let `A, B ∈ ℂ^{N×N}` be Hermitian (time-independent), `t > 0`,
`H_I(s) = e^{iAs} B e^{−iAs}`, and let `U_I` be the time-ordered exponential
`T e^{−i∫_0^s H_I(r) dr}` on `[0, t]` (`U_I 0 = 1`, `U_I' = −i H_I U_I`). Then
`e^{−iAt} U_I(t) = e^{−i(A+B)t}`: evolving any initial state `|ψ(0)⟩` in the interaction picture
and rotating back gives the Schrödinger-picture state `e^{−i(A+B)t}|ψ(0)⟩`. -/
theorem eq_18 {N : ℕ} (A B : Mat N) (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ)
    (ht : 0 < t) (UI : ℝ → Mat N) (hUI : IsPropagatorOn (interactionHam A B) t UI) :
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • A) * UI t =
      NormedSpace.exp ((-(Complex.I * (t : ℂ))) • (A + B)) := by sorry

end InteractionPictureSim

