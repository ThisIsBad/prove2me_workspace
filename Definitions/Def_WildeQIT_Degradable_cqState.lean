import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Complex.Basic

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, §13.3, pp. 400–401, eqs. (13.82)–(13.83) (classical–quantum states).
-/

open Matrix
open scoped Kronecker

namespace WildeQIT.Degradable

/-- **Classical–quantum state** `ρ_{XB} ≡ ∑ₓ p_X(x) |x⟩⟨x|_X ⊗ ρˣ_B`
(Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, pp. 400–401, eqs. (13.82)–(13.83), (13.110)–(13.112), (13.178)).

**Formalization Note.** `|x⟩⟨x|_X` is `Matrix.single x x 1` on the classical alphabet `X`, the
left factor of `X × B`. The weights are a real function `p`; every use in this mission supplies
a probability distribution (or a convex combination of two). -/
noncomputable def cqState {X B : Type} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (ρ : X → Matrix B B ℂ) : Matrix (X × B) (X × B) ℂ :=
  ∑ x, Matrix.single x x ((p x : ℂ)) ⊗ₖ ρ x

end WildeQIT.Degradable
