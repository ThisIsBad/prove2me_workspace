import Mathlib
import Definitions.Def_TucciCIT_metaDensity
import Definitions.Def_TucciCIT_sTanglement
import Definitions.Def_TucciCIT_entanglementOfFormation

namespace TucciCIT

/-- Tucci, *Quantum Entanglement and Conditional Information Transmission*,
arXiv:quant-ph/9909041v2, eq. (4.12), p.9 (PDF p.9): "Combining the last equation and
Eq.(4.8) yields Sµ(x : y|e) = EF(ψxy) for the special case that U and V make ψ diagonal."

Let `e : S_x ↪ S_y` (so `N_x ≤ N_y`) and let `ψ` be a unit amplitude that is diagonal along `e`:
`ψ(x, y) = 0` whenever `y ≠ e(x)`. Then the S-tanglement of its meta density matrix equals its
entanglement of formation: `S_μ(x : y|e) = EF(ψ)`.

**Formalization Note.** `ψ` is the already rotated amplitude `Uψ⁰V†` (eq. (4.9)); the hypothesis
`hdiag` is "U and V make ψ diagonal", with the paper's `x = y` read through `e`. The diagonal
entries may be any complex numbers. -/
theorem eq_4_12 {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ↪ Y) (ψ : Matrix X Y ℂ) (hψ : ∑ x, ∑ y, ‖ψ x y‖ ^ 2 = 1)
    (hdiag : ∀ x y, y ≠ e x → ψ x y = 0) :
    sTanglement (metaDensity ψ) = entanglementOfFormation ψ := by sorry

end TucciCIT

