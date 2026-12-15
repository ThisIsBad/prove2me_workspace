import Mathlib
import Definitions.Def_TucciCIT_entanglementOfFormation

open scoped Matrix

namespace TucciCIT

/-- Tucci, *Quantum Entanglement and Conditional Information Transmission*,
arXiv:quant-ph/9909041v2, eq. (2.9), p.4 (PDF p.4): "By Eq.(2.4) and (2.6),
EF(ψxy) = EF(ψ̃x,y) = −Σx px log2 px", and the last equality of eq. (4.11), p.9:
"EF(ψ⁰xy) = EF(ψxy)" for `ψ = Uψ⁰V†`.

Two parts:
1. local-unitary invariance: for every amplitude `ψ` and all unitaries `U` on `H_x` and `V` on
   `H_y`, `EF(UψV†) = EF(ψ)`;
2. the value on the diagonal form: for an injection `e : S_x ↪ S_y` and numbers `p_x ≥ 0`, the
   matrix `ψ̃` with `ψ̃_{xy} = √p_x` if `y = e(x)` and `0` otherwise has
   `EF(ψ̃) = −Σ_x p_x log₂ p_x` (with `0 log 0 = 0`).

**Formalization Note.** `ψ̃` is the diagonal form produced by the SVD milestone (eqs. (2.5)–(2.6)).
Part 2 does not assume `Σ p_x = 1`. -/
theorem eq_2_9 {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    (∀ (ψ : Matrix X Y ℂ) (U : Matrix.unitaryGroup X ℂ) (V : Matrix.unitaryGroup Y ℂ),
      entanglementOfFormation ((U : Matrix X X ℂ) * ψ * (V : Matrix Y Y ℂ)ᴴ) =
        entanglementOfFormation ψ) ∧
    ∀ (e : X ↪ Y) (p : X → ℝ), (∀ x, 0 ≤ p x) →
      entanglementOfFormation
          (Matrix.of fun x y => if y = e x then ((Real.sqrt (p x) : ℝ) : ℂ) else 0) =
        -∑ x, p x * Real.logb 2 (p x) := by sorry

end TucciCIT

