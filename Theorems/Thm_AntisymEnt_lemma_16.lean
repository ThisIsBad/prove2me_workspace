import Mathlib
import Definitions.Def_AntisymEnt_Basic
import Definitions.Def_AntisymEnt_RepTheory

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Lemma 16** (arXiv:0910.4151v5, p. 20, (A8)-(A10)). With `ρ_y` the states (A5)-(A7),
`ρ̃_y = Tr_{BB'} ρ_y` and `t_y = Tr ρ̃_y F_{A:A'}`: `t = (−1, ½, 0)`; equivalently
`ρ̃_[1111] = α`, `ρ̃_[22] = ¼α + ¾σ`, `ρ̃_[211] = ½α + ½σ`. The `[1111]` clause is for `d ≥ 4`
(`ρ_[1111]` does not exist for `d = 3`); the others for `d ≥ 3`. -/
theorem lemma_16 :
    (∀ d : ℕ, 4 ≤ d →
      traceBBp (rhoY d .d1111) = alphaState d ∧
        (traceBBp (rhoY d .d1111) * swapOp d).trace = -1) ∧
    (∀ d : ℕ, 3 ≤ d →
      traceBBp (rhoY d .d22) = (1 / 4 : ℂ) • alphaState d + (3 / 4 : ℂ) • sigmaState d ∧
        (traceBBp (rhoY d .d22) * swapOp d).trace = 1 / 2) ∧
    (∀ d : ℕ, 3 ≤ d →
      traceBBp (rhoY d .d211) = (1 / 2 : ℂ) • alphaState d + (1 / 2 : ℂ) • sigmaState d ∧
        (traceBBp (rhoY d .d211) * swapOp d).trace = 0) := by sorry

end AntisymEnt

