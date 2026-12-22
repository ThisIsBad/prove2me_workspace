import Mathlib
import Definitions.Def_SelbergZeros_Defs

namespace SelbergZeros
open scoped ComplexConjugate
open Complex Set
noncomputable section
theorem counterexample_of_signs {F : ℂ → ℂ} (hF : IsSelberg F)
    (hd : Differentiable ℂ F) (hr : ∀ x : ℝ, conj (F x) = F x)
    (hl : (F lo).re < 0) (hh : 0 < (F hi).re) : RealCounterexample := by sorry
end
end SelbergZeros

