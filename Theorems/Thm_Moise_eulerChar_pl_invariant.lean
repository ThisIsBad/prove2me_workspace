import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra
import Definitions.Def_Moise_Surfaces

namespace Moise

theorem eulerChar_pl_invariant {n m : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (h₁ : K₁.IsFinite) (h₂ : K₂.IsFinite)
    (heq : IsCombinatoriallyEquivalent K₁ K₂) :
    eulerChar K₁ = eulerChar K₂ := by sorry

end Moise

