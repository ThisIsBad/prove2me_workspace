import Mathlib
import Definitions.Def_TwinWidthI_FOInterp_Setting
import Definitions.Def_TwinWidthI_FOInterp_MorphismTree

namespace TwinWidthI.FOInterp

open Finset

theorem lemma_7_12 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (univ : Finset V)) (ℓ : ℕ) (hℓ : 0 < ℓ) (F : Finset V → Set (List V))
    (hF : ∀ X ∈ P.parts, IsTreeIn G P ℓ X (F X)) (X₁ : Finset V) (hX₁ : X₁ ∈ P.parts)
    (T₁r : Set (List V)) (hr : IsReduction G P (F X₁) T₁r) :
    IsReduction G P (prunedShuffle G P ℓ F)
      (prunedShuffle G P ℓ (Function.update F X₁ T₁r)) := by sorry

end TwinWidthI.FOInterp

