import Mathlib
import Definitions.Def_TwinWidthI_FOInterp_Setting
import Definitions.Def_TwinWidthI_FOInterp_MorphismTree

namespace TwinWidthI.FOInterp

open Finset

theorem lemma_7_14 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (univ : Finset V)) (ℓ : ℕ) (hℓ : 0 < ℓ) (F : Finset V → Set (List V))
    (hF : ∀ X ∈ P.parts, IsReduct G P (MTX G P ℓ X) (F X)) :
    IsReduction G P (MT V ℓ) (prunedShuffle G P ℓ F) := by sorry

end TwinWidthI.FOInterp

