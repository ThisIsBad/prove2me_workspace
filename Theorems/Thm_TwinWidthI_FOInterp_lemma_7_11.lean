import Mathlib
import Definitions.Def_TwinWidthI_FOInterp_Setting
import Definitions.Def_TwinWidthI_FOInterp_MorphismTree

namespace TwinWidthI.FOInterp

open Finset

theorem lemma_7_11 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (univ : Finset V)) (ℓ : ℕ) (hℓ : 0 < ℓ) (T Tr : Set (List V))
    (hT : IsTupleTree T) (hTℓ : T ⊆ MT V ℓ) (X : Finset V) (hX : X ∈ P.parts)
    (hTr : IsReduction G P T Tr) :
    IsReduction G P (restrictTo G P ℓ T X) (restrictTo G P ℓ Tr X) := by sorry

end TwinWidthI.FOInterp

