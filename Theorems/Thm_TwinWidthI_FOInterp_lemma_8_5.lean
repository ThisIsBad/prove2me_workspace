import Mathlib
import Definitions.Def_TwinWidthI_FOInterp_Setting
import Definitions.Def_TwinWidthI_FOInterp_MorphismTree

namespace TwinWidthI.FOInterp

open Finset

theorem lemma_8_5 (d ℓ : ℕ) :
    ∃ B : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (P : Finpartition (univ : Finset V)), TwinWidthI.BoolWidth.IsDPartition G P d → ∀ X ∈ P.parts,
        ((Eind G P (ℓ + 2)).connectedComponentMk '' (X : Set V)).ncard ≤ B := by sorry

end TwinWidthI.FOInterp

