import Mathlib
import Definitions.Def_TwinWidthI_FOInterp_Setting
import Definitions.Def_TwinWidthI_FOInterp_MorphismTree

namespace TwinWidthI.FOInterp

open Finset

theorem lemma_7_3 (ℓ : ℕ) :
    ∃ H : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (T : Set (List V)),
      IsReduct G ⊤ (MT V ℓ) T → T.ncard ≤ H := by sorry

end TwinWidthI.FOInterp

