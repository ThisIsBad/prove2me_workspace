import Mathlib
import Definitions.Def_TwinWidthI_FOInterp_Setting
import Definitions.Def_TwinWidthI_FOInterp_MorphismTree

namespace TwinWidthI.FOInterp

open Finset FirstOrder FirstOrder.Language

theorem lemma_8_4_reduction {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (univ : Finset V)) (ℓ : ℕ) (T : Set (List V))
    (hT : IsReduction G P (MT V (ℓ + 2)) T) (u v v' : V) (h : EquivSiblings G P T [u] v v')
    (φ : Language.graph.Formula (Fin 2)) (hφ : IsPrenexOfDepth φ ℓ) :
    letI := G.structure
    φ.Realize ![u, v] ↔ φ.Realize ![u, v'] := by sorry

end TwinWidthI.FOInterp

