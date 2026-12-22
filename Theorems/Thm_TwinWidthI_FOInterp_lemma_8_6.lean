import Mathlib
import Definitions.Def_TwinWidthI_FOInterp_Setting
import Definitions.Def_TwinWidthI_FOInterp_MorphismTree

namespace TwinWidthI.FOInterp

open Finset FirstOrder FirstOrder.Language

theorem lemma_8_6 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d ℓ : ℕ)
    (φ : Language.graph.Formula (Fin 2)) (hφ : IsPrenexOfDepth φ ℓ)
    (P : Finpartition (univ : Finset V)) (hP : TwinWidthI.BoolWidth.IsDPartition G P d)
    (X Y : Finset V) (hX : X ∈ P.parts) (hY : Y ∈ P.parts)
    (hXY : ((3 ^ (ℓ + 2) : ℕ) : ℕ∞) ≤ (redGraph G P).edist X Y)
    (u v v' : V) (hu : u ∈ X) (hv : v ∈ Y) (hv' : v' ∈ Y)
    (hvv' : (Eind G P (ℓ + 2)).Reachable v v') :
    letI := G.structure
    φ.Realize ![u, v] ↔ φ.Realize ![u, v'] := by sorry

end TwinWidthI.FOInterp

