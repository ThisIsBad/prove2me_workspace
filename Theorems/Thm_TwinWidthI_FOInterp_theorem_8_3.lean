import Mathlib
import Definitions.Def_TwinWidthI_FOInterp_Setting

namespace TwinWidthI.FOInterp

open Finset FirstOrder FirstOrder.Language

theorem theorem_8_3 (φ : Language.graph.Formula (Fin 2)) (hφ : φ.IsPrenex) (d : ℕ) :
    ∃ D : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), TwinWidthI.BoolWidth.TwinWidthLE G d →
      ∀ S : Finset V, TwinWidthI.BoolWidth.TwinWidthLE ((interp φ G).induce (S : Set V)) D := by sorry

end TwinWidthI.FOInterp

