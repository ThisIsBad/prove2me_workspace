import Mathlib
import Definitions.Def_HarmonicGames_Decomposition_Pinv
import Definitions.Def_EffResSparsify_ResistanceSketch_Graph

namespace EffResSparsify.ResistanceSketch

open Matrix

/-- §3, p. 8 (used on p. 12 "by Lemma 3.(iii)"): for a connected weighted graph on `n` vertices,
`∑_e w_e R_e = Tr(Π) = n − 1`, where `R_e = (χ_tail − χ_head)ᵀ L⁺ (χ_tail − χ_head)` is the
effective resistance across the edge `e`. -/
theorem sum_weight_resistance {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : WGraph V E) (hconn : G.IsConnected) :
    ∑ e, G.w e * G.R (G.tail e) (G.head e) = (Fintype.card V : ℝ) - 1 := by sorry

end EffResSparsify.ResistanceSketch

