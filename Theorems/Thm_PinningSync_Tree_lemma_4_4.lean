import Mathlib
import Definitions.Def_PinningSync_Tree_Setting

open Matrix Kronecker Filter Topology

namespace PinningSync.Tree

theorem lemma_4_4 {N M : ℕ} (blk : Fin N → Fin M) (Gbar : Matrix (Fin N) (Fin N) ℝ)
    (hGbar : ∀ i j, blk i < blk j → Gbar i j = 0) (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (h44 : ∀ j : Fin M,
      (-(diagonal (fun a : Blk blk j => π a.val)
            * Gbar.submatrix (Subtype.val : Blk blk j → Fin N) Subtype.val
          + (Gbar.submatrix (Subtype.val : Blk blk j → Fin N) Subtype.val)ᵀ
            * diagonal (fun a : Blk blk j => π a.val))).PosDef) :
    ∃ Δ : Fin M → ℝ, (∀ j, 0 < Δ j) ∧
      (-(diagonal (fun i => Δ (blk i) * π i) * Gbar
          + Gbarᵀ * diagonal (fun i => Δ (blk i) * π i))).PosDef := by sorry

end PinningSync.Tree

