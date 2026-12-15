import Mathlib
import Definitions.Def_QROMSuccinctQMA_CompressedOracle

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix

namespace QROMSuccinctQMA

/-- **Claim 5.12** (arXiv:2609.37429v2, Claim 5.12 in the proof of Claim 5.7, p. 35). For every
`x ∈ X` and every query bound `t`,
`‖Π_t (I − |0̂^m⟩⟨0̂^m|)_{D[x]} Π_NoCol |0̂^m⟩⟨0̂^m|_{D[x]} Π_t‖ ≤ 2^{−(m−1)/2} √t`. -/
theorem claim_5_12 {X : Type} [Fintype X] [DecidableEq X] (m t : ℕ) (x : X) :
    opNorm (PiSize X m t * siteOp x (1 - hatZeroProj m) * PiNoCol X m * siteOp x (hatZeroProj m) *
      PiSize X m t) ≤ (2 : ℝ) ^ (-((m : ℝ) - 1) / 2) * Real.sqrt t := by sorry

end QROMSuccinctQMA

