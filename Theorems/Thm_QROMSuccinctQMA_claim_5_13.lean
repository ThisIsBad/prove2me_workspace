import Mathlib
import Definitions.Def_QROMSuccinctQMA_CM

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix

namespace QROMSuccinctQMA

/-- **Claim 5.13** (arXiv:2609.37429v2, Claim 5.13 in the proof of Claim 5.7, p. 37). For every
`x ∈ X = {0,1}^n` and every query bound `t`,
`‖Π_t (I − |0̂^m⟩⟨0̂^m|)_{D[x]} Inv_{TDW} |0̂^m⟩⟨0̂^m|_{D[x]} Π_t‖ ≤ 2^{−m/2+3}`. -/
theorem claim_5_13 (n m t : ℕ) (x : Bits n) :
    opNorm (onSnd (PiSize (Bits n) m t) * onSnd (siteOp x (1 - hatZeroProj m)) * oracleInv n m *
        onSnd (siteOp x (hatZeroProj m)) * onSnd (PiSize (Bits n) m t) :
          Matrix (InvIface n m × DB (Bits n) m) (InvIface n m × DB (Bits n) m) ℂ) ≤
      (2 : ℝ) ^ (-(m : ℝ) / 2 + 3) := by sorry

end QROMSuccinctQMA

