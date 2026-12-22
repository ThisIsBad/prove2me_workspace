import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P08
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eq. (1), p.6, and the block
displays (4), (17), (18), (47), (48): a matrix over interleaved quadratures
`(Q̂₁, P̂₁, …, Q̂ₙ, P̂ₙ)` assembled from its `2 × 2` mode blocks.

**Formalization Note** `modeBlocks M (k, a) (l, b)` is entry `(a, b)` of the block `M k l`, with
`a, b = 0` for `Q̂` and `1` for `P̂`. -/
def modeBlocks {n m : ℕ} (M : Fin n → Fin m → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (QuadratureIndex n) (QuadratureIndex m) ℝ :=
  fun i j => M i.1 j.1 i.2 j.2

end TwoWayCVQKD
