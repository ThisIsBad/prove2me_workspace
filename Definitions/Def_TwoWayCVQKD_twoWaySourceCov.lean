import Mathlib
import Definitions.Def_TwoWayCVQKD_eprCov
import Definitions.Def_TwoWayCVQKD_TwoWaySrc

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.8: the block-diagonal
covariance matrix of the two-way sources for a triple `Vbar, V, W`: `V(Q_A) = V(P_A) = Vbar`,
Bob's `V_EPR(V)`, two independent `V_EPR(W)` (one-mode attack, the two paths are attacked
incoherently), and the two vacuum modes.

**Formalization Note** The rates use `Vbar = V - 1`, the "identical resources" of p.9. -/
noncomputable def twoWaySourceCov (Vbar V W : ℝ) : Matrix TwoWaySrc TwoWaySrc ℝ :=
  Matrix.fromBlocks (Vbar • 1) 0 0 (Matrix.fromBlocks (eprCov V) 0 0
    (Matrix.fromBlocks (eprCov W) 0 0 (Matrix.fromBlocks (eprCov W) 0 0 (Matrix.fromBlocks 1 0 0 1))))

end TwoWayCVQKD
