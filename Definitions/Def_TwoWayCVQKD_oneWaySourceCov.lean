import Mathlib
import Definitions.Def_TwoWayCVQKD_eprCov
import Definitions.Def_TwoWayCVQKD_OneWaySrc

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.7: the block-diagonal
covariance matrix of the one-way sources: `V(Q_A) = V(P_A) = V - 1`, unit shot noise of the signal
mode, Eve's `V_EPR(W)`, and the vacuum mode `0`. -/
noncomputable def oneWaySourceCov (V W : ℝ) : Matrix OneWaySrc OneWaySrc ℝ :=
  Matrix.fromBlocks ((V - 1) • 1) 0 0 (Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks (eprCov W) 0 0 1))

end TwoWayCVQKD
