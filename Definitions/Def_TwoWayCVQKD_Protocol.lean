import Mathlib

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.6: the individual protocols
`Hom`, `Het` (one-way) and `Hom²`, `Het²` (two-way). -/
inductive Protocol
  | hom
  | het
  | hom2
  | het2

end TwoWayCVQKD
