import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P08
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.7 and Fig. 1: the source
variables of the one-way protocols, in order: Alice's classical `{Q_A, P_A}`; the shot noise
`Q̂_A|Q_A, P̂_A|P_A` of her signal mode; Eve's EPR modes `E, E''`; Bob's heterodyne vacuum mode `0`
of Eq. (32). -/
abbrev OneWaySrc : Type :=
  Fin 2 ⊕ QuadratureIndex 1 ⊕ QuadratureIndex 2 ⊕ QuadratureIndex 1

end TwoWayCVQKD
