import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P08
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.8 and Fig. 5 (p.4): the
source variables of the two-way protocols, in order: Alice's classical `{Q_A, P_A}`; Bob's EPR
modes `B₁, C₁`; the EPR modes `E₁, E₁''` of the first cloner; the EPR modes `E₂, E₂''` of the second
cloner; the heterodyne vacuum modes `0` and `0'` of Eqs. (67)–(68). -/
abbrev TwoWaySrc : Type :=
  Fin 2 ⊕ QuadratureIndex 2 ⊕ QuadratureIndex 2 ⊕ QuadratureIndex 2 ⊕ QuadratureIndex 1 ⊕
    QuadratureIndex 1

end TwoWayCVQKD
