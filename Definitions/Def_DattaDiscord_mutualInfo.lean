import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Measurement
import Definitions.Def_QAlgorithms_Defs_Ensemble

open scoped ComplexConjugate

namespace DattaDiscord

/-- **Quantum mutual information** `I(A : B) = H(A) + H(B) − H(A, B)`, Datta, *A Condition for the Nullity of Quantum Discord*, arXiv:1003.5256v2, p.1, where
`H` is the von Neumann entropy in bits.

**Formalization Note** `H(A) = H(ρ_A)` with `ρ_A = QAlgorithms.traceRight ρ` (trace out `B`),
`H(B) = H(ρ_B)` with `ρ_B = QAlgorithms.traceLeft ρ` (trace out `A`), and `H(A, B) = H(ρ_AB)`;
`H` is the published `QAlgorithms.vnEntropy` (base 2). -/
noncomputable def mutualInfo {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  QAlgorithms.vnEntropy (QAlgorithms.traceRight ρ) + QAlgorithms.vnEntropy (QAlgorithms.traceLeft ρ)
    - QAlgorithms.vnEntropy ρ

end DattaDiscord
