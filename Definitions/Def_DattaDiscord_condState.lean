import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Measurement
import Definitions.Def_QAlgorithms_Defs_Ensemble
import Definitions.Def_DattaDiscord_outcomeProb

open scoped ComplexConjugate

namespace DattaDiscord

/-- **Post-measurement state of `A`**, Datta, *A Condition for the Nullity of Quantum Discord*, arXiv:1003.5256v2, Eq. (1), p.1: the state of `A` after the
measurement of `B` gives the outcome with POVM element `Π` is
`ρ_{A|Π} = Tr_B(Π ρ_AB) / p`, with `p = Tr_{A,B}(Π ρ_AB)` (`outcomeProb`).

**Formalization Note** `Tr_B` is the published `QAlgorithms.traceRight` (it traces out the second
factor `B`), and `Π` acts as `I_A ⊗ Π`. When `p = 0` Lean's `0⁻¹ = 0` makes the state the zero
matrix; every place it is used multiplies it by `p`, so the junk value never contributes. -/
noncomputable def condState {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) (M : Matrix B B ℂ) : Matrix A A ℂ :=
  ((outcomeProb ρ M : ℂ)⁻¹) •
    QAlgorithms.traceRight (Matrix.kronecker (1 : Matrix A A ℂ) M * ρ)

end DattaDiscord
