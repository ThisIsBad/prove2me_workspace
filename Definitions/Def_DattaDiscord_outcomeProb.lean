import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Measurement
import Definitions.Def_QAlgorithms_Defs_Ensemble

open scoped ComplexConjugate

namespace DattaDiscord

/-- **Outcome probability**, Datta, *A Condition for the Nullity of Quantum Discord*, arXiv:1003.5256v2, Eq. (1), p.1: when `B` is measured with the POVM
element `Π`, the probability of that outcome on the joint state `ρ_AB` is
`p = Tr_{A,B}(Π ρ_AB)`, where `Π` acts on `A ⊗ B` as `I_A ⊗ Π`.

**Formalization Note** `A ⊗ B` is indexed by `A × B` with `A` the first factor, `I_A ⊗ Π` is
`Matrix.kronecker 1 Π`, and the value is the real part of the trace (the trace is real for a
density matrix and a positive semidefinite `Π`). -/
noncomputable def outcomeProb {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) (M : Matrix B B ℂ) : ℝ :=
  (Matrix.trace (Matrix.kronecker (1 : Matrix A A ℂ) M * ρ)).re

end DattaDiscord
