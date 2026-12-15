import Mathlib

open scoped Matrix

namespace LindenReversibility

/-- Linden, Popescu, Schumacher, Westmoreland, arXiv:quant-ph/9912039v1, p.2 (the local
operations: "measurements" with spectral projectors `P_k`, eq. (7), followed by unitary
transformations, eq. (14)): a finite family `K_1, …, K_n` of operators on one party's local system
is a (complete) family of measurement operators, `∑_k K_kᴴ K_k = 1`.

**Formalization Note.** This is the class of local steps of the mission's protocols. It contains
the paper's steps: spectral projectors `{P_k}` (`∑ P_k = 1`), projectors followed by unitaries
`{U_k P_k}`, and a single unitary `{U}`. The operators are square: the local Hilbert space,
"including ancilla's" (p.2), is fixed throughout. -/
def IsKrausFamily {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (K : Fin n → Matrix X X ℂ) : Prop :=
  ∑ k, (K k)ᴴ * K k = 1

end LindenReversibility
