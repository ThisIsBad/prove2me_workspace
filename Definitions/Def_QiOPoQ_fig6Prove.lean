import Mathlib
import Definitions.Def_QiOPoQ_pair

set_option autoImplicit false

namespace QiOPoQ

open QAlgorithms.Complexity QAdvFew.PoQOracle

/-- **Figure 6, Prove** (p.21): "Parse the challenge chall = (Ĉ_1, . . . , Ĉ_t, y). Evaluate each
Ĉ_i on |0⟩, measure its logical output qubit in the computational basis, and output the
resulting string resp = (b′_1, . . . , b′_t)." The classical part: the list `(Ĉ_1, …, Ĉ_t)` of
circuit descriptions handed to the quantum machine (`qptExpect`), which runs each on `|0…0⟩`
and outputs the measured output qubits in the order `1, …, t`. An unparsable challenge gives the
empty list. -/
noncomputable def fig6Prove (t : ℕ → ℕ) (n : ℕ) (chall : Str) : Str :=
  match untuple chall with
  | some l => tup (l.take (t n))
  | none => tup []

end QiOPoQ
