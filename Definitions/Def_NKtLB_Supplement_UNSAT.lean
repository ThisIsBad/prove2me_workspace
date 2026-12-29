import Mathlib
import Definitions.Def_NKtLB_Supplement_CNF

namespace NKtLB.Supplement

/-- **UNSAT** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorems 59 and 65, pp.39, 43): the encodings of unsatisfiable CNF formulas.
Strings that encode no formula are not in UNSAT.

**Formalization Note.** The paper's Theorem 2 (p.8) uses TAUT, and Theorems 59/65 use UNSAT; UNSAT
is taken over CNF formulas under the encoding `CNF.enc`. -/
def UNSAT : Set (List Bool) := {z | ∃ φ : CNF, z = φ.enc ∧ ¬ φ.Sat}

end NKtLB.Supplement
