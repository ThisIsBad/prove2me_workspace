import Mathlib
import Definitions.Def_NKtLB_IsTimeEfficient
import Definitions.Def_NKtLB_Simulates

namespace NKtLB

/-- **The fixed universal machine** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), §3.2–3.3, pp.21–22): "We fix such a machine `U` when
specifying Kolmogorov complexity", where `U` is time-efficient and simulates every machine through
the program format `s_α 01 ⟨M⟩ α`. `IsValidUniversal U code` is the conjunction of the two
conditions; every statement of this mission is made for every such pair `(U, code)`. -/
def IsValidUniversal (U : Machine) (code : Machine → List Bool) : Prop :=
  IsTimeEfficient U ∧ Simulates U code

end NKtLB
