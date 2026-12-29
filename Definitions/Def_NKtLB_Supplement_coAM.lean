import Mathlib
import Definitions.Def_NKtLB_Supplement_AM

namespace NKtLB.Supplement

/-- **`coAM`** (used in Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 9 item 3, p.13): the complements of the languages in `AM`. -/
def coAM : Set (Set (List Bool)) := {L | Lᶜ ∈ AM}

end NKtLB.Supplement
