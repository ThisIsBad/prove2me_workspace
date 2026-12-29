import Mathlib
import Definitions.Def_NKtLB_Supplement_NPpoly

namespace NKtLB.Supplement

/-- **`coNP/poly`**: the complements of the languages in `NP/poly` (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorems 4, 5, 80, 82). -/
def coNPpoly : Set (Set (List Bool)) := {L | Lᶜ ∈ NPpoly}

end NKtLB.Supplement
