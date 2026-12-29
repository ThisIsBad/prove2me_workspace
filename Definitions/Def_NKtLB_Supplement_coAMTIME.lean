import Mathlib
import Definitions.Def_NKtLB_Supplement_AMTIME

namespace NKtLB.Supplement

/-- **`coAMTIME[T(n)]`**: the complements of the languages in `AMTIME[T(n)]` (used in Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026),
Theorem 9, pp.12–13). -/
def coAMTIME (T : ℕ → ℕ) : Set (Set (List Bool)) := {L | Lᶜ ∈ AMTIME T}

end NKtLB.Supplement
