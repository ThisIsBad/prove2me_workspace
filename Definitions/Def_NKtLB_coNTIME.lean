import Mathlib
import Definitions.Def_NKtLB_NTIME

namespace NKtLB

/-- **`coNTIME[T(n)]`**: the complements of the languages in `NTIME[T(n)]` (used in Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026),
Theorem 8, p.12). -/
def coNTIME (T : ℕ → ℕ) : Set (Set (List Bool)) := {L | Lᶜ ∈ NTIME T}

end NKtLB
