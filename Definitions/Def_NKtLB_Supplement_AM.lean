import Mathlib
import Definitions.Def_NKtLB_Supplement_AMTIME

namespace NKtLB.Supplement

/-- **`AM`** (used in Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 9 item 3, p.13): `⋃_k AMTIME[n^k]`. -/
def AM : Set (Set (List Bool)) := {L | ∃ k : ℕ, L ∈ AMTIME (fun n => n ^ k)}

end NKtLB.Supplement
