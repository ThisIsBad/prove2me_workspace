import Mathlib
import Definitions.Def_NKtLB_NTIME

namespace NKtLB.Supplement

/-- **`NP`** (used in Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 4, p.9, as the oracle class of `BPP^{NP}`, `EXP^{∥NP}`, …):
`⋃_k NTIME[n^k]`, with the base `NTIME`. -/
def NP : Set (Set (List Bool)) := {L | ∃ k : ℕ, L ∈ NTIME (fun n => n ^ k)}

end NKtLB.Supplement
