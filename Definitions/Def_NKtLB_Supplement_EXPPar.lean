import Mathlib
import Definitions.Def_NKtLB_Supplement_AdaptRounds

namespace NKtLB.Supplement

/-- **`EXP^{∥O}`** (for `EXP^{∥NP}`, Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 4 (ii), p.9 and Theorem 80, p.51): languages decided
in deterministic time `2^{n^{O(1)}}` with non-adaptive access to `O`. There are `k`, `M` and `c` such
that, with `τ = c·2^{|x|^k} + c`, `M^O(x)` halts within `τ` steps with output `1` if `x ∈ L` and `0`
otherwise, and its first `τ` steps make one round of queries (`AdaptRounds … 1`). -/
def EXPPar (O : Set (List Bool)) : Set (Set (List Bool)) :=
  {L | ∃ (k : ℕ) (M : Machine) (c : ℕ), ∀ x : List Bool,
    AdaptRounds M O ⟨x, [], [], []⟩ (c * 2 ^ (x.length ^ k) + c) 1 ∧
    (x ∈ L → M.HaltsWith O ⟨x, [], [], []⟩ (c * 2 ^ (x.length ^ k) + c) [Sym.one]) ∧
    (x ∉ L → M.HaltsWith O ⟨x, [], [], []⟩ (c * 2 ^ (x.length ^ k) + c) [Sym.zero])}

end NKtLB.Supplement
