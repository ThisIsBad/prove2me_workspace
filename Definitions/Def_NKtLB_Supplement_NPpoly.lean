import Mathlib
import Definitions.Def_NKtLB_Machine

namespace NKtLB.Supplement

/-- **`NP/poly`** (used in Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorems 4, 5, 80, 82, pp.9–10, 51, 53; standard): languages decided
by a nondeterministic polynomial-time machine with polynomial advice. There are `M`, `k`, `c` and an
advice sequence `a` with `|a(n)| ≤ c·n^k + c` such that, with `τ = c·|x|^k + c`, `x ∈ L` iff some guess
`w ∈ {0,1}^τ` makes `M` (input `x`, advice `a(|x|)` on the auxiliary tape) halt within `τ` steps with
output `1`. -/
def NPpoly : Set (Set (List Bool)) :=
  {L | ∃ (M : Machine) (k c : ℕ) (a : ℕ → List Bool), (∀ n, (a n).length ≤ c * n ^ k + c) ∧
    ∀ x : List Bool, (x ∈ L ↔ ∃ w : List Bool, w.length = c * x.length ^ k + c ∧
      M.HaltsWith ∅ ⟨x, a x.length, w, []⟩ (c * x.length ^ k + c) [Sym.one])}

end NKtLB.Supplement
