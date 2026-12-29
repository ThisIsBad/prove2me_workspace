import Mathlib

namespace NKtLB

/-- **`{0,1}^n` in lexicographic order** (the order of the loops of Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Algorithm 1, p.75:
"for `s′ ∈ {0,1}^n` by lexicographical order"), with `0 < 1`. -/
def allStrs : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allStrs n).map (List.cons false) ++ (allStrs n).map (List.cons true)

end NKtLB
