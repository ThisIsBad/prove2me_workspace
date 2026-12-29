import Mathlib

namespace NKtLB

/-- **Bit doubling** `b₁b₂… ↦ b₁b₁b₂b₂…`, the self-delimiting device of the program format
`s_α 01 ⟨M⟩ α` (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), §3.2, p.21: "`s_α` is the binary representation of the integer specifying
the length of `α`, with each bit duplicated"). -/
def dbl (l : List Bool) : List Bool := l.flatMap (fun b => [b, b])

end NKtLB
