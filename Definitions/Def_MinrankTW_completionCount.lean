import Mathlib
import Definitions.Def_MinrankTW_IsCompletion

namespace MinrankTW

/-- The number of completions of `S` of rank `j` (Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), §1.2, p.5: the coefficient of
`z^j` in the rank enumerator `Z(z)` "counts rank-`j` completions"). -/
noncomputable def completionCount {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ}
    (S : Fin m → Fin n → Finset F) (j : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin m) (Fin n) F // IsCompletion S M ∧ M.rank = j}

end MinrankTW
