import Mathlib
import Definitions.Def_MinrankTW_IsNormalizedFit

namespace MinrankTW

/-- The number of **normalized** fitting matrices of `G` of rank `j` over the finite field
`F` (Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), Theorem 1, p.3: "the number of normalized fitting matrices of every rank"; it is
the coefficient of `z^j` in `Z_G(z)`, §1.2, p.5).

**Formalization Note** The cardinality of the (finite) subtype of `F^{n×n}` of matrices that
fit `G`, have unit diagonal and have rank `j`. Fitting matrices with arbitrary nonzero diagonal
are `(q − 1)^n` times as many (p.5); they are not what is counted here. -/
noncomputable def fitCount (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (G : SimpleGraph (Fin n)) (j : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin n) (Fin n) F // IsNormalizedFit G M ∧ M.rank = j}

end MinrankTW
