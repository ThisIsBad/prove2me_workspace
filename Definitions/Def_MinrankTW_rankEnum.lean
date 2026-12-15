import Mathlib
import Definitions.Def_MinrankTW_IsCompletion

namespace MinrankTW

open Polynomial

/-- The **rank enumerator** of the entry constraints `S` (Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), §1.2, p.5, Eq. (1)):
`Z(z) = ∑_{M : M_ij ∈ S_ij} z^{rank M}`.

**Formalization Note** A polynomial with natural-number coefficients; the sum ranges over the
finite set of completions of `S` in `F^{m×n}` (decidability of the completion predicate is
classical). -/
noncomputable def rankEnum {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ}
    (S : Fin m → Fin n → Finset F) : ℕ[X] := by
  classical
  exact ∑ M ∈ (Finset.univ : Finset (Matrix (Fin m) (Fin n) F)).filter (IsCompletion S),
    X ^ M.rank

end MinrankTW
