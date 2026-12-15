import Mathlib
import Definitions.Def_MinrankTW_rankEnum
import Definitions.Def_MinrankTW_relOfPartial
import Definitions.Def_MinrankTW_interiorRank
import Definitions.Def_MinrankTW_NiceTree
import Definitions.Def_MinrankTW_dpTable

namespace MinrankTW

open Polynomial

open Classical in
/-- **Eq. (14) and the root identity**, Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), §3.3, pp.11–12. For entry constraints `S` and
a well-formed nice decomposition, the tables of the recursion satisfy, at every node `t`,
`F_t(R, z) = ∑_{M_t : R(M_t) = R} z^{rank M_t[I_t, I_t]}` (14), the sum ranging over the
assignments of the entries introduced in the subtree, each `(M_t)_ij ∈ S_ij` (all other entries
zero). At an empty root at which every support entry has been introduced (every `S_ij`
nonempty), `F_root({0}, z) = Z(z)`.

**Formalization Note** An assignment of the introduced entries is a matrix that lies in `S_ij`
at the introduced positions and is `0` elsewhere. `R(M_t)` is `relOfPartial` with interior the
forgotten rows/columns and bag the current bag; `{0}` is `⊥`. "Every support entry introduced"
is: the introduced positions are exactly the `(i, j)` with a nonzero element in `S_ij`. -/
theorem eq_14 {F : Type} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ}
    (S : Fin m → Fin n → Finset F) :
    (∀ t : NiceTree m n, t.WF → ∀ R : Submodule F ((Fin n → F) × (Fin m → F)),
      dpTable S t R =
        ∑ M ∈ (Finset.univ : Finset (Matrix (Fin m) (Fin n) F)).filter (fun M =>
            (∀ i j, ((i, j) ∈ t.assigned → M i j ∈ S i j) ∧ ((i, j) ∉ t.assigned → M i j = 0)) ∧
            relOfPartial M t.forgottenRows t.bagRows t.forgottenCols t.bagCols = R),
          X ^ interiorRank M t.forgottenRows t.forgottenCols) ∧
    (∀ t : NiceTree m n, (∀ i j, (S i j).Nonempty) → t.WF → t.bagRows = ∅ → t.bagCols = ∅ →
      (∀ i j, (i, j) ∈ t.assigned ↔ ∃ a ∈ S i j, a ≠ 0) →
      dpTable S t ⊥ = rankEnum S) := by sorry

end MinrankTW

