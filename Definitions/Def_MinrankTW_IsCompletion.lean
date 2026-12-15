import Mathlib

namespace MinrankTW

/-- A **completion** of the independent entry constraints `S = (S_ij)` (Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), §1.2, p.5):
a matrix `M ∈ F^{m×n}` with `M_ij ∈ S_ij` for every `i, j`.

**Formalization Note** The allowed sets are `Finset`s of the finite field. The paper's standing
requirement that every `S_ij` is nonempty is not part of this predicate; the theorems that need
it carry it as a hypothesis. -/
def IsCompletion {F : Type*} {m n : ℕ} (S : Fin m → Fin n → Finset F)
    (M : Matrix (Fin m) (Fin n) F) : Prop :=
  ∀ i j, M i j ∈ S i j

end MinrankTW
