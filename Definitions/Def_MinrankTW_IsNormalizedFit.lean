import Mathlib
import Definitions.Def_MinrankTW_Fits

namespace MinrankTW

/-- A **normalized** fitting matrix (Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), §1, p.2, and §1.2, p.4): `M` fits `G` and all
its diagonal entries equal one. -/
def IsNormalizedFit {F : Type*} [Field F] {n : ℕ} (G : SimpleGraph (Fin n))
    (M : Matrix (Fin n) (Fin n) F) : Prop :=
  Fits G M ∧ ∀ i, M i i = 1

end MinrankTW
