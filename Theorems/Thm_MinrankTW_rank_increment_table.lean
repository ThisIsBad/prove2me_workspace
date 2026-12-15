import Mathlib
import Definitions.Def_MinrankTW_LinRel
import Definitions.Def_MinrankTW_relOfPartial
import Definitions.Def_MinrankTW_interiorRank

namespace MinrankTW

open Matrix

/-- **Section 3.2, the rank-increment table**, Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), p.11. For a partial matrix `M` with
interior `(I_r, I_c)` and bag `(B_r, B_c)` (disjoint), interior block `A = M[I_r, I_c]` and
`R = R(M)`:
1. assigning an entry of the bag leaves the interior block unchanged, so `δ = 0` (introductions
   do not change `M` or the interior at all);
2. forgetting bag row `i`: `rank [A; V[i, :]] − rank A = dim R(0) − dim R′(0)`, where `R′` is the
   relation after the operation;
3. forgetting bag column `j`: `rank [A U[:, j]] − rank A = 1 + dim dom R′ − dim dom R`;
and both increments belong to `{0, 1}`.

**Formalization Note** `rank [A; V[i, :]]` is the interior rank with `i` added to the interior
rows, `rank [A U[:, j]]` the interior rank with `j` added to the interior columns; `R′` is
`relOfPartial` for the new interior and bag. The differences are stated in `ℤ`, and
membership in `{0, 1}` as "equal or one more". -/
theorem rank_increment_table {F : Type} [Field F] [Fintype F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (Ir Br : Finset (Fin m)) (Ic Bc : Finset (Fin n))
    (hr : Disjoint Ir Br) (hc : Disjoint Ic Bc) :
    (∀ (i : Fin m) (j : Fin n) (α : F), i ∈ Br → j ∈ Bc →
      interiorRank (M + Matrix.single i j α) Ir Ic = interiorRank M Ir Ic) ∧
    (∀ i : Fin m, i ∈ Br →
      ((interiorRank M (insert i Ir) Ic : ℤ) - interiorRank M Ir Ic =
        (Module.finrank F (relZero (relOfPartial M Ir Br Ic Bc)) : ℤ) -
          Module.finrank F (relZero (relOfPartial M (insert i Ir) (Br.erase i) Ic Bc))) ∧
      (interiorRank M (insert i Ir) Ic = interiorRank M Ir Ic ∨
        interiorRank M (insert i Ir) Ic = interiorRank M Ir Ic + 1)) ∧
    (∀ j : Fin n, j ∈ Bc →
      ((interiorRank M Ir (insert j Ic) : ℤ) - interiorRank M Ir Ic =
        1 + (Module.finrank F (relDom (relOfPartial M Ir Br (insert j Ic) (Bc.erase j))) : ℤ) -
          Module.finrank F (relDom (relOfPartial M Ir Br Ic Bc))) ∧
      (interiorRank M Ir (insert j Ic) = interiorRank M Ir Ic ∨
        interiorRank M Ir (insert j Ic) = interiorRank M Ir Ic + 1)) := by sorry

end MinrankTW

