import Mathlib
import Definitions.Def_MinrankTW_relOfPartial

namespace MinrankTW

open Matrix

/-- **Section 3.2, the relation-update table**, Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), pp.10–11, with Eq. (13). Let `M` be a
partial matrix with interior rows `I_r`, interior columns `I_c`, bag rows `B_r` and bag columns
`B_c` (interior and bag disjoint), and `R = R(M)`. Then:
1. introducing a row `i` (in neither the bag nor the interior, with no entries) gives
   `{(x, (y, 0)) : (x, y) ∈ R}`;
2. introducing a column `j` (likewise) gives `{((x, v), y) : (x, y) ∈ R, v ∈ F}`;
3. assigning value `α` to entry `(i, j)` of the bag (`M′ = M + α E_ij`) gives
   `{(x, y + α x_j e_i) : (x, y) ∈ R}`;
4. forgetting bag row `i` (it moves to the interior) gives `{(x, y_{−i}) : (x, y) ∈ R, y_i = 0}`;
5. forgetting bag column `j` gives `{(x_{−j}, y) : (x, y) ∈ R}`.

**Formalization Note** Ambient coordinates (`relOfPartial`): appending a coordinate with value
`0` and deleting a coordinate are `Function.update · k 0`, appending a free coordinate is
`Function.update x j v`, `E_ij` is `Matrix.single i j` and `α x_j e_i` is
`Pi.single i (α * x j)`. Each clause is an equality of the underlying sets. -/
theorem relation_update_table {F : Type} [Field F] [Fintype F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (Ir Br : Finset (Fin m)) (Ic Bc : Finset (Fin n))
    (hr : Disjoint Ir Br) (hc : Disjoint Ic Bc) :
    (∀ i : Fin m, i ∉ Br → i ∉ Ir → (∀ j, M i j = 0) →
      (relOfPartial M Ir (insert i Br) Ic Bc : Set ((Fin n → F) × (Fin m → F))) =
        {p | ∃ x y, (x, y) ∈ relOfPartial M Ir Br Ic Bc ∧ p = (x, Function.update y i 0)}) ∧
    (∀ j : Fin n, j ∉ Bc → j ∉ Ic → (∀ i, M i j = 0) →
      (relOfPartial M Ir Br Ic (insert j Bc) : Set ((Fin n → F) × (Fin m → F))) =
        {p | ∃ x y, ∃ v : F, (x, y) ∈ relOfPartial M Ir Br Ic Bc ∧
          p = (Function.update x j v, y)}) ∧
    (∀ (i : Fin m) (j : Fin n) (α : F), i ∈ Br → j ∈ Bc →
      (relOfPartial (M + Matrix.single i j α) Ir Br Ic Bc : Set ((Fin n → F) × (Fin m → F))) =
        {p | ∃ x y, (x, y) ∈ relOfPartial M Ir Br Ic Bc ∧ p = (x, y + Pi.single i (α * x j))}) ∧
    (∀ i : Fin m, i ∈ Br →
      (relOfPartial M (insert i Ir) (Br.erase i) Ic Bc : Set ((Fin n → F) × (Fin m → F))) =
        {p | ∃ x y, (x, y) ∈ relOfPartial M Ir Br Ic Bc ∧ y i = 0 ∧
          p = (x, Function.update y i 0)}) ∧
    (∀ j : Fin n, j ∈ Bc →
      (relOfPartial M Ir Br (insert j Ic) (Bc.erase j) : Set ((Fin n → F) × (Fin m → F))) =
        {p | ∃ x y, (x, y) ∈ relOfPartial M Ir Br Ic Bc ∧ p = (Function.update x j 0, y)}) := by sorry

end MinrankTW

