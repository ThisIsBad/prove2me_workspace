import Mathlib
import Definitions.Def_MinrankTW_LinRel
import Definitions.Def_MinrankTW_relJoin
import Definitions.Def_MinrankTW_relOfBlocks

namespace MinrankTW

open Matrix

/-- **Lemma 1** (Rank of a completed matrix), Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), p.10, Eqs. (11)–(12). Order the rows as
`(I₁ | B | I₂)` and the columns likewise and write
`M = [[A₁, U₁, 0], [V₁, W₁ + W₂, V₂], [0, U₂, A₂]]`, with rectangular blocks; the boundary has
`a` columns and `c` rows. With `R_i = {(x, y) : ∃ x_i, A_i x_i + U_i x = 0, y = V_i x_i + W_i x}`,
`R = R₁ ⊞ R₂` and `K(R) = {x : (x, 0) ∈ R}`,
`rank M = rank A₁ + rank A₂ + a + dim R(0) − dim K(R)`.

**Formalization Note** Interior rows/columns of side `i` are the types `ιᵢ`/`κᵢ`, boundary
columns `β` (`a = |β|`) and boundary rows `ρ` (`c = |ρ|`). `M` is assembled with
`fromBlocks`, `fromRows`, `fromCols` on rows `ι₁ ⊕ (ρ ⊕ ι₂)` and columns `κ₁ ⊕ (β ⊕ κ₂)`.
The identity is stated in `ℤ`. -/
theorem lemma_1 {F : Type} [Field F] [Fintype F] {ι₁ κ₁ ι₂ κ₂ β ρ : Type} [Fintype ι₁] [Fintype κ₁]
    [Fintype ι₂] [Fintype κ₂] [Fintype β] [Fintype ρ]
    (A₁ : Matrix ι₁ κ₁ F) (U₁ : Matrix ι₁ β F) (V₁ : Matrix ρ κ₁ F) (W₁ W₂ : Matrix ρ β F)
    (V₂ : Matrix ρ κ₂ F) (U₂ : Matrix ι₂ β F) (A₂ : Matrix ι₂ κ₂ F) :
    ((fromBlocks A₁ (fromCols U₁ 0) (fromRows V₁ 0) (fromBlocks (W₁ + W₂) V₂ U₂ A₂)).rank : ℤ) =
      (A₁.rank : ℤ) + A₂.rank + Fintype.card β +
        Module.finrank F (relZero (relJoin (relOfBlocks A₁ U₁ V₁ W₁) (relOfBlocks A₂ U₂ V₂ W₂))) -
        Module.finrank F (relKer (relJoin (relOfBlocks A₁ U₁ V₁ W₁) (relOfBlocks A₂ U₂ V₂ W₂))) := by sorry

end MinrankTW

