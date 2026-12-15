import Mathlib
import Definitions.Def_MinrankTW_relJoin
import Definitions.Def_MinrankTW_relOfPartial
import Definitions.Def_MinrankTW_interiorRank

namespace MinrankTW

/-- **Section 3.2, the join step**, Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), p.11. Let `M_u`, `M_v` be the partial matrices of
the two children of a join, with the same bag `(B_r, B_c)` and interiors `(I_{u,r}, I_{u,c})`,
`(I_{v,r}, I_{v,c})`: the children's forgotten vertices are disjoint, disjoint from the bag, and no
support edge connects them (`M_u` vanishes on the rows and columns of `I_v`, and `M_v` on those of
`I_u`); every entry is introduced in exactly one child (`M_u`, `M_v` vanish off the disjoint
introduced-entry sets `Ω_u`, `Ω_v`). Then for `M_t = M_u + M_v` with interior `I_u ∪ I_v`:
`M_t` determines each child matrix by restriction to its introduced positions, the new linear
relation is `R(M_u) ⊞ R(M_v)` (Eq. (7)), and the interior ranks add. -/
theorem join_step {F : Type} [Field F] [Fintype F] {m n : ℕ} (Mu Mv : Matrix (Fin m) (Fin n) F)
    (Iur Ivr Br : Finset (Fin m)) (Iuc Ivc Bc : Finset (Fin n))
    (hr : Disjoint Iur Ivr) (hc : Disjoint Iuc Ivc)
    (hrB : Disjoint (Iur ∪ Ivr) Br) (hcB : Disjoint (Iuc ∪ Ivc) Bc)
    (hu : ∀ i j, (i ∈ Ivr ∨ j ∈ Ivc) → Mu i j = 0)
    (hv : ∀ i j, (i ∈ Iur ∨ j ∈ Iuc) → Mv i j = 0)
    (Ωu Ωv : Finset (Fin m × Fin n)) (hΩ : Disjoint Ωu Ωv)
    (hΩu : ∀ i j, (i, j) ∉ Ωu → Mu i j = 0) (hΩv : ∀ i j, (i, j) ∉ Ωv → Mv i j = 0) :
    (∀ i j, Mu i j = (if (i, j) ∈ Ωu then (Mu + Mv) i j else 0) ∧
      Mv i j = (if (i, j) ∈ Ωv then (Mu + Mv) i j else 0)) ∧
    relOfPartial (Mu + Mv) (Iur ∪ Ivr) Br (Iuc ∪ Ivc) Bc =
      relJoin (relOfPartial Mu Iur Br Iuc Bc) (relOfPartial Mv Ivr Br Ivc Bc) ∧
    interiorRank (Mu + Mv) (Iur ∪ Ivr) (Iuc ∪ Ivc) =
      interiorRank Mu Iur Iuc + interiorRank Mv Ivr Ivc := by sorry

end MinrankTW

