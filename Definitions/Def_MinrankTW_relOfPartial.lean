import Mathlib

namespace MinrankTW

open Matrix

/-- The linear relation of a partial matrix at a bag (Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), §3.2, p.10, Eq. (13)): for a
partial matrix `M_t` whose interior consists of the row set `I_r` and the column set `I_c`
and whose bag consists of the row set `B_r` and the column set `B_c`,
`R(M_t) = {(x, y) : ∃ u, M_t[V_t, V_t] (u; x) = (0; y)}`, where `u` has one coordinate per
interior column, `x` one per bag column and `y` one per bag row.

**Formalization Note** Ambient coordinates: `x` and `u` are vectors in `F^n` (all columns)
and `y` a vector in `F^m` (all rows); `x` is supported on the bag columns, `u` on the
interior columns and `y` on the bag rows, so this is (13) with the bag coordinates embedded in
`F^n`, `F^m`. The equation `M_t[V_t, V_t] (u; x) = (0; y)` reads: the entries of
`M_t (u + x)` vanish on the interior rows and equal `y` on the bag rows. It is (13) when the
interior and the bag are disjoint (rows and columns), as in a tree decomposition; the theorems
using it assume this. -/
def relOfPartial {F : Type*} [Field F] {m n : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (Ir Br : Finset (Fin m)) (Ic Bc : Finset (Fin n)) :
    Submodule F ((Fin n → F) × (Fin m → F)) where
  carrier := {p | (∀ j ∉ Bc, p.1 j = 0) ∧ (∀ i ∉ Br, p.2 i = 0) ∧
    ∃ u : Fin n → F, (∀ j ∉ Ic, u j = 0) ∧ (∀ i ∈ Ir, (M *ᵥ (u + p.1)) i = 0) ∧
      ∀ i ∈ Br, (M *ᵥ (u + p.1)) i = p.2 i}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, 0, fun _ _ => rfl, by simp, by simp⟩
  add_mem' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, hy, u, hu, h0, h1⟩ ⟨hx', hy', u', hu', h0', h1'⟩
    dsimp only at hx hy h0 h1 hx' hy' h0' h1'
    have e : u + u' + (x + x') = (u + x) + (u' + x') := by abel
    refine ⟨fun j hj => ?_, fun i hi => ?_, u + u', fun j hj => ?_, fun i hi => ?_,
      fun i hi => ?_⟩
    · simp [hx j hj, hx' j hj]
    · simp [hy i hi, hy' i hi]
    · simp [hu j hj, hu' j hj]
    · rw [Prod.fst_add, e, mulVec_add, Pi.add_apply, h0 i hi, h0' i hi, add_zero]
    · rw [Prod.fst_add, Prod.snd_add, e, mulVec_add, Pi.add_apply, h1 i hi, h1' i hi,
        Pi.add_apply]
  smul_mem' := by
    rintro r ⟨x, y⟩ ⟨hx, hy, u, hu, h0, h1⟩
    dsimp only at hx hy h0 h1
    refine ⟨fun j hj => ?_, fun i hi => ?_, r • u, fun j hj => ?_, fun i hi => ?_,
      fun i hi => ?_⟩
    · simp [hx j hj]
    · simp [hy i hi]
    · simp [hu j hj]
    · rw [Prod.smul_fst, ← smul_add, mulVec_smul, Pi.smul_apply, h0 i hi, smul_zero]
    · rw [Prod.smul_fst, Prod.smul_snd, ← smul_add, mulVec_smul, Pi.smul_apply, h1 i hi,
        Pi.smul_apply]

end MinrankTW
