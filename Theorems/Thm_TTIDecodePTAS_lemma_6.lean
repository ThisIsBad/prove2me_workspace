import Mathlib
import Definitions.Def_TTIDecodePTAS_Dissection

namespace TTIDecodePTAS

open Finset

open Classical in
/-- **Lemma 6** (p. 11). There is a constant `A` such that for every `s₀ ≥ 3`, every dissection of
`L = s₀ 2^{i₀}` with every shift, and every level-`i` line segment `T` (buffers of width two):
1. if `T′ ≠ T` is a segment of level at least `i`, then `(B_{T′} ∖ T′) ∩ T = ∅`;
2. `|(⋃_{T′ : level(T′) < i} (B_{T′} ∖ T′)) ∩ T| ≤ A` (counted in vertices). -/
theorem lemma_6 : ∃ A : ℕ, ∀ (s0 i0 L : ℕ) [NeZero L], L = s0 * 2 ^ i0 → 3 ≤ s0 →
    ∀ D : Shift, D.Valid s0 i0 → ∀ T : Seg, T.Valid i0 →
      (∀ T' : Seg, T'.Valid i0 → T' ≠ T → T.lev ≤ T'.lev →
        Disjoint (buffer (L := L) 2 s0 i0 D T' \ segVerts (L := L) s0 i0 D T') (segVerts (L := L) s0 i0 D T)) ∧
      ((segVerts (L := L) s0 i0 D T).filter (fun v => ∃ T' : Seg, T'.Valid i0 ∧ T'.lev < T.lev ∧
          v ∈ buffer (L := L) 2 s0 i0 D T' \ segVerts (L := L) s0 i0 D T')).card ≤ A := by sorry

end TTIDecodePTAS

