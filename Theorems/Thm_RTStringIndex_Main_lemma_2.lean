import Mathlib
import Definitions.Def_RTStringIndex_Main_PST

set_option autoImplicit false

namespace RTStringIndex.Main

/-- **Lemma 2.** Kucherov, Nekrich, STOC 2027 submission #1543 (October 2026), p.9. "Let
s_i = a_{d−i+1} ⋯ a_d, S_i = s_i S_init, and h′_i = wlink(h_i, s_i). Let ν_a be the lowest ancestor
location of tail(h′_i) that matches a prefix of S_i, and let ν_l be the lowest location in the big
subtree that matches a prefix of S_i. Either (i) ν_l is an ancestor of tail(h′_i) and ν_l = ν_a or
(ii) ν_a is a node and ν_l is a location on a centroid path h′_p such that parent(head(h′_p)) = ν_a,
and h′_p is a leaf of the centroid-path tree."

**Formalization Note.** The block is `A = a_1 ⋯ a_d`, the main text `X = S_init`, and
`1 ≤ i ≤ d`. The PST is the suffix tree of `S_{i−1}` (before `S_i` is inserted), in any
admissible state. `h_0` is the path of the lowest big ancestor of the leaf `l_0` of `S_init`, and
`h_i` is the lowest ancestor-or-self of `h_0` with `wlink(h_i, s_i) ≠ NULL` (the form used in the
proof, p.10). `ν_a` is the longest common prefix of `tail(h′_i)` and `S_i$`. -/
theorem lemma_2 (A X : List ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hid : i ≤ A.length) (τ : ℝ)
    (Big : Set (List Chr)) (D : Finset CPath) (lev : CPath → ℕ)
    (hadm : Admissible (sufSet (Sk A X (i - 1))) τ Big D lev)
    (h₀ : CPath) (hh₀ : IsPathOf Big D (term X) h₀)
    (hi : CPath) (hhi : PathAnc D hi h₀)
    (hlow : ∀ g, PathAnc D g h₀ → PathAnc D hi g → g ≠ hi →
      wlinkNull (sufSet (Sk A X (i - 1))) D g (sk A i))
    (hi' : CPath) (hlink : IsWLinkTarget (sufSet (Sk A X (i - 1))) D hi (sk A i) hi')
    (νa νl : List Chr) (hνa : νa = lcpStr hi'.2 (term (Sk A X i)))
    (hνl : IsLowestBigMatch D (term (Sk A X i)) νl) :
    (νl <+: hi'.2 ∧ νl = νa) ∨
      (IsNode (sufSet (Sk A X (i - 1))) νa ∧
        ∃ hp ∈ D, InPath hp νl ∧ hp.1 = some νa ∧ IsLeafPath D hp) := by sorry

end RTStringIndex.Main

