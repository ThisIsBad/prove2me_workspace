import Mathlib
import Definitions.Def_RTStringIndex_Main_PST

set_option autoImplicit false

namespace RTStringIndex.Main

/-- **Lemma 10.** Kucherov, Nekrich, STOC 2027 submission #1543 (October 2026), p.25 (cited on
p.11). "The insertion of a suffix S_i described in Section 5, before any rebuilding work is
performed, does not change wlink(g, s) for any centroid path g and any string s."

**Formalization Note.** `A = a_1 ⋯ a_d`, `X = S_init`, `1 ≤ i ≤ d`. Before the insertion the PST
is the suffix tree of `S_{i−1}`, in any admissible state with paths `D`; the insertion of §5
(p.11) creates the leaf of `S_i` and possibly a node `u_b` on an edge `(u, v)`, which joins the
path of `v` when `v` is big. In the `(top, tail)` encoding of paths this is the suffix tree of
`S_i` with the same family `D`: `u_b` lies in the interval of `v`'s path exactly when `v` is big,
and the new leaf lies on no path. No rebuilding is performed. For every path `g` and every string
`s`, the w-link target and its being `NULL` are the same before and after. -/
theorem lemma_10 (A X : List ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hid : i ≤ A.length) (τ : ℝ)
    (Big : Set (List Chr)) (D : Finset CPath) (lev : CPath → ℕ)
    (hadm : Admissible (sufSet (Sk A X (i - 1))) τ Big D lev) :
    ∀ g ∈ D, ∀ s : List Chr,
      (∀ h', IsWLinkTarget (sufSet (Sk A X (i - 1))) D g s h' ↔
        IsWLinkTarget (sufSet (Sk A X i)) D g s h') ∧
      (wlinkNull (sufSet (Sk A X (i - 1))) D g s ↔ wlinkNull (sufSet (Sk A X i)) D g s) := by sorry

end RTStringIndex.Main

