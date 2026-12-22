import Mathlib
import Definitions.Def_RTStringIndex_Main_Leaves

set_option autoImplicit false

namespace RTStringIndex.Main

/-- **Lemma 4.** Kucherov, Nekrich, STOC 2027 submission #1543 (October 2026), p.13. "Let
path(l) = h and let h_1 denote the child of h in the centroid-path tree, such that the string depth
of parent(head(h_1)) is maximized. Let l_1 denote an arbitrary leaf descendant of head(h_1). If h is
a leaf path, we set h_1 = h and l_1 = l. Let l_p and l_s be the predecessor and successor of l_1 in
L_H, and write h_p = path(l_p) and h_s = path(l_s). Then an optimal leaf l_max, i.e., a leaf
x ∈ R(v) maximizing strdepth(lca(x, l)), can be chosen such that
path(l_max) ∈ {h, h_p, h_s, LCA(h, h_p), LCA(h, h_s), g_R(v)}. Here, LCAs of paths are taken in the
centroid-path tree, and terms involving nonexistent neighbors are omitted."

**Formalization Note.** The PST is the suffix tree of any text `Y`, in any admissible state, with
any leaf list `L_L` (`pos`) and any representative list `L_H` of `R(v)`. `a·v` is the root of a
small subtree and `v = slink(a·v)`, so `R(v)` is the set of leaves below `v` marked `a`; `l` is a
leaf below `v` (as the query leaf of p.14); `g_R(v)` is the path of `v` (of its lowest big
ancestor-or-self). `h_1` is any child of `h` maximizing `strdepth(parent(head(h_1)))`. The string
depth of `lca(x, l)` for leaves is the length of their longest common prefix. -/
theorem lemma_4 (Y : List ℕ) (τ : ℝ) (Big : Set (List Chr)) (D : Finset CPath)
    (lev : CPath → ℕ) (hadm : Admissible (sufSet Y) τ Big D lev)
    (pos : List Chr → ℕ) (hpos : IsLeafList (sufSet Y) Big D pos)
    (a : ℕ) (v : List Chr) (hroot : IsSmallRoot (sufSet Y) Big ((a : Chr) :: v))
    (l : List Chr) (hl : l ∈ sufSet Y) (hlv : v <+: l)
    (gR : CPath) (hgR : IsPathOf Big D v gR)
    (LH : Finset (List Chr)) (hLH : IsRepList Big D (Rset (sufSet Y) a v) gR LH)
    (h : CPath) (hh : IsPathOf Big D l h)
    (h₁ : CPath) (l₁ : List Chr)
    (hchoice : (IsLeafPath D h ∧ h₁ = h ∧ l₁ = l) ∨
      (¬ IsLeafPath D h ∧ IsPathParent D h h₁ ∧
        (∀ c, IsPathParent D h c → topDepth c ≤ topDepth h₁) ∧
        l₁ ∈ sufSet Y ∧ ∀ hd, IsHead (sufSet Y) h₁ hd → hd <+: l₁)) :
    ∃ x ∈ Rset (sufSet Y) a v,
      (∀ y ∈ Rset (sufSet Y) a v, lcpLen y l ≤ lcpLen x l) ∧
      ∃ g, IsPathOf Big D x g ∧
        (g = h ∨ g = gR ∨
          (∃ lp hp, IsPredIn pos LH l₁ lp ∧ IsPathOf Big D lp hp ∧ (g = hp ∨ IsPathLCA D h hp g)) ∨
          (∃ ls hs, IsSuccIn pos LH l₁ ls ∧ IsPathOf Big D ls hs ∧ (g = hs ∨ IsPathLCA D h hs g))) := by sorry

end RTStringIndex.Main

