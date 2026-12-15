import Mathlib
import Definitions.Def_RTStringIndex_Main_PST

set_option autoImplicit false

namespace RTStringIndex.Main

/-- **Lemma 9.** Kucherov, Nekrich, STOC 2027 submission #1543 (October 2026), p.25. "We call a
big node an lb-node if none of its children is big. A w-link needs to be added or changed only when
a new lb-node is added to the big subtree or when a new centroid path is created."

**Formalization Note.** A path is the interval `(parent(head), tail]`. Adding big nodes without a
new lb-node and without a new centroid path leaves this family `D` unchanged: such a node is created
on an edge between big nodes and lies inside the interval of the path it joins (p.11). The
statement covers every such change: the PST passes from the suffix tree of `Y`, in any admissible
state, to the suffix tree of `B ++ Y` for any prepended letters `B`, with the same family `D`, and
then no w-link changes. The big set, the levels and `τ` after the change play no role, and the
state after the change need not be admissible. -/
theorem lemma_9 (Y B : List ℕ) (τ : ℝ) (Big : Set (List Chr)) (D : Finset CPath)
    (lev : CPath → ℕ) (hadm : Admissible (sufSet Y) τ Big D lev) :
    ∀ g ∈ D, ∀ s : List Chr,
      (∀ h', IsWLinkTarget (sufSet Y) D g s h' ↔ IsWLinkTarget (sufSet (B ++ Y)) D g s h') ∧
      (wlinkNull (sufSet Y) D g s ↔ wlinkNull (sufSet (B ++ Y)) D g s) := by sorry

end RTStringIndex.Main

