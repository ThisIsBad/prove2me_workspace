import Mathlib
import Definitions.Def_NondualOpt_sfat

set_option autoImplicit false

namespace DynHaussler

/-- The **rank** of a class `V ⊆ [0,1]^X` at scale `η`: its sequential fat-shattering dimension
`sfat_η(V)` (Definition 3), with the paper's convention `sfat_η(∅) = −1`.
Shao–Tao, *A Sharp Dynamic Haussler Lemma*, arXiv:2610.29898 (held version, sha256 b9ad736f…),
Definition 3, p.13 (PDF p.15): "A nonempty class has dimension at least zero; we set
`sfat_η(∅) = −1`"; "The rank of a class `V` means `sfat_η(V)`", Section 4.1, p.18 (PDF p.20).

**Formalization Note** The published `NondualOpt.sfat` gives the empty class the value `0`. This
wrapper restores the paper's `−1`: it is `⊥` on the empty class and `sfat_η(V)` (in `ℕ∞`, with
`⊤` for unbounded depths) on a nonempty class. So `⊥` plays the role of `−1`, and "rank at most
`r − 1`" for an integer `r ≥ 0` reads `rank η V < r`. -/
noncomputable def rank {X : Type*} (η : ℝ) (V : Set (X → ℝ)) : WithBot ℕ∞ :=
  open Classical in
  if V.Nonempty then ((NondualOpt.sfat V η : ℕ∞) : WithBot ℕ∞) else ⊥

theorem rank_empty {X : Type*} (η : ℝ) : rank η (∅ : Set (X → ℝ)) = ⊥ := by
  simp [rank]

theorem rank_of_nonempty {X : Type*} (η : ℝ) {V : Set (X → ℝ)} (hV : V.Nonempty) :
    rank η V = ((NondualOpt.sfat V η : ℕ∞) : WithBot ℕ∞) := by
  simp [rank, hV]

end DynHaussler
