import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words
import Definitions.Def_ResetThreshold748_MergeGraph
open SyncPrefix.Huffman

namespace ResetThreshold748

/-! Kernel blocks of a word `v`, the graph `Γ_t` on them, and the counts `K_t(q)` and `K_t`
(Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*, hexagon:2611.00506v1, Section 3, p. 5).

**Formalization Note.** As in the paper, the blocks are labelled by the states of `Q · v`: the vertex type of
`Γ_t` is `image A Set.univ v`, which has `rk(v)` elements, and every block is nonempty. -/

variable {σ α : Type}

/-- The kernel block of `v` with label `y`: all states sent to `y` by `v` (p. 5). -/
def kernelBlock (A : σ → α → σ) (v : List α) (y : σ) : Set σ := {q | run A q v = y}

/-- The graph `Γ_t` on the kernel blocks of `v` (p. 5): two distinct blocks are joined when all cross pairs
are edges of `E_t`. -/
def blockGraph (A : σ → α → σ) (v : List α) (t : ℕ) : SimpleGraph (image A Set.univ v) where
  Adj a b := a ≠ b ∧
    ∀ p ∈ kernelBlock A v a, ∀ q ∈ kernelBlock A v b, (mergeGraph A t).Adj p q
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun p hp q hq => (h.2 q hq p hp).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `K_t(q)`: the number of kernel blocks of `v` wholly contained in the open neighbourhood of `q` in `E_t`
(p. 5). -/
noncomputable def blockCount (A : σ → α → σ) (v : List α) (t : ℕ) (q : σ) : ℕ :=
  {b : image A Set.univ v | kernelBlock A v b ⊆ (mergeGraph A t).neighborSet q}.ncard

/-- `K_t = max_{q ∈ Q} K_t(q)` (p. 5). On a nonempty finite state set the supremum is a maximum. -/
noncomputable def maxBlockCount (A : σ → α → σ) (v : List α) (t : ℕ) : ℕ := ⨆ q, blockCount A v t q

end ResetThreshold748
