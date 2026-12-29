import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_ClosedComponent
open SyncPrefix.Huffman

namespace ResetThreshold748

/-- **Lemma 8.2** (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*,
hexagon:2611.00506v1, Lemma 8.2, p. 11, PDF p. 11). Entry into a closed core. A complete synchronizing automaton has a unique closed strongly connected component `K`.
If `|K| = s`, some word of length at most `(n − s)²` sends all states into `K`. The restricted automaton on `K` is
complete and synchronizing over the same alphabet.

**Formalization Note.** The restricted automaton `restrict A K _` has the same alphabet `α` and a total transition function, so
completeness holds by construction. -/
theorem lemma_8_2 {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ) (hsync : IsSynchronizing A) :
    ∃ (K : Set σ) (hK : IsClosedComponent A K),
      (∀ K' : Set σ, IsClosedComponent A K' → K' = K) ∧
      (∃ w : List α, w.length ≤ (Nat.card σ - K.ncard) ^ 2 ∧ ∀ q, run A q w ∈ K) ∧
      IsSynchronizing (restrict A K hK.closed) := by sorry

end ResetThreshold748

