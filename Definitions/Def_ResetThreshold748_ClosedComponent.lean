import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
open SyncPrefix.Huffman

namespace ResetThreshold748

/-! Closed strongly connected components and restricted automata (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*, hexagon:2611.00506v1, Lemma 8.2,
p. 11). -/

variable {σ α : Type}

/-- `K` is a closed strongly connected component: a nonempty set of states, closed under every letter, whose
states are mutually reachable (p. 11).

**Formalization Note.** A set with these properties is automatically a full strongly connected component,
because no word leaves it. -/
structure IsClosedComponent (A : σ → α → σ) (K : Set σ) : Prop where
  /-- `K` is nonempty. -/
  nonempty : K.Nonempty
  /-- No letter leaves `K`. -/
  closed : ∀ q ∈ K, ∀ a, A q a ∈ K
  /-- Any two states of `K` are joined by a word. -/
  connected : ∀ p ∈ K, ∀ q ∈ K, ∃ w : List α, run A p w = q

/-- The restriction of the automaton to a closed set `K`, over the same alphabet (p. 11). It is complete by
construction: its transition function is total. -/
def restrict (A : σ → α → σ) (K : Set σ) (hK : ∀ q ∈ K, ∀ a, A q a ∈ K) : K → α → K :=
  fun q a => ⟨A q a, hK q q.2 a⟩

end ResetThreshold748
