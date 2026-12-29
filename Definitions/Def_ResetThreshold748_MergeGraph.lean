import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
open SyncPrefix.Huffman

namespace ResetThreshold748

/-! The merge graphs `E_t` and their degrees (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*, hexagon:2611.00506v1, Section 2, p. 3). -/

variable {σ α : Type}

/-- The merge graph `E_t` (p. 3): the simple graph on the states in which distinct `p, q` are adjacent when
some word of length at most `t` sends them to the same state. -/
def mergeGraph (A : σ → α → σ) (t : ℕ) : SimpleGraph σ where
  Adj p q := p ≠ q ∧ ∃ w : List α, w.length ≤ t ∧ run A p w = run A q w
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hw => ⟨hw.1, hw.2.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The degree of a vertex: the cardinality of its (open) neighbourhood. -/
noncomputable def degree {V : Type} (G : SimpleGraph V) (x : V) : ℕ := (G.neighborSet x).ncard

/-- The minimum degree, `δ_t = min_q deg_{E_t}(q)` for `G = E_t` (p. 3).

**Formalization Note.** An infimum of natural numbers; it is a minimum on every nonempty vertex type. -/
noncomputable def minDegree {V : Type} (G : SimpleGraph V) : ℕ := ⨅ x, degree G x

/-- The maximum degree, `Δ_t = max_q deg_{E_t}(q)` for `G = E_t` (p. 3).

**Formalization Note.** A supremum of natural numbers; it is a maximum on every nonempty finite vertex
type. -/
noncomputable def maxDegree {V : Type} (G : SimpleGraph V) : ℕ := ⨆ x, degree G x

end ResetThreshold748
