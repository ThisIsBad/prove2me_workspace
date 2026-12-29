import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words
import Definitions.Def_ResetThreshold748_MergeGraph
import Definitions.Def_ResetThreshold748_Plateau
import Definitions.Def_ResetThreshold748_KernelBlocks
open SyncPrefix.Huffman

namespace ResetThreshold748

/-- **Lemma 3.2** (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*,
hexagon:2611.00506v1, Lemma 3.2, p. 5, PDF p. 5). Exact transport. For a plateau word `v` of Lemma 3.1 and every `t ≥ 0`, with `d = D(h)` and `B = ℓ + h`:
`max deg(Γ_t) ≤ K_t` (3.3); `K_t ≤ deg_{Γ_{t+B}}(A) + a₀` for every kernel block (3.4); and
`deg_{E_t}(q) ≤ d + deg_{E_{t+h}}(p)` for all states `p, q` (3.5).

**Formalization Note.** Kernel blocks are indexed by the states of `Q · v`. The variable `b` is the block called `A` on the
page, since `A` is the automaton here. -/
theorem lemma_3_2 {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ)
    (hconn : StronglyConnected A) (hsync : IsSynchronizing A)
    (J j : ℕ) (hJ : 1 ≤ J) (v : List α) (hv : IsPlateauWord A J j v)
    (h B : ℕ) (hh : h = Nat.card σ - 1) (hB : B = plateauLength (Nat.card σ) j + h) (t : ℕ) :
    maxDegree (blockGraph A v t) ≤ maxBlockCount A v t ∧
    (∀ b : image A Set.univ v,
      maxBlockCount A v t ≤ degree (blockGraph A v (t + B)) b + plateauDefect A j) ∧
    (∀ p q : σ,
      degree (mergeGraph A t) q ≤ maxCorank A h + degree (mergeGraph A (t + h)) p) := by sorry

end ResetThreshold748

