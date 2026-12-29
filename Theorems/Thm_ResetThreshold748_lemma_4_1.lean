import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words
import Definitions.Def_ResetThreshold748_MergeGraph
import Definitions.Def_ResetThreshold748_Plateau
import Definitions.Def_ResetThreshold748_KernelBlocks
open SyncPrefix.Huffman

namespace ResetThreshold748

/-- **Lemma 4.1** (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*,
hexagon:2611.00506v1, Lemma 4.1, p. 5, PDF p. 5). A simultaneous time of small growth. For a plateau word `v` of Lemma 3.1, `M ≥ 1`, `B = ℓ + h`, `L = B + 3h` and
`τ = ⌊3n/M⌋`: if `T ≥ B + ML`, some integer `q` satisfies `B ≤ q ≤ T`, `T − q ≤ ML` (4.1),
`K_q ≤ deg_{Γ_q}(A) + a₀ + τ` for every block (4.2), and `Δ_q ≤ δ_q + d + τ` with `d = D(h)` (4.3).

**Formalization Note.** Here `T` and `q` are natural numbers (time horizons), not a set and a state. `T − q ≤ ML` is written
`T ≤ q + ML`. `d = D(h)` is the notation of Lemma 3.2. -/
theorem lemma_4_1 {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ)
    (hconn : StronglyConnected A) (hsync : IsSynchronizing A)
    (J j : ℕ) (hJ : 1 ≤ J) (v : List α) (hv : IsPlateauWord A J j v)
    (M : ℕ) (hM : 1 ≤ M) (h B L τ : ℕ) (hh : h = Nat.card σ - 1)
    (hB : B = plateauLength (Nat.card σ) j + h) (hL : L = B + 3 * h)
    (hτ : τ = 3 * Nat.card σ / M) (T : ℕ) (hT : B + M * L ≤ T) :
    ∃ q : ℕ, B ≤ q ∧ q ≤ T ∧ T ≤ q + M * L ∧
      (∀ b : image A Set.univ v,
        maxBlockCount A v q ≤ degree (blockGraph A v q) b + plateauDefect A j + τ) ∧
      maxDegree (mergeGraph A q) ≤ minDegree (mergeGraph A q) + maxCorank A h + τ := by sorry

end ResetThreshold748

