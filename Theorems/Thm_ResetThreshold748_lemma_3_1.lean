import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words
import Definitions.Def_ResetThreshold748_Plateau
open SyncPrefix.Huffman

namespace ResetThreshold748

/-- **Lemma 3.1** (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*,
hexagon:2611.00506v1, Lemma 3.1, p. 4, PDF p. 4). Dyadic plateau. For every `J ≥ 1` there are `j < J` and a word `v` such that, with `ℓ = (2^{j+1} − 1)h`,
`C = D(ℓ)` and `m = n − C`: `|v| ≤ ℓ < 2^J n`, `rk(v) = m`, `D(h) ≤ C` (equation (3.1)), and
`a₀ = D(2ℓ + h) − C ≤ ⌊(n − 1)/J⌋` (equation (3.2)). In particular every word of length at most `2ℓ + h` has rank at
least `m − a₀`.

**Formalization Note.** `IsPlateauWord A J j v` packages `j < J`, `|v| ≤ ℓ`, `rk(v) = n − D(ℓ)` and the bound (3.2); the
remaining claims are the other conjuncts. -/
theorem lemma_3_1 {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ)
    (hconn : StronglyConnected A) (hsync : IsSynchronizing A) (J : ℕ) (hJ : 1 ≤ J) :
    ∃ (j : ℕ) (v : List α), IsPlateauWord A J j v ∧
      plateauLength (Nat.card σ) j < 2 ^ J * Nat.card σ ∧
      maxCorank A (Nat.card σ - 1) ≤ maxCorank A (plateauLength (Nat.card σ) j) ∧
      ∀ w : List α, w.length ≤ 2 * plateauLength (Nat.card σ) j + (Nat.card σ - 1) →
        Nat.card σ - maxCorank A (plateauLength (Nat.card σ) j) - plateauDefect A j
          ≤ rank A w := by sorry

end ResetThreshold748

