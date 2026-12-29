import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words

namespace ResetThreshold748

/-! The compression cap of Proposition 6.3 (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*, hexagon:2611.00506v1, p. 8). -/

variable {σ α : Type}

/-- The word `v`, of corank `C`, supplies the compression cap `C² + U` at level `ε`: every set `T` of at least
two states with `|T| ≥ (n − C)/2 + εn` is compressed by some word of length at most `C² + U`
(Proposition 6.3, p. 8; the same condition is the conclusion of Corollary 5.4, p. 7).

**Formalization Note.** The size condition and the length bound are inequalities between real numbers. -/
def HasCompressionCap (A : σ → α → σ) (v : List α) (ε U : ℝ) : Prop :=
  ∀ T : Set σ, 2 ≤ T.ncard →
    ((Nat.card σ : ℝ) - corank A v) / 2 + ε * Nat.card σ ≤ T.ncard →
    ∃ w : List α, (w.length : ℝ) ≤ (corank A v : ℝ) ^ 2 + U ∧ Compresses A w T

end ResetThreshold748
