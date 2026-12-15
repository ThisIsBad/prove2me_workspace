import Mathlib
import Definitions.Def_LocalDOvS_SUS_sampleSizes
import Definitions.Def_LocalDOvS_SUS_sampleMean
import Definitions.Def_LocalDOvS_SUS_halfWidth

open scoped NNReal

namespace LocalDOvS.SUS

/-- The good event of the proof of Theorem 2 (Zhang–Zheng–Lavaei, arXiv:2012.02427v2, pp.ec15–
ec16, "By the definition of confidence intervals", corrected union bound): the set of tapes on
which every confidence interval the algorithm can use is correct,
`|F̂_n(x) − f(x)| ≤ h(n, σ, α)` for all `x ∈ [N]` and all `n ∈ L = sampleSizes`, with `F̂_n(x)`
the mean of the first `n` tape entries of `x`.

**Formalization Note.** The event is about the tape, not the run: since the algorithm only ever
uses means of the first `n ∈ L` outputs of a point, no adaptivity enters. -/
def GoodEvent (N : ℕ) (σ : ℝ≥0) (ε δ : ℝ) (f : ℕ → ℝ) : Set (ℕ × ℕ → ℝ) :=
  {ω | ∀ x ∈ Finset.Icc 1 N, ∀ n ∈ sampleSizes N σ ε δ,
    |sampleMean (fun x j => ω (x, j)) x n - f x| ≤ halfWidth σ (alphaSUS N δ) n}

end LocalDOvS.SUS
