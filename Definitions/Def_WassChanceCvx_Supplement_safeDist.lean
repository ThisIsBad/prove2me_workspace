import Mathlib
import Definitions.Def_WassChanceCvx_safeSet

namespace WassChanceCvx.Supplement

/-- **Distance to the safe set, `d(ζ, 𝒮(x))`.**
Shen, Jiang, arXiv:2111.02486v2, Theorem 5, p.20: "`d(ζ, 𝒮(x))` is the distance from `ζ ∈ ℝ^m` to the safe set `𝒮(x)`,
`d(ζ, 𝒮(x)) := inf_{ξ∈Ξ} {‖ζ − ξ‖ : A(x)ξ ≤ b(x)}`"; Lemma 5, p.20, writes it as a minimum.

`safeDist a β ζ = inf {‖ζ − ξ‖ : ξ ∈ E, aᵢ(ξ) ≤ βᵢ for all i}` in `[0, ∞]`; with `a = A(x)`,
`β = b(x)` it is `d(ζ, 𝒮(x))`.

**Formalization Note.** The infimum ranges over all of `E` (`Ξ = ℝ^m`, as in the published
mission). It is `Metric.infEDist`, valued in `[0, ∞]`: the distance to an empty safe set is `+∞`
(the paper's `inf ∅`), not the junk `0` of `Metric.infDist`. When the safe set is nonempty it is
closed, so in finite dimension the infimum is attained (Lemma 5's `min`). -/
noncomputable def safeDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (a : Fin k → StrongDual ℝ E) (β : Fin k → ℝ) (ζ : E) : ENNReal :=
  Metric.infEDist ζ (WassChanceCvx.safeSet a β)

end WassChanceCvx.Supplement
