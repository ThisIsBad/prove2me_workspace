import Mathlib
import Definitions.Def_WassersteinDRO_StrongDuality_ambiguityBall

open MeasureTheory

namespace WassChanceCvx.Supplement

/-- **The primitive set `𝒳^o_{T₀}`.**
Shen, Jiang, arXiv:2111.02486v2, §5.2, pp.20–21: "`𝒳^o_{T₀} := {(ℓ, u) ∈ ℝ₋ × ℝ₊ : sup_{ℚ∈𝒫₀} ℚ[ℓ ≤ ζ ≤ u] ≥ 1 − ϵ}`,
where `𝒫₀` is a Wasserstein ball centered around `ℙ₀` with the same radius `δ` as in `𝒫`."

`primitiveOptimisticSet P0 δ ϵ` is the set of `(ℓ, u)` with `ℓ ≤ 0 ≤ u` and
`sup_{ℚ ∈ 𝒫₀} ℚ([ℓ, u]) ≥ 1 − ϵ`, where `𝒫₀ = ambiguityBall δ 1 P0 univ` on `ℝ`.

**Formalization Note.** `𝒫₀` is the published type-1 ball on `ℝ` with the norm `|·|` (the
projection of the ellipsoidal norm onto the line), `Ξ = ℝ`. The supremum is taken in `[0, ∞]`. In
Lemma 6 and Theorem 7, `P0` is `refLaw0 Sig P`. -/
def primitiveOptimisticSet (P0 : Measure ℝ) (δ ϵ : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ≤ 0 ∧ 0 ≤ q.2 ∧ ENNReal.ofReal (1 - ϵ) ≤
    ⨆ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P0 Set.univ, Q (Set.Icc q.1 q.2)}

end WassChanceCvx.Supplement
