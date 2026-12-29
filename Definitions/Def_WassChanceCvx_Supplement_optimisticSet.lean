import Mathlib
import Definitions.Def_WassersteinDRO_StrongDuality_ambiguityBall
import Definitions.Def_WassChanceCvx_safeSet

open MeasureTheory

namespace WassChanceCvx.Supplement

/-- **The feasible region `𝒳^o` of the optimistic chance constraint (O-CC).**
Shen, Jiang, arXiv:2111.02486v2, p.3: "`𝒫 := {ℚ ∈ 𝒫₀ : d_W(ℚ, ℙ) ≤ δ}`" (type-1 Wasserstein distance (1)) and (O-CC):
"`sup_{ℚ∈𝒫} ℚ[A(x)ξ ≤ b(x)] ≥ 1 − ϵ`"; Notation, p.4: "`𝒳^o` … the feasible region of (O-CC)".

`optimisticSet A b P δ ϵ = {x ∈ ℝⁿ : sup_{ℚ ∈ 𝒫} ℚ(𝒮(x)) ≥ 1 − ϵ}`, where `𝒫` is the type-1
Wasserstein ball `ambiguityBall δ 1 P univ` and `𝒮(x) = safeSet (A x) (b x)`.

**Formalization Note.** As in the published `WassChanceCvx.pessimisticSet`: the ball is the
published `WassersteinDRO.StrongDuality.ambiguityBall` with `p = 1` and `Ξ = E` (all Borel
probability measures `ℚ` with `W₁(ℚ, P) ≤ δ` for the norm of `E`). The supremum is taken in
`[0, ∞]` (`⨆`); all values lie in `[0, 1]`, so it is the paper's real supremum when the ball is
nonempty. `A` is an affine map into `k`-tuples of continuous linear functionals on `E`. -/
def optimisticSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {n k : ℕ} (A : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → StrongDual ℝ E))
    (b : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → ℝ)) (P : Measure E) (δ ϵ : ℝ) : Set (Fin n → ℝ) :=
  {x | ENNReal.ofReal (1 - ϵ) ≤
    ⨆ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ,
      Q (WassChanceCvx.safeSet (A x) (b x))}

end WassChanceCvx.Supplement
