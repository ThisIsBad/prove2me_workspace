import Mathlib
import Definitions.Def_WassersteinDRO_StrongDuality_ambiguityBall
import Definitions.Def_WassChanceCvx_safeSet

open MeasureTheory

namespace WassChanceCvx

/-- **The feasible region `𝒳^p` of the pessimistic chance constraint (P-CC).**
Shen, Jiang, arXiv:2111.02486v2, p.3: "`𝒫 := {ℚ ∈ 𝒫₀ : d_W(ℚ, ℙ) ≤ δ}`, where `𝒫₀` is the set of
all probability distributions, `δ > 0` is a pre-specified radius of `𝒫`", with `d_W` the type-1
Wasserstein distance (1); (P-CC): "`inf_{ℚ∈𝒫} ℚ[A(x)ξ ≤ b(x)] ≥ 1 − ϵ`"; Notation, p.4: "`𝒳^p` …
the feasible region of (P-CC)". `A(x) ∈ ℝ^{m×q}` and `b(x) ∈ ℝ^m` are affine in `x` (p.1).

`pessimisticSet A b P δ ϵ = {x ∈ ℝⁿ : inf_{ℚ ∈ 𝒫} ℚ(𝒮(x)) ≥ 1 − ϵ}`, where `𝒫` is the type-1
Wasserstein ball of radius `δ` around `P`, `ambiguityBall δ 1 P univ`.

**Formalization Note.** The ball is the published `WassersteinDRO.StrongDuality.ambiguityBall`
with `p = 1` and support `Ξ = E`: all Borel probability measures `ℚ` on `E` with
`W₁(ℚ, P) ≤ δ`, where `W₁(ℚ, P) = inf_{π ∈ Π(ℚ, P)} ∫ ‖ξ − ξ'‖ dπ ∈ [0, ∞]` for the norm of `E`. No
moment condition restricts the ball. The infimum is taken in `[0, ∞]` (`⨅`), where it is the real
infimum of the paper (all values lie in `[0, 1]`; the ball contains `P`). The decision space is
`ℝⁿ = Fin n → ℝ`; `A` is an affine map into `k`-tuples of continuous linear functionals on `E`. -/
def pessimisticSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {n k : ℕ} (A : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → StrongDual ℝ E))
    (b : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → ℝ)) (P : Measure E) (δ ϵ : ℝ) : Set (Fin n → ℝ) :=
  {x | ENNReal.ofReal (1 - ϵ) ≤
    ⨅ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ, Q (safeSet (A x) (b x))}

end WassChanceCvx
