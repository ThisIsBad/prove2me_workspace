import Mathlib
import Definitions.Def_WassChanceCvx_pessimisticSet
import Definitions.Def_WassChanceCvx_unsafeDist
import Definitions.Def_WassChanceCvx_CVaR

open MeasureTheory

namespace WassChanceCvx

/-- **Proposition 1 (CVaR reformulation of (P-CC), adapted from Xie 2019).**
Shen, Jiang, arXiv:2111.02486v2, Proposition 1, p.6: "For `δ > 0`, it holds that
`𝒳^p = {x ∈ ℝⁿ : δ/ϵ + CVaR_{1−ϵ}(−d(ζ, 𝒮ᶜ(x))) ≤ 0}`. (2) Here, random variable `ζ` follows the
reference distribution `ℙ` …"

For every decision `x` whose unsafe set `𝒮ᶜ(x)` is nonempty, `x ∈ 𝒳^p` if and only if
`δ/ϵ + CVaR_{1−ϵ}(−d(ζ, 𝒮ᶜ(x))) ≤ 0`, with `ζ ∼ P`.

**Formalization Note.** General affine `A(x)`, `b(x)` and any Borel probability measure `P` on
`E` (no α-concavity). `Ξ = E`. The set identity is stated pointwise for the `x` with
`𝒮ᶜ(x) ≠ ∅`; for the others `d ≡ +∞`, the paper's `CVaR` of the constant `−∞` is undefined, and
`x ∈ 𝒳^p` holds trivially. For such `x` the distance `d` is finite, and `−d` is a real random
variable bounded above by `0` (`toReal` of a finite value). -/
theorem proposition_1_cvar_reformulation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n k : ℕ}
    (A : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → StrongDual ℝ E)) (b : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → ℝ))
    (P : Measure E) [IsProbabilityMeasure P] (δ ϵ : ℝ) (hδ : 0 < δ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1)
    (x : Fin n → ℝ) (hx : (safeSet (A x) (b x))ᶜ.Nonempty) :
    x ∈ pessimisticSet A b P δ ϵ ↔
      δ / ϵ + CVaR (1 - ϵ) (P.map (fun ζ => -(unsafeDist (A x) (b x) ζ).toReal)) ≤ 0 := by sorry

end WassChanceCvx

