import Mathlib
import Definitions.Def_WassChanceCvx_Supplement_optimisticSet
import Definitions.Def_WassChanceCvx_Supplement_safeDist
import Definitions.Def_WassChanceCvx_CVaR

open MeasureTheory

namespace WassChanceCvx.Supplement

/-- **Theorem 5 (CVaR reformulation of the optimistic feasible region `𝒳^o`).**
Shen, Jiang, arXiv:2111.02486v2, Theorem 5, p.20: "For `δ > 0` it holds that
`𝒳^o = {x ∈ ℝⁿ : CVaR_ϵ(−d(ζ, 𝒮(x))) + δ/(1 − ϵ) ≥ 0}`, where the CVaR is with respect to the
reference distribution `ℙ` and `d(ζ, 𝒮(x))` is the distance from `ζ ∈ ℝ^m` to the safe set `𝒮(x)`,
`d(ζ, 𝒮(x)) := inf_{ξ∈Ξ} {‖ζ − ξ‖ : A(x)ξ ≤ b(x)}`."

**Formalization Note.** `ℝ^m` with an arbitrary norm is a finite-dimensional real normed space `E`
with its Borel σ-algebra; the rows of `A(x)` are continuous linear functionals; `Ξ = E`. The ball
is the published type-1 ball (`optimisticSet`). `CVaR_ϵ` is the published `WassChanceCvx.CVaR ϵ`
(`inf_γ {γ + (1/(1 − ϵ)) 𝔼[(X − γ)⁺]}`, Definition 5 with `1 − ϵ` replaced by `ϵ`) of the law of
`−d(ζ, 𝒮(x))` under `P`. `d` is `[0, ∞]`-valued: when `𝒮(x) = ∅`, `d ≡ +∞` and the paper's
`CVaR_ϵ(−d) = −∞`, so `x` is not in the right-hand side (and not in `𝒳^o`, since `ℚ(∅) = 0`). A
real-valued CVaR cannot express `−∞`, so the right-hand side is written as
"`𝒮(x) ≠ ∅` and `CVaR_ϵ(−d.toReal) + δ/(1 − ϵ) ≥ 0`"; when `𝒮(x) ≠ ∅`, `d` is finite and
`(−d − γ)⁺ ≤ (−γ)⁺`, so the Bochner integral inside `CVaR` is that of an integrable function. -/
theorem theorem_5_optimistic_cvar_reformulation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n k : ℕ}
    (A : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → StrongDual ℝ E)) (b : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → ℝ))
    (P : Measure E) [IsProbabilityMeasure P] (δ ϵ : ℝ) (hδ : 0 < δ) (hϵ0 : 0 < ϵ)
    (hϵ1 : ϵ < 1) :
    optimisticSet A b P δ ϵ =
      {x | (WassChanceCvx.safeSet (A x) (b x)).Nonempty ∧
        0 ≤ WassChanceCvx.CVaR ϵ (P.map (fun ζ => -(safeDist (A x) (b x) ζ).toReal)) +
          δ / (1 - ϵ)} := by sorry

end WassChanceCvx.Supplement

