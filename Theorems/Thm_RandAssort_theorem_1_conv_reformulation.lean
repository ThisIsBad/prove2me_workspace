import Mathlib
import Definitions.Def_RandAssort_Model
import Definitions.Def_RandAssort_RevenueVectors

open MeasureTheory

namespace RandAssort

/-- **Proof of Theorem 1**, e-companion pp.ec8–ec9 of Z. Wang, H. Peura, W. Wiesemann,
*Randomized Assortment Optimization*, Operations Research (2024), doi:10.1287/opre.2022.0129:
the condition of Theorem 1 in convex-hull form.

For a valid instance and every real threshold `c`: there is a probability distribution `ℚ` on `𝒰`
with `E_ℚ[R(S, ũ)] ≤ c` for all `S ∈ 𝒮` if and only if there is `R′ ∈ conv ℛ` with `R′ ≤ c · e`
(componentwise). The paper uses `c = R⋆_det(𝒰)`.

**Formalization Note** `𝒫(𝒰)` is the set of Borel probability measures on `𝒰` (as a subspace of
`E`), `MeasureTheory.ProbabilityMeasure 𝒰`, and `E_ℚ[R(S, ũ)]` is the Bochner integral of
`u ↦ R(S, u)` over `𝒰`. The condition requires this function to be `ℚ`-integrable, so that the
expectation is meaningful (the Bochner integral of a non-integrable function would be `0`).
No continuity of `u ↦ R(S, u)` is assumed. -/
theorem theorem_1_conv_reformulation {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (I : Instance n E) (hI : I.IsValid) (c : ℝ) :
    (∃ Q : ProbabilityMeasure I.U, ∀ S ∈ I.S,
        Integrable (fun u : I.U => I.R S u) (Q : Measure I.U) ∧
        ∫ u, I.R S u ∂(Q : Measure I.U) ≤ c) ↔
      ∃ R' ∈ convexHull ℝ I.revSet, ∀ S : I.S, R' S ≤ c := by sorry

end RandAssort

