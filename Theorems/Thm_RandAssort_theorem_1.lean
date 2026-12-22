import Mathlib
import Definitions.Def_RandAssort_Model

open MeasureTheory

namespace RandAssort

/-- **Theorem 1**, p.9 of Z. Wang, H. Peura, W. Wiesemann, *Randomized Assortment Optimization*,
Operations Research (2024), doi:10.1287/opre.2022.0129 (corrected: lower semicontinuity of
`u ↦ R(S, u)` added for the "only if" half).

Fix a robust assortment optimization instance `(𝒩, 𝒮, ℭ, 𝒰, r)` satisfying the assumptions of
§3 (`Instance.IsValid`) in a finite-dimensional real normed space.

1. If for every `S ∈ 𝒮` the expected revenue `u ↦ R(S, u)` is lower semicontinuous on `𝒰`, then
   the instance is randomization-proof if and only if there is `ℚ ∈ 𝒫(𝒰)` such that
   `E_ℚ[R(S, ũ)] ≤ R⋆_det(𝒰)` for all `S ∈ 𝒮`, where `𝒫(𝒰)` denotes the set of all probability
   distributions supported on `𝒰`.
2. The "if" half holds for every instance, with no semicontinuity: if some `ℚ ∈ 𝒫(𝒰)` has
   `E_ℚ[R(S, ũ)] ≤ R⋆_det(𝒰)` for all `S ∈ 𝒮`, the instance is randomization-proof.

**Formalization Note**
* `𝒫(𝒰)` is `MeasureTheory.ProbabilityMeasure 𝒰`, the Borel probability measures on `𝒰` as a
  subspace of `E`; `E_ℚ[R(S, ũ)]` is the Bochner integral of `u ↦ R(S, u)` over `𝒰`, required to
  be `ℚ`-integrable, so that the expectation is defined (under the lower semicontinuity
  hypothesis it always is: the function is bounded and lower semicontinuous, hence Borel).
* `R⋆_det(𝒰)` and `R⋆_rand(𝒰)` are the max–min values of §3 (`Instance.Rdet`,
  `Instance.Rrand`), written as real suprema and infima; randomization-proof is Definition 1,
  `¬ (R⋆_rand(𝒰) > R⋆_det(𝒰))`.
* The lower semicontinuity hypothesis is not in the paper, which assumes only that `𝒰` is
  compact. It is required only for the "only if" half (clause 2 states the "if" half without it).
  Without it the "only if" half fails: `n = 2`, `𝒮 = {{1},{2}}`, `r = (2,2)`,
  `𝒰 = [0,1]`, with `(R({1},s), R({2},s)) = (1 + s², 1 − s)` for `s > 0` and `(1, 2)` at `s = 0`,
  is randomization-proof (`R⋆_rand = R⋆_det = 1`, all minima attained), but no `ℚ` exists. -/
theorem theorem_1 {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (I : Instance n E) (hI : I.IsValid) :
    ((∀ S ∈ I.S, LowerSemicontinuousOn (fun u => I.R S u) I.U) →
      (I.RandomizationProof ↔
        ∃ Q : ProbabilityMeasure I.U, ∀ S ∈ I.S,
          Integrable (fun u : I.U => I.R S u) (Q : Measure I.U) ∧
          ∫ u, I.R S u ∂(Q : Measure I.U) ≤ I.Rdet)) ∧
    ((∃ Q : ProbabilityMeasure I.U, ∀ S ∈ I.S,
        Integrable (fun u : I.U => I.R S u) (Q : Measure I.U) ∧
        ∫ u, I.R S u ∂(Q : Measure I.U) ≤ I.Rdet) →
      I.RandomizationProof) := by sorry

end RandAssort

