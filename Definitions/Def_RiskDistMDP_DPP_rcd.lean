import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace RiskDistMDP.DPP

/-- The **regular conditional distribution** `P^{Y|𝒢}(ω, ·)` of a real random variable `Y` given a
sub-σ-algebra `𝒢` (arXiv:2203.09612v4, Definition 2.1, p.5): a version of `ℙ(Y ∈ · | 𝒢)` that is a
probability measure for every `ω` and `𝒢`-measurable in `ω`.

**Formalization Note** It is Mathlib's `condDistrib Y id Pr` with the identity `Ω → Ω`, whose
codomain carries `𝒢`; it is a Markov kernel from `(Ω, 𝒢)` to `ℝ`, so `rcd Pr 𝒢 Y ω` is a probability
measure for every `ω` and `ω ↦ rcd Pr 𝒢 Y ω` is `𝒢`-measurable. For `𝒢 ≤ ℋ` and measurable `Y`
it is a version of `ℙ(Y ∈ · | 𝒢)` (`condDistrib_ae_eq_condExp`); it is a specific version, and every
use of it in the mission is a `Pr`-a.s. statement, so the choice of version is immaterial. -/
noncomputable def rcd {Ω : Type*} [mΩ : MeasurableSpace Ω] (Pr : Measure Ω) [IsFiniteMeasure Pr]
    (𝒢 : MeasurableSpace Ω) (Y : Ω → ℝ) (ω : Ω) : Measure ℝ :=
  @condDistrib Ω Ω ℝ _ _ _ mΩ 𝒢 Y id Pr _ ω

end RiskDistMDP.DPP
