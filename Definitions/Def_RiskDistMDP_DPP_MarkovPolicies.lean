import Mathlib
import Definitions.Def_RiskDistMDP_DPP_BorelMDP

set_option autoImplicit false

open MeasureTheory

namespace RiskDistMDP.DPP

/-- The admissible randomized actions `ϖ_t(x)` (arXiv:2203.09612v4, §2, p.5): the probability
measures `λ` on `ℬ(𝔸)` with `λ(𝒜_t(x)) = 1`. -/
def varpi {𝕏 𝔸 : Type*} [MeasurableSpace 𝕏] [MeasurableSpace 𝔸] (M : BorelMDP 𝕏 𝔸) (t : ℕ)
    (x : 𝕏) : Set (ProbabilityMeasure 𝔸) :=
  {l | (l : Measure 𝔸) (M.adm t x) = 1}

/-- The **Markovian policies** `Π` (arXiv:2203.09612v4, §2, p.5): sequences `𝔭 = (π_t)_{t∈ℕ}` with
`π_t : (𝕏, ℬ(𝕏)) → (Λ, ℰ(Λ))` measurable and `π_t(x) ∈ ϖ_t(x)` for every `x`, where
`Λ = ProbabilityMeasure 𝔸`.

**Formalization Note** `ℰ(Λ)` is Mathlib's σ-algebra on `ProbabilityMeasure 𝔸` (the Giry,
evaluation σ-algebra). Only `t ≥ 1` is constrained; `𝔭 0` is unused. -/
def MarkovPolicies {𝕏 𝔸 : Type*} [MeasurableSpace 𝕏] [MeasurableSpace 𝔸] (M : BorelMDP 𝕏 𝔸) :
    Set (ℕ → 𝕏 → ProbabilityMeasure 𝔸) :=
  {𝔭 | ∀ t, 1 ≤ t → Measurable (𝔭 t) ∧ ∀ x, 𝔭 t x ∈ varpi M t x}

end RiskDistMDP.DPP
