import Mathlib

set_option autoImplicit false

namespace RiskDistMDP.DPP

/-- `v ∈ ℓ^∞(𝕏, ℬ(𝕏))` (arXiv:2203.09612v4, §2, p.4): `v` is a bounded real-valued
`ℬ(𝕏)`-measurable function. -/
def IsLinf {𝕏 : Type*} [MeasurableSpace 𝕏] (v : 𝕏 → ℝ) : Prop :=
  Measurable v ∧ ∃ c : ℝ, ∀ x, |v x| ≤ c

/-- `𝔳 = (v_t)_{t∈ℕ} ∈ ℓ^∞(ℕ; 𝕏, ℬ(𝕏))` (arXiv:2203.09612v4, §2, p.4, and p.22): every `v_t` is
`ℬ(𝕏)`-measurable and `‖𝔳‖_∞ = sup_{t∈ℕ, x∈𝕏} |v_t(x)| < ∞`.

**Formalization Note** The paper's `ℕ = {1,2,…}`; `v 0` is unconstrained and unused. -/
def IsLinfSeq {𝕏 : Type*} [MeasurableSpace 𝕏] (v : ℕ → 𝕏 → ℝ) : Prop :=
  (∀ t, 1 ≤ t → Measurable (v t)) ∧ ∃ c : ℝ, ∀ t, 1 ≤ t → ∀ x, |v t x| ≤ c

end RiskDistMDP.DPP
