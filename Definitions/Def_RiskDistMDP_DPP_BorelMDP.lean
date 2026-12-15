import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace RiskDistMDP.DPP

/-- The data of the controlled Markov model of arXiv:2203.09612v4, §2 and §2.5, pp.5–6, 13:
the initial law `μ` of `X₁` (Assumption 2.11 (i)), the transition kernel `P(t, x, a, ·)` (2.3),
the admissible-action correspondence `𝒜_t : 𝕏 → 2^𝔸` (p.5) and the cost functions
`C_t : 𝕏 × 𝔸 × 𝕏 → ℝ` (p.13).

**Formalization Note** All four are indexed by `t : ℕ`; only `t ≥ 1` (the paper's `ℕ = {1,2,…}`)
is ever used, and `C₀ ≡ 0` is built into the cost process (`cost`). `P t x a` is a probability
measure on `𝕏` for every `(t, x, a)`, as Assumption 2.11 (i) requires. -/
structure BorelMDP (𝕏 𝔸 : Type*) [MeasurableSpace 𝕏] [MeasurableSpace 𝔸] where
  /-- the initial law `μ`, `X₁ ∼ μ` -/
  μ : ProbabilityMeasure 𝕏
  /-- the transition kernel `P(t, x, a, ·)` -/
  P : ℕ → 𝕏 → 𝔸 → ProbabilityMeasure 𝕏
  /-- the admissible actions `𝒜_t(x)` -/
  adm : ℕ → 𝕏 → Set 𝔸
  /-- the cost functions `C_t(x, a, y)` -/
  C : ℕ → 𝕏 → 𝔸 → 𝕏 → ℝ

/-- The standing conditions on the model data (arXiv:2203.09612v4): for every `t ∈ ℕ`,
`(x, a) ↦ P(t, x, a, B)` is `ℬ(𝕏) ⊗ ℬ(𝔸)`-measurable for every `B ∈ ℬ(𝕏)` (Assumption 2.11 (i),
p.13); `𝒜_t` is nonempty closed valued and weakly measurable, i.e.
`{x : 𝒜_t(x) ∩ U ≠ ∅} ∈ ℬ(𝕏)` for every open `U ⊆ 𝔸` (§2, p.5); and `C_t` is
`ℬ(𝕏) ⊗ ℬ(𝔸) ⊗ ℬ(𝕏)`-measurable (p.13).

**Formalization Note** Measurability of `(x, a) ↦ P(t, x, a, ·)` into `ProbabilityMeasure 𝕏` with
the Giry (evaluation) σ-algebra is the same as measurability of every `(x, a) ↦ P(t, x, a, B)`. -/
structure BorelMDP.Standing {𝕏 𝔸 : Type*} [MeasurableSpace 𝕏] [MeasurableSpace 𝔸]
    [TopologicalSpace 𝕏] [TopologicalSpace 𝔸] (M : BorelMDP 𝕏 𝔸) : Prop where
  P_meas : ∀ t, 1 ≤ t → Measurable fun p : 𝕏 × 𝔸 => M.P t p.1 p.2
  adm_nonempty : ∀ t, 1 ≤ t → ∀ x, (M.adm t x).Nonempty
  adm_closed : ∀ t, 1 ≤ t → ∀ x, IsClosed (M.adm t x)
  adm_weaklyMeasurable : ∀ t, 1 ≤ t → ∀ U : Set 𝔸, IsOpen U →
    MeasurableSet {x : 𝕏 | (M.adm t x ∩ U).Nonempty}
  C_meas : ∀ t, 1 ≤ t → Measurable fun p : 𝕏 × 𝔸 × 𝕏 => M.C t p.1 p.2.1 p.2.2

end RiskDistMDP.DPP
