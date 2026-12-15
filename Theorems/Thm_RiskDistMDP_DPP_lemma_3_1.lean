import Mathlib
import Definitions.Def_RiskDistMDP_DPP_RiskMDP
import Definitions.Def_RiskDistMDP_DPP_Assumption213
import Definitions.Def_RiskDistMDP_DPP_G
import Definitions.Def_RiskDistMDP_DPP_H0
import Definitions.Def_RiskDistMDP_DPP_IsLinf

set_option autoImplicit false

open MeasureTheory Filter Set Topology

namespace RiskDistMDP.DPP

/-- **Lemma 3.1** (arXiv:2203.09612v4, p.15; corrected: the shift is `γa`). For every `(t, λ) ∈ ℕ × Λ`:
(a) under Assumption 2.13 (iv), `v¹ ≤ v²` in `ℓ^∞(𝕏, ℬ(𝕏))` implies `G^λ_t v¹ ≤ G^λ_t v²`, and if
`σ_{t,x}` is normalized for `x ∈ 𝕏` then `G^λ_t v(x) ∈ [−b − γ‖v‖_∞, b + γ‖v‖_∞]`;
(b) for `a ∈ ℝ` and `v ∈ ℓ^∞(𝕏, ℬ(𝕏))`, `G^λ_t(a + v) = γa + G^λ_t v`.
The properties for `H₀` hold analogously.

**Formalization Note**
* The page prints `G^λ_t(a + v) = a + G^λ_t v`; by (3.3) the shift enters as `γa` (with `γ = 1/2`,
  `σ_{t,x}` the mean, `C_t ≡ 0`, `v ≡ 0`, `a = 1` the left side is `1/2`, the printed right side `1`).
* `b` is the cost bound `b t` of Assumption 2.13 (iv) at time `t`; `‖v‖_∞` enters through any `c`
  with `|v| ≤ c`.
* (b) is stated at the states `x` where `P̃^v_{t,x,λ} ∈ 𝒫_b(ℝ)`, the domain of `σ_{t,x}` (it holds
  for every `x` under Assumption 2.13 (iv)).
* The third clause of (a) (range without normalization, from Assumption 2.6) is added: it is what
  makes the values of `G^λ_t` finite.
* "Analogously" for `H₀` is spelled out: monotone, shift `γa`, and range `[−γ‖v‖_∞, γ‖v‖_∞]` when
  `σ₀` is normalized (normalization of `(σ_{t,x})` says nothing about `σ₀`). -/
theorem lemma_3_1 {𝕏 𝔸 : Type*} [TopologicalSpace 𝕏] [PolishSpace 𝕏] [MeasurableSpace 𝕏] [BorelSpace 𝕏]
    [TopologicalSpace 𝔸] [PolishSpace 𝔸] [MeasurableSpace 𝔸] [BorelSpace 𝔸]
    (R : RiskMDP 𝕏 𝔸) (hR : R.Standing) (t : ℕ) (ht : 1 ≤ t) (l : ProbabilityMeasure 𝔸) :
    (∀ b : ℕ → ℝ, A213iv R.toBorelMDP b →
      (∀ v₁ v₂ : 𝕏 → ℝ, IsLinf v₁ → IsLinf v₂ → v₁ ≤ v₂ → ∀ x, G R t l v₁ x ≤ G R t l v₂ x) ∧
      ((∀ x, Normalized (R.σ t x)) → ∀ v : 𝕏 → ℝ, IsLinf v → ∀ c : ℝ, (∀ y, |v y| ≤ c) → ∀ x,
        ((-(b t) - R.γ * c : ℝ) : EReal) ≤ G R t l v x ∧
          G R t l v x ≤ ((b t + R.γ * c : ℝ) : EReal)) ∧
      (∀ bσ : ℕ → ℝ, SigmaBounded R.σ bσ → ∀ v : 𝕏 → ℝ, IsLinf v → ∀ c : ℝ, (∀ y, |v y| ≤ c) →
        ∀ x, ((-(bσ t) - b t - R.γ * c : ℝ) : EReal) ≤ G R t l v x ∧
          G R t l v x ≤ ((bσ t + b t + R.γ * c : ℝ) : EReal))) ∧
    (∀ (a : ℝ) (v : 𝕏 → ℝ), IsLinf v → ∀ x, InPb (lawG R t x l v) →
      G R t l (fun y => a + v y) x = ((R.γ * a : ℝ) : EReal) + G R t l v x) ∧
    (∀ v₁ v₂ : 𝕏 → ℝ, IsLinf v₁ → IsLinf v₂ → v₁ ≤ v₂ → H0 R v₁ ≤ H0 R v₂) ∧
    (∀ (a : ℝ) (v : 𝕏 → ℝ), IsLinf v →
      H0 R (fun y => a + v y) = ((R.γ * a : ℝ) : EReal) + H0 R v) ∧
    (Normalized R.σ0 → ∀ v : 𝕏 → ℝ, IsLinf v → ∀ c : ℝ, (∀ y, |v y| ≤ c) →
      ((-(R.γ * c) : ℝ) : EReal) ≤ H0 R v ∧ H0 R v ≤ ((R.γ * c : ℝ) : EReal)) := by sorry

end RiskDistMDP.DPP

