import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_WeakMFG_Existence_Model
import Definitions.Def_WeakMFG_Existence_Hyp
import Definitions.Def_WeakMFG_Existence_Reward
import Definitions.Def_WeakMFG_Existence_FixedPoint

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix

namespace WeakMFG.Existence

/-- Lemma 7.7 (Carmona–Lacker, arXiv:1307.1152v2, p. 24): for any `q ∈ ℝ` with `|q| ≥ 1`,
`M_q := sup_{(μ, α) ∈ P_ψ(C) × 𝔸} ∫ (dΦ(μ, α)/d𝒳)^q d𝒳 < ∞` (7.5), where `𝒳 = P ∘ X⁻¹` and the
first component of `Φ(μ, α)` is `P^{μ,α} ∘ X⁻¹`. Formalization Note: `M_q` is an `ℝ≥0∞` supremum,
also over all density versions. -/
theorem lemma_7_7 {d : ℕ} {T : ℝ≥0} (hT : 0 < T) {ψ : Path d T → ℝ}
    {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
    {A : Set EA} {Ω : Type*} [MeasurableSpace Ω] (B : Base d T Ω)
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ) (g : Path d T → Ppsi ψ → ℝ)
    (X : ℝ≥0 → Ω → Fin d → ℝ) (Xp : Ω → Path d T)
    (hS : Standing B A ψ σ b f g X Xp) :
    ∀ q : ℝ, 1 ≤ |q| → Mq (A := A) B σ b Xp q < ⊤ := by sorry

end WeakMFG.Existence

