import Definitions.Def_SeqExpDiffusion_gammaOf
import Definitions.Def_SeqExpDiffusion_contValue

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace SeqExpDiffusion

/-- The general solution (16), Araman & Caldentey, *Diffusion Approximations for a Class of Sequential Testing Problems*, arXiv:2102.07030v3, p.19: in a continuation region the value solves
`(σ̃ δ (1 − δ))²/2 · 𝒢̃″_ij(δ) − r 𝒢̃_ij(δ) = 0`, whose general solution is
`𝒢̃_ij(δ) = C⁰ (1 − δ)^γ / δ^{γ−1} + C¹ δ^γ / (1 − δ)^{γ−1}`, `γ := (1 + √(1 + 8r/σ̃²))/2`, with
`C⁰`, `C¹` two constants of integration.

On any open interval `(a, b) ⊆ (0, 1)`, a twice differentiable `f` solves the ODE on `(a, b)` if and
only if it has this form there for some constants.

**Formalization Note** `contValue γ C₀ C₁ δ = C₀ (1 − δ)^γ δ^{1−γ} + C₁ (1 − δ)^{1−γ} δ^γ`, the same
function as printed in (16). "General solution" is read as both directions. -/
theorem eq_16 (r σ : ℝ) (hr : 0 < r) (hσ : 0 < σ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (f : ℝ → ℝ)
    (hf : ∀ δ ∈ Ioo a b, DifferentiableAt ℝ f δ ∧ DifferentiableAt ℝ (deriv f) δ) :
    (∀ δ ∈ Ioo a b, (σ * δ * (1 - δ)) ^ 2 / 2 * deriv (deriv f) δ - r * f δ = 0) ↔
      ∃ C₀ C₁ : ℝ, ∀ δ ∈ Ioo a b, f δ = contValue (gammaOf r σ) C₀ C₁ δ := by sorry

end SeqExpDiffusion

