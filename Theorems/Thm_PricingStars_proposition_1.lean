import Mathlib
import Definitions.Def_PricingStars_Model

open Filter Topology

namespace PricingStars

/-- Proposition 1 (Stenzel–Wolf–Schmidt, Pricing for the Stars, CRC TR 224 DP No. 143 (Jan 2020),
p.14 (PDF 16); proof Appendix A, pp.24–26 (PDF 26–28)). For a seller of type `θ > −1`, `δ ∈ (0,1)`,
`κ ∈ [0,1)` and `σ` in the admissible set, let `Ψ̃` be (28) and `p̃` be (29). Then there is a unique
stationary equilibrium characterized by `Ψ̃`, `p̃` and `μ̃ = θ` (30):
1. `(Ψ̃, p̃)` is the long-run outcome: from every initial rating an optimal plan exists, and along
   every optimal plan the ratings converge to `Ψ̃` and the prices to `p̃`;
2. from every initial rating the optimal plan is unique;
3. along every optimal plan, every sequence of consumer inferences `(μ_t, ω_t)` at `(ψ̄_t, p_t)` has
   inferred quality `μ_t → θ` (consumers learn the quality);
4. from `ψ̄₀ = Ψ̃` the constant plan `p̃` is optimal and keeps the rating at `Ψ̃`, and the inferred
   quality at `(Ψ̃, p̃)` is `θ`.

**Formalization Note** The point `(κ, σ) = (1/2, 1)` is excluded by the admissible set: there
(`θ = 0`, `δ = 1/2`, `ψ̄₀ = 0`) the optimal plan is myopic and the ratings run `0, 1, 0, 1, …`.
The denominator `4δσ + (1 − δ)(3 − 2κ)` is positive. The model is the paper's unclamped
linear-quadratic one, and optimality is `IsOptimalPlan`. -/
theorem proposition_1 (θ δ κ σ : ℝ) (hθ : -1 < θ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) (hσ : σ ∈ admissibleSet κ) :
    let Ψ := (θ + 1) * (2 * (1 - δ) * (1 - κ) + δ * σ * (3 - 2 * κ)) /
      (4 * δ * σ + (1 - δ) * (3 - 2 * κ))
    let p := (θ + 1) * ((1 - δ) + 2 * δ * σ) / (4 * δ * σ + (1 - δ) * (3 - 2 * κ))
    IsLongRunOutcome θ δ κ σ Ψ p ∧
    (∀ ψ₀ : ℝ, ∃! plan : ℕ → ℝ, IsOptimalPlan θ δ κ σ ψ₀ plan) ∧
    (∀ (ψ₀ : ℝ) (plan : ℕ → ℝ) (μ ω : ℕ → ℝ), IsOptimalPlan θ δ κ σ ψ₀ plan →
      (∀ t, IsInference κ (ratingPath θ κ σ ψ₀ plan t) (plan t) (μ t) (ω t)) →
      Tendsto μ atTop (𝓝 θ)) ∧
    (IsOptimalPlan θ δ κ σ Ψ (fun _ => p) ∧ (∀ t, ratingPath θ κ σ Ψ (fun _ => p) t = Ψ) ∧
      ∀ μ ω : ℝ, IsInference κ Ψ p μ ω → μ = θ) := by sorry

end PricingStars

