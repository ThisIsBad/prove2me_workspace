import Mathlib
import Definitions.Def_PricingStars_Model

namespace PricingStars

/-- Appendix A, Derivation and Proof of Proposition 1, (56)–(58) and footnote 12 (Stenzel–Wolf–
Schmidt, Pricing for the Stars, CRC TR 224 DP No. 143 (Jan 2020), p.25 (PDF 27); `|b| < 1` also
p.15 (PDF 17)). For `δ ∈ (0,1)`, `κ ∈ [0,1)`, `σ` in the admissible set and any `θ`, let
`a` be (57) and `b` be (58). Then `|b| < 1`; from every initial rating the seller's problem
(18)–(20) has exactly one optimal plan; along it the rating follows the linear law of motion
`ψ̄' = a + bψ̄` (56); and the optimal value is quadratic in the initial rating,
`V(ψ̄₀) = c + dψ̄₀ + eψ̄₀²`.

**Formalization Note** At `σ = 2(1 − κ)/(3 − 2κ)` the numerator and denominator of (58) both
vanish and the true coefficient is `b = 0`; Lean's `x / 0 = 0` returns exactly that value, so no
hypothesis excludes the point. The point `(κ, σ) = (1/2, 1)` (where `b = −1`) is outside the
admissible set. Optimality is `IsOptimalPlan` (convergent value, limsup comparison with every real
plan); the model is the paper's unclamped linear-quadratic one; `θ` is unrestricted. -/
theorem optimal_policy_linear (θ δ κ σ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) (hσ : σ ∈ admissibleSet κ) :
    let r := Real.sqrt ((δ * (1 - 2 * σ) ^ 2 - 1) * (δ * (κ + σ - 1) ^ 2 - (κ - 1) ^ 2))
    let a := σ * (θ + 1) * (δ * (3 - 2 * κ) * σ + 2 * (1 - δ) * (1 - κ)) /
      (2 * δ * σ ^ 2 + (1 - κ) * (1 - δ) + r)
    let b := (1 - κ + δ * (2 * σ - 1) * (κ + σ - 1) - r) /
      (δ * (2 * (1 - κ) - (3 - 2 * κ) * σ))
    |b| < 1 ∧
    (∀ ψ₀ : ℝ, ∃! plan : ℕ → ℝ, IsOptimalPlan θ δ κ σ ψ₀ plan) ∧
    (∀ (ψ₀ : ℝ) (plan : ℕ → ℝ), IsOptimalPlan θ δ κ σ ψ₀ plan →
      ∀ t : ℕ, ratingPath θ κ σ ψ₀ plan (t + 1) = a + b * ratingPath θ κ σ ψ₀ plan t) ∧
    ∃ c d e : ℝ, ∀ (ψ₀ : ℝ) (plan : ℕ → ℝ), IsOptimalPlan θ δ κ σ ψ₀ plan →
      HasSum (discProfit θ δ κ σ ψ₀ plan) (c + d * ψ₀ + e * ψ₀ ^ 2) := by sorry

end PricingStars

