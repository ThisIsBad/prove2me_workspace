import Mathlib
import Definitions.Def_CommodityCPC_Model

namespace CommodityCPC

/-- **Eq. (6): the ex ante profit in the CC subgame**, Xing–Liu–Zhang–Zhao, *The Bright Side of
Price Volatility in Global Commodity Procurement*, SSRN 4717149 (2023-12-27), Management Science
(2024), doi:10.1287/mnsc.2023.00304, §4.2, eq. (6), p. 14. At every Bayesian Nash equilibrium `σ`
of the CC subgame, for a firm `i` with rival `j`,
`Π^CC_i = (a − μ_s)²/(2 + γ)² + (1 − ρθ)²[2 − γλ_j(1 + β)]²κ²λ_iσ_a²`.

**Formalization Note.** `Π` is the integral of the realized profit at `σ`, not this formula. -/
theorem eq_6 (p : Params) {θ : ℝ} (hθ : 0 < θ) (σ : Firm → ℝ → ℝ)
    (hσ : (p.game θ CC).IsBNE σ) (i : Firm) :
    p.exAnteProfit θ CC i σ =
      (p.a - p.μs) ^ 2 / (2 + p.γ) ^ 2 +
        (1 - p.ρ * θ) ^ 2 * (2 - p.γ * p.lam i.other * (1 + p.β)) ^ 2 * p.κ ^ 2 * p.lam i *
          p.σa ^ 2 := by sorry

end CommodityCPC

