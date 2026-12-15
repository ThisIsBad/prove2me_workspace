import Mathlib
import Definitions.Def_CommodityCPC_Model

namespace CommodityCPC

/-- **Eqs. (7)–(8): the ex ante profits in the FC subgame**, Xing–Liu–Zhang–Zhao, *The Bright Side
of Price Volatility in Global Commodity Procurement*, SSRN 4717149 (2023-12-27), Management
Science (2024), doi:10.1287/mnsc.2023.00304, §4.2, eqs. (7)–(8), p. 14. At every Bayesian Nash
equilibrium `σ` of the FC subgame,
`Π^FC_A = [(2 − γ)a − 2w + γμ_s]²/(4 − γ²)² + [2 − (1 − ρθ)γλ_B(1 + β)]²κ²λ_Aσ_a²` and
`Π^FC_B = [(2 − γ)a − 2μ_s + γw]²/(4 − γ²)² + [2(1 − ρθ) − γλ_A(1 + β)]²κ²λ_Bσ_a²`.

**Formalization Note.** `Π` is the integral of the realized profit at `σ`, not these formulas. -/
theorem eq_7_8 (p : Params) {θ : ℝ} (hθ : 0 < θ) (σ : Firm → ℝ → ℝ)
    (hσ : (p.game θ FC).IsBNE σ) :
    p.exAnteProfit θ FC .A σ =
        ((2 - p.γ) * p.a - 2 * p.w + p.γ * p.μs) ^ 2 / (4 - p.γ ^ 2) ^ 2 +
          (2 - (1 - p.ρ * θ) * p.γ * p.lam .B * (1 + p.β)) ^ 2 * p.κ ^ 2 * p.lam .A * p.σa ^ 2 ∧
    p.exAnteProfit θ FC .B σ =
        ((2 - p.γ) * p.a - 2 * p.μs + p.γ * p.w) ^ 2 / (4 - p.γ ^ 2) ^ 2 +
          (2 * (1 - p.ρ * θ) - p.γ * p.lam .A * (1 + p.β)) ^ 2 * p.κ ^ 2 * p.lam .B * p.σa ^
            2 := by sorry

end CommodityCPC

