import Mathlib
import Definitions.Def_CommodityCPC_Model

namespace CommodityCPC

open MeasureTheory

/-- **Lemma 2(b): the unique equilibrium of the CC subgame**, Xing–Liu–Zhang–Zhao, *The Bright Side
of Price Volatility in Global Commodity Procurement*, SSRN 4717149 (2023-12-27), Management
Science (2024), doi:10.1287/mnsc.2023.00304, Lemma 2(b), eq. (2), p. 12. The profile
`q_i = (a − μ_s)/(2 + γ) + (1 − ρθ)[2 − γλ_j(1 + β)]κλ_i f_i` is a Bayesian Nash equilibrium of the
CC subgame, and every equilibrium plays these quantities.

**Formalization Note.** Uniqueness is `P`-almost sure on the quantities `σ i (f_i)`: as functions
on `ℝ`, two equilibrium strategies may differ on a Lebesgue-null set. Strategies are unrestricted
in sign. -/
theorem lemma_2_b (p : Params) {θ : ℝ} (hθ : 0 < θ) :
    (p.game θ CC).IsBNE (fun i x =>
      (p.a - p.μs) / (2 + p.γ) +
        (1 - p.ρ * θ) * (2 - p.γ * p.lam i.other * (1 + p.β)) * p.κ * p.lam i * x) ∧
    ∀ σ, (p.game θ CC).IsBNE σ → ∀ i,
      (fun ω => σ i (p.signal i ω)) =ᵐ[P] fun ω =>
        (p.a - p.μs) / (2 + p.γ) +
          (1 - p.ρ * θ) * (2 - p.γ * p.lam i.other * (1 + p.β)) * p.κ * p.lam i *
            p.signal i ω := by sorry

end CommodityCPC

