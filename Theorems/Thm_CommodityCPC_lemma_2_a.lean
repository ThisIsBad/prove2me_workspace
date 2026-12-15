import Mathlib
import Definitions.Def_CommodityCPC_Model

namespace CommodityCPC

open MeasureTheory

/-- **Lemma 2(a): the unique equilibrium of the FF subgame**, Xing–Liu–Zhang–Zhao, *The Bright Side
of Price Volatility in Global Commodity Procurement*, SSRN 4717149 (2023-12-27), Management
Science (2024), doi:10.1287/mnsc.2023.00304, Lemma 2(a), eq. (1), p. 12. The profile
`q_i = (a − w)/(2 + γ) + [2 − γλ_j(1 + β)]κλ_i f_i` is a Bayesian Nash equilibrium of the FF
subgame, and every equilibrium plays these quantities.

**Formalization Note.** Uniqueness is `P`-almost sure on the quantities `σ i (f_i)`: as functions
on `ℝ`, two equilibrium strategies may differ on a Lebesgue-null set. Strategies are unrestricted
in sign. -/
theorem lemma_2_a (p : Params) {θ : ℝ} (hθ : 0 < θ) :
    (p.game θ FF).IsBNE (fun i x =>
      (p.a - p.w) / (2 + p.γ) + (2 - p.γ * p.lam i.other * (1 + p.β)) * p.κ * p.lam i * x) ∧
    ∀ σ, (p.game θ FF).IsBNE σ → ∀ i,
      (fun ω => σ i (p.signal i ω)) =ᵐ[P] fun ω =>
        (p.a - p.w) / (2 + p.γ) +
          (2 - p.γ * p.lam i.other * (1 + p.β)) * p.κ * p.lam i * p.signal i ω := by sorry

end CommodityCPC

