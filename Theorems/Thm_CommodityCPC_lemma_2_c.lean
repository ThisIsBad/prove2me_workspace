import Mathlib
import Definitions.Def_CommodityCPC_Model

namespace CommodityCPC

open MeasureTheory

/-- **Lemma 2(c): the unique equilibrium of the FC subgame, and of the CF subgame**,
Xing–Liu–Zhang–Zhao, *The Bright Side of Price Volatility in Global Commodity Procurement*, SSRN
4717149 (2023-12-27), Management Science (2024), doi:10.1287/mnsc.2023.00304, Lemma 2(c),
eqs. (3)–(4), p. 12. In the FC subgame the profile
`q_A = ((2 − γ)a − 2w + γμ_s)/(4 − γ²) + [2 − (1 − ρθ)γλ_B(1 + β)]κλ_A f_A`,
`q_B = ((2 − γ)a − 2μ_s + γw)/(4 − γ²) + [2(1 − ρθ) − γλ_A(1 + β)]κλ_B f_B`
is a Bayesian Nash equilibrium and every equilibrium plays these quantities. The same holds in the
CF subgame for the profile obtained by exchanging the firms.

**Formalization Note.** The paper's "unique Bayesian Nash equilibrium for each Cournot subgame"
covers CF, for which it prints no formula; the CF formulas are the exchange of `A` and `B` in
(3)–(4). Uniqueness is `P`-almost sure on the quantities. Strategies are unrestricted in sign. -/
theorem lemma_2_c (p : Params) {θ : ℝ} (hθ : 0 < θ) :
    ((p.game θ FC).IsBNE (fun i x =>
        match i with
        | .A => ((2 - p.γ) * p.a - 2 * p.w + p.γ * p.μs) / (4 - p.γ ^ 2) +
            (2 - (1 - p.ρ * θ) * p.γ * p.lam .B * (1 + p.β)) * p.κ * p.lam .A * x
        | .B => ((2 - p.γ) * p.a - 2 * p.μs + p.γ * p.w) / (4 - p.γ ^ 2) +
            (2 * (1 - p.ρ * θ) - p.γ * p.lam .A * (1 + p.β)) * p.κ * p.lam .B * x) ∧
      ∀ σ, (p.game θ FC).IsBNE σ →
        (fun ω => σ .A (p.signal .A ω)) =ᵐ[P] (fun ω =>
          ((2 - p.γ) * p.a - 2 * p.w + p.γ * p.μs) / (4 - p.γ ^ 2) +
            (2 - (1 - p.ρ * θ) * p.γ * p.lam .B * (1 + p.β)) * p.κ * p.lam .A * p.signal .A ω) ∧
        (fun ω => σ .B (p.signal .B ω)) =ᵐ[P] (fun ω =>
          ((2 - p.γ) * p.a - 2 * p.μs + p.γ * p.w) / (4 - p.γ ^ 2) +
            (2 * (1 - p.ρ * θ) - p.γ * p.lam .A * (1 + p.β)) * p.κ * p.lam .B * p.signal .B ω)) ∧
    ((p.game θ CF).IsBNE (fun i x =>
        match i with
        | .A => ((2 - p.γ) * p.a - 2 * p.μs + p.γ * p.w) / (4 - p.γ ^ 2) +
            (2 * (1 - p.ρ * θ) - p.γ * p.lam .B * (1 + p.β)) * p.κ * p.lam .A * x
        | .B => ((2 - p.γ) * p.a - 2 * p.w + p.γ * p.μs) / (4 - p.γ ^ 2) +
            (2 - (1 - p.ρ * θ) * p.γ * p.lam .A * (1 + p.β)) * p.κ * p.lam .B * x) ∧
      ∀ σ, (p.game θ CF).IsBNE σ →
        (fun ω => σ .A (p.signal .A ω)) =ᵐ[P] (fun ω =>
          ((2 - p.γ) * p.a - 2 * p.μs + p.γ * p.w) / (4 - p.γ ^ 2) +
            (2 * (1 - p.ρ * θ) - p.γ * p.lam .B * (1 + p.β)) * p.κ * p.lam .A * p.signal .A ω) ∧
        (fun ω => σ .B (p.signal .B ω)) =ᵐ[P] (fun ω =>
          ((2 - p.γ) * p.a - 2 * p.w + p.γ * p.μs) / (4 - p.γ ^ 2) +
            (2 - (1 - p.ρ * θ) * p.γ * p.lam .A * (1 + p.β)) * p.κ * p.lam .B * p.signal .B ω)) := by sorry

end CommodityCPC

