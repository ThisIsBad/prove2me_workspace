import Mathlib
import Definitions.Def_CommodityCPC_Model

namespace CommodityCPC

/-- **Proposition 1: equilibrium profits fall and then rise in the price volatility**,
Xing–Liu–Zhang–Zhao, *The Bright Side of Price Volatility in Global Commodity Procurement*, SSRN
4717149 (2023-12-27), Management Science (2024), doi:10.1287/mnsc.2023.00304, Proposition 1 and
eq. (9), p. 15. Let `ρ > 0`, and hold every parameter except `θ` fixed.

* An equilibrium of the CC and of the FC subgame exists at every `θ > 0`.
* (a) In the CC subgame, for a firm `i` with rival `j`, comparing any equilibrium at `θ1` with any
  equilibrium at `θ2`, `0 < θ1 < θ2`: if `1/ρ ≤ θ1` then `Π_i` is weakly higher at `θ2`, and
  strictly higher when `γλ_j(1 + β) ≠ 2`; if `θ2 ≤ 1/ρ` then `Π_i` is weakly lower at `θ2`, and
  strictly lower when `γλ_j(1 + β) ≠ 2`.
* (b) In the FC subgame with `γ ≠ 0`, `Π_A` is strictly higher at `θ2` if `θ^T_A ≤ θ1` and strictly
  lower if `θ2 ≤ θ^T_A`, and likewise for `Π_B` and `θ^T_B`.

**Formalization Note.** `Π^k_i` is the ex ante profit at an equilibrium. Rather than choose one,
the statement compares any two, and the first clause keeps the comparisons from being vacuous.
The strict claims of (a) carry the hypothesis `γλ_j(1 + β) ≠ 2`, because at equality `Π^CC_i` is
constant in `θ`. The thresholds of (9) divide by `ργλ_B(1 + β) > 0` in (b) and by `2ρ > 0`; they
do not depend on `θ`. -/
theorem proposition_1 (p : Params) (hρ : 0 < p.ρ) :
    (∀ θ : ℝ, 0 < θ → (∃ σ, (p.game θ CC).IsBNE σ) ∧ ∃ σ, (p.game θ FC).IsBNE σ) ∧
    (∀ (i : Firm) (θ1 θ2 : ℝ) (σ1 σ2 : Firm → ℝ → ℝ), 0 < θ1 → θ1 < θ2 →
      (p.game θ1 CC).IsBNE σ1 → (p.game θ2 CC).IsBNE σ2 →
      (1 / p.ρ ≤ θ1 →
        p.exAnteProfit θ1 CC i σ1 ≤ p.exAnteProfit θ2 CC i σ2 ∧
        (p.γ * p.lam i.other * (1 + p.β) ≠ 2 →
          p.exAnteProfit θ1 CC i σ1 < p.exAnteProfit θ2 CC i σ2)) ∧
      (θ2 ≤ 1 / p.ρ →
        p.exAnteProfit θ2 CC i σ2 ≤ p.exAnteProfit θ1 CC i σ1 ∧
        (p.γ * p.lam i.other * (1 + p.β) ≠ 2 →
          p.exAnteProfit θ2 CC i σ2 < p.exAnteProfit θ1 CC i σ1))) ∧
    (p.γ ≠ 0 → ∀ (θ1 θ2 : ℝ) (σ1 σ2 : Firm → ℝ → ℝ), 0 < θ1 → θ1 < θ2 →
      (p.game θ1 FC).IsBNE σ1 → (p.game θ2 FC).IsBNE σ2 →
      (p.θTA ≤ θ1 → p.exAnteProfit θ1 FC .A σ1 < p.exAnteProfit θ2 FC .A σ2) ∧
      (θ2 ≤ p.θTA → p.exAnteProfit θ2 FC .A σ2 < p.exAnteProfit θ1 FC .A σ1) ∧
      (p.θTB ≤ θ1 → p.exAnteProfit θ1 FC .B σ1 < p.exAnteProfit θ2 FC .B σ2) ∧
      (θ2 ≤ p.θTB → p.exAnteProfit θ2 FC .B σ2 < p.exAnteProfit θ1 FC .B σ1)) := by sorry

end CommodityCPC

