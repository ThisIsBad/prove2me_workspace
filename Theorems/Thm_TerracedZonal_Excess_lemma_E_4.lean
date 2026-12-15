import Definitions.Def_TerracedZonal_Excess_ContinuumCosts

namespace TerracedZonal.Excess

/-- Lemma E.4, p. 28 (PDF 29). (a) For every `α ∈ ℝ` and every `r ∈ (0,1)` there is a constant
`C`, depending only on `α` and `r`, such that for every terrace of `n ≥ 1` rings with ideal
populations `y_k = ȳ + δ_k`, `ȳ > 0`, `∑ δ_k = 0`, `|δ_k| ≤ r ȳ`, the cost `F_α` is
differentiable at `ȳ` and
`|F_α'(ȳ) - (2 - 3α) ∑ δ_k²/ȳ²| ≤ C ∑ |δ_k|³/ȳ³`.
(b) The derivative at the arithmetic mean vanishes through second order in `δ_k/ȳ`
(i.e. is bounded by a constant times `∑ |δ_k|³/ȳ³`, uniformly as in (a)) if and only if
`α = 2/3`. -/
theorem lemma_E_4 :
    (∀ α r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ (n : ℕ), 0 < n → ∀ (ybar : ℝ) (δ : Fin n → ℝ),
      0 < ybar → ∑ k, δ k = 0 → (∀ k, |δ k| ≤ r * ybar) →
        DifferentiableAt ℝ (Fcost α (fun k => ybar + δ k)) ybar ∧
        |deriv (Fcost α (fun k => ybar + δ k)) ybar - (2 - 3 * α) * ∑ k, δ k ^ 2 / ybar ^ 2|
          ≤ C * ∑ k, |δ k| ^ 3 / ybar ^ 3) ∧
    (∀ α : ℝ, α = 2 / 3 ↔
      ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ (n : ℕ), 0 < n → ∀ (ybar : ℝ) (δ : Fin n → ℝ),
        0 < ybar → ∑ k, δ k = 0 → (∀ k, |δ k| ≤ r * ybar) →
          |deriv (Fcost α (fun k => ybar + δ k)) ybar| ≤ C * ∑ k, |δ k| ^ 3 / ybar ^ 3) := by sorry

end TerracedZonal.Excess

