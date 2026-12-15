import Definitions.Def_TerracedZonal_Excess_ContinuumCosts

namespace TerracedZonal.Excess

open Real

/-- App. E.4, display after (33), p. 29 (PDF 30):
`∫₀^π (cos²θ sin θ)^{1/3} dθ = B(2/3, 5/6)`; for every `λ > 0` and `N ≥ 1`,
`f_λ(θ) = 3 (A(θ) B_λ(θ)² / 4)^{1/3}` on `(0, π)` and
`∫₀^π f_λ(θ) (N^{1/2}/C₀) dθ = C(λ) N^{2/3}`. -/
theorem eq_E4_beta_integral :
    (∫ θ in (0 : ℝ)..π, (Real.cos θ ^ 2 * Real.sin θ) ^ (1 / 3 : ℝ)) = betaB ∧
    ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 0 < N →
      (∀ θ ∈ Set.Ioo (0 : ℝ) π,
        fLam lam N θ = 3 * (Acoef N θ * Bcoef lam N θ ^ 2 / 4) ^ (1 / 3 : ℝ)) ∧
      (∫ θ in (0 : ℝ)..π, fLam lam N θ * ((N : ℝ) ^ (1 / 2 : ℝ) / C0))
        = Cfun lam * (N : ℝ) ^ (2 / 3 : ℝ) := by sorry

end TerracedZonal.Excess

