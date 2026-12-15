import Mathlib

open MeasureTheory ProbabilityTheory

namespace ImpactInvesting.OmittedFactor

/-- Assumption (A2) of Lo & Zhang (p. 19), read as in (A.40) (p. 67): the 2N-vector (X, λ) is jointly
Gaussian with the exchangeable moments (22)–(23), normalised μ_x = 0, σ_x = 1 (p. 19). `lam` stands for
λ, `μlam` for μ_λ, `σlam` for σ_λ, `ρxlam` for ρ_{x,λ}, `ρx` for ρ_x, `ρlam` for ρ_λ and `ρxlamt` for
ρ̃_{x,λ}. Correlations are stated as covariances: with σ_x = 1, Corr(X_i, λ_j) = ρ means
Cov(X_i, λ_j) = ρ σ_λ, and Corr(λ_i, λ_j) = ρ_λ means Cov(λ_i, λ_j) = ρ_λ σ_λ². -/
structure IsA2 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (X lam : Fin N → Ω → ℝ) (μlam σlam ρxlam ρx ρlam ρxlamt : ℝ) : Prop where
  gaussian : HasGaussianLaw (fun ω => ((fun i => X i ω), (fun i => lam i ω))) P
  mean_X : ∀ i, P[X i] = 0
  var_X : ∀ i, Var[X i; P] = 1
  mean_lam : ∀ i, P[lam i] = μlam
  var_lam : ∀ i, Var[lam i; P] = σlam ^ 2
  cov_X_lam : ∀ i, cov[X i, lam i; P] = ρxlam * σlam
  cov_X_X : ∀ i j, i ≠ j → cov[X i, X j; P] = ρx
  cov_lam_lam : ∀ i j, i ≠ j → cov[lam i, lam j; P] = ρlam * σlam ^ 2
  cov_X_lam_cross : ∀ i j, i ≠ j → cov[X i, lam j; P] = ρxlamt * σlam

/-- The adjusted correlation (24) of Proposition 5 (p. 19): ρ_adj = (ρ_{x,λ} − ρ̃_{x,λ}) / (1 − ρ_x). -/
noncomputable def rhoAdj (ρxlam ρx ρxlamt : ℝ) : ℝ := (ρxlam - ρxlamt) / (1 - ρx)

end ImpactInvesting.OmittedFactor
