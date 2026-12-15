import Definitions.Def_TerracedZonal_Excess_Constants

namespace TerracedZonal.Excess

open Real

/-- The homogeneous stretching cost of Lemma E.4, p. 28 (PDF 29), for a terrace whose `n`
rings have ideal populations `y : Fin n → ℝ`, as a function of a common real population `m`:
`F_α(m) = ∑_k (m - y_k)² / (y_k^{1-α} m^α)` (real powers, used at positive `y_k`, `m`). -/
noncomputable def Fcost (α : ℝ) {n : ℕ} (y : Fin n → ℝ) (m : ℝ) : ℝ :=
  ∑ k, (m - y k) ^ 2 / (y k ^ (1 - α) * m ^ α)

/-- `A(θ) = c_stretch C₀³ cos²θ / (24 N^{1/2} sin θ)`, eq. (31), p. 29 (PDF 30). -/
noncomputable def Acoef (N : ℕ) (θ : ℝ) : ℝ :=
  cStretch * C0 ^ 3 * Real.cos θ ^ 2 / (24 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.sin θ)

/-- `B_λ(θ) = λ y(θ) = ½ λ C₀ N^{1/2} sin θ`, eq. (32), p. 29 (PDF 30). -/
noncomputable def Bcoef (lam : ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  (1 / 2) * lam * C0 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.sin θ

/-- The minimal per-ring cost after (33), p. 29 (PDF 30), in its closed form
`f_λ(θ) = 3 (c_stretch λ² C₀⁵ / 384)^{1/3} (cos²θ sin θ)^{1/3} N^{1/6}`. -/
noncomputable def fLam (lam : ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  3 * (cStretch * lam ^ 2 * C0 ^ 5 / 384) ^ (1 / 3 : ℝ)
    * (Real.cos θ ^ 2 * Real.sin θ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ)

end TerracedZonal.Excess
