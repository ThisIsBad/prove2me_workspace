import Mathlib

open MeasureTheory

namespace RegevLWE.GaussConv

/-- The Gaussian function `ρ_s(x) = exp(-π ‖x / s‖²) = exp(-π ‖x‖² / s²)` on `ℝⁿ`
(Regev, J. ACM 2009, p. 34:15, Eq. (4)); the paper uses it for `s > 0`. -/
noncomputable def rho {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2)

/-- The shifted Gaussian `ρ_{s,c}(x) = ρ_s(x - c)` (p. 34:15). -/
noncomputable def rhoShift {n : ℕ} (s : ℝ) (c x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  rho s (x - c)

/-- The continuous Gaussian density `ν_s = ρ_s / sⁿ` on `ℝⁿ` (p. 34:15, Eq. (5)). -/
noncomputable def nu {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  rho s x / s ^ n

/-- The statistical distance `Δ(φ₁, φ₂) = ∫_{ℝⁿ} |φ₁(x) - φ₂(x)| dx` of two densities on `ℝⁿ`
(p. 34:14), with **no** factor `1/2` (its range on probability densities is `[0, 2]`).
It is a lower Lebesgue integral with values in `ℝ≥0∞`, so it never collapses to `0` on a
non-integrable difference. -/
noncomputable def statDist {n : ℕ} (φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal |φ₁ x - φ₂ x|

end RegevLWE.GaussConv
