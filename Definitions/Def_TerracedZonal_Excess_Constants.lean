import Mathlib

namespace TerracedZonal.Excess

open Real

/-- Stretching stiffness `c_stretch = 1/4`, eq. (5), p. 6 (PDF 7). -/
noncomputable def cStretch : ℝ := 1 / 4

/-- Nearest-neighbour seam price `c_step = log (1 + e^{-π√3})`, eq. (6), p. 7 (PDF 8). -/
noncomputable def cStep : ℝ := Real.log (1 + Real.exp (-(π * Real.sqrt 3)))

/-- All-pairs seam cost `c_seam = ∑_{d ≥ 1} d · log (1 - (-1)^d e^{-π√3 d})`, p. 10 (PDF 11).
The index is shifted, `d = n + 1` for `n : ℕ`. The series is absolutely summable
(its terms are `O(d e^{-π√3 d})`), so `tsum` is its sum. -/
noncomputable def cSeam : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) *
    Real.log (1 - (-1 : ℝ) ^ (n + 1) * Real.exp (-(π * Real.sqrt 3 * ((n : ℝ) + 1))))

/-- `C₀ = √(2π√3)`, below (29), p. 29 (PDF 30). -/
noncomputable def C0 : ℝ := Real.sqrt (2 * π * Real.sqrt 3)

/-- `B(2/3, 5/6) = Γ(2/3) Γ(5/6) / Γ(3/2)`, below (29), p. 29 (PDF 30). -/
noncomputable def betaB : ℝ := Real.Gamma (2 / 3) * Real.Gamma (5 / 6) / Real.Gamma (3 / 2)

/-- `C(λ) = (3/C₀) (c_stretch λ² C₀⁵ / 384)^{1/3} B(2/3, 5/6)`, eq. (29), p. 29 (PDF 30).
The base of the real power is `≥ 0` for every real `λ`. -/
noncomputable def Cfun (lam : ℝ) : ℝ :=
  (3 / C0) * (cStretch * lam ^ 2 * C0 ^ 5 / 384) ^ (1 / 3 : ℝ) * betaB

/-- `C₁ = ⅓ (1 + 2 c_seam / c_step) C(c_step)`, eq. (29), p. 29 (PDF 30). -/
noncomputable def C1 : ℝ := (1 / 3) * (1 + 2 * cSeam / cStep) * Cfun cStep

end TerracedZonal.Excess
