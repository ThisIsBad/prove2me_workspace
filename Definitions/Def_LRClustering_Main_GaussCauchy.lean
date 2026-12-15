import Mathlib

/-!
# The Gaussian-damped Cauchy integral of Lemma 1

Nachtergaele and Sims, arXiv:math-ph/0506030v3, Lemma 1, p. 9, Eq. (50).
-/

noncomputable section

namespace LRClustering.Main

/-- The truncated Gaussian-damped Cauchy integral on the left of Eq. (50) (p. 9):
`(1/(2πi)) ∫_{−T}^{T} e^{iEt} e^{−αt²} / (t − z) dt`, for `E ∈ ℝ`, `α > 0`, `T > 0` and
`Im z > 0` (then `t − z ≠ 0` on the real axis and the integrand is continuous). -/
def gaussCauchyTrunc (E α : ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) *
    ∫ t in (-T)..T, Complex.exp (Complex.I * E * t) * Real.exp (-(α * t ^ 2)) / ((t : ℂ) - z)

/-- The right-hand side of Eq. (50) (p. 9): `(1/(2√(πα))) ∫_0^∞ e^{iwz} e^{−(w−E)²/(4α)} dw`.
For `Im z > 0` (or `Im z ≥ 0`) the integrand is bounded by the Gaussian `e^{−(w−E)²/(4α)}`, so the
integral converges absolutely. -/
def gaussCauchyLimit (E α : ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * Real.sqrt (Real.pi * α)) : ℝ) *
    ∫ w in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * w * z) * Real.exp (-((w - E) ^ 2 / (4 * α)))

end LRClustering.Main
