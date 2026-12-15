import Mathlib

namespace SeqExpDiffusion

/-- The exponent `γ := (1 + √(1 + 8r/σ̃²))/2` of (16), Araman & Caldentey, *Diffusion Approximations for a Class of Sequential Testing Problems*, arXiv:2102.07030v3, display (16), p.19, and
Proposition 5, p.20. -/
noncomputable def gammaOf (r σ : ℝ) : ℝ := (1 + Real.sqrt (1 + 8 * r / σ ^ 2)) / 2

end SeqExpDiffusion
