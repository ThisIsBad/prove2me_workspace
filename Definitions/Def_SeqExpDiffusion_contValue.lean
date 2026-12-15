import Mathlib

namespace SeqExpDiffusion

/-- The continuation-region solution
`C⁰ (1 − δ)^γ δ^{1−γ} + C¹ (1 − δ)^{1−γ} δ^γ = C⁰ (1 − δ)^γ / δ^{γ−1} + C¹ δ^γ / (1 − δ)^{γ−1}`,
Araman & Caldentey, *Diffusion Approximations for a Class of Sequential Testing Problems*, arXiv:2102.07030v3, displays (16), p.19, and (18), p.20.

**Formalization Note** Powers are `Real.rpow`; the formula is used only for `δ ∈ (0, 1)`, where both
bases are positive. -/
noncomputable def contValue (γ C₀ C₁ δ : ℝ) : ℝ :=
  C₀ * (1 - δ) ^ γ * δ ^ (1 - γ) + C₁ * (1 - δ) ^ (1 - γ) * δ ^ γ

end SeqExpDiffusion
