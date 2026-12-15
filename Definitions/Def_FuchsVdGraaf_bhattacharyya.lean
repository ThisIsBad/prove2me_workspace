import Mathlib

namespace FuchsVdGraaf

/-- Fuchs and van de Graaf, arXiv:quant-ph/9712042v2, Definition 7, eq. (22), p.13: the
Bhattacharyya coefficient between two probability distributions,
`B(p₀, p₁) = ∑_{x∈X} √(p₀(x) p₁(x))`.

**Formalization Note.** This is the unsquared coefficient. `Real.sqrt` is applied to
`p₀(x) p₁(x) ≥ 0` for probability distributions. -/
noncomputable def bhattacharyya {X : Type} [Fintype X] (p0 p1 : X → ℝ) : ℝ :=
  ∑ x, Real.sqrt (p0 x * p1 x)

end FuchsVdGraaf
