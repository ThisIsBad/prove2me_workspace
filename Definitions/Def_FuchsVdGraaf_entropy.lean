import Mathlib

namespace FuchsVdGraaf

/-- Fuchs and van de Graaf, arXiv:quant-ph/9712042v2, §4.4, p.15: the Shannon entropy
`H(p) = −∑_{x∈X} p(x) log p(x)` of a distribution on a finite set, in bits (the page's
`H(T) = 1` for a fair coin fixes base 2), with `0 log 0 = 0`.

**Formalization Note.** `Real.logb 2 0 = 0` gives the convention `0 log 0 = 0`. The body is that
of the published `WildeQIT.entropy`, written on a plain function `X → ℝ` instead of the
`WildeQIT.FinDist` structure so that it applies directly to outcome distributions of a POVM. -/
noncomputable def entropy {X : Type} [Fintype X] (p : X → ℝ) : ℝ :=
  -∑ x, p x * Real.logb 2 (p x)

end FuchsVdGraaf
