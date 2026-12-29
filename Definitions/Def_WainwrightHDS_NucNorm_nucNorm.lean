import Mathlib
import Definitions.Def_WainwrightHDS_NucNorm_singVal

namespace WainwrightHDS.NucNorm

/-- **Nuclear norm** `|||Θ|||_nuc = Σ_{j=1}^{d'} σ_j(Θ)`, `d' = min{d₁, d₂}`.
Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University
Press 2019, p. 268 (PDF p. 288), Eq. (9.19), and p. 313 (PDF p. 333), Eq. (10.5).

Formalization Note: the book's `j = 1, …, d'` is `j ∈ Finset.range (min d₁ d₂)` with 0-based
`singVal`. -/
noncomputable def nucNorm {d₁ d₂ : ℕ} (Θ : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  ∑ j ∈ Finset.range (min d₁ d₂), singVal j Θ

end WainwrightHDS.NucNorm
