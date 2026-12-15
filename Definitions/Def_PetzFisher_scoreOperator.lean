import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Bridge50_P31
import Definitions.Def_PetzFisher_partialDeriv

namespace PetzFisher

/-- The quantum score operator (logarithmic derivative) `L^f_i(θ) := (𝕁^f_{ρ(θ)})^{-1}(∂_{θ_i} ρ(θ))`
(Petz–Ghinea, *Introduction to quantum Fisher information*, arXiv:1008.2417v1, §2, eq. (25), p.14:
"The quantum score operators (or logarithmic derivatives) are defined as
`L^f_i(θ) := (𝕁^f_{ρ(θ)})^{-1}(∂_{θ_i} ρ(θ))` (1 ≤ i ≤ m)"; the printed range `1 ≤ i ≤ m` is a slip
for `1 ≤ i ≤ k`, the dimension of the parameter).

**Formalization Note.** `(𝕁^f_D)^{-1}` is the published `Bridge50.P31.inverseMetric f D`, i.e.
`B ↦ Σ_{u,v} (v f(u/v))^{-1} P_u B P_v` over the distinct eigenvalues of `D`, which is the mapping
`(1/f)(𝕃_D ℝ_D^{-1}) ℝ_D^{-1}` of p.8. The parameter `θ` ranges over `ℝᵏ = Fin k → ℝ`, and
`∂_{θ_i} ρ(θ)` is the entrywise `PetzFisher.partialDeriv`. -/
noncomputable def scoreOperator {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} (f : ℝ → ℝ)
    (ρ : (Fin k → ℝ) → Matrix I I ℂ) (θ : Fin k → ℝ) (i : Fin k) : Matrix I I ℂ :=
  QAlgorithms.Papers.Independent.Bridge50.P31.inverseMetric f (ρ θ) (partialDeriv ρ θ i)

end PetzFisher
