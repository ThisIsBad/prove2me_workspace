import Mathlib

open scoped Manifold ContDiff

namespace GPHigherGauge.Flatness

/-- The infinitesimal map `τ = dt : 𝔥 → 𝔤` of the crossed-module homomorphism `t : H → G`.

Girelli, Pfeiffer, *Higher gauge theory — differential versus integral formulation*,
arXiv:hep-th/0309173v2, §3.1, p. 14 ("the derivative τ = dt") and §3.3, Eq. (3.21), p. 16:
"The map τ: 𝔥 → 𝔤 is the infinitesimal version of the map t: H → G, t(h_µν) ∼ e^{a²τ(B_µν)}."

`τ` is the manifold derivative of `t` at the unit `1 ∈ H`.

**Formalization Note** When `t 1 = 1` (part of every crossed module) the codomain
`T_{t 1}G` is `T₁G = 𝔤`; both are definitionally the model space, so the map is typed
`𝔥 →L[ℝ] 𝔤` throughout. -/
noncomputable def tau {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] [ChartedSpace F H] [Group H] (t : H → G) :
    GroupLieAlgebra 𝓘(ℝ, F) H →L[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G :=
  mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) t 1

end GPHigherGauge.Flatness
