import Mathlib
import Definitions.Def_GPHigherGauge_Flatness_tau

open scoped Manifold ContDiff

namespace GPHigherGauge.Flatness

/-- `t(h) ∼ e^{a²τ(B)}`: a smooth map `t` with `t 1 = 1` carries the `a²`-coefficient of a curve
of zero velocity at the unit to its image under `τ = dt`.

Girelli, Pfeiffer, *Higher gauge theory — differential versus integral formulation*,
arXiv:hep-th/0309173v2, §3.3, Eq. (3.21), p. 16:
"The map τ: 𝔥 → 𝔤 is the infinitesimal version of the map t: H → G, t(h_µν) ∼ e^{a²τ(B_µν)}."

Let `G`, `H` be Lie groups, `t : H → G` smooth with `t 1 = 1`, and `c : ℝ → H` smooth at `0` with
`c 0 = 1` and velocity `0` at `0`. Then `t ∘ c` has velocity `0` at `0`, and its second
derivative at `0` in the chart of `G` at `1` is `τ` of the second derivative of `c` in the chart
of `H` at `1`.

**Formalization Note** Reading 2: "∼ e^{a²τ(B)}" is read as equality of the second-order
coefficients, given that the first-order coefficient vanishes; with `c = h_μν(x, ·)` and the
coefficient `B_μν = ½ c''(0)` this is `t(h_μν)`'s coefficient `τ(B_μν)`. Only smoothness of `t`
and `t 1 = 1` are assumed. -/
theorem tau_secondOrder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] [ChartedSpace F H] [Group H] [LieGroup 𝓘(ℝ, F) ∞ H]
    (t : H → G) (ht : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ t) (ht1 : t 1 = 1)
    (c : ℝ → H) (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ c 0) (hc0 : c 0 = 1)
    (hc' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c 0 = 0) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun a => t (c a)) 0 = 0 ∧
      deriv (deriv (fun a => extChartAt 𝓘(ℝ, E) (1 : G) (t (c a)))) 0 =
        tau t (deriv (deriv (fun a => extChartAt 𝓘(ℝ, F) (1 : H) (c a))) 0) := by sorry

end GPHigherGauge.Flatness

