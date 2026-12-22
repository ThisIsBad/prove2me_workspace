import Mathlib
import Definitions.Def_SilverRateSC_envSupp
import Definitions.Def_SilverRateSC_repairPhi

namespace SilverRateSC

/-- The outgoing threshold of the bridge, `ℓ_{i+1} = D_i η_i / 2` (p. 16). -/
noncomputable def bridgeEll (κ : ℝ) (hs : List ℝ) (ℓ D : ℝ) : ℝ := D * etaGap κ hs ℓ D / 2

/-- The triangle `K_△ = conv{0, (δ_H, −δ_H), (δ_H, 0)}` (p. 16). -/
noncomputable def bridgeK (κ : ℝ) (hs : List ℝ) (ℓ D : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {0, !₂[deltaH κ hs ℓ D, -deltaH κ hs ℓ D], !₂[deltaH κ hs ℓ D, 0]}

/-- **The bridging component** (§3.3): with `δ_H` from (13), `ℓ_{i+1} = D_i η_i / 2`,
`K_△ = conv{0, (δ_H, −δ_H), (δ_H, 0)}` and
`Φ_i(X, Y) = max_{g ∈ K_△} {⟨g, (X − ℓ_i − ℓ_{i+1}, Y − ℓ_{i+1})⟩ − ½‖g‖²}`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, §3.3, p. 16.

**Formalization Note** The max is `envSupp K_△` (a real supremum over the compact nonempty
triangle, hence a maximum). `hs` are the gap stepsizes, `ℓ = ℓ_i`, `D = D_i`. -/
noncomputable def bridgePhi (κ : ℝ) (hs : List ℝ) (ℓ D : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  envSupp (bridgeK κ hs ℓ D)
    !₂[z 0 - ℓ - bridgeEll κ hs ℓ D, z 1 - bridgeEll κ hs ℓ D]

end SilverRateSC
