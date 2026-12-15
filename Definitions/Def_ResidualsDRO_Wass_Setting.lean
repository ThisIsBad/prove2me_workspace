import Mathlib
import Definitions.Def_WassersteinDRO_Duality_wassersteinDistance
import Definitions.Def_WassersteinDRO_Duality_ambiguitySet
import Definitions.Def_WassersteinDRO_Duality_nominalRisk
import Definitions.Def_WassersteinDRO_Duality_worstCaseRisk
import Definitions.Def_WassersteinDRO_Duality_empiricalDistribution

open MeasureTheory

namespace ResidualsDRO.Wass

/-- Notation, p. 5: `proj_𝒴`, the orthogonal projection onto a nonempty closed convex set `𝒴`,
encoded as a map `proj` with the nearest-point property: `proj v ∈ 𝒴` and
`‖v - proj v‖ ≤ ‖v - y‖` for every `y ∈ 𝒴`. On a nonempty closed convex subset of a Euclidean
space such a map exists and is unique (Mathlib: `exists_norm_eq_iInf_of_complete_convex`). -/
def IsNearestPointProj {Y : Type*} [NormedAddCommGroup Y] (𝒴 : Set Y) (proj : Y → Y) : Prop :=
  ∀ v, proj v ∈ 𝒴 ∧ ∀ y ∈ 𝒴, ‖v - proj v‖ ≤ ‖v - y‖

/-- §2.1, p. 7: `P_{Y|X=x}`, the conditional distribution of `Y = f*(X) + ε` given `X = x`,
which (ε independent of X) is the law of `f*(x) + ε` with `ε ∼ P_ε`. -/
noncomputable def condLaw {X Y : Type*} [AddCommGroup Y] [MeasurableSpace Y]
    (Pε : Measure Y) (fstar : X → Y) (x : X) : Measure Y :=
  Pε.map (fun e => fstar x + e)

/-- (3), p. 7: the true objective `g(z; x) = E[c(z, f*(x) + ε)]`, expectation under `P_ε`. -/
noncomputable def trueObjective {X Y Z : Type*} [AddCommGroup Y] [MeasurableSpace Y]
    (Pε : Measure Y) (fstar : X → Y) (c : Z → Y → ℝ) (x : X) (z : Z) : ℝ :=
  ∫ e, c z (fstar x + e) ∂Pε

/-- §2.2, p. 7: the empirical residual `ε̂ⁱ_n = yⁱ - f̂_n(xⁱ)` of the regression estimate `fhat`
on the data `(yⁱ, xⁱ)`, where `yⁱ = f*(xⁱ) + εⁱ` (model of §2.1). -/
def residual {X Y : Type*} [AddCommGroup Y] {n : ℕ} (fstar fhat : X → Y) (xs : Fin n → X)
    (eps : Fin n → Y) (i : Fin n) : Y :=
  (fstar (xs i) + eps i) - fhat (xs i)

/-- (6), p. 8: `ε̃ⁱ_n(x) := (f̂_n(x) + ε̂ⁱ_n) - (f*(x) + εⁱ)`. -/
def epsTilde {X Y : Type*} [AddCommGroup Y] {n : ℕ} (fstar fhat : X → Y) (xs : Fin n → X)
    (eps : Fin n → Y) (x : X) (i : Fin n) : Y :=
  (fhat x + residual fstar fhat xs eps i) - (fstar x + eps i)

/-- p. 8: the true empirical distribution `P*_n(x) := (1/n) Σᵢ δ_{f*(x) + εⁱ}`. -/
noncomputable def trueEmpirical {X Y : Type*} [AddCommGroup Y] [MeasurableSpace Y] {n : ℕ}
    (fstar : X → Y) (eps : Fin n → Y) (x : X) : Measure Y :=
  WassersteinDRO.Duality.empiricalDistribution (fun i => fstar x + eps i)

/-- p. 8: the estimated empirical distribution
`P̂^ER_n(x) := (1/n) Σᵢ δ_{proj_𝒴(f̂_n(x) + ε̂ⁱ_n)}`. -/
noncomputable def erEmpirical {X Y : Type*} [AddCommGroup Y] [MeasurableSpace Y] {n : ℕ}
    (proj : Y → Y) (fstar fhat : X → Y) (xs : Fin n → X) (eps : Fin n → Y) (x : X) :
    Measure Y :=
  WassersteinDRO.Duality.empiricalDistribution
    (fun i => proj (fhat x + residual fstar fhat xs eps i))

/-- pp. 13–14: the power mean `((1/n) Σᵢ vᵢ^p)^{1/p}` of nonnegative reals `v₁, …, v_n`. -/
noncomputable def powerMean {n : ℕ} (p : ℝ) (v : Fin n → ℝ) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i, v i ^ p) ^ (1 / p)

/-- (8), p. 9, with the Wasserstein ambiguity set of p. 10:
`v̂^DRO_n(x) = min_{z ∈ 𝒵} sup_{Q ∈ P(𝒴), d_{W,p}(Q, P̂^ER_n(x)) ≤ ζ} E_{Y∼Q}[c(z, Y)]`,
in `EReal` (`⊤` if `𝒵 = ∅`). The worst-case risk counts the `Q` under which `c(z, ·)` is
integrable. -/
noncomputable def erDROValue {Y Z : Type*} [NormedAddCommGroup Y] [MeasurableSpace Y]
    (𝒵 : Set Z) (c : Z → Y → ℝ) (ζ p : ℝ) (𝒴 : Set Y) (PER : Measure Y) : EReal :=
  ⨅ z ∈ 𝒵, WassersteinDRO.Duality.worstCaseRisk ζ p 𝒴 PER (c z)

end ResidualsDRO.Wass
