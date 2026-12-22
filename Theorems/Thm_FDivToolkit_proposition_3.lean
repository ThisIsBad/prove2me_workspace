import Definitions.Def_FDivToolkit_IsRefModel
import Definitions.Def_FDivToolkit_IsAdmissibleH
import Definitions.Def_FDivToolkit_fDiv
import Definitions.Def_FDivToolkit_Fh

open MeasureTheory Filter Set
open scoped ENNReal

namespace FDivToolkit

/-- Proposition 3, Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020), p.11. Let `θ > 1` and
`t ∈ (1, θ)`. Assume `F(0) < ∞`, that `(x̂, ∞) ⊂ 𝓢` for some `x̂ ∈ (0, ∞)`, that `H` is continuously
differentiable on `(ỹ, ∞)` for some `ỹ ∈ (1, ∞)`, that `lim sup_{y→∞} H′(y)/H(y) < ∞`, and that
`lim inf_{x→∞} H(ϕ(x) − (t+1) log x − c)/x^t > 0` for all `c ∈ (0, ∞)`. Let η be a distribution on `𝓢`,
absolutely continuous with respect to ν, with density `g`. Suppose `lim inf_{x→∞} x^{t+1} g(x) > 0`
and `lim_{x→∞} g(x)/f(x) = ∞`. Then `D_F(η|ν) = +∞`.

**Formalization Note.** The paper's `ϕ = −log f` is `+∞` where `f = 0`, where the quotient in the
lim inf condition is `+∞`; hence the alternative `f x = 0`. The condition `g/f → ∞` is written
without a quotient, as `M * f x < g x` eventually for every `M`. -/
theorem proposition_3 {H f g : ℝ → ℝ} {θ t : ℝ} (hH : IsAdmissibleH H) (hf : IsRefModel f)
    (hθ : 1 < θ) (ht : t ∈ Ioo 1 θ) (hF0 : F0 H < ⊤)
    (hS : ∃ xhat : ℝ, 0 < xhat ∧ Ioi xhat ⊆ refSupport f)
    (hC1 : ∃ ytilde : ℝ, 1 < ytilde ∧ ContDiffOn ℝ 1 H (Ioi ytilde))
    (hC : ∃ C : ℝ, ∀ᶠ y in atTop, deriv H y ≤ C * H y)
    (hϕ : ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in atTop,
      f x = 0 ∨ ε * x ^ t ≤ H (-Real.log (f x) - (t + 1) * Real.log x - c))
    (hg : IsDensity g) (hac : densityMeasure g ≪ densityMeasure f)
    (hgtail : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in atTop, δ ≤ x ^ (t + 1) * g x)
    (hratio : ∀ M : ℝ, ∀ᶠ x in atTop, M * f x < g x) :
    fDiv (Fbar H) f g = ⊤ := by sorry

end FDivToolkit

