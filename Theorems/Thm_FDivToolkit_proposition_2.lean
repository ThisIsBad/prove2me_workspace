import Definitions.Def_FDivToolkit_IsRefModel
import Definitions.Def_FDivToolkit_IsAdmissibleH
import Definitions.Def_FDivToolkit_fDiv
import Definitions.Def_FDivToolkit_Fh

open MeasureTheory Filter Set
open scoped ENNReal

namespace FDivToolkit

/-- Proposition 2, Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020), p.11. Let `θ > 1`. Assume
`F(0) < ∞` and `lim sup_{|x|→∞} H(ϕ(x)) 1_𝓢(x)/|x|^θ < ∞`, where `ϕ = −log f`. Let η be a distribution
on `𝓢`, absolutely continuous with respect to ν, with density `g`. Suppose
`∫_{𝓢∩[−r,r]} F(g(x)/f(x)) f(x) dx < ∞` for all `r ∈ (0, ∞)`, `lim sup_{|x|→∞} g(x) < 1` and
`∫_𝓢 |x|^θ g(x) dx < ∞`. Then `D_F(η|ν) < ∞`.

**Formalization Note.** The paper's `ϕ` is `+∞` where `f = 0`, and the expression in its lim sup is `0`
off `𝓢` (footnote 11). So the lim sup condition says: for `x ∈ 𝓢` with `|x|` large, `f x > 0` and
`H(ϕ(x)) ≤ C |x|^θ`. The radius of the paper's `[−k, k]` is written `r`. -/
theorem proposition_2 {H f g : ℝ → ℝ} {θ : ℝ} (hH : IsAdmissibleH H) (hf : IsRefModel f)
    (hθ : 1 < θ) (hF0 : F0 H < ⊤)
    (hϕ : ∃ C x₀ : ℝ, ∀ x ∈ refSupport f, x₀ ≤ |x| →
      0 < f x ∧ H (-Real.log (f x)) ≤ C * |x| ^ θ)
    (hg : IsDensity g) (hac : densityMeasure g ≪ densityMeasure f)
    (hloc : ∀ r : ℝ, 0 < r → ∫⁻ x in refSupport f ∩ Icc (-r) r, divIntegrand (Fbar H) f g x < ⊤)
    (hgtail : ∃ c : ℝ, c < 1 ∧ ∀ᶠ x in cocompact ℝ, g x ≤ c)
    (hmom : ∫⁻ x in refSupport f, ENNReal.ofReal (|x| ^ θ * g x) < ⊤) :
    fDiv (Fbar H) f g < ⊤ := by sorry

end FDivToolkit

