import Mathlib
import Definitions.Def_ParetoDDO_Setting
import Definitions.Def_ParetoDDO_Statistic
import Definitions.Def_ParetoDDO_ExpFamily

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ParetoDDO

/-- **The rate at the exponential tilt** (Sutter, Van Parys, Kuhn, arXiv:2010.06606v4, proof of Theorem 4.2,
pp.45–46, used in the proof of Theorem 4.3, p.47). Under Assumptions 4.1 and 4.2, for `θ₀, θ⋆₀ ∈ Θ`
with `s₀ = S∞(θ₀)` and `η = g(θ₀) − g(θ⋆₀)`, the tilt `η` attains the supremum in (4.4):
`I(s₀, θ⋆₀) = ⟨η, s₀⟩ − Λ(η, θ⋆₀)`. -/
theorem rate_at_tilt
    {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d)) (hP : IsAmbiguitySet P Θ)
    (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d)) (Sinf : Vec d → Vec d)
    (hS : IsStatistic ξ P Θ Ŝ S Sinf)
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g)
    (Λ : Vec d → Vec d → EReal) (h42 : IsLogMGFRegular P Θ Ŝ Λ)
    (θ₀ θ' : Vec d) (hθ₀ : θ₀ ∈ Θ) (hθ' : θ' ∈ Θ) :
    gartnerEllisRate Λ (Sinf θ₀) θ' =
      ((⟪g θ₀ - g θ', Sinf θ₀⟫ : ℝ) : EReal) - Λ (g θ₀ - g θ') θ' := by sorry

end ParetoDDO

