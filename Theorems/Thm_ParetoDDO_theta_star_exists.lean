import Mathlib
import Definitions.Def_ParetoDDO_Setting
import Definitions.Def_ParetoDDO_Statistic
import Definitions.Def_ParetoDDO_RateFunction
import Definitions.Def_ParetoDDO_DRPredictor

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ParetoDDO

/-- **The model `θ⋆₀` in the proof of Theorem 4.3** (Sutter, Van Parys, Kuhn, arXiv:2010.06606v4, p.46, reusing the
beginning of Step 2 of the proof of Theorem 3.1, (D.2)–(D.4), p.41). Under Assumptions 2.1, 2.2 and
3.1 and `r > 0`: for every `θ₀ ∈ Θ`, `x₀ ∈ X` and `ε > 0`, with `s₀ = S∞(θ₀)`, there is `θ⋆₀ ∈ Θ`
with `I(s₀, θ⋆₀) < r` and `c̃⋆(x₀, s₀) < c(x₀, θ⋆₀) + ε`. -/
theorem theta_star_exists
    {Ω : Type*} [MeasurableSpace Ω] {m n d : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d)) (hP : IsAmbiguitySet P Θ)
    (X : Set (Vec n)) (hX : IsCompact X) (hXne : X.Nonempty)
    (c : Vec n → Vec d → ℝ) (hc : IsModelPredictor X Θ c)
    (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d)) (Sinf : Vec d → Vec d)
    (hS : IsStatistic ξ P Θ Ŝ S Sinf)
    (I : Vec d → Vec d → ℝ≥0∞) (hLDP : IsLDP P Θ Ŝ S I)
    (hIreg : IsRegularRateFunction S Θ Sinf I)
    (r : ℝ) (hr : 0 < r)
    (θ₀ : Vec d) (hθ₀ : θ₀ ∈ Θ) (x₀ : Vec n) (hx₀ : x₀ ∈ X) (ε : ℝ) (hε : 0 < ε) :
    ∃ θ' ∈ Θ, I (Sinf θ₀) θ' < ENNReal.ofReal r ∧
      drPredictor c Θ I r x₀ (Sinf θ₀) < c x₀ θ' + ε := by sorry

end ParetoDDO

