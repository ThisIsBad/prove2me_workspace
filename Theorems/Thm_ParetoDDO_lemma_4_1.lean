import Mathlib
import Definitions.Def_ParetoDDO_Setting
import Definitions.Def_ParetoDDO_Statistic
import Definitions.Def_ParetoDDO_ExpFamily

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ParetoDDO

/-- **Lemma 4.1** (Sutter, Van Parys, Kuhn, arXiv:2010.06606v4, p.24). If Assumption 4.2 holds, then
`∇_λ Λ(0, θ) = lim_T E_θ[Ŝ_T]` for all `θ ∈ Θ`.

**Formalization Note** The conclusion also records that each `Ŝ_T` is `P_θ`-integrable, so `E_θ[Ŝ_T]`
is a genuine expectation. The gradient is that of the real-valued `Λ(·, θ)` near `0`. -/
theorem lemma_4_1
    {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d)) (hP : IsAmbiguitySet P Θ)
    (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d)) (Sinf : Vec d → Vec d)
    (hS : IsStatistic ξ P Θ Ŝ S Sinf)
    (Λ : Vec d → Vec d → EReal) (h42 : IsLogMGFRegular P Θ Ŝ Λ) :
    ∀ θ ∈ Θ, (∀ T, 1 ≤ T → Integrable (Ŝ T) (P θ)) ∧
      Tendsto (fun T => ∫ ω, Ŝ T ω ∂(P θ)) atTop
        (𝓝 (gradient (fun v => (Λ v θ).toReal) 0)) := by sorry

end ParetoDDO

