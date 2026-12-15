import Mathlib
import Definitions.Def_ParetoDDO_Setting
import Definitions.Def_ParetoDDO_Statistic
import Definitions.Def_ParetoDDO_ExpFamily

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ParetoDDO

/-- **Lemma 4.2** (asymptotic consistency of `Ŝ`; Sutter, Van Parys, Kuhn, arXiv:2010.06606v4, p.25). If
Assumption 4.2 holds, then `Ŝ_T → ∇_λ Λ(0, θ)` in `P_θ`-probability for every `θ ∈ Θ`, and hence
`S∞(θ) = ∇_λ Λ(0, θ)`. -/
theorem lemma_4_2
    {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d)) (hP : IsAmbiguitySet P Θ)
    (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d)) (Sinf : Vec d → Vec d)
    (hS : IsStatistic ξ P Θ Ŝ S Sinf)
    (Λ : Vec d → Vec d → EReal) (h42 : IsLogMGFRegular P Θ Ŝ Λ) :
    ∀ θ ∈ Θ, TendstoInMeasure (P θ) Ŝ atTop (fun _ => gradient (fun v => (Λ v θ).toReal) 0) ∧
      Sinf θ = gradient (fun v => (Λ v θ).toReal) 0 := by sorry

end ParetoDDO

