import Mathlib
import Definitions.Def_ParetoDDO_Setting
import Definitions.Def_ParetoDDO_Statistic
import Definitions.Def_ParetoDDO_ExpFamily

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ParetoDDO

/-- **The change-of-measure bound in (E.9)** (Sutter, Van Parys, Kuhn, arXiv:2010.06606v4, p.47; the argument of
(E.4)–(E.5), p.45). Under Assumptions 4.1 and 4.2, let `θ₀, θ⋆₀ ∈ Θ`, `η = g(θ₀) − g(θ⋆₀)`,
`s₀ ∈ ℝ^d` and `δ > 0`. For events `E_T ∈ F_T` contained in `{‖Ŝ_T − s₀‖ ≤ δ}`,
`limsup_T (1/T) log P_θ⋆₀(E_T) ≥ Λ(η, θ⋆₀) − ⟨η, s₀⟩ − ‖η‖δ + limsup_T (1/T) log P_θ₀(E_T)`.

**Formalization Note** The inequality is in `[−∞, ∞]` (`log 0 = −∞`). The paper applies it to one
event inside the open ball `B_δ(s₀)`; it is stated here for every such sequence of events in the
closed ball. -/
theorem eq_E_9
    {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d)) (hP : IsAmbiguitySet P Θ)
    (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d)) (Sinf : Vec d → Vec d)
    (hS : IsStatistic ξ P Θ Ŝ S Sinf)
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g)
    (Λ : Vec d → Vec d → EReal) (h42 : IsLogMGFRegular P Θ Ŝ Λ)
    (θ₀ θ' : Vec d) (hθ₀ : θ₀ ∈ Θ) (hθ' : θ' ∈ Θ) (s₀ : Vec d) (δ : ℝ) (hδ : 0 < δ)
    (E : ℕ → Set Ω) (hE : ∀ T, 1 ≤ T → MeasurableSet[histSigma ξ T] (E T))
    (hEsub : ∀ T, 1 ≤ T → E T ⊆ {ω | ‖Ŝ T ω - s₀‖ ≤ δ}) :
    Λ (g θ₀ - g θ') θ' - ((⟪g θ₀ - g θ', s₀⟫ + ‖g θ₀ - g θ'‖ * δ : ℝ) : EReal) +
        decayRate (P θ₀) E ≤ decayRate (P θ') E := by sorry

end ParetoDDO

