import Mathlib
import Definitions.Def_ParetoDDO_Setting
import Definitions.Def_ParetoDDO_Statistic
import Definitions.Def_ParetoDDO_ExpFamily

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ParetoDDO

/-- **Remark 4.1** (Sutter, Van Parys, Kuhn, arXiv:2010.06606v4, p.24). If Assumptions 4.1 and 4.2 hold and
`η = g(θ') − g(θ)` for some `θ, θ' ∈ Θ`, then
`∇_λ[Λ(λ, θ)]_{λ=η} = lim_T E_θ[Ŝ_T · exp(⟨η, T Ŝ_T⟩ − Λ_T(Tη, θ))]`.

**Formalization Note** The conclusion also states that `η` lies in the interior of `dom Λ(·, θ)` (so
the gradient exists by Assumption 4.2) and that the integrands are `P_θ`-integrable. -/
theorem remark_4_1
    {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d)) (hP : IsAmbiguitySet P Θ)
    (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d)) (Sinf : Vec d → Vec d)
    (hS : IsStatistic ξ P Θ Ŝ S Sinf)
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g)
    (Λ : Vec d → Vec d → EReal) (h42 : IsLogMGFRegular P Θ Ŝ Λ)
    (θ θ' : Vec d) (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) :
    g θ' - g θ ∈ interior {u : Vec d | Λ u θ ≠ ⊤} ∧
      (∀ T : ℕ, 1 ≤ T → Integrable (fun ω => Real.exp (⟪g θ' - g θ, (T : ℝ) • Ŝ T ω⟫ -
        (logMGF (P θ) (Ŝ T) ((T : ℝ) • (g θ' - g θ))).toReal) • Ŝ T ω) (P θ)) ∧
      Tendsto (fun T : ℕ => ∫ ω, Real.exp (⟪g θ' - g θ, (T : ℝ) • Ŝ T ω⟫ -
          (logMGF (P θ) (Ŝ T) ((T : ℝ) • (g θ' - g θ))).toReal) • Ŝ T ω ∂(P θ)) atTop
        (𝓝 (gradient (fun v => (Λ v θ).toReal) (g θ' - g θ))) := by sorry

end ParetoDDO

