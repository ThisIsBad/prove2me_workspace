import Mathlib
import Definitions.Def_ParetoDDO_Setting
import Definitions.Def_ParetoDDO_Statistic
import Definitions.Def_ParetoDDO_ExpFamily

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ParetoDDO

/-- **Equation (E.3)** (Sutter, Van Parys, Kuhn, arXiv:2010.06606v4, p.44). Under Assumption 4.1, for `θ, θ' ∈ Θ` and
`η = g(θ) − g(θ')`, the restrictions of `P_θ` and `P_θ'` to `F_T` satisfy
`dP^T_θ / dP^T_θ' = exp(⟨η, T Ŝ_T⟩ − Λ_T(Tη, θ'))`, with `Λ_T(Tη, θ')` finite.

**Formalization Note** The density identity is written setwise over `A ∈ F_T`. -/
theorem eq_E_3
    {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d)) (hP : IsAmbiguitySet P Θ)
    (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d)) (Sinf : Vec d → Vec d)
    (hS : IsStatistic ξ P Θ Ŝ S Sinf)
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g)
    (θ θ' : Vec d) (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) (T : ℕ) (hT : 1 ≤ T) :
    logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ')) ≠ ⊤ ∧
      ∀ A : Set Ω, MeasurableSet[histSigma ξ T] A →
        P θ A = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (⟪g θ - g θ', (T : ℝ) • Ŝ T ω⟫ -
          (logMGF (P θ') (Ŝ T) ((T : ℝ) • (g θ - g θ'))).toReal)) ∂(P θ') := by sorry

end ParetoDDO

