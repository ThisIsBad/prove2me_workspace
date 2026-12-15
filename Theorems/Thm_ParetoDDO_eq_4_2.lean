import Mathlib
import Definitions.Def_ParetoDDO_Setting
import Definitions.Def_ParetoDDO_Statistic
import Definitions.Def_ParetoDDO_ExpFamily

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ParetoDDO

/-- **Equation (4.2)** (Sutter, Van Parys, Kuhn, arXiv:2010.06606v4, p.23). Under Assumption 4.1 with baseline `θ̄` and
parametrization `g`, every log-moment generating function is recovered from the log-partition
function `A_T = Λ_T(·, θ̄)`: `Λ_T(λ, θ) = A_T(λ + T g(θ)) − A_T(T g(θ))` for all `T`, `θ ∈ Θ`,
`λ ∈ ℝ^d`.

**Formalization Note** Values are in `(−∞, ∞]`; `A_T(T g(θ))` is finite, so the right side is `+∞`
exactly when `A_T(λ + T g(θ))` is. -/
theorem eq_4_2
    {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d)) (hP : IsAmbiguitySet P Θ)
    (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d)) (Sinf : Vec d → Vec d)
    (hS : IsStatistic ξ P Θ Ŝ S Sinf)
    (θbar : Vec d) (g : Vec d → Vec d) (h41 : IsExpFamily ξ P Θ Ŝ θbar g) :
    ∀ θ ∈ Θ, ∀ T : ℕ, 1 ≤ T → ∀ u : Vec d,
      logMGF (P θ) (Ŝ T) u = logMGF (P θbar) (Ŝ T) (u + (T : ℝ) • g θ) -
        logMGF (P θbar) (Ŝ T) ((T : ℝ) • g θ) := by sorry

end ParetoDDO

