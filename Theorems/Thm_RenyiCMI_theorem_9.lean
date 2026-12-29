import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_partialTrace
import Definitions.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.Def_RenyiCMI_Basic
import Definitions.Def_RenyiCMI_Core
import Definitions.Def_RenyiCMI_Optimized

namespace RenyiCMI

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

/-- **Theorem 9** (arXiv:1403.6102v6, p. 15, Eq. (5.14)). For states `ρ_ABC, τ_AC, θ_BC, ω_C` obeying
the support condition (4.3), `Δ_α → Δ(ρ_ABC, τ_AC, θ_BC, ω_C)` of (4.1) as `α → 1` (two-sided),
for each of the six orderings (5.3), (5.7)-(5.11). -/
theorem theorem_9 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (τ : Matrix (A × C) (A × C) ℂ) (hτ : WildeQIT.IsDensityOperator τ)
    (θ : Matrix (B × C) (B × C) ℂ) (hθ : WildeQIT.IsDensityOperator θ)
    (ω : Matrix C C ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hsupp : SuppCond ρ τ θ ω) :
    ∀ o : Ordering, Tendsto (fun α => deltaα o ρ τ ω θ α) (𝓝[≠] 1)
      (𝓝 ((delta ρ τ θ ω : ℝ) : EReal)) := by sorry

end RenyiCMI

