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

/-- **Theorem 20** (arXiv:1403.6102v6, p. 21, Eq. (6.14)). For positive definite states
`ρ_ABC, τ_AC, θ_BC, ω_C`, `Δ̃_α → Δ(ρ_ABC, τ_AC, θ_BC, ω_C)` as `α → 1` (two-sided), for each of the
six orderings (6.1), (6.7)-(6.11). -/
theorem theorem_20 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (τ : Matrix (A × C) (A × C) ℂ) (hτ : WildeQIT.IsDensityOperator τ)
    (θ : Matrix (B × C) (B × C) ℂ) (hθ : WildeQIT.IsDensityOperator θ)
    (ω : Matrix C C ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hρpd : ρ.PosDef) (hτpd : τ.PosDef) (hθpd : θ.PosDef) (hωpd : ω.PosDef) :
    ∀ o : Ordering, Tendsto (fun α => deltaTα o ρ τ ω θ α) (𝓝[≠] 1)
      (𝓝 ((delta ρ τ θ ω : ℝ) : EReal)) := by sorry

end RenyiCMI

