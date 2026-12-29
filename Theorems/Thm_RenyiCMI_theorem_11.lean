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

/-- **Theorem 11** (arXiv:1403.6102v6, p. 16, Eq. (5.22)). For a positive definite tripartite
state `ρ_ABC`, the Rényi conditional mutual information of Definition 7 converges to the conditional
mutual information as `α → 1` (two-sided, `α ≠ 1`). -/
theorem theorem_11 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (hpd : ρ.PosDef) :
    Tendsto (fun α => renyiCMI ρ α) (𝓝[≠] 1) (𝓝 ((cmi ρ : ℝ) : EReal)) := by sorry

end RenyiCMI

