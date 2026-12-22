import Mathlib
import Definitions.Def_DHRUniq_BipartiteFunctional
import Definitions.Def_DHRUniq_IsUnitVec
import Definitions.Def_WildeQIT_EntManip_tensorPowVec
import Definitions.Def_ObliviousRSP_pureState

open ObliviousRSP (pureState)
open WildeQIT.EntManip (tensorPowVec)

namespace DHRUniq

/-- **Condition (P4′), asymptotic additivity on pure states** (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2, §5.2, p. 10): "Given `ε > 0`
and `ϱ ∈ Σ_p(H^A ⊗ H^B)`, there exists an integer `N > 0` such that `n ≥ N` implies
`E(ϱ^{⊗n})/n − ε ≤ E(ϱ) ≤ E(ϱ^{⊗n})/n + ε`." -/
def P4prime (E : BipartiteFunctional) : Prop :=
  ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : a × b → ℂ) (ε : ℝ),
    0 < ε → IsUnitVec ψ → ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n →
      E (pureState (tensorPowVec ψ n)) / n - ε ≤ E (pureState ψ) ∧
        E (pureState ψ) ≤ E (pureState (tensorPowVec ψ n)) / n + ε

end DHRUniq
