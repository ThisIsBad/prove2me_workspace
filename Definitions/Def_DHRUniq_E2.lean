import Mathlib
import Definitions.Def_DHRUniq_BipartiteFunctional
import Definitions.Def_DHRUniq_IsLQCC
import Definitions.Def_WildeQIT_IsDensityOperator

open WildeQIT (IsDensityOperator)

namespace DHRUniq

/-- **Condition (E2), LQCC monotonicity** (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2, §5.1, p. 8): "If `Λ` is an LQCC operation, then
`E(Λ(σ)) ≤ E(σ)` (13) for all `σ ∈ Σ(H^A ⊗ H^B)`."

**Formalization Note** As in (P2), `Λ` ranges over LQCC operations between any two pairs of local
spaces. -/
def E2 (E : BipartiteFunctional) : Prop :=
  ∀ ⦃a b a' b' : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ)
    (σ : Matrix (a × b) (a × b) ℂ), IsLQCC Λ → IsDensityOperator σ → E (Λ σ) ≤ E σ

end DHRUniq
