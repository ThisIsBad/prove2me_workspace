import Mathlib
import Definitions.Def_DHRUniq_BipartiteFunctional
import Definitions.Def_DHRUniq_psiPlus
import Definitions.Def_ObliviousRSP_pureState

open ObliviousRSP (pureState)

namespace DHRUniq

/-- **Condition (P1′) = (E1′)** (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2, §5.2, p. 9): "`E(P_+(ℂ²)) = 1`."

**Formalization Note** `P_+(ℂ²)` is the state of `|Ψ_+(ℂ²)⟩ = (|00⟩ + |11⟩)/√2` on
`Fin 2 × Fin 2`. -/
def P1prime (E : BipartiteFunctional) : Prop :=
  E (pureState (psiPlus 2)) = 1

end DHRUniq
