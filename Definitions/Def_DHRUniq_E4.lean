import Mathlib
import Definitions.Def_DHRUniq_BipartiteFunctional
import Definitions.Def_DHRUniq_tensorPowMat
import Definitions.Def_WildeQIT_IsDensityOperator

open WildeQIT (IsDensityOperator)

namespace DHRUniq

/-- **Condition (E4), additivity** (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2, §5.1, p. 8): "For all `n ≥ 1` and all
`ϱ ∈ Σ(H^A ⊗ H^B)`, `E(ϱ^{⊗n}) / n = E(ϱ)`." -/
def E4 (E : BipartiteFunctional) : Prop :=
  ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (n : ℕ),
    1 ≤ n → IsDensityOperator ρ → E (tensorPowMat ρ n) / n = E ρ

end DHRUniq
