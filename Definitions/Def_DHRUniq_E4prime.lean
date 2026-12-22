import Mathlib
import Definitions.Def_DHRUniq_BipartiteFunctional
import Definitions.Def_DHRUniq_tensorPowMat
import Definitions.Def_WildeQIT_IsDensityOperator

open WildeQIT (IsDensityOperator)

namespace DHRUniq

/-- **Condition (E4′), asymptotic additivity** (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2, §5.1, p. 8): "Given `ε > 0` and
`ϱ ∈ Σ(H^A ⊗ H^B)`, there exists an integer `N > 0` such that `n ≥ N` implies
`E(ϱ^{⊗n})/n − ε ≤ E(ϱ) ≤ E(ϱ^{⊗n})/n + ε`." -/
def E4prime (E : BipartiteFunctional) : Prop :=
  ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (ε : ℝ),
    0 < ε → IsDensityOperator ρ → ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n →
      E (tensorPowMat ρ n) / n - ε ≤ E ρ ∧ E ρ ≤ E (tensorPowMat ρ n) / n + ε

end DHRUniq
