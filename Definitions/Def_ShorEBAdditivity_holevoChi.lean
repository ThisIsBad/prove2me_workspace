import Mathlib
import Definitions.Def_QAlgorithms_Defs_Channel
import Definitions.Def_QAlgorithms_Defs_Ensemble

open QAlgorithms

namespace ShorEBAdditivity

/-- Shor, arXiv:quant-ph/0201149v3, eq. (2), p.1 and the objective of eq. (15), p.3: the Holevo
quantity of the ensemble `{p_i, ρ_i}` through the channel `Ψ`,
`χ({p_i, ρ_i}) = H(Ψ(Σ_i p_i ρ_i)) − Σ_i p_i H(Ψ(ρ_i))`,
where `H(ρ) = −Tr ρ log ρ` is the von Neumann entropy.

**Formalization Note.** `H` is `QAlgorithms.vnEntropy`, computed in bits
(`−Re Tr (ρ log₂ ρ)` by the continuous functional calculus, `0 log 0 = 0`); the paper leaves the
base of the logarithm open. The first term is written as in (15), `H(Ψ(Σ p_i ρ_i))`; for a linear
`Ψ` (a channel) it equals (2)'s `H(Σ Ψ(p_i ρ_i))`. No condition on `p`, `ρ` is built in: the
ensemble conditions are `IsEnsemble`. -/
noncomputable def holevoChi {A A' : Type*} [Fintype A'] [DecidableEq A'] {n : ℕ}
    (Ψ : Superop A A') (p : Fin n → ℝ) (ρ : Fin n → Matrix A A ℂ) : ℝ :=
  vnEntropy (Ψ (∑ i, (p i : ℂ) • ρ i)) - ∑ i, p i * vnEntropy (Ψ (ρ i))

end ShorEBAdditivity
