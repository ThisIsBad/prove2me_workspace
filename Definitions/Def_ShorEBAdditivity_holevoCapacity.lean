import Mathlib
import Definitions.Def_ShorEBAdditivity_IsEnsemble
import Definitions.Def_ShorEBAdditivity_holevoChi

open QAlgorithms

namespace ShorEBAdditivity

/-- Shor, arXiv:quant-ph/0201149v3, eq. (1), p.1 and eq. (15), p.3: the
Holevo–Schumacher–Westmoreland capacity
`χ*(Ψ) = max_{p_i, ρ_i} H(Ψ(Σ_i p_i ρ_i)) − Σ_i p_i H(Ψ(ρ_i))`
"over probability distributions pi and density matrices ρi" on the input space of `Ψ`.

**Formalization Note.** The maximum is taken as a supremum in `EReal` over all finite ensembles
(`IsEnsemble`) of every size `n` and of mixed states. The paper notes (p.1) that the maximum is
attained, so the supremum has the same value; `EReal` avoids the junk value of a real `sSup`.
For an empty input type there is no density matrix, so the supremum is `⊥`. Entropy is in bits
(`QAlgorithms.vnEntropy`). For a tensor channel `Ψ ⊗ Φ` on `A × B` the ensembles range over all
density matrices on `A × B`, entangled ones included. -/
noncomputable def holevoCapacity {A A' : Type*} [Fintype A] [Fintype A'] [DecidableEq A']
    (Ψ : Superop A A') : EReal :=
  ⨆ (n : ℕ) (p : Fin n → ℝ) (ρ : Fin n → Matrix A A ℂ) (_ : IsEnsemble p ρ),
    ((holevoChi Ψ p ρ : ℝ) : EReal)

end ShorEBAdditivity
