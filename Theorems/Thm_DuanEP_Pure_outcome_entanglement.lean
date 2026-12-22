import Mathlib
import Definitions.Def_DuanEP_Pure_outcomeState
import Definitions.Def_DuanEP_Pure_entanglement
import Definitions.Def_DuanEP_Pure_IsMaximallyEntangled

namespace DuanEP.Pure

/-- The outcome state `|j⟩_{(AᵢBᵢ)}` is a two-party maximally entangled state (of dimension
`f_j^{(m)}`), and its entanglement is `E(|j⟩_{(AᵢBᵢ)}) = log(f_j^{(m)})`
(Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, unnumbered, p. 2).

**Formalization Note** Natural logarithm. The dimension `f_j^{(m)}` is the number of terms of
(3). The hypothesis `1 ≤ m` is the paper's setting; at `m = 0` and `j > 0` the state (3) is
empty. -/
theorem outcome_entanglement (m : ℕ) (hm : 1 ≤ m) (j : ℕ) :
    IsMaximallyEntangled (outcomeState m j) (fCount m j) ∧
      entanglement (outcomeState m j) = ENNReal.ofReal (Real.log (fCount m j)) := by sorry

end DuanEP.Pure

