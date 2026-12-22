import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.Def_DuanEP_Pure_pureKernel

open scoped ENNReal
open QAlgorithms.Papers.Independent.Frontier18.P01

namespace DuanEP.Pure

/-- The entanglement `E(|ψ⟩)` of a bipartite pure state with coefficients `ψ : I × J → ℂ`: "for and
only for a pure state, the entanglement is uniquely quantified by the von Neumann entropy of the reduced
density operator of its one-component" (Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, p. 1, after Eq. (1)). It is the von Neumann entropy of
the `I`-marginal `Tr_J |ψ⟩⟨ψ|`.

**Formalization Note** The marginal is the platform's `traceSecond` (partial trace over the second
factor `J`, here the `B` side) and the entropy is the platform's `homogeneousEntropy`
(Lindblad's `Tr η(X) − η(Tr X)`, computed as the supremum over finite coordinate compressions, valued
in `ℝ≥0∞` so that infinite entropy is allowed); for a density operator it is the von Neumann entropy.
Logarithms are natural (nats); the paper does not state a base. -/
noncomputable def entanglement {I J : Type} (ψ : I × J → ℂ) : ℝ≥0∞ :=
  homogeneousEntropy (traceSecond (pureKernel ψ))

end DuanEP.Pure
