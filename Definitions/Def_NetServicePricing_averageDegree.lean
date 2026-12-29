import Mathlib
import Definitions.Def_NetServicePricing_weightedDegree

namespace NetServicePricing

/-- **Average degree `D = (∑ᵢ Dᵢ)/n`.**
Alizamir, Chen, Kim, Manshadi, *Impact of Network Structure on New Service Pricing*, SSRN 3236225, Definition 1, p.16: "the average degree for a network is D = ∑_{i=1}^n Di/n".

**Formalization Note** Real division by `n`; for `n = 0` Lean's convention gives `0`, a case the
paper never considers. -/
noncomputable def averageDegree {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i, weightedDegree M i) / n

end NetServicePricing
