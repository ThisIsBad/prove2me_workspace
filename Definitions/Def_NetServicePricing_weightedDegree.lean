import Mathlib

namespace NetServicePricing

/-- **Weighted degree `Dᵢ = ∑ⱼ mᵢⱼ`.**
Alizamir, Chen, Kim, Manshadi, *Impact of Network Structure on New Service Pricing*, SSRN 3236225, Definition 1, p.16: "The weighted degree of consumer i is Di = ∑_{j=1}^n mij".

**Formalization Note** Consumers are indexed by `Fin n`. -/
def weightedDegree {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j, M i j

end NetServicePricing
