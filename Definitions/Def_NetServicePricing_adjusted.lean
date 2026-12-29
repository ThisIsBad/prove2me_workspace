import Mathlib

namespace NetServicePricing

/-- **Adjusted adjacency matrix `M̂ = M + μ Iₙ`.**
Alizamir, Chen, Kim, Manshadi, *Impact of Network Structure on New Service Pricing*, SSRN 3236225, §4, p.11: "Define adjusted adjacency matrix M̂ = M + µIn, where In is the n × n identity
matrix."

**Formalization Note** `1` is the identity matrix of `Matrix (Fin n) (Fin n) ℝ`. -/
def adjusted {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M + μ • (1 : Matrix (Fin n) (Fin n) ℝ)

end NetServicePricing
