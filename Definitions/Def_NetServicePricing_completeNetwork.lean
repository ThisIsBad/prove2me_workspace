import Mathlib

namespace NetServicePricing

/-- **Complete network with average degree `D`.**
Alizamir, Chen, Kim, Manshadi, *Impact of Network Structure on New Service Pricing*, SSRN 3236225, §5.1, p.17: "a homogeneous network with a complete graph structure, in which all n
consumers exert identical influence on one another: mij = γ for all i ≠ j. This corresponds to a
network in which Di = D = (n−1)γ for all i."

The matrix with zero diagonal and every off-diagonal entry `γ = D/(n − 1)`.

**Formalization Note** For `n = 1` there are no off-diagonal entries and the matrix is `0`
(Lean's `D/0 = 0` is never used). -/
noncomputable def completeNetwork (n : ℕ) (D : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 0 else D / ((n : ℝ) - 1)

end NetServicePricing
