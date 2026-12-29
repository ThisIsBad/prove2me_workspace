import Mathlib
import Definitions.Def_NetServicePricing_IsNetwork
import Definitions.Def_NetServicePricing_averageDegree
import Definitions.Def_NetServicePricing_completeNetwork

open Matrix

namespace NetServicePricing

/-- **(EC.19): walks of length `k` are fewest in the complete network.**
Alizamir, Chen, Kim, Manshadi, *Impact of Network Structure on New Service Pricing*, SSRN 3236225, EC.3.2, proof of Theorem 2, (EC.19), p.ec11:
"∑_{i=1}^n λi^k⟨vi,1⟩² ≥ ∑_{i=1}^n (λi^C)^k⟨vi^C,1⟩² = nD^k, k ∈ Z+ (EC.19)
where λi^C and vi^C are the eigenvalues and eigenvectors of a complete network with average
degree D."

For every network `M` with average degree `D`, every orthonormal eigenbasis `v` of `M` with
eigenvalues `λᵢ`, every orthonormal eigenbasis `v^C` of the complete network `C` with average
degree `D` (off-diagonal weight `D/(n − 1)`) with eigenvalues `λᵢ^C`, and every `k ∈ ℕ`:
`∑ᵢ (λᵢ^C)^k ⟨vᵢ^C,𝟏⟩² ≤ ∑ᵢ λᵢ^k ⟨vᵢ,𝟏⟩²` and `∑ᵢ (λᵢ^C)^k ⟨vᵢ^C,𝟏⟩² = n D^k`.

**Formalization Note** `⟨vᵢ, 𝟏⟩ = ∑ⱼ vᵢⱼ`. Assumption 1 is not required. For `n = 1`, `D = 0` and
`C = 0`; `0 ^ 0 = 1`. -/
theorem eq_EC_19 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsNetwork M) (D : ℝ)
    (hD : averageDegree M = D)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ)
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i))
    (vC : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lamC : Fin n → ℝ)
    (hvC : ∀ i, completeNetwork n D *ᵥ ⇑(vC i) = lamC i • ⇑(vC i)) (k : ℕ) :
    ∑ i, lamC i ^ k * (∑ j, vC i j) ^ 2 ≤ ∑ i, lam i ^ k * (∑ j, v i j) ^ 2 ∧
      ∑ i, lamC i ^ k * (∑ j, vC i j) ^ 2 = (n : ℝ) * D ^ k := by sorry

end NetServicePricing

