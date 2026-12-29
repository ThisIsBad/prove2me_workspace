import Mathlib
import Definitions.Def_NetServicePricing_IsNetwork
import Definitions.Def_NetServicePricing_Assumption1
import Definitions.Def_NetServicePricing_consumption
import Definitions.Def_NetServicePricing_revenue

open Matrix

namespace NetServicePricing

/-- **Lemma EC.1 (closed form of the revenue of a policy `(τ, p)`).**
Alizamir, Chen, Kim, Manshadi, *Impact of Network Structure on New Service Pricing*, SSRN 3236225, Lemma EC.1, p.ec4: "Denote the total discounted revenue when the firm follows a given
policy (τ,p) by J(0;τ,p), starting from x0 = 0. … The revenue for a given policy (τ,p) is
J(0;τ,p) = ∑_{i=1}^n p(α − βp)δ^{τ+1}⟨vi,1⟩² / [(1 − δ)(1 − δλ̂i)]
+ α ∑_{i=1}^n δ^{τ+1}λ̂i p(1 − λ̂i^τ)⟨vi,1⟩² / [(1 − δλ̂i)(1 − λ̂i)]. (EC.2)"

Under the standing assumptions, for every policy `(τ, p)` (`τ ∈ ℕ`, `p ∈ [0, α/β]`) the series
(3) converges and its sum is (EC.2).

**Formalization Note** `v` is an arbitrary orthonormal eigenbasis of `M` with eigenvalues `lam`,
and `λ̂ᵢ = lam i + μ` are the eigenvalues of `M̂` for the same eigenvectors (Fact 3, p.ec2).
`⟨vᵢ, 𝟏⟩ = ∑ⱼ vᵢⱼ`. Under Assumption 1, `1 − λ̂ᵢ > 0` and `1 − δλ̂ᵢ > 0`, so no denominator
vanishes. -/
theorem lemma_EC_1 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ δ α β : ℝ)
    (hM : IsNetwork M) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 < α) (hβ : 0 < β) (hA : Assumption1 M μ δ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ)
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i))
    (τ : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) (α / β)) :
    Summable (fun t : ℕ => δ ^ (τ + t + 1) * p * ∑ i, consumption M μ α β τ p (τ + t + 1) i) ∧
    revenue M μ α β δ τ p =
      (∑ i, p * (α - β * p) * δ ^ (τ + 1) * (∑ j, v i j) ^ 2 /
          ((1 - δ) * (1 - δ * (lam i + μ)))) +
        α * ∑ i, δ ^ (τ + 1) * (lam i + μ) * p * (1 - (lam i + μ) ^ τ) * (∑ j, v i j) ^ 2 /
          ((1 - δ * (lam i + μ)) * (1 - (lam i + μ))) := by sorry

end NetServicePricing

