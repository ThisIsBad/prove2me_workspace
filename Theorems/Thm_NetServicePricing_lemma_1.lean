import Mathlib
import Definitions.Def_NetServicePricing_IsNetwork
import Definitions.Def_NetServicePricing_Assumption1
import Definitions.Def_NetServicePricing_fixedPriceTraj
import Definitions.Def_NetServicePricing_fixedPriceRevenue

open Matrix

namespace NetServicePricing

/-- **Lemma 1 (closed form of the fixed-price revenue).**
Alizamir, Chen, Kim, Manshadi, *Impact of Network Structure on New Service Pricing*, SSRN 3236225, Lemma 1, p.13: "For any given price p ≤ α/β and initial consumption vector x,
Γ(x;p) = ∑_{i=1}^n [p(α − βp)δ⟨vi,1⟩² + pδ(1 − δ)λ̂i⟨vi,1⟩⟨vi,x⟩] / [(1 − δ)(1 − δλ̂i)]",
where "λ̂i and vi are the ith eigenvalue and eigenvector of matrix M̂" (p.12).

Under the standing assumptions (a network `M`, `μ ∈ [0,1]`, `δ ∈ (0,1)`, `α, β > 0`,
Assumption 1), the series defining `Γ(x;p)` converges and its sum is the closed form.

**Formalization Note** `v` is an arbitrary orthonormal eigenbasis of `M` with eigenvalues `lam`;
it is an eigenbasis of `M̂ = M + μI` with eigenvalues `λ̂ᵢ = lam i + μ` (Fact 3, p.ec2), and
conversely. `⟨vᵢ, 𝟏⟩ = ∑ⱼ vᵢⱼ`, `⟨vᵢ, x⟩ = ∑ⱼ vᵢⱼ xⱼ`. The initial vector `x` is any real vector.
Time is shifted to `ℕ` (`t + 1` is the paper's `t`). -/
theorem lemma_1 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ δ α β : ℝ)
    (hM : IsNetwork M) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 < α) (hβ : 0 < β) (hA : Assumption1 M μ δ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ)
    (hv : ∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i))
    (p : ℝ) (hp : p ≤ α / β) (x : Fin n → ℝ) :
    Summable (fun t : ℕ => δ ^ (t + 1) * p * ∑ j, fixedPriceTraj M μ α β p x (t + 1) j) ∧
    fixedPriceRevenue M μ α β δ p x =
      ∑ i, (p * (α - β * p) * δ * (∑ j, v i j) ^ 2 +
          p * δ * (1 - δ) * (lam i + μ) * (∑ j, v i j) * (∑ j, v i j * x j)) /
        ((1 - δ) * (1 - δ * (lam i + μ))) := by sorry

end NetServicePricing

