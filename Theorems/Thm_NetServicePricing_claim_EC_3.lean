import Mathlib
import Definitions.Def_NetServicePricing_IsNetwork
import Definitions.Def_NetServicePricing_Assumption1
import Definitions.Def_NetServicePricing_revenue

open Matrix

namespace NetServicePricing

/-- **Claim EC.3 (the revenue as a nonnegative power series in the spectrum).**
Alizamir, Chen, Kim, Manshadi, *Impact of Network Structure on New Service Pricing*, SSRN 3236225, Claim EC.3, p.ec11: "For given τ and p, the discounted revenue J(0;τ,p) given by (EC.2)
can be expressed as the following infinite sums:
J(0;τ,p) = ∑_{k=0}^∞ ak ∑_{i=1}^n λ̂i^k⟨vi,1⟩² (EC.17)
J(0;τ,p) = ∑_{k=0}^∞ bk ∑_{i=1}^n λi^k⟨vi,1⟩² (EC.18)
where ak,bk ≥ 0, for all k ∈ Z+, and they are independent of the eigenvalues and eigenvectors."

Fix `μ ∈ [0,1]`, `δ ∈ (0,1)`, `α, β > 0`, `τ ∈ ℕ` and `p ∈ [0, α/β]`. There are nonnegative
sequences `a, b` such that for every number of consumers `n`, every network `M` satisfying
Assumption 1 and every orthonormal eigenbasis `v` of `M` with eigenvalues `λᵢ`
(`λ̂ᵢ = λᵢ + μ`), both series converge to `J(0;τ,p)`.

**Formalization Note** The sequences are chosen before the network: this is the content of
"independent of the eigenvalues and eigenvectors"; choosing them before `n` too is harmless,
since they depend only on `α, β, δ, μ, τ, p`. Convergence is stated as `HasSum` (unconditional,
i.e. absolute, convergence in `ℝ`). `⟨vᵢ, 𝟏⟩ = ∑ⱼ vᵢⱼ`. -/
theorem claim_EC_3 (μ δ α β : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : 0 < α) (hβ : 0 < β) (τ : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) (α / β)) :
    ∃ a b : ℕ → ℝ, (∀ k, 0 ≤ a k ∧ 0 ≤ b k) ∧
      ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), IsNetwork M → Assumption1 M μ δ →
        ∀ (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ),
          (∀ i, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) →
          HasSum (fun k : ℕ => a k * ∑ i, (lam i + μ) ^ k * (∑ j, v i j) ^ 2)
              (revenue M μ α β δ τ p) ∧
            HasSum (fun k : ℕ => b k * ∑ i, lam i ^ k * (∑ j, v i j) ^ 2)
              (revenue M μ α β δ τ p) := by sorry

end NetServicePricing

