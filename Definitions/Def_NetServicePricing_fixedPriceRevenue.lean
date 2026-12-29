import Mathlib
import Definitions.Def_NetServicePricing_fixedPriceTraj

namespace NetServicePricing

/-- **Fixed-price revenue `Γ(x; p)`.**
Alizamir, Chen, Kim, Manshadi, *Impact of Network Structure on New Service Pricing*, SSRN 3236225, §4.1, p.12: "let Γ(x;p) denote the firm's total discounted revenue where x = (x1,...,xn) is
the initial consumption vector and a fixed price p is charged at τ = 0. That is,
Γ(x;p) = ∑_{t=1}^∞ δ^t p⟨xt|x0 = x,1⟩".

**Formalization Note** A real `tsum` over `t ∈ ℕ`, with the paper's `t` shifted to `t + 1`;
`⟨y, 𝟏⟩ = ∑ᵢ yᵢ`. -/
noncomputable def fixedPriceRevenue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ α β δ p : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑' t : ℕ, δ ^ (t + 1) * p * ∑ i, fixedPriceTraj M μ α β p x (t + 1) i

end NetServicePricing
