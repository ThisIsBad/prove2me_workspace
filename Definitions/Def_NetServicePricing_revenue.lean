import Mathlib
import Definitions.Def_NetServicePricing_consumption

namespace NetServicePricing

/-- **Total discounted revenue `J(0; τ, p)` of the policy `(τ, p)`.**
Alizamir, Chen, Kim, Manshadi, *Impact of Network Structure on New Service Pricing*, SSRN 3236225, (3), p.10: "J(x0) = max_{π∈Π} { ∑_{t=1}^∞ δ^{τ+t} p⟨xτ+t,1⟩ }", the objective of (3) for
the policy `(τ, p)` from `x0 = 0`; the notation `J(0;τ,p)` is that of p.ec4.

$$J(0;\tau,p)=\sum_{t=1}^\infty \delta^{\tau+t}\,p\,\langle x_{\tau+t},\mathbf 1\rangle.$$

**Formalization Note** The sum is a real `tsum` over `t ∈ ℕ` with the paper's `t` shifted to
`t + 1`; `⟨x, 𝟏⟩ = ∑ᵢ xᵢ`. Under Assumption 1 the series converges absolutely (the theorems of the
mission state this), so the `tsum` is the genuine sum. -/
noncomputable def revenue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ α β δ : ℝ) (τ : ℕ) (p : ℝ) : ℝ :=
  ∑' t : ℕ, δ ^ (τ + t + 1) * p * ∑ i, consumption M μ α β τ p (τ + t + 1) i

end NetServicePricing
