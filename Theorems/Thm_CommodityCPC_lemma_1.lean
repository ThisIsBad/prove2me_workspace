import Mathlib
import Definitions.Def_CommodityCPC_Model

namespace CommodityCPC

open MeasureTheory

/-- **Lemma 1: the posterior means**, Xing–Liu–Zhang–Zhao, *The Bright Side of Price Volatility in
Global Commodity Procurement*, SSRN 4717149 (2023-12-27), Management Science (2024),
doi:10.1287/mnsc.2023.00304, Lemma 1, p. 11. For a firm `i` with rival `j`:
`E[ε_a | f_i] = λ_i f_i`, `E[ε_s | f_i] = ρθλ_i f_i` and `E[f_j | f_i] = (1 + β)λ_i f_i`.

**Formalization Note.** Conditioning is on `σ(f_i)`, and the equalities hold `P`-almost surely. -/
theorem lemma_1 (p : Params) {θ : ℝ} (hθ : 0 < θ) (i : Firm) :
    P[p.εa | p.signalAlgebra i] =ᵐ[P] (fun ω => p.lam i * p.signal i ω) ∧
    P[p.εs θ | p.signalAlgebra i] =ᵐ[P] (fun ω => p.ρ * θ * p.lam i * p.signal i ω) ∧
    P[p.signal i.other | p.signalAlgebra i] =ᵐ[P]
      (fun ω => (1 + p.β) * p.lam i * p.signal i ω) := by sorry

end CommodityCPC

