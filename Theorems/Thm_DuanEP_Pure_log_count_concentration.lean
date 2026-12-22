import Mathlib
import Definitions.Def_DuanEP_Pure_fCount

open Filter Topology

namespace DuanEP.Pure

/-- Proof step of the asymptotic claim (Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, unnumbered, p. 2: "It can be easily proven that if
`m` goes to infinity, with unit probability we would get a maximally entangled state with
entanglement `mE(|Ψ⟩_{AᵢBᵢ})`"): under the outcome law `p_j = (1 − λ²)^m λ^{2j} f_j^{(m)}`,
`λ = tanh r`, the normalized entanglement `log f_J^{(m)} / m` of the outcome converges in probability
to `E₁ = cosh²(r) log(cosh²(r)) − sinh²(r) log(sinh²(r))`: for every `ε > 0`, the probability of
`|log f_J^{(m)} − m E₁| ≤ ε m E₁` tends to `1` as `m → ∞`.

**Formalization Note** Pure real analysis; no quantum object appears. The probability is a sum
in `ℝ≥0∞`. Every real `r` and every `ε > 0`; at `r = 0` (`E₁ = 0`) the event is `f_J^{(m)} = 1`.
Natural logarithms. -/
theorem log_count_concentration (r ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m : ℕ => ∑' j : ℕ,
      ENNReal.ofReal ((1 - Real.tanh r ^ 2) ^ m * Real.tanh r ^ (2 * j) * fCount m j) *
        (if |Real.log (fCount m j) - m * (Real.cosh r ^ 2 * Real.log (Real.cosh r ^ 2) -
              Real.sinh r ^ 2 * Real.log (Real.sinh r ^ 2))|
            ≤ ε * m * (Real.cosh r ^ 2 * Real.log (Real.cosh r ^ 2) -
              Real.sinh r ^ 2 * Real.log (Real.sinh r ^ 2)) then 1 else 0))
      atTop (𝓝 1) := by sorry

end DuanEP.Pure

