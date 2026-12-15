import Mathlib

namespace DuanEP.Pure

/-- The two-mode squeezed state `|Ψ⟩_{AᵢBᵢ} = √(1 − λ²) ∑ₙ λⁿ |n⟩_{Aᵢ} |n⟩_{Bᵢ}` with
`λ = tanh r` (Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, Eq. (1), p. 1), as its coefficient function on Fock labels:
`pairCoeff r (n, n')` is the coefficient of `|n⟩_A |n'⟩_B`.

**Formalization Note** The state is a coefficient function `ℕ × ℕ → ℂ` (first label: mode `Aᵢ`,
second: mode `Bᵢ`); its normalization is proved in `pair_entanglement`, not typed. The squeezing
parameter `r` ranges over all of `ℝ` (the paper has `r ≥ 0`). At `r = 0` the coefficient
`tanh 0 ^ 0 = 0 ^ 0 = 1` gives the vacuum `|0⟩|0⟩`. -/
noncomputable def pairCoeff (r : ℝ) : ℕ × ℕ → ℂ := fun p =>
  if p.1 = p.2 then ((Real.sqrt (1 - Real.tanh r ^ 2) * Real.tanh r ^ p.1 : ℝ) : ℂ) else 0

end DuanEP.Pure
