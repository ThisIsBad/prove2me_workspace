import Mathlib
import Definitions.Def_DuanEP_Pure_totalNumber
import Definitions.Def_DuanEP_Pure_fCount

namespace DuanEP.Pure

/-- The normalized state `|j⟩_{(AᵢBᵢ)} = (f_j^{(m)})^{-1/2} ∑_{i₁+⋯+i_m = j} |i₁,…,i_m⟩_{(Aᵢ)} ⊗
|i₁,…,i_m⟩_{(Bᵢ)}` of Eq. (3) (Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, p. 1), as a coefficient function on the Fock labels
`(a, b)` of the `A` and `B` sides: it is `(f_j^{(m)})^{-1/2}` when `a = b` and `∑ᵢ aᵢ = j`, and `0`
otherwise. -/
noncomputable def outcomeState (m j : ℕ) : (Fin m → ℕ) × (Fin m → ℕ) → ℂ := fun p =>
  if p.1 = p.2 ∧ totalNumber p.1 = j then (((Real.sqrt (fCount m j))⁻¹ : ℝ) : ℂ) else 0

end DuanEP.Pure
