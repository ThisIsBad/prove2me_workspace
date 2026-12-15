import Mathlib

namespace DuanEP.Pure

/-- The total excitation number `n_{A₁} + n_{A₂} + ⋯ + n_{A_m}` of the `A` side on the Fock basis
vector with occupations `a` (Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, p. 2): the eigenvalue `∑ᵢ a i`. -/
def totalNumber {m : ℕ} (a : Fin m → ℕ) : ℕ := ∑ i, a i

end DuanEP.Pure
