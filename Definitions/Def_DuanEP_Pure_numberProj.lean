import Mathlib
import Definitions.Def_DuanEP_Pure_totalNumber

namespace DuanEP.Pure

/-- `(P_j ⊗ 1_B) ψ`, where `P_j` is the projection onto the eigenspace with eigenvalue `j` of the
total excitation number `n_{A₁} + ⋯ + n_{A_m}` on the `A` side (Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, p. 2: "we perform a QND
measurement of the total excitation number `n_{A₁} + n_{A₂} + ⋯ + n_{A_m}` on the A side").

**Formalization Note** The QND measurement is the projective measurement `{P_j ⊗ 1_B}_{j ∈ ℕ}`;
in the Fock basis `P_j ⊗ 1_B` keeps exactly the coefficients whose `A`-occupations sum to `j`. -/
def numberProj {m : ℕ} (j : ℕ) (ψ : (Fin m → ℕ) × (Fin m → ℕ) → ℂ) :
    (Fin m → ℕ) × (Fin m → ℕ) → ℂ :=
  fun p => if totalNumber p.1 = j then ψ p else 0

end DuanEP.Pure
