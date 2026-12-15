import Mathlib
import Definitions.Def_CovariantLearning_Basic
import Definitions.Def_CovariantLearning_Rep
import Definitions.Def_CovariantLearning_Bosonic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Lemma 19** (combined occupation encoding and beam splitters), arXiv:2609.39280v1, p. 47. On
`Sym^t(ℂ^q)`, `B_{t,2q} V_+^{⊗t} = U_BS^{⊗q} V_vac B_{t,q}`, and
`B_{t,2q} V_+^{⊗t} |D^{(t)}_n⟩ = Σ_{0 ≤ m_i ≤ n_i} √(2^{-t} Π_i binom(n_i, m_i)) ⊗_i |m_i, n_i - m_i⟩`
(Eq. (307)). -/
theorem lemma_19 (t q : ℕ) :
    (∀ v ∈ symSubspace t (Fin q),
      (Bocc t (Fin q × Fin 2) * VplusT t q) *ᵥ v =
        (UBSq t q * Vvac t q * Bocc t (Fin q)) *ᵥ v) ∧
    (∀ n : Occ t (Fin q),
      (Bocc t (Fin q × Fin 2) * VplusT t q) *ᵥ dicke n = fun m : Occ t (Fin q × Fin 2) =>
        if ∀ i, (m.1 (i, 0) : ℕ) + m.1 (i, 1) = n.1 i then
          (Real.sqrt ((2 : ℝ)⁻¹ ^ t * ∏ i, ((n.1 i : ℕ).choose (m.1 (i, 0)) : ℝ)) : ℂ)
        else 0) := by sorry

end CovariantLearning

