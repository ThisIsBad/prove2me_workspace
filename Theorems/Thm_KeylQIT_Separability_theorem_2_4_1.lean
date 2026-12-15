import Definitions.Def_QAlgorithms_Defs_BipartiteSeparability
import Definitions.Def_EquivPosMaps_TwoPositive_Basic

open scoped Matrix ComplexOrder

namespace KeylQIT.Separability

/-- **Theorem 2.4.1** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Theorem 2.4.1, p. 22). A state `ρ` on `H ⊗ K` (finite dimensional) is
separable iff for every positive linear map `T* : B*(K) → B*(H)` (Schrödinger picture, not
necessarily completely positive, unital or trace preserving) the operator `(Id ⊗ T*)ρ` on `H ⊗ H`
is positive.

Separability is the published `QAlgorithms.Entanglement.IsSeparableDensity`: a finite convex
combination `Σ_j λ_j ρ_j^{(1)} ⊗ ρ_j^{(2)}` of products of density matrices (Definition 2.2.5).
Positivity of `T*` is the published `EquivPosMaps.TwoPositive.IsPositiveMap`
(positive semidefinite inputs go to positive semidefinite outputs, Definition 2.3.1). -/
theorem theorem_2_4_1 {H K : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (ρ : Matrix (H × K) (H × K) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    QAlgorithms.Entanglement.IsSeparableDensity ρ ↔
      ∀ T : Matrix K K ℂ →ₗ[ℂ] Matrix H H ℂ, EquivPosMaps.TwoPositive.IsPositiveMap T →
        (QAlgorithms.idTensorSuperop (R := H) (⇑T) ρ).PosSemidef := by sorry

end KeylQIT.Separability

