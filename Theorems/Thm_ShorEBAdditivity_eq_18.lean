import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Channel
import Definitions.Def_ShorEBAdditivity_IsEntanglementBreaking

open QAlgorithms
open scoped Kronecker

namespace ShorEBAdditivity

/-- Shor, *Additivity of the Classical Capacity of Entanglement-Breaking Quantum Channels*,
arXiv:quant-ph/0201149v3, eq. (18), p.4 (and eq. (7), p.2): "Let us consider the state
(I ⊗ Φ)(ρi). Because Φ is an entanglement breaking map, this state is separable, and so
(I ⊗ Φ)(ρi) = Σ_j qij |aij⟩⟨aij| ⊗ |bij⟩⟨bij| for some qij, |aij⟩, |bij⟩."

For a channel `Φ : M_B → M_{B'}` that is entanglement breaking and a density matrix `ρ` on
`A ⊗ B`, there are finitely many probability weights `q_j`, unit vectors `|a_j⟩ ∈ ℂ^A` and unit
vectors `|b_j⟩ ∈ ℂ^{B'}` with `(I ⊗ Φ)(ρ) = Σ_j q_j |a_j⟩⟨a_j| ⊗ |b_j⟩⟨b_j|`.

**Formalization Note.** `I ⊗ Φ` is `QAlgorithms.idTensorSuperop Φ`, with the identity on the
first factor `A`. `|a⟩⟨a|` is `QAlgorithms.pureDensity a`. The weights are a probability
distribution and the vectors are unit vectors: this is the paper's reading of the display
(projectors onto pure states, and "Since Σ_j q_j = 1", p.3). `IsEntanglementBreaking` quantifies
over references `Fin a`; here the reference is an arbitrary finite type `A`. -/
theorem eq_18 {A B B' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] (Φ : Superop B B') (hΦ : IsChannel Φ)
    (hEB : IsEntanglementBreaking Φ) (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) :
    ∃ (m : ℕ) (q : Fin m → ℝ) (a : Fin m → EuclideanSpace ℂ A)
      (b : Fin m → EuclideanSpace ℂ B'),
      (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ (∀ j, ‖a j‖ = 1) ∧ (∀ j, ‖b j‖ = 1) ∧
      idTensorSuperop Φ ρ = ∑ j, (q j : ℂ) • (pureDensity (a j) ⊗ₖ pureDensity (b j)) := by sorry

end ShorEBAdditivity

