import Definitions.Def_EquivMapsEnt_Detect_Basic

namespace EquivMapsEnt.Detect

open scoped Matrix ComplexOrder

/-- Theorem 5.1: an increasing-output sequence of unitary-equivariant t-positive detectors. -/
theorem theorem_5_1 (m n N t : ℕ)
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (ht : 1 ≤ t) (htm : t ≤ m) (htn : t ≤ n)
    (hφ : IsTPositive t φ) (hnotCP : ¬ QAlgorithms.Entanglement.IsCompletelyPositive φ) :
    ∃ (Na : ℕ → ℕ)
      (Φ : (a : ℕ) → Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ]
        Matrix (Fin (Na a)) (Fin (Na a)) ℂ),
      (∀ a, IsUnitarilyEquivariant (Φ a)) ∧
      (∀ a, IsTPositive t (Φ a)) ∧
      Filter.Tendsto Na Filter.atTop Filter.atTop ∧
      (∀ a, detectionSet m (Φ (a + 1)) ⊆ detectionSet m (Φ a)) ∧
      (⋂ a, detectionSet m (Φ a)) ⊆ detectionSet m φ := by sorry

end EquivMapsEnt.Detect

