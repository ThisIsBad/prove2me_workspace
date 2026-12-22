import Mathlib

namespace AutomorphismTower

theorem wielandt_centerless_complete (G : Type) [Group G] [Finite G]
    (hZ : ∀ z : G, (∀ x, z * x = x * z) → z = 1) :
    ∃ n : ℕ, ∃ (H : ℕ → Type) (_ : ∀ m, Group (H m)),
      Nonempty (H 0 ≃* G) ∧
      (∀ m, Nonempty (H (m + 1) ≃* MulAut (H m))) ∧
      (∀ z : H n, (∀ x, z * x = x * z) → z = 1) ∧
      (∀ φ : MulAut (H n), ∃ g : H n, ∀ x, φ x = g * x * g⁻¹) := by
  sorry

end AutomorphismTower

