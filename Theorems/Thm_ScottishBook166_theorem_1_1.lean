import Mathlib
import Definitions.Def_ScottishBook166_Defs

namespace ScottishBook166
theorem theorem_1_1
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (hMN : ¬ Nonempty (M ≃ₜ N)) :
    ∃ f₀ : C(M, ℝ), ∀ g : C(N, ℝ),
      ¬ Nonempty (InvarianceGroup f₀ ≃* InvarianceGroup g) := by
  sorry
end ScottishBook166

