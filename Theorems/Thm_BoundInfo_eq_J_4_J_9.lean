import Mathlib
import Definitions.Def_BoundInfo_InfoTheory
import Definitions.Def_BoundInfo_PauwelsTableI
import Definitions.Def_BoundInfo_QuantumStates

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Eqs. (J.4)-(J.11), arXiv:2607.25838v2, pp. 21-22: for `2 ≤ α ≤ 4`, all entries of (J.4) are
nonnegative and each column sums to one (a valid POVM), and
`P(x, y, z) = Tr[(A_x ⊗ B_y ⊗ E_z)|Ψ_α⟩⟨Ψ_α|]` has the α-independent slices
`M₀ = [[11/210, 1/42], [1/42, 0]]`, `M₁ = [[0, 1/42], [1/42, 11/210]]`,
`M_⊥ = [[22/105, 4/21], [4/21, 22/105]]` (J.8)-(J.9); this is the member of the Appendix G family
with `t = 1/2 − √21/42`, `δ = 1/2 − √21/22`, `ϵ = 4/5` (J.10), and
`2δ = 1 − √21/11 < 4/5 < 100/121 = 4δ(1 − δ)` (J.11). -/
theorem eq_J_4_J_9 (α : ℝ) (h₂ : 2 ≤ α) (h₄ : α ≤ 4) :
    (∀ z k, 0 ≤ adaptedProb α z k) ∧ (∀ k, ∑ z, adaptedProb α z k = 1) ∧
    (∀ x y : Fin 2, adaptedLaw α (x, y, some 0) =
      (!![11 / 210, 1 / 42; 1 / 42, 0] : Matrix (Fin 2) (Fin 2) ℝ) x y) ∧
    (∀ x y : Fin 2, adaptedLaw α (x, y, some 1) =
      (!![0, 1 / 42; 1 / 42, 11 / 210] : Matrix (Fin 2) (Fin 2) ℝ) x y) ∧
    (∀ x y : Fin 2, adaptedLaw α (x, y, none) =
      (!![22 / 105, 4 / 21; 4 / 21, 22 / 105] : Matrix (Fin 2) (Fin 2) ℝ) x y) ∧
    adaptedLaw α = gSource (1 / 2 - Real.sqrt 21 / 42) (4 / 5) ∧
    gDelta (1 / 2 - Real.sqrt 21 / 42) = 1 / 2 - Real.sqrt 21 / 22 ∧
    2 * gDelta (1 / 2 - Real.sqrt 21 / 42) = 1 - Real.sqrt 21 / 11 ∧
    1 - Real.sqrt 21 / 11 < 4 / 5 ∧ (4 / 5 : ℝ) < 100 / 121 ∧
    4 * gDelta (1 / 2 - Real.sqrt 21 / 42) * (1 - gDelta (1 / 2 - Real.sqrt 21 / 42)) =
      100 / 121 := by sorry

end BoundInfo

