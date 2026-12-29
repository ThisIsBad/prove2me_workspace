import Mathlib
import Definitions.Def_CriticalEdges_Setting
import Definitions.Def_CriticalEdges_Gamma

open Filter Topology

namespace CriticalEdges

/-- **Theorem 2.1** (Pongrácz, *Critical edges in labelled complete graphs*, hexagon:2611.00254v1,
Theorem 2.1, p. 6). For every integer `ℓ ≥ 2`, `γ(ℓ) ≥ γ′(ℓ) ≥ 1/2 - 1/(4(ℓ-1))`. In particular these
lower bounds tend to `1/2` as `ℓ → ∞`. -/
theorem theorem_2_1 :
    (∀ ℓ : ℕ, 2 ≤ ℓ → gammaPrime ℓ ≤ gamma ℓ ∧
      ((1 / 2 - 1 / (4 * ((ℓ : ℝ) - 1)) : ℝ) : EReal) ≤ gammaPrime ℓ) ∧
    Tendsto (fun ℓ : ℕ => 1 / 2 - 1 / (4 * ((ℓ : ℝ) - 1))) atTop (𝓝 (1 / 2 : ℝ)) := by sorry

end CriticalEdges

