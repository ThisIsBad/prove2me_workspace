import Definitions.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem lemma_weighted {d : ℕ} (ω X W : Mat d) (hω : ω.PosDef)
    (hW : W ∈ unitaryGroup (Fin d) ℂ) :
    lam ω 0 * lam ω 1 * ∑ i, ∑ j,
        (if i = j then 0 else ‖(Wᴴ * X * W) i j‖ ^ 2 / ((Wᴴ * ω * W) i i).re)
      ≤ (expect ω (Xᴴ * X)).re := by
  sorry

end Yamashita2026

