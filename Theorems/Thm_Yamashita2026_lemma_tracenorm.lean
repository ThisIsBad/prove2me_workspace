import Definitions.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem lemma_tracenorm {d : ℕ} (ω X Y : Mat d) (hω : ω.PosDef) (hY : Y.IsHermitian)
    (hXY : comm X Y = comm Xᴴ Y) :
    lam ω 0 * lam ω 1 / 4 * schatten 1 (comm X Y) ^ 2
      ≤ (expect ω (Xᴴ * X)).re * (expect ω (Yᴴ * Y)).re := by
  sorry

end Yamashita2026

