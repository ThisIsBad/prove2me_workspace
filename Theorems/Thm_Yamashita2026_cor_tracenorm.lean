import Definitions.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem cor_tracenorm {d : ℕ} (ω A B : Mat d) (hω : ω.PosDef) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    lam ω 0 * lam ω 1 / 4 * schatten 1 (comm A B) ^ 2
      ≤ (expect ω (Aᴴ * A)).re * (expect ω (Bᴴ * B)).re - ‖expect ω (A * B)‖ ^ 2 := by
  sorry

end Yamashita2026

