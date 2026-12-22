import Definitions.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem rs_identity {d : ℕ} (ρ A B : Mat d) (hρ : IsState ρ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    ‖expect ρ ((A - (expect ρ A).re • (1 : Mat d)) * (B - (expect ρ B).re • (1 : Mat d)))‖ ^ 2
      = covariance ρ A B ^ 2 + ‖expect ρ (comm A B)‖ ^ 2 / 4 := by
  sorry

end Yamashita2026

