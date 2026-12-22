import Definitions.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem prop_main {d : ℕ} (ρ A B : Mat d) (hρ : IsState ρ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (p : ℝ) (hp : 1 ≤ p) :
    lam ρ 0 * lam ρ 1 / (4 : ℝ) ^ (1 / p) * schatten p (comm A B) ^ 2
      ≤ variance ρ A * variance ρ B := by
  sorry

end Yamashita2026

