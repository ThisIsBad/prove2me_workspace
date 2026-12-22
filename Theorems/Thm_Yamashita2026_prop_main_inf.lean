import Definitions.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem prop_main_inf {d : ℕ} (ρ A B : Mat d) (hρ : IsState ρ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    lam ρ 0 * lam ρ 1 * schattenInf (comm A B) ^ 2 ≤ variance ρ A * variance ρ B := by
  sorry

end Yamashita2026

