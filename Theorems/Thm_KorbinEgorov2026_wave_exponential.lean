import Definitions.Def_KorbinEgorov2026_Defs
import Mathlib

namespace KorbinEgorov2026

open Polynomial Finset

theorem wave_exponential (α β : ℝ) :
    IsUniformlyHurwitz (waveFamily α β) ↔ α < β ∧ β < 0 := by
  sorry

end KorbinEgorov2026

