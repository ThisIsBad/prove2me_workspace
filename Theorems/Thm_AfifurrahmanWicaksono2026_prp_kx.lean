import Definitions.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem prp_kx :
    ∃ C₀ : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      |(sumKX X : ℝ) - (1 / 2 * X * Real.log X + (3 / 2 * γ - 1 / 2) * X)|
          ≤ C₀ * (X : ℝ) ^ ((2 : ℝ) / 3) := by
  sorry

end AfifurrahmanWicaksono2026

