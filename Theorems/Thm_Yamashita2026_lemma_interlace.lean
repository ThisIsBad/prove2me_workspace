import Definitions.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem lemma_interlace {d : ℕ} (ω : Mat d) (hω : ω.PosDef) (φ ψ : Fin d → ℂ)
    (hφ : star φ ⬝ᵥ φ = 1) (hψ : star ψ ⬝ᵥ ψ = 1) (hφψ : star φ ⬝ᵥ ψ = 0) (z : ℂ) :
    lam ω 0 * lam ω 1 / (star φ ⬝ᵥ (ω *ᵥ φ)).re
      ≤ (star (ψ + z • φ) ⬝ᵥ (ω *ᵥ (ψ + z • φ))).re := by
  sorry

end Yamashita2026

