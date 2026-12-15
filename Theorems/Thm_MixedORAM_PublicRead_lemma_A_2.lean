import Mathlib
import Definitions.Def_MixedORAM_PublicRead_RandomAccessCode

set_option autoImplicit false

namespace MixedORAM.PublicRead

theorem lemma_A_2 {ζ : Type} (k w β : ℕ) [NeZero k] (hw : 0 < w) (μ : PMF ζ)
    (enc : (Fin k → BitVec w) → ζ → BitVec β) (dec : BitVec β → ζ → Fin k → BitVec w) :
    raeSuccess k w β μ enc dec ≤ ENNReal.ofReal ((β : ℝ) / ((k : ℝ) * w) + 1 / (w : ℝ)) ∧
      ((β : ℝ) ≤ (k : ℝ) * w / 16 → 4 ≤ w →
        raeSuccess k w β μ enc dec ≤ ENNReal.ofReal (5 / 16)) := by sorry

end MixedORAM.PublicRead

