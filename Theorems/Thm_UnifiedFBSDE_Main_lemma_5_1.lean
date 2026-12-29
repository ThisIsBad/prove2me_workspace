import Mathlib
import Definitions.Def_UnifiedFBSDE_Main_BackwardODE

open MeasureTheory Set

namespace UnifiedFBSDE.Main

theorem lemma_5_1 (T : ℝ) (hT : 0 < T) (F0 F1 F2 : ℝ → ℝ → ℝ)
    (hF0 : Measurable (Function.uncurry F0)) (hF1 : Measurable (Function.uncurry F1))
    (hF2 : Measurable (Function.uncurry F2))
    (c1 c2 : ℝ → ℝ) (hc1 : IntegrableOn c1 (Icc 0 T)) (hc2 : IntegrableOn c2 (Icc 0 T))
    (h0 h1 h2 C1 C2 L : ℝ) (hL : 0 ≤ L) (y1 y2 : ℝ → ℝ)
    -- (i)
    (hh : h1 ≤ h0 ∧ h0 ≤ h2)
    (hF : ∀ t ∈ Icc 0 T, ∀ y : ℝ, F1 t y ≤ F0 t y ∧ F0 t y ≤ F2 t y)
    -- (ii)
    (hy1 : SolvesBackwardODE T (h1 - C1) (fun s y => F1 s y + c1 s) y1) (hy1b : BoundedOn T y1)
    (hy2 : SolvesBackwardODE T (h2 + C2) (fun s y => F2 s y - c2 s) y2) (hy2b : BoundedOn T y2)
    (hy12 : ∀ t ∈ Icc 0 T, y1 t ≤ y2 t)
    -- (iii)
    (hLip : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (y1 t) (y2 t), ∀ y' ∈ Icc (y1 t) (y2 t),
      |F0 t y - F0 t y'| ≤ L * |y - y'| ∧ |F1 t y - F1 t y'| ≤ L * |y - y'| ∧
        |F2 t y - F2 t y'| ≤ L * |y - y'|)
    -- (iv)
    (hC1 : ∀ α : ℝ → ℝ, Measurable α → (∀ s, |α s| ≤ L) → ∀ t ∈ Icc 0 T,
      ∫ s in t..T, Real.exp (-∫ r in s..T, α r) * c1 s ≤ C1)
    (hC2 : ∀ α : ℝ → ℝ, Measurable α → (∀ s, |α s| ≤ L) → ∀ t ∈ Icc 0 T,
      ∫ s in t..T, Real.exp (-∫ r in s..T, α r) * c2 s ≤ C2) :
    ∃ y0 : ℝ → ℝ, SolvesBackwardODE T h0 F0 y0 ∧
      (∀ t ∈ Icc 0 T, y1 t ≤ y0 t ∧ y0 t ≤ y2 t) ∧
      ∀ y : ℝ → ℝ, SolvesBackwardODE T h0 F0 y → (∀ t ∈ Icc 0 T, y1 t ≤ y t ∧ y t ≤ y2 t) →
        ∀ t ∈ Icc 0 T, y t = y0 t := by sorry

end UnifiedFBSDE.Main

