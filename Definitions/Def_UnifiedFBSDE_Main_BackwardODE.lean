import Mathlib

namespace UnifiedFBSDE.Main

open MeasureTheory Set

/-- `y` solves the backward integral equation `y_t = h + ∫ₜᵀ F(s, y_s) ds` on `[0, T]`:
for every `t ∈ [0, T]`, the integrand `s ↦ F(s, y_s)` is integrable on `[t, T]` and the equation
holds. Values of `y` outside `[0, T]` are irrelevant. -/
def SolvesBackwardODE (T h : ℝ) (F : ℝ → ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T,
    IntegrableOn (fun s => F s (y s)) (Icc t T) ∧ y t = h + ∫ s in t..T, F s (y s)

/-- `y` is bounded on `[0, T]`. -/
def BoundedOn (T : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) T, |y t| ≤ C

end UnifiedFBSDE.Main
