import Mathlib
import Definitions.Def_Arxiv1906_02008_Basic

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Arxiv1906_02008

theorem kirchhoff_strip_uniqueness {n : ℕ} (hn : n = 2 ∨ n = 3)
    (km kp : ℝ) (hkm : 0 < km) (hk : km < kp)
    (xh θ : Rn n) (hxh : ‖xh‖ = 1) (hθ : ‖θ‖ = 1) (hne : xh ≠ θ) (soft : Bool)
    (D₁ D₂ : Set (Rn n)) (h₁ : IsScatteringDomain D₁) (hc₁ : Convex ℝ D₁)
    (h₂ : IsScatteringDomain D₂) (hc₂ : Convex ℝ D₂)
    (hdata : ∀ k ∈ Ioo km kp, kirchhoffU soft D₁ xh θ k = kirchhoffU soft D₂ xh θ k) :
    strip D₁ (phiDir xh θ) = strip D₂ (phiDir xh θ) := by sorry

end Arxiv1906_02008

