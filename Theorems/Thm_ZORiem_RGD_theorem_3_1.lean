import Mathlib
import Definitions.Def_ProjLikeRetr_Retractor_IsSubmanifold
import Definitions.Def_ZORiem_RGD_IsRetraction
import Definitions.Def_ZORiem_RGD_rgrad
import Definitions.Def_ZORiem_RGD_Algorithm

open MeasureTheory ProbabilityTheory ProjLikeRetr.Retractor
open scoped InnerProductSpace ENNReal

namespace ZORiem.RGD

/-- Theorem 3.1, (3.1), p. 15: let `M` be a `C¹` embedded submanifold of dimension `d`, `R` a global
retraction, and `f` satisfy Assumption 2.1 with constant `L > 0`, with a minimizer `x*` over `M`. Run
ZO-RGD (Algorithm 1) from `x₀ ∈ M` with smoothing `µ > 0` and step `η̂ = 1/(2(d+4)L)` on i.i.d.
standard Gaussian draws. Then for every `N`,
`(1/(N+1)) Σ_{k=0}^{N} E‖grad f(x_k)‖² ≤ (4/η̂)((f(x₀) − f(x*))/(N+1) + C(µ))`,
with `C(µ) = Cmu L µ d` (the corrected constant, see `Cmu`). -/
theorem theorem_3_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M)
    (R : E → E → E) (hR : IsRetraction M R) (hRmeas : Measurable (Function.uncurry R))
    (hPmeas : Measurable (fun x : E => (tangentSpace M x).starProjection))
    (f : E → ℝ) (hf : Differentiable ℝ f) (L : ℝ) (hL : 0 < L)
    (hA21 : ∀ x ∈ M, ∀ η ∈ tangentSpace M x,
      |f (R x η) - f x - ⟪rgrad M f x, η⟫_ℝ| ≤ L / 2 * ‖η‖ ^ 2)
    (xstar : E) (hxstar : xstar ∈ M) (hmin : ∀ y ∈ M, f xstar ≤ f y)
    (x₀ : E) (hx₀ : x₀ ∈ M) (mu : ℝ) (hmu : 0 < mu) (N : ℕ) :
    (1 / ((N : ℝ≥0∞) + 1)) * ∑ k ∈ Finset.range (N + 1),
        ∫⁻ ω, ENNReal.ofReal
          (‖rgrad M f (iterate M R f mu (1 / (2 * ((d : ℝ) + 4) * L)) x₀ k ω)‖ ^ 2) ∂(gaussSeq E) ≤
      ENNReal.ofReal ((4 / (1 / (2 * ((d : ℝ) + 4) * L))) *
        ((f x₀ - f xstar) / ((N : ℝ) + 1) + Cmu L mu d)) := by sorry

end ZORiem.RGD

