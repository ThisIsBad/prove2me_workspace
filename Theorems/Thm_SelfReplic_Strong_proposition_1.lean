import Mathlib
import Definitions.Def_SelfReplic_Strong_Model

namespace SelfReplic.Strong

open MeasureTheory

/-- Proposition 1, p. 9: after production is switched on, it is never optimal to switch it off
(until `T` or inventory depletion). If an optimal trajectory has produced a positive amount by
time `t₀` and still holds inventory at `t₁ ≥ t₀`, then `p = rI` almost everywhere on `[t₀, t₁]`.
The hypothesis `0 < ρc + h` is an addition (see the natural-language statement). -/
theorem proposition_1 (P : Params) (hP : P.Standing) (hcost : 0 < P.rho * P.c + P.h)
    (x : Traj) (hx : IsOptimal P x) (t₀ t₁ : ℝ) (h0 : 0 ≤ t₀) (h01 : t₀ ≤ t₁) (h1T : t₁ ≤ P.T)
    (hon : 0 < ∫ u in (0:ℝ)..t₀, x.p u) (hI : 0 < x.I t₁) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ t₁)), x.p t = P.r * x.I t := by sorry

end SelfReplic.Strong

