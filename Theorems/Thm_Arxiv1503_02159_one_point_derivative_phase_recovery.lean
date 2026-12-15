import Mathlib
import Definitions.Def_Arxiv1503_02159_Basic

open MeasureTheory Filter Topology

namespace Arxiv1503_02159

theorem one_point_derivative_phase_recovery (v : ℝ → ℝ) (hv : IsAdmissiblePotential v)
    (k : ℝ) (hk : 0 < k) (ψ : ℝ → ℂ) (s21 s22 : ℂ) (hψ : IsScatteringSolution v k ψ s21 s22)
    (x : ℝ) (hx : x < 0) :
    0 < ‖ψ x‖ ^ 2 - (s21 * Complex.exp (-(2 * k * x * Complex.I))).im ^ 2 ∧
    (s21 * Complex.exp (-(2 * k * x * Complex.I))).re =
      -1 + Real.sqrt (‖ψ x‖ ^ 2 - (s21 * Complex.exp (-(2 * k * x * Complex.I))).im ^ 2) ∧
    (s21 * Complex.exp (-(2 * k * x * Complex.I))).im =
      1 / (4 * k) * deriv (fun y => ‖ψ y‖ ^ 2) x := by sorry

end Arxiv1503_02159

