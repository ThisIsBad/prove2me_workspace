import Mathlib
import Definitions.Def_UncoupledDyn_Continuum_Setting

namespace UncoupledDyn.Continuum

/-- Appendix, p. 1835, and footnote 21: there are `C > 0` and `ε₀ > 0` such that for every
`0 < ε < ε₀` and all `a, b` with `‖a‖, ‖b‖ < ε`, `ψ_a` is a continuous map `D → D` and
(1) `‖ψ_a − φ‖ ≤ Cε` on `D`; (2) `ψ_a(z) = a` for `‖z‖ ≤ 2ε`; (3) `φ(ψ_a(z)) = z` iff `z = 2a`;
(4) `ψ_b(ψ_a(z)) = z` iff `z = b`. -/
theorem psi_conditions :
    ∃ C > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ a b : ℂ, ‖a‖ < ε → ‖b‖ < ε →
      (ContinuousOn (psi ε a) D ∧ Set.MapsTo (psi ε a) D D) ∧
      (∀ z ∈ D, ‖psi ε a z - phi z‖ ≤ C * ε) ∧
      (∀ z : ℂ, ‖z‖ ≤ 2 * ε → psi ε a z = a) ∧
      (∀ z ∈ D, phi (psi ε a z) = z ↔ z = 2 * a) ∧
      (∀ z ∈ D, psi ε b (psi ε a z) = z ↔ z = b) := by sorry

end UncoupledDyn.Continuum

