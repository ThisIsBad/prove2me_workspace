import Definitions.Def_FDivToolkit_IsAdmissibleH
import Definitions.Def_FDivToolkit_Fstar

open Set

namespace FDivToolkit

open Classical in

/-- The conjugate formula, Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020), proof of
Proposition 1, p.31: `F*` is real-valued, `F*(x) = x exp(H⁻¹(x)) − F(exp(H⁻¹(x)))` for all `x > L`,
`F*(x) = −F(0)` for all `x ≤ L`, and `(F*)′(x) = 1_{x>L} e^{H⁻¹(x)}`.

**Formalization Note.** `x > L` is `x ∈ range H`. If some `x ≤ L` exists then `L` is finite, and then
`F(0) ≤ −L < ∞`, so `F(0)` is a real number in the second case. -/
theorem conjugate_formula {H : ℝ → ℝ} (hH : IsAdmissibleH H) :
    (∀ x : ℝ, FstarE H x ≠ ⊤ ∧ FstarE H x ≠ ⊥) ∧
    (∀ x ∈ range H,
      Fstar H x = x * Real.exp (Hinv H x) - Fh H (Real.exp (Hinv H x))) ∧
    (∀ x, x ∉ range H → F0 H ≠ ⊤ ∧ Fstar H x = -(F0 H).toReal) ∧
    (∀ x : ℝ, HasDerivAt (Fstar H) (if x ∈ range H then Real.exp (Hinv H x) else 0) x) := by sorry

end FDivToolkit

