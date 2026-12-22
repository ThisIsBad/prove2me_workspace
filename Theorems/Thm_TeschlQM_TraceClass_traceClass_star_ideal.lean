import Mathlib
import Definitions.Def_TeschlQM_TraceClass_schattenClass

namespace TeschlQM.TraceClass

open scoped ENNReal

/-- Teschl, Corollary 6.14, p. 143. The set of trace class operators forms a `∗`-ideal in `𝔏(ℌ)`:
it contains `0`, is closed under sums and scalar multiples, under multiplication by an arbitrary
bounded operator `A` on either side, and under taking adjoints; and
`‖KA‖₁ ≤ ‖A‖‖K‖₁`, respectively `‖AK‖₁ ≤ ‖A‖‖K‖₁` (6.25). -/
theorem traceClass_star_ideal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    IsTraceClass (0 : H →L[ℂ] H) ∧
    (∀ K L : H →L[ℂ] H, IsTraceClass K → IsTraceClass L → IsTraceClass (K + L)) ∧
    (∀ (c : ℂ) (K : H →L[ℂ] H), IsTraceClass K → IsTraceClass (c • K)) ∧
    (∀ K : H →L[ℂ] H, IsTraceClass K → IsTraceClass (ContinuousLinearMap.adjoint K)) ∧
    (∀ K A : H →L[ℂ] H, IsTraceClass K →
      IsTraceClass (K * A) ∧ IsTraceClass (A * K) ∧
      schattenNorm 1 (K * A) ≤ (‖A‖₊ : ℝ≥0∞) * schattenNorm 1 K ∧
      schattenNorm 1 (A * K) ≤ (‖A‖₊ : ℝ≥0∞) * schattenNorm 1 K) := by sorry

end TeschlQM.TraceClass

