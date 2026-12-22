import Mathlib
import Definitions.Def_TeschlQM_TraceClass_schattenClass

namespace TeschlQM.TraceClass

open scoped ENNReal

/-- Teschl, Corollary 6.11, p. 141. The set of Hilbert–Schmidt operators forms a `∗`-ideal in
`𝔏(ℌ)`: it contains `0`, is closed under sums and scalar multiples, under multiplication by an
arbitrary bounded operator `A` on either side, and under taking adjoints; and
`‖KA‖₂ ≤ ‖A‖‖K‖₂`, respectively `‖AK‖₂ ≤ ‖A‖‖K‖₂` (6.18). -/
theorem hilbertSchmidt_star_ideal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    IsHilbertSchmidt (0 : H →L[ℂ] H) ∧
    (∀ K L : H →L[ℂ] H, IsHilbertSchmidt K → IsHilbertSchmidt L → IsHilbertSchmidt (K + L)) ∧
    (∀ (c : ℂ) (K : H →L[ℂ] H), IsHilbertSchmidt K → IsHilbertSchmidt (c • K)) ∧
    (∀ K : H →L[ℂ] H, IsHilbertSchmidt K → IsHilbertSchmidt (ContinuousLinearMap.adjoint K)) ∧
    (∀ K A : H →L[ℂ] H, IsHilbertSchmidt K →
      IsHilbertSchmidt (K * A) ∧ IsHilbertSchmidt (A * K) ∧
      schattenNorm 2 (K * A) ≤ (‖A‖₊ : ℝ≥0∞) * schattenNorm 2 K ∧
      schattenNorm 2 (A * K) ≤ (‖A‖₊ : ℝ≥0∞) * schattenNorm 2 K) := by sorry

end TeschlQM.TraceClass

