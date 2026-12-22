import Mathlib
import Definitions.Def_TeschlQM_TraceClass_schattenClass

namespace TeschlQM.TraceClass

/-- Teschl, Lemma 6.13, pp. 142–143. An operator is trace class if and only if it can be written as
the product of two Hilbert–Schmidt operators, `K = K₁K₂`, and in this case (for every such
factorization) `‖K‖₁ ≤ ‖K₁‖₂‖K₂‖₂` (6.24). -/
theorem traceClass_iff_mul_hilbertSchmidt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) :
    (IsTraceClass K ↔
      ∃ K₁ K₂ : H →L[ℂ] H, IsHilbertSchmidt K₁ ∧ IsHilbertSchmidt K₂ ∧ K = K₁ * K₂) ∧
    (∀ K₁ K₂ : H →L[ℂ] H, IsHilbertSchmidt K₁ → IsHilbertSchmidt K₂ → K = K₁ * K₂ →
      schattenNorm 1 K ≤ schattenNorm 2 K₁ * schattenNorm 2 K₂) := by sorry

end TeschlQM.TraceClass

