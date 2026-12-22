import Mathlib
import Definitions.Def_TeschlQM_TraceClass_schattenClass
import Definitions.Def_TeschlQM_TraceClass_trace

namespace TeschlQM.TraceClass

open scoped ComplexOrder

/-- Teschl, Lemma 6.16, p. 144. Suppose `K`, `K₁`, `K₂` are trace class and `A` is bounded.
(i) The trace is linear: `tr(K₁ + K₂) = tr(K₁) + tr(K₂)` and `tr(cK) = c tr(K)`.
(ii) `tr(K*) = tr(K)*` (complex conjugate).
(iii) If `K₁ ≤ K₂` (i.e. `K₂ - K₁ ≥ 0`, Mathlib's Loewner order), then `tr(K₁) ≤ tr(K₂)`, in the
partial order of `ℂ` (`tr(K₂) - tr(K₁)` is a nonnegative real number).
(iv) `tr(AK) = tr(KA)`. -/
theorem trace_properties {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K K₁ K₂ A : H →L[ℂ] H) (hK : IsTraceClass K) (hK₁ : IsTraceClass K₁)
    (hK₂ : IsTraceClass K₂) :
    (trace (K₁ + K₂) = trace K₁ + trace K₂ ∧ ∀ c : ℂ, trace (c • K) = c * trace K) ∧
    trace (ContinuousLinearMap.adjoint K) = starRingEnd ℂ (trace K) ∧
    (K₁ ≤ K₂ → trace K₁ ≤ trace K₂) ∧
    trace (A * K) = trace (K * A) := by sorry

end TeschlQM.TraceClass

