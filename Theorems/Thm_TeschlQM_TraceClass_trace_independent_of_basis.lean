import Mathlib
import Definitions.Def_TeschlQM_TraceClass_schattenClass
import Definitions.Def_TeschlQM_TraceClass_trace

namespace TeschlQM.TraceClass

universe v w

open scoped InnerProductSpace

/-- Teschl, Lemma 6.15, p. 143. If `K` is trace class, then for any orthonormal basis `{φ_n}` the
trace `tr(K) = ∑_n ⟨φ_n, Kφ_n⟩` (6.26) is finite and independent of the orthonormal basis: for every
Hilbert basis the family `⟨φ_n, Kφ_n⟩` is summable (unconditionally, hence absolutely, in `ℂ`), any
two Hilbert bases give the same sum, and that sum is `trace K`. -/
theorem trace_independent_of_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : H →L[ℂ] H) (hK : IsTraceClass K) :
    (∀ (ι : Type v) (φ : HilbertBasis ι ℂ H), Summable (fun n => ⟪φ n, K (φ n)⟫_ℂ)) ∧
    (∀ (ι : Type v) (κ : Type w) (φ : HilbertBasis ι ℂ H) (ψ : HilbertBasis κ ℂ H),
      ∑' n, ⟪φ n, K (φ n)⟫_ℂ = ∑' m, ⟪ψ m, K (ψ m)⟫_ℂ) ∧
    (∀ (ι : Type v) (φ : HilbertBasis ι ℂ H), ∑' n, ⟪φ n, K (φ n)⟫_ℂ = trace K) := by sorry

end TeschlQM.TraceClass

