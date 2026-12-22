import Mathlib
import Definitions.Def_TeschlQM_TraceClass_schattenClass

namespace TeschlQM.TraceClass

universe u v

open scoped ENNReal

/-- Teschl, Lemma 6.10, p. 140. A compact operator `K` is Hilbert–Schmidt if and only if
`∑_n ‖Kψ_n‖² < ∞` (6.16) for some orthonormal basis `{ψ_n}`, and in this case
`∑_n ‖Kψ_n‖² = ‖K‖₂²` (6.17) for any orthonormal basis. Sums of the nonnegative terms `‖Kψ_n‖²` are
taken in `[0, ∞]`. -/
theorem hilbertSchmidt_iff_sum_norm_sq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (hK : K ∈ TeschlQM.Shared.compactOperators H) :
    (IsHilbertSchmidt K ↔
      ∃ (ι : Type u) (ψ : HilbertBasis ι ℂ H), ∑' n, (‖K (ψ n)‖₊ : ℝ≥0∞) ^ 2 < ⊤) ∧
    (IsHilbertSchmidt K → ∀ (ι : Type v) (ψ : HilbertBasis ι ℂ H),
      ∑' n, (‖K (ψ n)‖₊ : ℝ≥0∞) ^ 2 = schattenNorm 2 K ^ 2) := by sorry

end TeschlQM.TraceClass

