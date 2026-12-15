import Mathlib
import Definitions.Def_QubitPhaseEst_avgCost

open scoped Matrix ComplexOrder

namespace QubitPhaseEst

/-- **Eq. (10).** arXiv:quant-ph/0411133v3, Sec. II, Eq. (10), p. 2: the averaged cosine is
`⟨c⟩ = Re Σ_{m,a,b} ⟨m, a|ξ|m+1, b⟩⟨m+1, b|R|m, a⟩`.

**Formalization Note.** The labels `(m, a)` and `(m+1, b)` are computational basis vectors `x`, `y`
with `m(y) = m(x) + 1`. The Hermiticity hypotheses hold for every density matrix and seed; they are
what makes the two terms `e^{±iφ′}` of (9) complex conjugates. -/
theorem eq_10 {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) (hR : R.IsHermitian) (hξ : ξ.IsHermitian) :
    avgCost Real.cos R ξ = (∑ x, ∑ y, if mz y = mz x + 1 then ξ x y * R y x else 0).re := by sorry

end QubitPhaseEst

