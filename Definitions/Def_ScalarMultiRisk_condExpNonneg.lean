import Mathlib
import Definitions.Def_ScalarMultiRisk_FilteredSpace

open MeasureTheory

namespace ScalarMultiRisk

/-- **Conditional expectation of a nonnegative extended random variable.** The term
`𝔼^ℚ[β_s(ℚ,S) | F_t]` of arXiv:1807.10694v5, Theorem 4.15(4), p.24.

**Formalization Note.** `β_s(ℚ,S)` can be `+∞` on a non-null set, and Mathlib's real `condExp`
is `0` on non-integrable functions, so it cannot be used. This is Mathlib's `condLExp`, the
conditional Lebesgue expectation of the `ℝ≥0∞`-valued function `Y.toENNReal`, read back in
`EReal`. It is applied to `Y ≥ 0` a.s. only: under normalization `β_s(ℚ,S) ≥ −π^S_s(0) = 0`,
so `toENNReal` does not change `Y`. -/
noncomputable def condExpNonneg {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    (B : FilteredSpace Ω T) (Q : Measure Ω) (t : Fin (T + 1)) (Y : Ω → EReal) : Ω → EReal :=
  fun ω => ((condLExp (B.F t) Q (fun ω' => (Y ω').toENNReal) ω : ENNReal) : EReal)

end ScalarMultiRisk
