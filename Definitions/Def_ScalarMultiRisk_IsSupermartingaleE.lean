import Mathlib
import Definitions.Def_ScalarMultiRisk_FilteredSpace

open MeasureTheory

namespace ScalarMultiRisk

/-- **`ℚ`-supermartingale, for an `EReal`-valued process.** The meaning of "is a
`ℚ`-supermartingale" in arXiv:1807.10694v5, Theorem 4.15(5), p.25.

**Formalization Note.** `V` is `ℚ`-a.s. equal to a real process that is a `ℚ`-supermartingale in
Mathlib's sense for `(F_t)`, that is, adapted, `ℚ`-integrable, with `ℚ[W_s|F_t] ≤ W_t` for
`t ≤ s`. So each `V_t` is `ℚ`-a.s. finite. The process is compared with a version because the
filtration need not contain the null sets, and `V_t` is only a.e. `F_t`-measurable. -/
def IsSupermartingaleE {Ω : Type*} [m : MeasurableSpace Ω] {T : ℕ} (B : FilteredSpace Ω T)
    (Q : Measure Ω) (V : Fin (T + 1) → Ω → EReal) : Prop :=
  ∃ W : Fin (T + 1) → Ω → ℝ, Supermartingale W B.F Q ∧
    ∀ t, V t =ᵐ[Q] fun ω => (W t ω : EReal)

end ScalarMultiRisk
