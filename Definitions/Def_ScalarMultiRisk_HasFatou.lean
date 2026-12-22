import Mathlib
import Definitions.Def_ScalarMultiRisk_LinftyFull

open MeasureTheory

namespace ScalarMultiRisk

/-- **Fatou property.** arXiv:1807.10694v5, Definition 3.5, p.9:
`ρ_t(X) ≤ lim inf_{n→∞} ρ_t(X_n)` a.s. for any `‖·‖_∞`-bounded sequence `X_n` converging to `X`
almost surely.

**Formalization Note.** The `lim inf` is taken in `EReal`, so it is meaningful for every
sequence of reals. -/
def HasFatou {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {E : Type*} [NormedAddCommGroup E]
    (B : FilteredSpace Ω T) (r : (Ω → E) → Ω → ℝ) : Prop :=
  ∀ X ∈ LinftyFull B (Fin.last T), ∀ Xn : ℕ → Ω → E,
    (∀ n, Xn n ∈ LinftyFull B (Fin.last T)) →
    (∃ C : ℝ, ∀ n, ∀ᵐ ω ∂B.P, ‖Xn n ω‖ ≤ C) →
    (∀ᵐ ω ∂B.P, Filter.Tendsto (fun n => Xn n ω) Filter.atTop (nhds (X ω))) →
    ∀ᵐ ω ∂B.P, (r X ω : EReal) ≤ Filter.liminf (fun n => (r (Xn n) ω : EReal)) Filter.atTop

end ScalarMultiRisk
