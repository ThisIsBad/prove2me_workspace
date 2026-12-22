import Mathlib
import Definitions.Def_ScalarMultiRisk_LinftyFull

open MeasureTheory

namespace ScalarMultiRisk

/-- **`L∞_t(ℝ)` membership for an extended random variable.** arXiv:1807.10694v5, p.18–20: the
condition "`π^S_t(X) ∈ L∞_t(ℝ)`" for the extended-valued `π^S_t(X)`: it is a.s. finite and
a.s. equal to a bounded `F_t`-measurable real random variable. -/
def InLinftyE {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} (B : FilteredSpace Ω T)
    (t : Fin (T + 1)) (f : Ω → EReal) : Prop :=
  ∃ g ∈ (LinftyFull B t : Set (Ω → ℝ)), f =ᵐ[B.P] fun ω => (g ω : EReal)

end ScalarMultiRisk
