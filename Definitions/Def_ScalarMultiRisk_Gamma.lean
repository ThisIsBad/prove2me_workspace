import Mathlib
import Definitions.Def_ScalarMultiRisk_LinftyFull
import Definitions.Def_ScalarMultiRisk_payoff

open MeasureTheory

namespace ScalarMultiRisk

/-- **The set `Γ_t(S_t)`.** arXiv:1807.10694v5, Definition 4.3, p.18:
`Γ_t(S_t) := {Z ∈ L∞_t(ℝ^d) | S_t^T Z ≥ 0 a.s.}`. -/
def Gamma {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} (B : FilteredSpace Ω T)
    (S : Fin (T + 1) → Ω → Fin d → ℝ) (t : Fin (T + 1)) : Set (Ω → Fin d → ℝ) :=
  {Z ∈ LinftyFull B t | ∀ᵐ ω ∂B.P, 0 ≤ payoff (S t) Z ω}

end ScalarMultiRisk
