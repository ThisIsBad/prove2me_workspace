import Mathlib
import Definitions.Def_ScalarMultiRisk_beta
import Definitions.Def_ScalarMultiRisk_Qe

open MeasureTheory

namespace ScalarMultiRisk

/-- **The set `Q*(S)`.** arXiv:1807.10694v5, (4.9), p.24:
`Q*(S) := {ℚ ∈ 𝒬^e(S) | β_0(ℚ,S) < ∞}`.

**Formalization Note.** `β_0(ℚ,S)` is `F₀`-measurable, hence a.s. a constant, and `< ∞` means
a.s. -/
def QStar {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} (A : Market Ω T d)
    (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ) :
    Set (Measure Ω) :=
  {Q ∈ Qe A S | ∀ᵐ ω ∂A.P, beta A ρ 0 Q S ω < ⊤}

end ScalarMultiRisk
