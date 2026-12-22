import Mathlib
import Definitions.Def_ScalarMultiRisk_ApiStep
import Definitions.Def_ScalarMultiRisk_essSupE
import Definitions.Def_ScalarMultiRisk_payoff

open MeasureTheory

namespace ScalarMultiRisk

/-- **The stepped penalty `β^S_{t,s}(ℚ)`.** arXiv:1807.10694v5, Corollary 4.11(2), p.23:
`β^S_{t,s}(ℚ) = ess sup_{X ∈ A^π_{t,s}} −𝔼^ℚ[S_s^T X | F_t]`.

**Formalization Note.** The corollary asserts that this formula is the minimal penalty of the
stepped risk measure `φ^S_{t,s}`. Here it is the definition, and that assertion is a statement
of the corollary about the ess sup over `A^φ_{t,s}`. -/
noncomputable def betaStep {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} (A : Market Ω T d)
    (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (t s : Fin (T + 1)) (Q : Measure Ω) : Ω → EReal :=
  essSupE A.P fun X : ApiStep A ρ S t s =>
    fun ω => ((-(Q[payoff (S s) X.1 | A.F t] ω) : ℝ) : EReal)

end ScalarMultiRisk
