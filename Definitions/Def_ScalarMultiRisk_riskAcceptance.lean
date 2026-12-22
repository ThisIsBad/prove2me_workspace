import Mathlib
import Definitions.Def_ScalarMultiRisk_Market
import Definitions.Def_ScalarMultiRisk_acceptanceSet

open MeasureTheory

namespace ScalarMultiRisk

/-- **The acceptance set `A_t`.** arXiv:1807.10694v5, Assumption 3.3, p.8:
`A_t = {X ∈ L∞(ℝ^d) | 0 ∈ R_t(X)}`, which is `{X ∈ L∞(ℝ^d) | ρ_t(X) ≤ 0 a.s.}` because
`R_t(X) = (ρ_t(X) + L∞_t(ℝ₊))e₁` (Theorem 3.2). -/
def riskAcceptance {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} (A : Market Ω T d)
    (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ) (t : Fin (T + 1)) : Set (Ω → Fin d → ℝ) :=
  acceptanceSet A.toFilteredSpace fun X ω => (ρ t X ω : EReal)

end ScalarMultiRisk
