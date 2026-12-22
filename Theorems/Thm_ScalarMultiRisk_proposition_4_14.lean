import Mathlib
import Definitions.Def_ScalarMultiRisk_StandingAssumptions
import Definitions.Def_ScalarMultiRisk_priceSetStar
import Definitions.Def_ScalarMultiRisk_phiS
import Definitions.Def_ScalarMultiRisk_TimeConsistent

open MeasureTheory

namespace ScalarMultiRisk

/-- **Proposition 4.14.** arXiv:1807.10694v5, Proposition 4.14, p.24. For `S ∈ 𝒮*`, `(π^S_t)` is
time consistent if and only if `(φ^S_t)` is. -/
theorem proposition_4_14 {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d]
    (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (hρ : StandingAssumptions A ρ)
    {S : Fin (T + 1) → Ω → Fin d → ℝ} (hS : S ∈ priceSetStar A ρ) :
    TimeConsistent A.toFilteredSpace (fun t => piS A ρ S t) ↔
      TimeConsistent A.toFilteredSpace (fun t => phiS A ρ S t) := by sorry

end ScalarMultiRisk

