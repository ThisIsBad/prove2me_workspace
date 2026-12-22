import Mathlib
import Definitions.Def_ScalarMultiRisk_StandingAssumptions
import Definitions.Def_ScalarMultiRisk_priceSet
import Definitions.Def_ScalarMultiRisk_piS
import Definitions.Def_ScalarMultiRisk_InLinftyE

open MeasureTheory

namespace ScalarMultiRisk

/-- **Proposition 4.7.** arXiv:1807.10694v5, Proposition 4.7, p.20. For `S ∈ 𝒮`, `X ∈ L∞(ℝ^d)`
and any time `t`: `π^S_t(X) ∈ L∞_t(ℝ)` if and only if `π^S_t(0) ∈ L∞_t(ℝ)`. -/
theorem proposition_4_7 {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d]
    (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (hρ : StandingAssumptions A ρ)
    {S : Fin (T + 1) → Ω → Fin d → ℝ} (hS : S ∈ priceSet A)
    {X : Ω → Fin d → ℝ} (hX : X ∈ LinftyFull A.toFilteredSpace (Fin.last T))
    (t : Fin (T + 1)) :
    InLinftyE A.toFilteredSpace t (piS A ρ S t X) ↔
      InLinftyE A.toFilteredSpace t (piS A ρ S t 0) := by sorry

end ScalarMultiRisk

