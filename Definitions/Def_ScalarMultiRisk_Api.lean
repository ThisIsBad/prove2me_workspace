import Mathlib
import Definitions.Def_ScalarMultiRisk_piS
import Definitions.Def_ScalarMultiRisk_acceptanceSet

open MeasureTheory

namespace ScalarMultiRisk

/-- **The acceptance set `A^π_t`.** arXiv:1807.10694v5, Proposition 4.5, p.19:
`A^π_t := {X ∈ L∞(ℝ^d) | π^S_t(X) ≤ 0}`. -/
def Api {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} (A : Market Ω T d)
    (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (t : Fin (T + 1)) : Set (Ω → Fin d → ℝ) :=
  acceptanceSet A.toFilteredSpace (piS A ρ S t)

end ScalarMultiRisk
