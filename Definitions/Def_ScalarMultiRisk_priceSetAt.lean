import Mathlib
import Definitions.Def_ScalarMultiRisk_priceSet
import Definitions.Def_ScalarMultiRisk_piS
import Definitions.Def_ScalarMultiRisk_InLinftyE

open MeasureTheory

namespace ScalarMultiRisk

/-- **The set `𝒮_t`.** arXiv:1807.10694v5, p.20: `𝒮_t := {S ∈ 𝒮 | π^S_t(0) ∈ L∞_t(ℝ)}`. -/
def priceSetAt {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d] (A : Market Ω T d)
    (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ) (t : Fin (T + 1)) :
    Set (Fin (T + 1) → Ω → Fin d → ℝ) :=
  {S ∈ priceSet A | InLinftyE A.toFilteredSpace t (piS A ρ S t 0)}

end ScalarMultiRisk
