import Mathlib
import Definitions.Def_ScalarMultiRisk_priceSetAt

open MeasureTheory

namespace ScalarMultiRisk

/-- **The set `𝒮*`.** arXiv:1807.10694v5, Definition 4.13, p.24: `𝒮* := ⋂_{t ≥ 0} 𝒮_t`. -/
def priceSetStar {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d] (A : Market Ω T d)
    (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ) : Set (Fin (T + 1) → Ω → Fin d → ℝ) :=
  ⋂ t, priceSetAt A ρ t

end ScalarMultiRisk
