import Mathlib
import Definitions.Def_ScalarMultiRisk_Market

open MeasureTheory Matrix

namespace ScalarMultiRisk

/-- **The pointwise dual cone `K_t⁺(ω)`.** arXiv:1807.10694v5, (4.3), p.18:
`K_t⁺(ω) = {y ∈ ℝ^d | yᵀx ≥ 0 ∀ x ∈ K_t(ω)}`. -/
def pointwiseDual {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} (A : Market Ω T d)
    (t : Fin (T + 1)) (ω : Ω) : Set (Fin d → ℝ) :=
  {y | ∀ x ∈ A.K t ω, 0 ≤ y ⬝ᵥ x}

end ScalarMultiRisk
