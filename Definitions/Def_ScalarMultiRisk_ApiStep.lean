import Mathlib
import Definitions.Def_ScalarMultiRisk_Api
import Definitions.Def_ScalarMultiRisk_LinftyFull

open MeasureTheory

namespace ScalarMultiRisk

/-- **The stepped acceptance set `A^π_{t,s}`.** arXiv:1807.10694v5, Corollary 4.11(1), p.23:
`A^π_{t,s} := A^π_t ∩ L∞_s(ℝ^d)`. -/
def ApiStep {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} (A : Market Ω T d)
    (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (t s : Fin (T + 1)) : Set (Ω → Fin d → ℝ) :=
  Api A ρ S t ∩ LinftyFull A.toFilteredSpace s

end ScalarMultiRisk
