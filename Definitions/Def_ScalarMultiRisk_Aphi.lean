import Mathlib
import Definitions.Def_ScalarMultiRisk_phiS
import Definitions.Def_ScalarMultiRisk_acceptanceSet

open MeasureTheory

namespace ScalarMultiRisk

/-- **The acceptance set `A^φ_t`.** arXiv:1807.10694v5, proof of Corollary 4.10, p.22:
`A^φ_t = {Z ∈ L∞(ℝ) | φ^S_t(Z) ≤ 0}`. -/
def Aphi {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d] (A : Market Ω T d)
    (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (t : Fin (T + 1)) : Set (Ω → ℝ) :=
  acceptanceSet A.toFilteredSpace (phiS A ρ S t)

end ScalarMultiRisk
