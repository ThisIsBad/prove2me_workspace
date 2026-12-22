import Mathlib
import Definitions.Def_ScalarMultiRisk_payoff

open MeasureTheory

namespace ScalarMultiRisk

/-- **The image `S^T 𝒟`.** arXiv:1807.10694v5, Corollary 4.10, p.22, and Corollary 4.11, p.23:
`S^T 𝒟 := {S^T X | X ∈ 𝒟}` for a set `𝒟` of portfolios.

**Formalization Note.** Portfolios are classes in the paper, so the image is taken up to
`P`-a.e. equality. -/
def payoffImage {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) (S : Ω → Fin d → ℝ)
    (C : Set (Ω → Fin d → ℝ)) : Set (Ω → ℝ) :=
  {Z | ∃ X ∈ C, Z =ᵐ[P] payoff S X}

end ScalarMultiRisk
