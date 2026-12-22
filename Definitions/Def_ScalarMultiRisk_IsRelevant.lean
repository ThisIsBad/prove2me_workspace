import Mathlib
import Definitions.Def_ScalarMultiRisk_FilteredSpace

open MeasureTheory

namespace ScalarMultiRisk

/-- **Relevance.** arXiv:1807.10694v5, Definition 3.15, p.15:
`ℙ(ρ_t(−ε 1_D e₁) > ρ_t(0)) > 0` for every `ε > 0` and every `D ∈ F` with `ℙ(D) > 0`. -/
def IsRelevant {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : FilteredSpace Ω T) (e : E) (r : (Ω → E) → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : Set Ω, MeasurableSet D → 0 < B.P D →
    0 < B.P {ω | r 0 ω < r (fun ω' => (-ε * D.indicator 1 ω') • e) ω}

end ScalarMultiRisk
