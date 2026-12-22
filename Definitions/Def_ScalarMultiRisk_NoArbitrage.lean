import Mathlib
import Definitions.Def_ScalarMultiRisk_Gamma

open MeasureTheory

namespace ScalarMultiRisk

/-- **The no-arbitrage condition (NA).** arXiv:1807.10694v5, Definition 4.3, p.18:
`[∑_{s=0}^T Γ_s(S_s)] ∩ [−Γ_T(S_T)] ⊆ Γ_T(S_T)`.

**Formalization Note.** The Minkowski sum is taken on a.e.-classes. -/
def NoArbitrage {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} (B : FilteredSpace Ω T)
    (S : Fin (T + 1) → Ω → Fin d → ℝ) : Prop :=
  ∀ X : Ω → Fin d → ℝ, (∃ f : Fin (T + 1) → Ω → Fin d → ℝ,
      (∀ s, f s ∈ Gamma B S s) ∧ X =ᵐ[B.P] ∑ s, f s) →
    -X ∈ Gamma B S (Fin.last T) → X ∈ Gamma B S (Fin.last T)

end ScalarMultiRisk
