import Mathlib
import Definitions.Def_ScalarMultiRisk_LinftyFull

open MeasureTheory

namespace ScalarMultiRisk

/-- **Conditional positive homogeneity.** arXiv:1807.10694v5, Definition 3.1, p.7:
`ρ_t(λX) = λρ_t(X)` for every `λ ∈ L∞_t(ℝ₊)`. A scalarized conditional convex risk measure with
this property is *coherent*. -/
def IsCoherent {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : FilteredSpace Ω T) (t : Fin (T + 1)) (r : (Ω → E) → Ω → ℝ) : Prop :=
  ∀ X ∈ LinftyFull B (Fin.last T), ∀ l ∈ Linfty B t (fun _ => Set.Ici (0 : ℝ)),
    r (fun ω => l ω • X ω) =ᵐ[B.P] fun ω => l ω * r X ω

end ScalarMultiRisk
