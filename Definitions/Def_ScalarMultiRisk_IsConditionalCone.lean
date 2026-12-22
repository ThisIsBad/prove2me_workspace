import Mathlib
import Definitions.Def_ScalarMultiRisk_Linfty

open MeasureTheory

namespace ScalarMultiRisk

/-- **Conditional cone.** arXiv:1807.10694v5, Proposition 4.6, p.20 (used, not defined, there): a
set `C` with `λX ∈ C` for every `X ∈ C` and `λ ∈ L∞_t(ℝ₊)`. -/
def IsConditionalCone {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : FilteredSpace Ω T) (t : Fin (T + 1)) (C : Set (Ω → E)) : Prop :=
  ∀ X ∈ C, ∀ l ∈ Linfty B t (fun _ => Set.Ici (0 : ℝ)), (fun ω => l ω • X ω) ∈ C

end ScalarMultiRisk
