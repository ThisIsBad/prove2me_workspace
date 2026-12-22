import Mathlib
import Definitions.Def_ScalarMultiRisk_FilteredSpace

open MeasureTheory

namespace ScalarMultiRisk

/-- **`L∞_t(D)`.** arXiv:1807.10694v5, §2, p.5: the `F_t`-measurable essentially bounded random
vectors with values a.s. in `D`. Here `D` may be a random set, as in `L∞_s(K_s)` (p.7) and
`L∞_t(K_t⁺)` (4.3).

**Formalization Note.** Random vectors are functions `Ω → E`, not a.e.-classes: membership is
invariant under `P`-a.e. modification, and every statement of the mission concludes a.e.
(in)equalities. -/
def Linfty {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {E : Type*} [NormedAddCommGroup E]
    (B : FilteredSpace Ω T) (t : Fin (T + 1)) (D : Ω → Set E) : Set (Ω → E) :=
  {X | AEStronglyMeasurable[B.F t] X B.P ∧ MemLp X ⊤ B.P ∧ ∀ᵐ ω ∂B.P, X ω ∈ D ω}

end ScalarMultiRisk
