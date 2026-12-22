import Mathlib
import Definitions.Def_ScalarMultiRisk_LinftyFull

open MeasureTheory

namespace ScalarMultiRisk

/-- **Acceptance set of a map.** `{X ∈ L∞(E) | r(X) ≤ 0 a.s.}`. arXiv:1807.10694v5: this is the
form of `A^π_t` (Prop 4.5, p.19) and `A^φ_t` (p.22), and of `A_t` by Assumption 3.3 (p.8).

**Formalization Note.** The maps are `EReal`-valued because `π^S_t` is (Definition 4.2). -/
def acceptanceSet {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {E : Type*} [NormedAddCommGroup E]
    (B : FilteredSpace Ω T) (r : (Ω → E) → Ω → EReal) : Set (Ω → E) :=
  {X ∈ LinftyFull B (Fin.last T) | r X ≤ᵐ[B.P] 0}

end ScalarMultiRisk
