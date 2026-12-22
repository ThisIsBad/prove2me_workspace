import Mathlib
import Definitions.Def_ScalarMultiRisk_phiS

open MeasureTheory

namespace ScalarMultiRisk

/-- **The real version of `φ^S_t`.** Proposition 4.9 of arXiv:1807.10694v5, p.22, says that
`φ^S_t` is a map into `L∞_t(ℝ)`; this is the same map with its values read as reals.

**Formalization Note.** `EReal.toReal` sends `±∞` to `0`; Proposition 4.9 states alongside that
`φ^S_t(Z)` is a.s. equal to this real version, so that junk value is confined to a null set. -/
noncomputable def phiReal {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d]
    (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (S : Fin (T + 1) → Ω → Fin d → ℝ) (t : Fin (T + 1)) (Z : Ω → ℝ) : Ω → ℝ :=
  fun ω => (phiS A ρ S t Z ω).toReal

end ScalarMultiRisk
