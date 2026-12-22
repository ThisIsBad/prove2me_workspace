import Mathlib
import Definitions.Def_ScalarMultiRisk_Aphi
import Definitions.Def_ScalarMultiRisk_LinftyFull

open MeasureTheory

namespace ScalarMultiRisk

/-- **The stepped acceptance set `A^φ_{t,s}`.** arXiv:1807.10694v5, proof of Corollary 4.11, p.23:
`A^φ_{t,s} := A^φ_t ∩ L∞_s(ℝ)`, the acceptance set of the restriction `φ^S_{t,s}` of `φ^S_t` to
`L∞_s(ℝ)`.

**Formalization Note.** The definition makes sense for `t ≤ s`, including `t = s`, as used by
Lemma 4.18. -/
def AphiStep {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d] (A : Market Ω T d)
    (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (t s : Fin (T + 1)) : Set (Ω → ℝ) :=
  Aphi A ρ S t ∩ LinftyFull A.toFilteredSpace s

end ScalarMultiRisk
