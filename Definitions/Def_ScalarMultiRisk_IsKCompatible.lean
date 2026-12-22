import Mathlib
import Definitions.Def_ScalarMultiRisk_KK
import Definitions.Def_ScalarMultiRisk_LinftyFull
import Definitions.Def_ScalarMultiRisk_IsEssInf

open MeasureTheory

namespace ScalarMultiRisk

/-- **`𝕂_t`-compatibility.** arXiv:1807.10694v5, Definition 3.1, p.7:
`ρ_t(X) = ess inf_{k ∈ 𝕂_t} ρ_t(X − k)` for every `X ∈ L∞(ℝ^d)`. -/
def IsKCompatible {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} (A : Market Ω T d)
    (t : Fin (T + 1)) (r : (Ω → Fin d → ℝ) → Ω → ℝ) : Prop :=
  ∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
    IsEssInf A.P (fun k : KK A t => fun ω => (r (X - k.1) ω : EReal)) fun ω => (r X ω : EReal)

end ScalarMultiRisk
