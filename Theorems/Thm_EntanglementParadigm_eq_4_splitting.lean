import Definitions.Def_EntanglementParadigm_IsSideInformation
import Definitions.Def_QAlgorithms_Papers_Independent_Dependency50_P19

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Intakenext100.P75 (conditionedLastCMIBits discardReference)
open QAlgorithms.Papers.Independent.Dependency50.P19 (conditionalMutual)

namespace EntanglementParadigm

/-- Oppenheim, arXiv:0801.0458v1, Eq. (4), first equality, p.2: for a fixed purification
`|Ψ⟩_{ABE}` of `ρ_AB`, the values `½ I(A : B|C)` over all splittings of the purifying system into
`A′` and `C` are exactly the values `½ I(A : B|Λ(E))` over all channels `Λ` on `E`.

**Formalization Note.** Stated as an equality of sets of reals, which implies the equality of the
two infima of Eq. (4) and involves no `sInf`. Registers of a splitting are ordered
`B × (R × (A × C))`, with `R` the paper's `A′`, and positive dimensions are `Fin (k + 1)`. No
bound on any dimension is imposed. Entropies are in bits. Nonemptiness of the registers follows
from `‖Ψ‖ = 1`. -/
theorem eq_4_splitting {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (ρ : Mat (A × B)) (Ψ : EuclideanSpace ℂ ((A × B) × E)) (hΨ : ‖Ψ‖ = 1)
    (hpur : traceRight (pureDensity Ψ) = ρ) :
    {x : ℝ | ∃ r c : ℕ, ∃ ψ : Mat (B × (Fin (r + 1) × (A × Fin (c + 1)))),
        IsSideInformation ρ ψ ∧ x = conditionedLastCMIBits (discardReference ψ) / 2} =
      {x : ℝ | ∃ e : ℕ, 0 < e ∧ ∃ L : Superop E (Fin e), IsChannel L ∧
        x = conditionalMutual (idTensorSuperop L (pureDensity Ψ)) / 2} := by sorry

end EntanglementParadigm

