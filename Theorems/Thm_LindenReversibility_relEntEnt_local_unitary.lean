import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Papers_Independent_Information100_P56
import Definitions.Def_LindenReversibility_relEntEnt

open QAlgorithms (IsDensityMatrix)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy)
open scoped Matrix ENNReal

namespace LindenReversibility

/-- Linden, Popescu, Schumacher, Westmoreland, arXiv:quant-ph/9912039v1, p.3, after (14): local
unitaries do not change the quantities of the bound. "These transformations do not change
S(ρ^A_k). E_r(ρ^{BC}_k) is also left unchanged by these transformations since the set of separable
states is invariant under local unitary transformations."

Clause 1: for unitaries `U` on Bob's and `V` on Claire's system and every state `ρ` of `B × C`,
`E_r((U ⊗ V) ρ (U ⊗ V)†) = E_r(ρ)`. Clause 2: for a unitary `W` on Alice's system and every state
`ρ_A`, `S(W ρ_A W†) = S(ρ_A)`.

**Formalization Note.** Unitaries are members of `Matrix.unitaryGroup`; `U ⊗ V` is
`Matrix.kronecker U V`. The map is the intended `ρ ↦ (U ⊗ V) ρ (U ⊗ V)†`; the printed (14) omits
`(U^B_k)†`. -/
theorem relEntEnt_local_unitary {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Nonempty B] [Fintype C] [DecidableEq C] [Nonempty C]
    (U : Matrix B B ℂ) (hU : U ∈ Matrix.unitaryGroup B ℂ)
    (V : Matrix C C ℂ) (hV : V ∈ Matrix.unitaryGroup C ℂ)
    (ρ : Matrix (B × C) (B × C) ℂ) (hρ : IsDensityMatrix ρ)
    (W : Matrix A A ℂ) (hW : W ∈ Matrix.unitaryGroup A ℂ)
    (ρA : Matrix A A ℂ) (hρA : IsDensityMatrix ρA) :
    relEntEnt (Matrix.kronecker U V * ρ * (Matrix.kronecker U V)ᴴ) = relEntEnt ρ ∧
      entropy (W * ρA * Wᴴ) = entropy ρA := by sorry

end LindenReversibility

