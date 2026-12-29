import Definitions.Def_EntanglementParadigm_marginalAB

open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Information100.P08 (IsPure)

namespace EntanglementParadigm

/-- Oppenheim, arXiv:0801.0458v1, p.2: `ψ` is side-information for `ρ_AB`. The state of
Bob's register `B`, Alice's ancilla `A′` (here `R`), Alice's share `A` and Charlie's register `C`
is pure, and its `A × B` marginal is exactly `ρ_AB`: the purifying system `E` of `ρ_AB` has been
split into `A′` and `C` ("the purity of the total state", "`ρ_C` is a splitting of `ρ_E`").

**Formalization Note.** Registers are ordered `B × (R × (A × C))`, with `R` the paper's `A′`.
Every register is finite; nonemptiness follows from `IsPure`, whose vector has norm one. -/
def IsSideInformation {A B C R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype R]
    (ρ : Mat (A × B)) (ψ : Mat (B × (R × (A × C)))) : Prop :=
  IsPure ψ ∧ marginalAB ψ = ρ

end EntanglementParadigm
