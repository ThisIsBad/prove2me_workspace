import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P75

open QAlgorithms.Papers.Independent.Information100.P63 (Mat)

namespace EntanglementParadigm

/-- Oppenheim, arXiv:0801.0458v1, p.2: the reduced state `ρ_AB = Tr_{A′C} |ψ⟩⟨ψ|` of a state on
Bob's register, Alice's ancilla `A′` (here `R`), Alice's share `A` and Charlie's register `C`.

**Formalization Note.** Registers are ordered `B × (R × (A × C))`, the order of
`Intakenext100.P75`, where `R` is the paper's `A′`. The result is ordered `A × B`, the order of
`Dependency50.P19.squashed`. Only `R` and `C` are summed, so the off-diagonal `A × B` blocks are
kept. -/
def marginalAB {A B C R : Type} [Fintype C] [Fintype R]
    (ψ : Mat (B × (R × (A × C)))) : Mat (A × B) :=
  fun x y => ∑ r, ∑ c, ψ (x.2, (r, (x.1, c))) (y.2, (r, (y.1, c)))

end EntanglementParadigm
