import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Gap48_P20

open QAlgorithms.Papers.Independent.Gap48.P20

namespace TucciCIT

/-- Tucci, *Quantum Entanglement and Conditional Information Transmission*,
arXiv:quant-ph/9909041v2, eq. (2.1), p.3 (PDF p.3).

The entanglement of formation of a bipartite **pure** state `|ψ⟩ = Σ_{x,y} ψ(x,y)|x, y⟩`:
`EF(|ψ⟩) = S[tr_y(|ψ⟩⟨ψ|)]`, the von Neumann entropy (bits) of the reduced density matrix on
`H_x` of the projector `|ψ⟩⟨ψ|` on `H_x ⊗ H_y`.

**Formalization Note.** This is the pure-state EF of eq. (2.1), not the mixed-state EF of
eq. (2.3) (a minimum over ensembles), which the paper does not use for this result. The state is
given by its rectangular amplitude matrix `ψ : Matrix X Y ℂ` (`ψ x y = ⟨x, y|ψ⟩`, p.3). The
partial trace over `y` is the platform's `Gap48.P20.redistributionMarginal` with `keep = Prod.fst`,
`forget = Prod.snd`. No normalization is imposed here. -/
noncomputable def entanglementOfFormation {X Y : Type*} [Fintype X] [Fintype Y]
    (ψ : Matrix X Y ℂ) : ℝ :=
  subsystemEntropy (Matrix.of fun i j : X × Y => ψ i.1 i.2 * star (ψ j.1 j.2))
    Prod.fst Prod.snd

end TucciCIT
