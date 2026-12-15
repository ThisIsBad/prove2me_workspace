import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Channel
import Definitions.Def_QAlgorithms_Defs_BipartiteSeparability

open QAlgorithms

namespace ShorEBAdditivity

/-- Shor, *Additivity of the Classical Capacity of Entanglement-Breaking Quantum Channels*,
arXiv:quant-ph/0201149v3, p.2, "Entanglement breaking channels are channels which destroy
entanglement with other quantum systems. That is, when the input state is entangled between the
input space Hin and another quantum system Href, the output of the channel is no longer entangled
with the system Href."

`Φ : M_B → M_{B'}` is entanglement breaking if for every finite-dimensional reference system
`Href = ℂ^a` (every `a : ℕ`) and every density matrix `X` on `Href ⊗ Hin`, the output
`(I ⊗ Φ)(X)` is separable: a nonnegative combination `Σ_j w_j A_j ⊗ B_j` of products of density
matrices (`QAlgorithms.Entanglement.IsSeparablePositive`).

**Formalization Note.** The reference system is the **first** tensor factor (`Fin a × B`), and
`I ⊗ Φ` is `QAlgorithms.idTensorSuperop Φ`, which applies `Φ` to every block. Every
finite-dimensional reference space is isomorphic to `ℂ^a` for some `a`, so quantifying over
`Fin a` covers every reference. The definition is the paper's operational one, not the Holevo
form (5), which the paper credits to Horodecki [9] and Ruskai [10]. `Φ` is a bare function;
linearity, complete positivity and trace preservation come from `QAlgorithms.IsChannel` in the
statements that use it. -/
def IsEntanglementBreaking {B B' : Type*} [Fintype B] [Fintype B'] (Φ : Superop B B') : Prop :=
  ∀ (a : ℕ) (X : Matrix (Fin a × B) (Fin a × B) ℂ), IsDensityMatrix X →
    Entanglement.IsSeparablePositive (idTensorSuperop Φ X)

end ShorEBAdditivity
