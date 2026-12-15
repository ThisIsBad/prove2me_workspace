import Mathlib
import Definitions.Def_QAlgorithms_Defs_Channel

open QAlgorithms

namespace ShorEBAdditivity

/-- Shor, arXiv:quant-ph/0201149v3, eqs. (4), (16), pp.1, 4: the tensor product `Ψ ⊗ Φ` of two
superoperators `Ψ : M_A → M_{A'}` and `Φ : M_B → M_{B'}`, acting on every operator on
`A ⊗ B` (entangled inputs included) by the matrix-unit expansion
`(Ψ ⊗ Φ)(X) = Σ_{i,j,k,l} X_{(i,k),(j,l)} Ψ(E_ij) ⊗ Φ(E_kl)`.

**Formalization Note.** `Ψ` acts on the **first** factor `A` and `Φ` on the second factor `B`,
as in the paper's `Ψ ⊗ Φ`. For linear `Ψ`, `Φ` (channels) this is the unique linear map with
`(Ψ ⊗ Φ)(X ⊗ Y) = Ψ(X) ⊗ Φ(Y)`. The body is copied verbatim from the public platform definition
`QAlgorithms.Papers.Independent.Information100.P62.tensorChannel` (5e296929-…), which is stated
only for types in universe 0; this copy allows arbitrary universes. -/
noncomputable def tensorChannel {A A' B B' : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (Ψ : Superop A A') (Φ : Superop B B') : Superop (A × B) (A' × B') :=
  fun X a b => ∑ i, ∑ j, ∑ k, ∑ l,
    X (i, k) (j, l) * Ψ (Matrix.single i j 1) a.1 b.1 * Φ (Matrix.single k l 1) a.2 b.2

end ShorEBAdditivity
