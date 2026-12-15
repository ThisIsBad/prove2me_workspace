import Mathlib
import Definitions.Def_WildeQIT_QChannel

open scoped Kronecker Matrix

namespace WildeQIT.EntManip

/-- **One-way LOCC round from Bob to Alice** (Wilde, *From Classical to Quantum Shannon Theory*,
arXiv:1106.1445v8, §19.2, item 2, p. 538): "The situation is reversed, with Bob performing the
initial instrument, who forwards the classical data to Alice, who then performs a quantum channel
conditioned on the classical data", i.e. a channel `∑_x G^x_A ⊗ F^x_B` of the form (19.21) with
the `A` and `B` labels switched: `{F^x_B}` completely positive with `∑_x F^x_B` a channel, and
`{G^x_A}` quantum channels.

`Λ : L(H_A ⊗ H_B) → L(H_{A'} ⊗ H_{B'})` is such a round when there are a finite outcome set `X`,
Kraus operators `F x k : H_B → H_{B'}` with `∑_{x,k} F_{x,k}† F_{x,k} = I_B`, and channels
`G x : H_A → H_{A'}` (published `WildeQIT.QChannel`), with
`Λ(ρ) = ∑_x (G^x_A ⊗ F^x_B)(ρ)` for every operator `ρ`.

**Formalization Note** As for `IsOneWayLOCCAB`: finite dimensions, Kronecker product on
`a' × b'` (Alice's factor first), Kraus form of the completely positive maps (Theorem 4.4.1). -/
def IsOneWayLOCCBA {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b']
    (Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (κ : Type) (_ : Fintype κ)
    (F : X → κ → Matrix b' b ℂ) (G : X → WildeQIT.QChannel a a'),
    (∑ x, ∑ k, (F x k)ᴴ * F x k = 1) ∧
    ∀ ρ : Matrix (a × b) (a × b) ℂ,
      Λ ρ = ∑ x, ∑ k, ∑ l, ((G x).K l ⊗ₖ F x k) * ρ * ((G x).K l ⊗ₖ F x k)ᴴ

end WildeQIT.EntManip
