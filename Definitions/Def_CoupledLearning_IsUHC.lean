import Mathlib

open Topology

namespace CoupledLearning

/-- Upper hemicontinuity of a correspondence `Γ : D ⇒ Y` on a domain `D ⊆ X` (the notion of
Assumption 1, arXiv:2206.05637v2, p.9): at every `x ∈ D`, for every open `V ⊇ Γ(x)` there is a
neighbourhood `W` of `x` with `Γ(x') ⊆ V` for all `x' ∈ W ∩ D`.

**Formalization Note.** This is the open-set definition. No closed, compact or nonempty values are
assumed: the paper does not assume them, and with non-compact values this notion differs from
closedness of the graph and from the `ε`-enlargement version. "Within `D`" is
`∀ᶠ x' in 𝓝[D] x`. -/
def IsUHC {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (D : Set X) (Γ : X → Set Y) :
    Prop :=
  ∀ x ∈ D, ∀ V : Set Y, IsOpen V → Γ x ⊆ V → ∀ᶠ x' in 𝓝[D] x, Γ x' ⊆ V

end CoupledLearning
