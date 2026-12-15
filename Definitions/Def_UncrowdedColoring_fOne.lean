import Mathlib

open scoped Classical

namespace UncrowdedColoring

/-- The edges of `F_{1,c}` (p.18): "the hypergraph with vertex set V(H) and edge set
{e ∈ E(H) : c ∈ ⋂_{v∈e} L_1(v)}." (Dhawan, Methuku, Vo, manuscript sha256 2e7243ce…, p.18.)

**Formalization Note.** `U` is `V(H)` as a `Finset`; every edge of `H` is a subset of `V(H)`, so the
filter over `U.powerset` selects exactly the edges of `H` with the stated property. -/
noncomputable def fOne {V : Type*} (H : Hypergraph V) (U : Finset V) (L₁ : V → Finset ℕ) (c : ℕ) :
    Finset (Finset V) :=
  U.powerset.filter fun e => (e : Set V) ∈ H.edgeSet ∧ ∀ v ∈ e, c ∈ L₁ v

end UncrowdedColoring
