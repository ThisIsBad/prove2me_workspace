import Mathlib

open scoped Classical

namespace UncrowdedColoring

/-- `L(U) := ⋃_{v∈U} L(v)` (§3.1, p.13). (Dhawan, Methuku, Vo, manuscript sha256 2e7243ce…, p.13.) -/
noncomputable def colours {V : Type*} (U : Finset V) (L : V → Finset ℕ) : Finset ℕ :=
  U.biUnion L

/-- **Family of restriction hypergraphs** (Definition 4.2, p.17): "a collection of hypergraphs
F = {F_c : c ∈ L(U)} with vertex set U such that, for every c ∈ L(U) and every e ∈ E(F_c),
c ∈ ∩_{u∈e} L(u)." (Dhawan, Methuku, Vo, manuscript sha256 2e7243ce…, p.17.)

**Formalization Note.** In §4 the vertex set is a finite subset `U` of an ambient type `V`, a list
assignment on `U` is `L : V → Finset ℕ` read on `U`, and each `F_c` is the finite set `F c` of its
edges, read only at `c ∈ L(U)`. The lists of §4 have size `⌈q_i⌉`, hence are finite; infinite lists
occur only in Theorems 1.5 and 1.8 (`Set ℕ`). Containment in `U` is what "with vertex set `U`" adds. -/
def IsRestrictionFamily {V : Type*} (U : Finset V) (L : V → Finset ℕ)
    (F : ℕ → Finset (Finset V)) : Prop :=
  ∀ c ∈ colours U L, ∀ e ∈ F c, e ⊆ U ∧ ∀ u ∈ e, c ∈ L u

/-- `E(F, ℓ, v)`: the `ℓ`-edges of the edge set `E` containing `v` (§3.1, p.13). -/
noncomputable def edgesOfSizeAt {V : Type*} (E : Finset (Finset V)) (ℓ : ℕ) (v : V) :
    Finset (Finset V) :=
  E.filter fun e => e.card = ℓ ∧ v ∈ e

/-- `deg(F, ℓ, v) = |E(F, ℓ, v)|`, the `ℓ`-degree of `v` (§3.1, p.13). -/
noncomputable def ellDegree {V : Type*} (E : Finset (Finset V)) (ℓ : ℕ) (v : V) : ℕ :=
  (edgesOfSizeAt E ℓ v).card

end UncrowdedColoring
