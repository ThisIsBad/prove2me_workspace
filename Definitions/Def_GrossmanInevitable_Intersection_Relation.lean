import Mathlib
import Definitions.Def_OneOfManyCC_Protocol
import Definitions.Def_GrossmanInevitable_Intersection_Transcript

namespace GrossmanInevitable.Intersection

open OneOfManyCC

/-- **Correct output for the search problem of a relation** (§1.1, printed p. 2 / PDF 4; §2.1,
printed p. 13 / PDF 15). A relation `R ⊆ A × B × W` is a predicate `R a b w`; `w` is a *witness*
of `(a, b)` if `R a b w`. An output in `W ∪ {⊥}` is encoded as `Option W` (`none` = `⊥`). The
output `o` is correct on `(a, b)` if it is a witness of `(a, b)` whenever `(a, b)` has one, and
`⊥` otherwise: `some w` is correct iff `R a b w`, and `none` is correct iff `(a, b)` has no
witness. -/
def CorrectOut {A B W : Type} (R : A → B → W → Prop) (a : A) (b : B) : Option W → Prop
  | some w => R a b w
  | none => ¬ ∃ w, R a b w

/-- **`D(R|P)`**, the deterministic communication complexity of the relation `R` under the promise
`(a, b) ∈ P` (§2.1, printed p. 14 / PDF 16): the minimum, over deterministic protocols `π` with
outputs in `W ∪ {⊥}` that are correct (`CorrectOut`) on every input pair of `P`, of the worst-case
cost `max_{(a,b) ∈ P} |π(a, b)|` on `P`; correctness and cost are measured only on `P`. For
`P = X ×ˢ Y` this is `D(R|X×Y)`. On a rectangle all of whose pairs have an `R`-witness it is
"the minimum worst-case communication of a deterministic protocol that finds an R-witness on every
input pair in X × Y" (Lemma 1.4). The finite input domains required by §2 are explicit:
a protocol exchanging both inputs is
correct on `P`, so the set below is nonempty and `sInf` is its minimum. -/
noncomputable def DPromise {A B W : Type} [Finite A] [Finite B] (R : A → B → W → Prop) (P : Set (A × B)) : ℕ :=
  sInf {c : ℕ | ∃ π : Protocol A B (Option W),
    ∀ p ∈ P, CorrectOut R p.1 p.2 (π.eval p.1 p.2) ∧ cost π p.1 p.2 ≤ c}

/-- `max_{∅ ≠ X × Y ⊆ f⁻¹(1)} D(R|X×Y)`, "where the maximum over an empty set is 0"
(Lemma 1.4, printed p. 4 / PDF 6). A decision problem is `f : A → B → Bool` (`true` = 1). The set
of values is the set of `D(R|X×Y)` over nonempty rectangles `X × Y` contained in `f⁻¹(1)`. For
finite `A`, `B` this set is finite, so its `sSup` in `ℕ` is its maximum, and `sSup ∅ = 0`. -/
noncomputable def oneRectMax {A B W : Type} [Finite A] [Finite B] (f : A → B → Bool) (R : A → B → W → Prop) : ℕ :=
  sSup {d : ℕ | ∃ X : Set A, ∃ Y : Set B, (X ×ˢ Y).Nonempty ∧
    X ×ˢ Y ⊆ {p | f p.1 p.2 = true} ∧ d = DPromise R (X ×ˢ Y)}

end GrossmanInevitable.Intersection
