import Mathlib

namespace CriticalEdges

/-!
# Red and blue alternating paths and cycles

Pongrácz, *Critical edges in labelled complete graphs*, hexagon:2611.00254v1, Section 3.1, p. 8.

**Formalization Note.** The red and the blue edges are two simple graphs on the same vertex type. A path
or cycle is listed by its red edges `x i — y i` in order; `Sum.elim x y` injective says that all its
vertices are distinct.
-/

variable {V : Type*}

/-- There is an alternating path with exactly `b` blue edges that begins and ends with a red edge: red
edges `x_0 y_0, …, x_b y_b` joined by blue edges `y_i x_{i+1}`, all `2b + 2` vertices distinct. -/
def HasAltPath (red blue : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ x y : Fin (b + 1) → V, Function.Injective (Sum.elim x y) ∧
    (∀ i, red.Adj (x i) (y i)) ∧ ∀ i : Fin b, blue.Adj (y i.castSucc) (x i.succ)

/-- There is an alternating cycle: `r + 2 ≥ 2` red edges `x_i y_i` joined cyclically by the blue edges
`y_i x_{i+1}` (indices modulo `r + 2`), all vertices distinct. A cycle with one red and one blue edge
would need a pair that is both red and blue. -/
def HasAltCycle (red blue : SimpleGraph V) : Prop :=
  ∃ (r : ℕ) (x y : Fin (r + 2) → V), Function.Injective (Sum.elim x y) ∧
    (∀ i, red.Adj (x i) (y i)) ∧ ∀ i, blue.Adj (y i) (x (i + 1))

/-- The blue degree of a vertex: the number of blue edges at it. -/
noncomputable def blueDegree (blue : SimpleGraph V) (v : V) : ℕ := (blue.neighborSet v).ncard

/-- The vertices that remain after removing every red pair having an endpoint of blue degree at most
three; degrees are taken in the original graph (Lemma 3.1). -/
def survivors (red blue : SimpleGraph V) : Set V :=
  {v | 3 < blueDegree blue v ∧ ∀ w, red.Adj v w → 3 < blueDegree blue w}

end CriticalEdges
