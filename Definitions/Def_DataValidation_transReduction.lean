import Mathlib

set_option autoImplicit false

namespace DataValidation

/-- A **directed path** from `u` to `v` in the edge set `E`: a walk of at least one edge. Tinguely,
van der Heijden, *Approximation and Hardness for the Data Validation Problem*, arXiv:2611.06773
(sha256 6595f819…), §1, p.1, footnote 1: "When we speak of paths on a DAG, we always mean directed
paths."

**Formalization Note.** At least one edge, so that `HasPath E v v` says that `E` has a cycle
through `v`; a path between distinct vertices is the same thing as in the page's reading. -/
def HasPath {V : Type*} (E : Finset (V × V)) (u v : V) : Prop :=
  Relation.TransGen (fun a b => (a, b) ∈ E) u v

/-- `E` is **acyclic**: it has no directed cycle (in particular no loop). arXiv:2611.06773
(sha256 6595f819…), §1, p.1, "directed acyclic graph". -/
def IsAcyclic {V : Type*} (E : Finset (V × V)) : Prop :=
  ∀ v, ¬ HasPath E v v

open scoped Classical in
/-- The **transitive reduction** `R(E)`: all edges `(u, v) ∈ E` such that `E ∖ {(u, v)}` contains no
directed `u`-`v` path. arXiv:2611.06773 (sha256 6595f819…), §1, p.1. -/
noncomputable def transReduction {V : Type*} [DecidableEq V] (E : Finset (V × V)) :
    Finset (V × V) :=
  E.filter fun e => ¬ HasPath (E.erase e) e.1 e.2

end DataValidation
