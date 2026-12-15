import Mathlib

namespace ImplicitParityWL

/-- A **colored graph** `G = (V(G), E(G), χ_G)` with vertices in `V` and colors in `K`: a simple
undirected graph on `V` together with a vertex coloring `χ : V → K` (Curticapean, Liu, Neuen,
Seppelt, *Lower Bounds for the Weisfeiler–Leman Algorithm via Implicit Parity Systems*, STOC 2027
submission, manuscript of November 3, 2026, §3, p.14).

**Formalization Note** Finiteness of the vertex set is a `[Fintype V]` binder wherever it is used.
Two graphs that are compared share the color type `K` and may have different vertex types. -/
structure ColoredGraph (K : Type*) (V : Type*) where
  /-- The underlying simple undirected graph. -/
  graph : SimpleGraph V
  /-- The vertex coloring. -/
  χ : V → K

end ImplicitParityWL
