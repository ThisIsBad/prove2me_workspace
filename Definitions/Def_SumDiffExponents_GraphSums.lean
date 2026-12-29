import Mathlib

namespace SumDiffExponents

/-! Sums and differences along a graph (Tomar, *Certified upper bounds for two sum-difference exponents*, hexagon:2611.00469v1, Section 1, p. 1). -/

/-- The sum `A +_G B = {a + b : (a, b) ∈ G}` along a finite graph `G ⊆ A × B` (Tomar, *Certified upper bounds for two sum-difference exponents*, hexagon:2611.00469v1, Section 1, p. 1).

**Formalization Note.** The graph is the argument `E`, a finite set of pairs. The set depends on `E` only; the
condition `E ⊆ A × B` is a hypothesis of the theorems. -/
def graphSum {G : Type*} [AddCommGroup G] [DecidableEq G] (E : Finset (G × G)) : Finset G :=
  E.image fun e => e.1 + e.2

/-- The difference `A −_G B = {a − b : (a, b) ∈ G}` along a finite graph `G ⊆ A × B` (Tomar, *Certified upper bounds for two sum-difference exponents*, hexagon:2611.00469v1, Section 1, p. 1).

**Formalization Note.** As for `graphSum`, the graph is the argument `E`. -/
def graphDiff {G : Type*} [AddCommGroup G] [DecidableEq G] (E : Finset (G × G)) : Finset G :=
  E.image fun e => e.1 - e.2

end SumDiffExponents
