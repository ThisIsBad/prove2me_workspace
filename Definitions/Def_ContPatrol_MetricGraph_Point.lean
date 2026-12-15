import Mathlib
import Definitions.Def_ContPatrol_MetricGraph

namespace ContPatrol

namespace MetricGraph

variable {V E : Type}

/-- **The points of the network Q.**
Alpern, Bui, Lidbetter, Papadaki, *Continuous Patrolling Games*, arXiv:2008.07369v2, §3, p.4:
"We can then identify an edge e with an open interval of length λ(e) ... The topology on these
intervals gives a topology on their union Q."

A point of Q is either a vertex `Sum.inl v`, or a point `Sum.inr ⟨e, s⟩` in the interior of edge
`e`, at distance `s ∈ (0, λ(e))` from `src e` along `e`.

**Formalization Note.** The measurable structure is the disjoint-union one: every set of vertices
is measurable, and on each open edge the Borel sets of the interval `(0, λ(e))`. These are the
Borel sets of the metric `d` (a finite union of closed points and open intervals). -/
def Point (G : MetricGraph V E) : Type := V ⊕ (Σ e : E, Set.Ioo (0 : ℝ) (G.len e))

/-- The measurable structure on the points of Q: discrete on vertices, Borel on each open edge. -/
instance instMeasurableSpacePoint (G : MetricGraph V E) : MeasurableSpace G.Point :=
  @Sum.instMeasurableSpace V (Σ e : E, Set.Ioo (0 : ℝ) (G.len e)) ⊤ inferInstance

end MetricGraph

end ContPatrol
