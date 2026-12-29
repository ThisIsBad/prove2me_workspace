import Mathlib
import Definitions.Def_CriticalEdges_AlternatingPaths

namespace CriticalEdges

/-- **Lemma 3.1** (Pongrácz, *Critical edges in labelled complete graphs*, hexagon:2611.00254v1,
Lemma 3.1, p. 8). A finite graph consists of a red perfect matching and a disjoint set of blue edges,
with no alternating cycle and no alternating path with four blue edges. Remove every red pair having an
endpoint of blue degree at most three. The remaining graph has no alternating path with two blue edges,
and each of its red pairs has an endpoint of residual blue degree at most one.

**Formalization Note.** Alternating paths begin and end with a red edge (p. 8). The removal is done once,
with blue degrees of the original graph; the remaining graph is the graph induced on `survivors`, and
the residual degree is the blue degree in it. -/
theorem lemma_3_1 {V : Type*} [Finite V] (red blue : SimpleGraph V)
    (hred : ∀ v, ∃! w, red.Adj v w) (hdisj : Disjoint red blue)
    (hcycle : ¬ HasAltCycle red blue) (hpath : ¬ HasAltPath red blue 4) :
    ¬ HasAltPath (red.induce (survivors red blue)) (blue.induce (survivors red blue)) 2 ∧
    ∀ u v : survivors red blue, (red.induce (survivors red blue)).Adj u v →
      blueDegree (blue.induce (survivors red blue)) u ≤ 1 ∨
      blueDegree (blue.induce (survivors red blue)) v ≤ 1 := by sorry

end CriticalEdges

