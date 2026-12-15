import Mathlib
import Definitions.Def_ContPatrol_MetricGraph_lengthMeasure

namespace ContPatrol

namespace MetricGraph

open MeasureTheory

variable {V E : Type}

/-- **Uniform attack strategy (Definition 1).**
Alpern, Bui, Lidbetter, Papadaki, *Continuous Patrolling Games*, arXiv:2008.07369v2, Definition 1,
p.6: "A uniform attack strategy is a mixture of pure attacks that have a common attack time
interval J = [M, M + α], where M can be chosen arbitrarily (for example M = 0). The attacked point
is chosen uniformly at random. That is, the probability that the attacked point lies in a set Y
is given by λ(Y)/µ."

`G.uniformAttack M` is the law of `(x, M)` with `x` distributed as `λ/µ`.

**Formalization Note.** `λ(Q)` is finite and positive on a network, so this is a probability
measure there. The theorems using it take `M ≥ 0` (attacks start at nonnegative times). -/
noncomputable def uniformAttack (G : MetricGraph V E) (M : ℝ) : Measure (G.Point × ℝ) :=
  ((G.lengthMeasure Set.univ)⁻¹ • G.lengthMeasure).prod (Measure.dirac M)

end MetricGraph

end ContPatrol
