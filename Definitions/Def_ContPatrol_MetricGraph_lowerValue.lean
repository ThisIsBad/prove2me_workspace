import Mathlib
import Definitions.Def_ContPatrol_MetricGraph_PatrolGuarantee

namespace ContPatrol

namespace MetricGraph

open MeasureTheory

variable {V E : Type}

/-- **The lower value of the continuous patrolling game (Q, α).**
Alpern, Bui, Lidbetter, Papadaki, *Continuous Patrolling Games*, arXiv:2008.07369v2, §3, p.6:
"The value of the game, denoted V, is the interception probability, with best play on both
sides."

`G.lowerValue α` is the supremum of the interception probabilities that a mixed patrol can
guarantee against every attack.

**Formalization Note.** The paper's `V` is used through the pair (lower value, upper value):
"V = v" is `lowerValue = v ∧ upperValue = v`, "V ≥ v" is `v ≤ lowerValue`, and "V ≤ v" is
`upperValue ≤ v`. Existence of the value (Garrec 2019) is not assumed. The set is nonempty
(`r = 0`) and bounded above by `1` on a network (which has a point), so the supremum is a genuine
one. -/
noncomputable def lowerValue (G : MetricGraph V E) (α : ℝ) : ℝ :=
  sSup {r | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (S : Ω → ℝ → G.Point),
    G.PatrolGuarantee α P S r}

/-- **The upper value of the continuous patrolling game (Q, α)**: the infimum of the
interception probabilities to which a mixed attack can hold every patrol.
Alpern, Bui, Lidbetter, Papadaki, *Continuous Patrolling Games*, arXiv:2008.07369v2, §3, p.6.

**Formalization Note.** The set is nonempty (`r = 1`) and bounded below by `0` (constant paths
are patrols), so the infimum is a genuine one. -/
noncomputable def upperValue (G : MetricGraph V E) (α : ℝ) : ℝ :=
  sInf {r | ∃ ν : Measure (G.Point × ℝ), G.AttackGuarantee α ν r}

end MetricGraph

end ContPatrol
