import Mathlib
import Definitions.Def_ContPatrol_MetricGraph_IsNetwork
import Definitions.Def_ContPatrol_MetricGraph_lowerValue
import Definitions.Def_ContPatrol_MetricGraph_uniformAttack

namespace ContPatrol

open MetricGraph

/-- **Lemma 1** (Alpern, Bui, Lidbetter, Papadaki, *Continuous Patrolling Games*, arXiv:2008.07369v2, Lemma 1, p.7; proof in the Appendix, p.29):
"Against any patrol S, a uniform attack strategy is intercepted with probability not more than
α/µ. Consequently V ≤ α/µ for any network."

For every network and every `α > 0`: for every `M ≥ 0` the uniform attack at time `M` holds every
patrol to interception probability at most `α/µ`, and the upper value is at most `α/µ`.

**Formalization Note.** The paper's standing assumption `α < µ̄` (p.6) is not needed and not
assumed. "V ≤ v" is stated for the upper value. -/
theorem lemma_1 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : MetricGraph V E) (hG : G.IsNetwork) (α : ℝ) (hα : 0 < α) :
    (∀ M : ℝ, 0 ≤ M → G.AttackGuarantee α (G.uniformAttack M) (α / G.totalLength)) ∧
      G.upperValue α ≤ α / G.totalLength := by sorry

end ContPatrol

