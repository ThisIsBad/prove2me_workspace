import Mathlib
import Definitions.Def_DuanEP_Pure_pairCoeff
import Definitions.Def_DuanEP_Pure_jointCoeff
import Definitions.Def_DuanEP_Pure_entanglement
import Definitions.Def_DuanEP_Pure_postState
import Definitions.Def_DuanEP_Pure_IsMaximallyEntangled

open Filter Topology

namespace DuanEP.Pure

open Classical in
/-- Asymptotic unit efficiency of the pure-state purification protocol
(Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, unnumbered, p. 2: "It can be easily proven that if `m` goes to infinity, with unit
probability we would get a maximally entangled state with entanglement `mE(|Ψ⟩_{AᵢBᵢ})`"; property
(i), p. 1). Let `m` pairs of modes each be in the two-mode squeezed state (1) with squeezing `r`, and
measure the total excitation number of the `A` side. For every `ε > 0`, the probability that the
post-measurement state is maximally entangled (in some finite dimension) and has entanglement between
`(1 − ε) m E(|Ψ⟩)` and `(1 + ε) m E(|Ψ⟩)` tends to `1` as `m → ∞`.

**Formalization Note** "With unit probability as `m → ∞`" is read as convergence of the probability
of the good event to `1` (the state spaces change with `m`); "with entanglement `mE`" is read with
relative error `ε`, for every `ε > 0`. The probability is `∑_j p_j 𝟙[event_j]` with the actual Born
probabilities `p_j` and the actual post-measurement states; outcomes of probability `0` contribute
`0`. Every real `r` (the paper has `r ≥ 0`). Natural logarithms. -/
theorem asymptotic_unit_efficiency (r ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m : ℕ => ∑' j : ℕ, bornProb (jointCoeff m r) j *
      (if (∃ d : ℕ, IsMaximallyEntangled (postState (jointCoeff m r) j) d) ∧
          ENNReal.ofReal ((1 - ε) * m) * entanglement (pairCoeff r)
            ≤ entanglement (postState (jointCoeff m r) j) ∧
          entanglement (postState (jointCoeff m r) j)
            ≤ ENNReal.ofReal ((1 + ε) * m) * entanglement (pairCoeff r)
        then 1 else 0)) atTop (𝓝 1) := by sorry

end DuanEP.Pure

