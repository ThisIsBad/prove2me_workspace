import Mathlib
import Definitions.Def_SelfAdaptingFNR_valueFunction
import Definitions.Def_SelfAdaptingFNR_FNR

open scoped Classical

namespace SelfAdaptingFNR

/-- **Proposition 4 (Bound Ordering)**, Nadarajah & Cire, *Self-Adapting Network Relaxations for
Weakly Coupled MDPs*, SSRN 4081430 (Aug. 2023), §4.1, p.18 (PDF 18):
`z^LAG ≥ z^FNR ≥ V₀(s⁰)`.

For every weakly coupled MDP and every family `(𝒩_t)_{t ∈ 𝒯}` of feasibility networks of the
sets `𝓕_t`, the optimal value of the feasibility network relaxation FNR lies between the value
`V₀(s⁰)` of an optimal policy and the optimal value `z^LAG` of the Lagrangian flow program D-LAG.

**Formalization Note.** Optimal values are suprema in `EReal`; `z^LAG` is the optimal value of
D-LAG (p.17), `V₀` is defined by the Bellman equations (1). -/
theorem proposition_4 {J K T : ℕ} (M : WDP J K T) (N : (t : ℕ) → LayeredNetwork M t)
    (hN : ∀ t, t < T → (N t).IsFeasibilityNetwork) :
    M.zFNR N ≤ M.zLAG ∧ (M.V 0 M.s0 : EReal) ≤ M.zFNR N := by sorry

end SelfAdaptingFNR

