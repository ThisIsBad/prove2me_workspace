import Mathlib
import Definitions.Def_SelfAdaptingFNR_FNR

open scoped Classical

namespace SelfAdaptingFNR

/-- **D-LAG is a relaxation of FNR**, proof of Proposition 4, (EC.20)–(EC.25), Nadarajah & Cire,
*Self-Adapting Network Relaxations for Weakly Coupled MDPs*, SSRN 4081430 (Aug. 2023), p.ec9
(PDF 47): if every `𝒩_t` is a feasibility network of `𝓕_t`, then for every feasible solution
`(x′, y′)` of FNR, `x′` satisfies the averaged linking constraints (9), hence is feasible for
D-LAG (whose remaining constraints (7), (8), (10) are shared with FNR). -/
theorem fnr_feasible_dlag_feasible {J K T : ℕ} (M : WDP J K T)
    (N : (t : ℕ) → LayeredNetwork M t) (hN : ∀ t, t < T → (N t).IsFeasibilityNetwork)
    (x : M.FlowVar) (y : M.ArcVar N) (hxy : M.FNRFeasible N x y) :
    M.DLAGFeasible x := by sorry

end SelfAdaptingFNR

