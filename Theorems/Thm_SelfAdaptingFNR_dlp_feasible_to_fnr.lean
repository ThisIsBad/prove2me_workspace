import Mathlib
import Definitions.Def_SelfAdaptingFNR_DLP
import Definitions.Def_SelfAdaptingFNR_FNR

open scoped Classical

namespace SelfAdaptingFNR

/-- **Every DLP solution maps to an FNR solution with the same objective value**, proof of
Proposition 4, (EC.27)–(EC.37) and the objective identity, Nadarajah & Cire, *Self-Adapting
Network Relaxations for Weakly Coupled MDPs*, SSRN 4081430 (Aug. 2023), pp.ec9–ec11 (PDF 47–49):
if every `𝒩_t` is a feasibility network of `𝓕_t`, then for every feasible solution `x″` of DLP
there exists a feasible solution `(x′, y′)` of FNR whose objective
`∑_t ∑_j ∑_{sⱼ} ∑_{aⱼ} r_{t,j}(sⱼ,aⱼ) x′_{t,j}(sⱼ,aⱼ)` equals the DLP objective
`∑_t ∑_s ∑_{a ∈ 𝒜_t(s)} r_t(s,a) x″_t(s,a)`.

The paper's construction is `y′_{t,j}(vⱼ,sⱼ,aⱼ) = ∑_{p ∈ 𝒫_t} x″_t((s,a)_p) 𝟙_{p,j}(vⱼ,sⱼ,aⱼ,vⱼ₊₁)`
(EC.27), with `x′` then given by (18). -/
theorem dlp_feasible_to_fnr {J K T : ℕ} (M : WDP J K T)
    (N : (t : ℕ) → LayeredNetwork M t) (hN : ∀ t, t < T → (N t).IsFeasibilityNetwork)
    (x'' : M.DLPVar) (hx'' : M.DLPFeasible x'') :
    ∃ (x : M.FlowVar) (y : M.ArcVar N), M.FNRFeasible N x y ∧
      M.flowObjective x = M.DLPObjective x'' := by sorry

end SelfAdaptingFNR

