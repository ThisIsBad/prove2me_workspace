import Mathlib
import Definitions.Def_SelfAdaptingFNR_FNR

open scoped Classical

namespace SelfAdaptingFNR

/-- **Lemma EC.2**, Nadarajah & Cire, *Self-Adapting Network Relaxations for Weakly Coupled MDPs*,
SSRN 4081430 (Aug. 2023), e-companion EC.4, p.ec8 (PDF 46): for any feasibility network `𝒩_t` of
`𝓕_t` at period `t ∈ 𝒯`, with path set `𝒫_t`, and any feasible solution `(x′, y′)` of FNR, there
is a vector `α ∈ ℝ^{𝒫_t}` with `α_p ∈ [0,1]` for all `p`, `∑_p α_p = 1`, and
`y′_{t,j}(vⱼ,sⱼ,aⱼ) = ∑_{p ∈ 𝒫_t} α_p 𝟙_{p,j}(vⱼ,sⱼ,aⱼ,vⱼ₊₁)` for every `j ∈ 𝒥` and every arc
`(vⱼ,sⱼ,aⱼ,vⱼ₊₁) ∈ ℰ_{t,j}` (EC.16), where `𝟙_{p,j}` indicates that the arc is the `j`-th arc of
`p`.

**Formalization Note.** FNR is posed for a family `N` of networks, one per period; `N t` is a
feasibility network for every decision period. The `j`-th arc of a path `p` is
`(p.node j.castSucc, p.st j, p.act j, p.node j.succ)`; since an arc is determined by its
node–state–action triple, the indicator compares the triple. -/
theorem lemma_EC_2 {J K T : ℕ} (M : WDP J K T) (N : (t : ℕ) → LayeredNetwork M t)
    (hN : ∀ t, t < T → (N t).IsFeasibilityNetwork)
    (x : M.FlowVar) (y : M.ArcVar N) (hxy : M.FNRFeasible N x y) (t : ℕ) (ht : t < T) :
    ∃ α : (N t).Path → ℝ, (∀ p, 0 ≤ α p ∧ α p ≤ 1) ∧ ∑ p, α p = 1 ∧
      ∀ (j : Fin J) (v : (N t).V j.castSucc) (s : M.S t j) (a : M.Act t j)
        (v' : (N t).V j.succ), (N t).succ j v s a = some v' →
        y t j v s a =
          ∑ p : (N t).Path,
            α p * (if p.node j.castSucc = v ∧ p.st j = s ∧ p.act j = a then 1 else 0) := by sorry

end SelfAdaptingFNR

