import Mathlib
import Definitions.Def_SelfAdaptingFNR_valueFunction
import Definitions.Def_SelfAdaptingFNR_DLP

open scoped Classical

namespace SelfAdaptingFNR

/-- **The optimal value of DLP is `V₀(s⁰)`**, Nadarajah & Cire, *Self-Adapting Network Relaxations
for Weakly Coupled MDPs*, SSRN 4081430 (Aug. 2023), §2.1, (PLP)–(DLP), p.7 (PDF 7); used in the
proof of Proposition 4, p.ec9. The Bellman equations (1) are formulated as the linear program
(PLP), whose optimal value is `V₀(s⁰)`, and (DLP) is its dual; the optimal value of (DLP) is
therefore `V₀(s⁰)`, and the maximum of (DLP) is attained.

**Formalization Note.** `WDP.zDLP` is the supremum in `EReal` of the DLP objective over the DLP
feasible set, and the second clause says that a feasible solution attains it (the paper writes
`max`); `WDP.V` is defined by (1). -/
theorem dlp_optimal_value {J K T : ℕ} (M : WDP J K T) :
    M.zDLP = (M.V 0 M.s0 : EReal) ∧
      ∃ x : M.DLPVar, M.DLPFeasible x ∧ M.DLPObjective x = M.V 0 M.s0 := by sorry

end SelfAdaptingFNR

