import Mathlib
import Definitions.Def_EuclidSPAgg_IsStrategyproof
import Definitions.Def_EuclidSPAgg_menu
import Definitions.Def_EuclidSPAgg_AR
open RBMSensitivity (E)

namespace EuclidSPAgg

/-- **Lemma 8.2** (Jia, *Strategyproof Aggregation in Euclidean Spaces: Rigidity and Median Optimality*, arXiv:2609.19394 (held version, sha256 891e6125…), p.33 (PDF p.35)). Let `n ≥ 2`, and let `f ∈ S_{n,d}` have approximation
ratio `R < n − 1`. Fix the reports `z₁, …, z_{n−1}` of all agents except one. If `y` belongs to the
remaining agent's unilateral menu, then, for every `b ∈ E`,
`‖y − b‖ ≤ (R + 1)/(n − 1 − R) · ∑_{j=1}^{n−1} ‖z_j − b‖` (display (8.1)).
Consequently, every unilateral menu of `f` is compact.

**Formalization Note** "Approximation ratio `R`" is `AR f = ENNReal.ofReal R` with `R : ℝ`
(so the ratio is finite). The remaining agent is any `i`, and `z₁, …, z_{n−1}` are the reports
`x j`, `j ≠ i` (the sum over `Finset.univ.erase i`); `x i` is ignored by `menu f i x`. For `n = 2`
the hypothesis `R < 1` cannot hold, since every ratio is at least one; the page has the same
vacuous case. `d ≥ 1` is standing (p.8). -/
theorem lemma_8_2 (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) (f : Mech n d) (hSP : IsStrategyproof f)
    (R : ℝ) (hAR : AR f = ENNReal.ofReal R) (hR : R < (n : ℝ) - 1) :
    (∀ (i : Fin n) (x : Fin n → E d) (y : E d), y ∈ menu f i x → ∀ b : E d,
        ‖y - b‖ ≤ (R + 1) / ((n : ℝ) - 1 - R) * ∑ j ∈ Finset.univ.erase i, ‖x j - b‖) ∧
      ∀ (i : Fin n) (x : Fin n → E d), IsCompact (menu f i x) := by sorry

end EuclidSPAgg

