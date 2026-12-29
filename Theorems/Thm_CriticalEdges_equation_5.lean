import Mathlib
import Definitions.Def_CriticalEdges_Setting
import Definitions.Def_CriticalEdges_BlockConstruction
import Definitions.Def_CriticalEdges_LayeredConstruction

namespace CriticalEdges

/-- **Section 2, equation (5)** (Pongrácz, *Critical edges in labelled complete graphs*, hexagon:2611.00254v1,
proof of Theorem 2.1, equation (5), p. 6). For `m = ℓ - 1 ≥ 1` and every positive integer `q`, label
`K_{4mq}` by (4) with parts of sizes `|A_1| = q`, `|A_i| = 2q` (`2 ≤ i ≤ m`), `|R| = (2m+1)q`. The
minimum number of critical edges over all perfect matchings is `(4m² - 2m)q² - (m-1)q`.

**Formalization Note.** The value is an integer expression (no truncated subtraction). `IsLeast` says
that it is attained and is a lower bound. -/
theorem equation_5 (m q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q) :
    IsLeast {c : ℤ | ∃ 𝓜 : (⊤ : SimpleGraph (Σ i, Fin (layeredSizes m q i))).Subgraph,
        𝓜.IsPerfectMatching ∧
        c = (criticalCount (blockLabeling (layeredLabels m) (layeredSizes m q)) 𝓜 : ℤ)}
      ((4 * (m : ℤ) ^ 2 - 2 * (m : ℤ)) * (q : ℤ) ^ 2 - ((m : ℤ) - 1) * (q : ℤ)) := by sorry

end CriticalEdges

