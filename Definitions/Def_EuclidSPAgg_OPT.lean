import Mathlib
import Definitions.Def_EuclidSPAgg_SC
open RBMSensitivity (E)

namespace EuclidSPAgg

/-- The optimal social cost `OPT(x) = min_{y ∈ E} SC(x, y)` (Jia, *Strategyproof Aggregation in Euclidean Spaces: Rigidity and Median Optimality*, arXiv:2609.19394 (held version, sha256 891e6125…), Section 2.1, p.8 (PDF p.10)).

**Formalization Note** Written as the real infimum `⨅ y, SC x y`. The family is nonempty and
bounded below by `0`, so this is the true infimum, which the paper notes is attained. -/
noncomputable def OPT {n d : ℕ} (x : Fin n → E d) : ℝ :=
  ⨅ y : E d, SC x y

end EuclidSPAgg
