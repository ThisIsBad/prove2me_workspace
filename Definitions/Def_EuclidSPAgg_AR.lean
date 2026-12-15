import Mathlib
import Definitions.Def_EuclidSPAgg_ratioAt
open RBMSensitivity (E)

namespace EuclidSPAgg

/-- The approximation ratio `AR(f) = sup_{x ∈ Eⁿ} SC(x, f(x)) / OPT(x)` (Jia, *Strategyproof Aggregation in Euclidean Spaces: Rigidity and Median Optimality*, arXiv:2609.19394 (held version, sha256 891e6125…), Section 2.1, p.9
(PDF p.11)).

**Formalization Note** The supremum is taken in `ℝ≥0∞`, so `AR f = ⊤` is the paper's infinite
ratio. The paper defines AR for `n ≥ 2`; the definition here is total in `n`, and every statement
using it assumes `n ≥ 2`. -/
noncomputable def AR {n d : ℕ} (f : Mech n d) : ENNReal :=
  ⨆ x : Fin n → E d, ratioAt f x

end EuclidSPAgg
