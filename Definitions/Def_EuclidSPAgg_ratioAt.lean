import Mathlib
import Definitions.Def_EuclidSPAgg_Mech
import Definitions.Def_EuclidSPAgg_OPT
open RBMSensitivity (E)

namespace EuclidSPAgg

/-- The ratio `SC(x, f(x)) / OPT(x)` at one profile, with the paper's conventions (Jia, *Strategyproof Aggregation in Euclidean Spaces: Rigidity and Median Optimality*, arXiv:2609.19394 (held version, sha256 891e6125…),
Section 2.1, p.9 (PDF p.11)): the quotient is one if both costs vanish and infinite if only the
denominator vanishes.

**Formalization Note** Valued in `ℝ≥0∞`. The conventions `0/0 = 1` and `c/0 = ∞` (`c > 0`) are
written out with `if`; `ENNReal` division is not used, since it has `0/0 = 0`. -/
noncomputable def ratioAt {n d : ℕ} (f : Mech n d) (x : Fin n → E d) : ENNReal :=
  if OPT x = 0 then (if SC x (f x) = 0 then 1 else ⊤)
  else ENNReal.ofReal (SC x (f x) / OPT x)

end EuclidSPAgg
