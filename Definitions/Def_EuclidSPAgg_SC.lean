import Mathlib
import Definitions.Def_RBMSensitivity_E
open RBMSensitivity (E)

namespace EuclidSPAgg

/-- The social cost `SC(x, y) = ∑ᵢ ‖xᵢ − y‖` of the location `y` at the profile `x` (Jia, *Strategyproof Aggregation in Euclidean Spaces: Rigidity and Median Optimality*, arXiv:2609.19394 (held version, sha256 891e6125…),
Section 2.1, p.8 (PDF p.10)). -/
noncomputable def SC {n d : ℕ} (x : Fin n → E d) (y : E d) : ℝ :=
  ∑ i, ‖x i - y‖

end EuclidSPAgg
