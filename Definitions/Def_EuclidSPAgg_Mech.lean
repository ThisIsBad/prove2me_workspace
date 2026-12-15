import Mathlib
import Definitions.Def_RBMSensitivity_E
open RBMSensitivity (E)

namespace EuclidSPAgg

/-- A deterministic mechanism `f : Eⁿ → E` for `n` agents (Jia, *Strategyproof Aggregation in Euclidean Spaces: Rigidity and Median Optimality*, arXiv:2609.19394 (held version, sha256 891e6125…), Section 2.1, p.8 (PDF p.10)).

**Formalization Note** `E d = ℝᵈ` is the published `RBMSensitivity.E d`, i.e.
`EuclideanSpace ℝ (Fin d)` with coordinates indexed by `Fin d` (0-based); the paper's standing
assumption `d ≥ 1` (p.8) is a hypothesis of every theorem. A profile is a function `Fin n → E d`
(agents 0-based). Determinism is
built in: a mechanism is a function. The topology on profiles is the product topology, which is
the Euclidean topology of `Eⁿ`. -/
abbrev Mech (n d : ℕ) : Type := (Fin n → E d) → E d

end EuclidSPAgg
