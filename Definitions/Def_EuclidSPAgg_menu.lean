import Mathlib
import Definitions.Def_EuclidSPAgg_Mech
open RBMSensitivity (E)

namespace EuclidSPAgg

/-- The unilateral menu `M_i(x₋ᵢ) = C_{i}(x₋ᵢ) = {f(a, x₋ᵢ) : a ∈ E}` of agent `i` against the
reports `x₋ᵢ` of the others (Jia, *Strategyproof Aggregation in Euclidean Spaces: Rigidity and Median Optimality*, arXiv:2609.19394 (held version, sha256 891e6125…), Section 2.2, p.9 (PDF p.11)).

**Formalization Note** The menu does not depend on `x i`: `Function.update x i a` overwrites it,
so `menu f i x` is the paper's `M_i(x₋ᵢ)` with `x₋ᵢ` the other coordinates of `x`. -/
def menu {n d : ℕ} (f : Mech n d) (i : Fin n) (x : Fin n → E d) : Set (E d) :=
  Set.range fun a : E d => f (Function.update x i a)

end EuclidSPAgg
