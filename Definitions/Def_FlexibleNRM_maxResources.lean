import Mathlib
import Definitions.Def_FlexibleNRM_Network

namespace FlexibleNRM

/-- `L = max_{j ∈ J, p ∈ R_j} |A_p|`, the maximum number of resources used by a route.

Zhu, Topaloglu, manuscript of November 16, 2022, §3, p.11.

**Formalization Note** The maximum is a `Finset.sup` in `ℕ`. With `n = 0` the index set is empty and
the value is `0`; for `n > 0` it is the paper's maximum, because `R_j` and `A_p` are nonempty. -/
def maxResources {n m r : ℕ} (N : Network n m r) : ℕ :=
  Finset.univ.sup fun j => (N.R j).sup fun p => (N.A p).card

end FlexibleNRM
