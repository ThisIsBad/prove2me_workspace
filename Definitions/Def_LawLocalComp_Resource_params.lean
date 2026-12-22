import Mathlib
import Definitions.Def_LawLocalComp_Resource

namespace LawLocalComp

/-- **The resource as machine input.**
Mahboub–Rahgoshay, *Optimal Law-Local Compression for Stochastic Loads*, STOC 2027
submission manuscript of Oct. 29, 2026 (sha256 5f71501c…aa873), Theorem 1.1, p.2 ("polynomial in input bits, 1/ε and logarithmic supplied resources").

A tag (`0` horizon, `1` rank, `2` both) followed by the supplied numbers, written later in binary.

**Formalization Note.** The numbers are encoded in binary by `RobustToDynamics.encListRat`, so the
machine's running time may depend on `log N` and `log q`, never on `N` or `q`. -/
def Resource.params : Resource → List ℚ
  | .horizon N => [0, (N : ℚ)]
  | .rank q => [1, (q : ℚ)]
  | .both N q => [2, (N : ℚ), (q : ℚ)]

end LawLocalComp
