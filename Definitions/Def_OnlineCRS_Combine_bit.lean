import Mathlib
import Definitions.Def_OnlineCRS_Combine_Sym

namespace OnlineCRS.Combine

/-- **A Boolean as a tape symbol.**
Feldman, Svensson, Zenklusen, *Online Contention Resolution Schemes*, arXiv:1508.00142v2, Definition 1.7, p. 4 (efficiency): auxiliary encoding.

`bit true = 1`, `bit false = 0` in `Sym = Fin 4`.

**Formalization Note.** Reading 6: Definition 1.7's "polynomial time" is read in Mathlib's
Turing-machine model `Turing.TM2ComputableInPolyTime`, which needs a fixed encoding of inputs as
lists of symbols. The encoding is fixed here (never a parameter); numbers are binary, via
Mathlib's `Computability.encodeNat`, so input length is the usual bit length. -/
def bit (b : Bool) : Sym := if b then 1 else 0

end OnlineCRS.Combine
