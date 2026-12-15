import Mathlib
import Definitions.Def_LoPopescuCC_Dilution_typeCount

namespace LoPopescuCC.Dilution

/-- **Size of the type class of a string** (Lo, Popescu, arXiv:quant-ph/9902045v2, Proof of the
Theorem, p. 5): the number of strings `y` with the same count vector as `x`. For `k = 2` and `x`
with `m` ones this is the paper's binomial coefficient `C(N, m)`. It is at least `1`, since `x`
itself is counted. -/
def typeClassCard {k N : ℕ} (x : Fin N → Fin k) : ℕ :=
  (Finset.univ.filter fun y : Fin N → Fin k => typeCount y = typeCount x).card

end LoPopescuCC.Dilution
