import Mathlib

namespace LoPopescuCC.Dilution

/-- **Count vector (type) of a string** (Lo, Popescu, arXiv:quant-ph/9902045v2, Proof of the
Theorem, p. 5): `typeCount x i` is the number of positions `j` with `x_j = i`. For `k = 2` this is
the paper's index `k`, the number of factors `a` in the coefficient `a^k b^{N−k}`. -/
def typeCount {k N : ℕ} (x : Fin N → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun j => x j = i).card

end LoPopescuCC.Dilution
