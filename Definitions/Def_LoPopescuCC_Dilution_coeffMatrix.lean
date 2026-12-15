import Mathlib

namespace LoPopescuCC.Dilution

/-- **Coefficient matrix of a bipartite vector** (Lo, Popescu, arXiv:quant-ph/9902045v2, footnote
[9], Eq. (11), p. 8): the matrix `M` with `M_{ij} = v(i, j)`, rows indexed by Alice's basis and
columns by Bob's. The Schmidt coefficients of `v` are the nonzero singular values of `M`, so
their squares are the nonzero eigenvalues of `M Mᴴ`, which is `ρ^A` when `v` is normalized. -/
def coeffMatrix {a b : Type} (v : EuclideanSpace ℂ (a × b)) : Matrix a b ℂ :=
  Matrix.of fun i j => v (i, j)

end LoPopescuCC.Dilution
