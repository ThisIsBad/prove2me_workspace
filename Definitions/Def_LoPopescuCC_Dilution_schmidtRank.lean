import Mathlib
import Definitions.Def_LoPopescuCC_Dilution_coeffMatrix

namespace LoPopescuCC.Dilution

/-- **Number of terms of the Schmidt decomposition** (Lo, Popescu, arXiv:quant-ph/9902045v2,
Theorem, pp. 4–5: "whose Schmidt decomposition contains 2^{O(√N)} terms"; proof of the Lemma, p. 4):
the number of nonzero Schmidt coefficients of `v`, which is the rank of its coefficient matrix.

**Formalization Note** It applies to unnormalized vectors, since the paper's `Δ` is "un-normalized". -/
noncomputable def schmidtRank {a b : Type} [Fintype b] (v : EuclideanSpace ℂ (a × b)) : ℕ :=
  (coeffMatrix v).rank

end LoPopescuCC.Dilution
