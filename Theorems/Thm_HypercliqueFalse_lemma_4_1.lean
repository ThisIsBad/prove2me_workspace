import Mathlib
import Definitions.Def_HypercliqueFalse_tPoly
import Definitions.Def_HypercliqueFalse_firstMain
import Definitions.Def_HypercliqueFalse_firstCorr
import Definitions.Def_HypercliqueFalse_secondMain
import Definitions.Def_HypercliqueFalse_secondCorr

set_option autoImplicit false

namespace HypercliqueFalse

/-- **Lemma 4.1 (Recursive Step), the identities and the sizes.** Fischer, *The Hyperclique Hypothesis is False*, arXiv:2611.03880 (held version, sha256 6bd5cf5d…7730), Lemma 4.1, p.10:
"T_h(A, B, C, D, E) = Σ_{g∈[q]} T_h(Ā^g, B̄^g, C̄^g, D̄^g, Ē^g) + Σ_{1≤i<j≤q} T_h(Ā^{ij}, B̄^{ij}, C̄^{ij},
D̄^{ij}, Ē^{ij}). Here, the polynomials in the first sum have size (N/q, M, qa, b, c) and those in the
second sum have size (N/q, M, a, b, 2c). Alternatively, we can achieve sizes (N, M/q, a, qb, c) and
(N, M/q, a, b, 2c) instead."

Both reductions, with the explicit children of the proof (pp.10–11; `firstMain`, `firstCorr`,
`secondMain`, `secondCorr`); the sizes are the children's types. The linear-time clause is
`lemma_4_1_linear_time`.

**Formalization Note.** `N = N'·q` (resp. `M = M'·q`) for the paper's "N/q" (resp. "M/q"); Section 4
has `h ≥ 3`; the identities are stated for every `q`. -/
theorem lemma_4_1 (h q : ℕ) (hh : 3 ≤ h) :
    (∀ (N' M a b c n : ℕ) (T : TData h (N' * q) M a b c n),
      tPoly T = ∑ g, tPoly (firstMain T g) + ∑ i, ∑ j ∈ Finset.Ioi i, tPoly (firstCorr T i j)) ∧
    (∀ (N M' a b c n : ℕ) (T : TData h N (M' * q) a b c n),
      tPoly T = ∑ g, tPoly (secondMain T g) + ∑ i, ∑ j ∈ Finset.Ioi i, tPoly (secondCorr T i j)) := by sorry

end HypercliqueFalse

