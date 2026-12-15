import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_WolfAreaLaw_entropy

open scoped Kronecker

namespace WolfAreaLaw

/-- **Additivity of the von Neumann entropy on product states.** For density matrices `ρA` on
`H_A` and `ρB` on `H_B`, `S(ρA ⊗ ρB) = S(ρA) + S(ρB)`.
Wolf–Verstraete–Hastings–Cirac, arXiv:0704.3906v2, p.2: "In particular, F(ρAB) ≤ F(ρA ⊗ ρB) from
which we obtain" (3). The page uses this identity silently: it turns the free energy of the
product state into `tr[H(ρA ⊗ ρB)] − (S(ρA) + S(ρB))/β`.

**Formalization Note** `⊗ₖ` is the Kronecker product, indexed by `A × B`; `S` is the
natural-log `WolfAreaLaw.entropy`. The trace-one hypotheses are needed: for general positive
semidefinite `X`, `Y` the identity reads `S(X ⊗ Y) = tr Y · S(X) + tr X · S(Y)`. -/
theorem entropy_kronecker {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρA : Matrix A A ℂ) (ρB : Matrix B B ℂ) (hA : QAlgorithms.IsDensityMatrix ρA)
    (hB : QAlgorithms.IsDensityMatrix ρB) :
    entropy (ρA ⊗ₖ ρB) = entropy ρA + entropy ρB := by sorry

end WolfAreaLaw

