import Mathlib
import Definitions.Def_GaussToomCook_IsEvalPoints
import Definitions.Def_GaussToomCook_vandMatrix
import Definitions.Def_GaussToomCook_IsInterpolation
import Definitions.Def_GaussToomCook_IsSmithNF

namespace GaussToomCook

/-- **Proposition 9.4**, Spiizer, Steiner, *Rational and Gaussian long integer multiplication*,
manuscript (STOC 2027 submission; sha256 f50b5362…27ad70), §9.3, p. 31 (PDF 33); proof pp. 32–33.

Let `p ∈ ℤ[i]` be a Gaussian prime. In every interpolation phase (V) of Gaussian Toom–Cook-k (a sequence
of ℤ[i]-linear combinations and divisions by nonzero Gaussian integers that starts from the rows of
`V(S)` and reaches every standard basis vector `q_j`), the number of divisions by multiples of `p` is at
least the number of elementary divisors of `V(S)` divisible by `p`.

**Formalization Note.** Elementary divisors: the diagonal of any Smith normal form with divisibility
chain (`IsSmithNF`). Divisions are counted as steps, with multiplicity (`numDiv`). -/
theorem proposition_9_4 (k : ℕ) (hk : 0 < k) (S : Fin (2 * k - 1) → GaussianInt × GaussianInt)
    (hS : IsEvalPoints k S) (prog : List Step) (hprog : IsInterpolation k S prog)
    (p : GaussianInt) (hp : Prime p)
    (U V : Matrix (Fin (2 * k - 1)) (Fin (2 * k - 1)) GaussianInt) (d : Fin (2 * k - 1) → GaussianInt)
    (hd : IsSmithNF (vandMatrix k S) U V d) :
    pdvdCount p d ≤ numDiv (fun l => p ∣ l) prog := by sorry

end GaussToomCook

