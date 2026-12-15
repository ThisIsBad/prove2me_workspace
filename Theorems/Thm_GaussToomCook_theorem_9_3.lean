import Mathlib
import Definitions.Def_GaussToomCook_Nr
import Definitions.Def_GaussToomCook_IsEvalPoints
import Definitions.Def_GaussToomCook_IsInterpolation

namespace GaussToomCook

/-- **Theorem 9.3**, Spiizer, Steiner, *Rational and Gaussian long integer multiplication*, manuscript
(STOC 2027 submission; sha256 f50b5362…27ad70), §9.3, p. 31 (PDF 33).

Let `p ∈ ℤ[i]` be a Gaussian prime. The number of divisions by multiples of `p` in the interpolation
phase (V) of the Gaussian Toom–Cook-k algorithm is at least `2k − 2 − Nr(p)`, for every set `S` of
evaluation points and every successful interpolation program.

**Formalization Note.** The bound is compared in `ℤ`. Divisions are steps of type (ii), counted with
multiplicity. -/
theorem theorem_9_3 (k : ℕ) (hk : 0 < k) (S : Fin (2 * k - 1) → GaussianInt × GaussianInt)
    (hS : IsEvalPoints k S) (prog : List Step) (hprog : IsInterpolation k S prog)
    (p : GaussianInt) (hp : Prime p) :
    2 * (k : ℤ) - 2 - (Nr p : ℤ) ≤ (numDiv (fun l => p ∣ l) prog : ℤ) := by sorry

end GaussToomCook

