import Mathlib
import Definitions.Def_GaussToomCook_IsEvalPoints
import Definitions.Def_GaussToomCook_IsInterpolation

namespace GaussToomCook

/-- **Theorem 1.1**, Spiizer, Steiner, *Rational and Gaussian long integer multiplication*, manuscript
(STOC 2027 submission; sha256 f50b5362…27ad70), §1.1, p. 4 (PDF 6).

"Every Gaussian Toom–Cook-k algorithm with k ≥ 2 contains at least 2k − 4 divisions (by a non-unit) and
2k − 7 divisions by a Gaussian integer which is not a power of 1 + i times a unit."

For every `k ≥ 2`, every set `S` of `2k − 1` pairwise non-proportional nonzero points of `ℤ[i]²`, and every
interpolation phase (V) on `S` (a sequence of ℤ[i]-linear combinations and divisions by nonzero Gaussian
integers, starting from the rows of `V(S)` and reaching every standard basis vector), the number of
divisions by non-units is at least `2k − 4`, and the number of divisions by Gaussian integers not of the
form `u · (1 + i)^m` (`u` a unit, `m ≥ 0`) is at least `2k − 7`.

**Formalization Note.** The divisions counted are those of the interpolation phase, the paper's model
(§9.1); divisions elsewhere in the algorithm only add to the count. `⟨1, 1⟩ : GaussianInt` is `1 + i`.
`m = 0` is allowed, so units are among the excluded divisors. Bounds are compared in `ℤ`. -/
theorem theorem_1_1 (k : ℕ) (hk : 2 ≤ k) (S : Fin (2 * k - 1) → GaussianInt × GaussianInt)
    (hS : IsEvalPoints k S) (prog : List Step) (hprog : IsInterpolation k S prog) :
    2 * (k : ℤ) - 4 ≤ (numDiv (fun l => ¬ IsUnit l) prog : ℤ) ∧
    2 * (k : ℤ) - 7 ≤ (numDiv (fun l => ¬ ∃ (m : ℕ) (u : GaussianIntˣ),
      l = (u : GaussianInt) * (⟨1, 1⟩ : GaussianInt) ^ m) prog : ℤ) := by sorry

end GaussToomCook

