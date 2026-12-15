import Mathlib

namespace GaussToomCook

/-- **The Vandermonde matrix `V(S)`**, Spiizer, Steiner, *Rational and Gaussian long integer multiplication*, manuscript (STOC 2027 submission; sha256 f50b5362…27ad70), §9.1, eq. (85), p. 30 (PDF 32):
`V(S) = [x^j y^{|S|−1−j}]_{(x,y)∈S, 0≤j≤|S|−1}`, a square matrix with entries in `ℤ[i]`. With
`|S| = 2k − 1` the entry in row `(x, y) = S r` and column `c` is `x^c · y^{2k−2−c}`.

**Formalization Note.** This is Mathlib's `Matrix.projVandermonde` applied to the first and second
coordinates of the points: its `(r, c)` entry is `(S r).1 ^ c * (S r).2 ^ (2k − 1 − 1 − c)`. -/
def vandMatrix (k : ℕ) (S : Fin (2 * k - 1) → GaussianInt × GaussianInt) :
    Matrix (Fin (2 * k - 1)) (Fin (2 * k - 1)) GaussianInt :=
  Matrix.projVandermonde (fun j => (S j).1) (fun j => (S j).2)

/-- **The row vectors of `V(S)` as vectors of `W`**, Spiizer, Steiner, *Rational and Gaussian long integer multiplication*, manuscript (STOC 2027 submission; sha256 f50b5362…27ad70), §9.1, p. 30 (PDF 32):
the row of the point `S j`, `(x^c y^{2k−2−c})_{c = 0, …, 2k−2}`, viewed in the coordinates of the
standard basis `q_0, …, q_{2k−2}` of `W`.

**Formalization Note.** `W = ⊕ ℚ(i) q_j` is represented as `Fin (2k − 1) → ℂ`, with `ℤ[i]` embedded in `ℂ`
by `GaussianInt.toComplex`; every vector the interpolation phase can produce lies in `ℚ(i)^{2k−1}`. The
paper's upper index `2k − 1` in `⊕_{j=0}^{2k−1}` is a typo for `2k − 2` (the basis is `q_0, …, q_{2k−2}`). -/
noncomputable def vandRow (k : ℕ) (S : Fin (2 * k - 1) → GaussianInt × GaussianInt)
    (j : Fin (2 * k - 1)) : Fin (2 * k - 1) → ℂ :=
  fun c => GaussianInt.toComplex (vandMatrix k S j c)

end GaussToomCook
