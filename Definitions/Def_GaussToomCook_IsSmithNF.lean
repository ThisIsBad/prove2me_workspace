import Mathlib

namespace GaussToomCook

/-- **Elementary divisors via a Smith normal form**, Spiizer, Steiner, *Rational and Gaussian long integer multiplication*, manuscript (STOC 2027 submission; sha256 f50b5362…27ad70), §9.3, proof of
Proposition 9.5, p. 31 (PDF 33): "Let e₁ | e₂ | ⋯ | e_{2k−1} be the elementary divisors of V(S)".

`IsSmithNF A U V d` says that `U` and `V` are invertible (unit determinant), `U * A * V` is the diagonal
matrix with diagonal `d`, and `d 0 ∣ d 1 ∣ ⋯` (`d i ∣ d j` whenever `i ≤ j`). Over a principal ideal domain
such a form exists and `d` is unique up to units; `d i` is the `(i+1)`-st elementary divisor `e_{i+1}`.

**Formalization Note.** Mathlib's `Basis.SmithNormalForm` carries no divisibility chain, which the
products and counts of (91), (94) and Propositions 9.4, 9.5 depend on, so the chain is part of this
definition. Statements are made for every Smith form, which equals "the" elementary divisors up to units. -/
def IsSmithNF {R : Type*} [CommRing R] {n : ℕ} (A U V : Matrix (Fin n) (Fin n) R)
    (d : Fin n → R) : Prop :=
  IsUnit U.det ∧ IsUnit V.det ∧ U * A * V = Matrix.diagonal d ∧
    ∀ i j : Fin n, i ≤ j → d i ∣ d j

/-- The number of entries of `d` divisible by `p`: "the number of elementary divisors … divisible by p"
(Propositions 9.4, 9.5, p. 31). -/
noncomputable def pdvdCount {R : Type*} [CommRing R] {n : ℕ} (p : R) (d : Fin n → R) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => p ∣ d i)).card

/-- The product of the first `i` entries of `d`, `e₁ ⋯ e_i` (eqs. (91), (94), pp. 31–32); for `i ≥ n`
it is the product of all entries, and for `i = 0` it is `1`. -/
def prefixProd {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → R) (i : ℕ) : R :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < i), d j

end GaussToomCook
