import Mathlib

namespace SoSPlantedCSP.Reduction

/-!
# k-XOR instances, biased bits and semirandom planted noisy k-XOR

Basu–Lin–Manohar, STOC 2027 submission #544 (October 2026): Definition 1.1 (k-XOR instance) and
Definition 1.2 (semirandom planted noisy k-XOR), printed p. 3 (PDF p. 5); Definition 2.1
(biased random bit), printed p. 9 (PDF p. 11).

* Signs `{−1, 1}` are the units `ℤˣ`; an assignment is `x : Fin n → ℤˣ` (the paper's `[n]` is
  `Fin n`, 0-based).
* The multiset `ℋ` of `k`-subsets of `[n]` with `m` elements is an indexed family
  `H : Fin m → Finset (Fin n)` (with `(H j).card = k` stated where it is used); repeated values
  are repeated hyperedges, and sub-multisets of `ℋ` are subsets of `Fin m`.
* Laws on finite sets are mass functions with values in `ℝ`.
-/

/-- The monomial `x_C = ∏_{i ∈ C} x_i` of a sign vector, as a sign. -/
def monoSign {n : ℕ} (x : Fin n → ℤˣ) (C : Finset (Fin n)) : ℤˣ :=
  ∏ i ∈ C, x i

/-- Definition 2.1: the mass function of `Bias(ε)`, the law on `{−1, 1}` equal to `1` with
probability `(1 + ε)/2` and to `−1` otherwise: `s ↦ (1 + s ε)/2`. It is a probability mass
function exactly when `−1 ≤ ε ≤ 1`. -/
noncomputable def biasMass (ε : ℝ) (s : ℤˣ) : ℝ :=
  (1 + ((s : ℤ) : ℝ) * ε) / 2

/-- The mass function of `t` independent samples, each with mass function `q`. -/
noncomputable def iidMass {t : ℕ} (q : ℤˣ → ℝ) (y : Fin t → ℤˣ) : ℝ :=
  ∏ i, q (y i)

/-- Definition 1.2: the mass function of the right-hand sides `b` of `XOR(ℋ, x*, ε)`.
Independently for every position `j`, `r_j ∼ Bias(ε)` and `b_j = r_j · x*_{H j}`; since
`x*_{H j} = ±1`, `b` has mass `∏_j Bias(ε)(b_j · x*_{H j})`. -/
noncomputable def xorMass {n m : ℕ} (H : Fin m → Finset (Fin n)) (xstar : Fin n → ℤˣ) (ε : ℝ)
    (b : Fin m → ℤˣ) : ℝ :=
  ∏ j, biasMass ε (b j * monoSign xstar (H j))

open Classical in
/-- The probability of the event `E` under the mass function `μ` on a finite type. -/
noncomputable def prob {α : Type*} [Fintype α] (μ : α → ℝ) (E : α → Prop) : ℝ :=
  ∑ a, if E a then μ a else 0

/-- Definition 1.1: the instance polynomial
`Ψ(x) = 1/2 + (1/(2m)) ∑_{j} b_j x_{H j}` of the instance `(H, b)`, as a real polynomial in
`x_1, …, x_n`. -/
noncomputable def instancePoly {n m : ℕ} (H : Fin m → Finset (Fin n)) (b : Fin m → ℤˣ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (1 / 2) +
    MvPolynomial.C (1 / (2 * (m : ℝ))) *
      ∑ j, MvPolynomial.C (((b j : ℤ) : ℝ)) * ∏ i ∈ H j, MvPolynomial.X i

end SoSPlantedCSP.Reduction
