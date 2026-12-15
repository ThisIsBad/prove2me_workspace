import Mathlib

set_option autoImplicit false

open scoped Classical

noncomputable section

namespace SmallSecretLWE.Classical

/-!
# Centered values and "norms" on `Z_q^n`, sparse vectors, k-LIN(Z_q) instances and their laws

Agrawal, Bagchi, Kumar, *Algorithms for Sparse LWE and LPN with Small Secrets*, STOC 2027
submission (manuscript sha256 8d93a268…): §3.1 and Definition 3.1, p. 10; footnote 3, p. 6;
Definitions 3.4–3.6, p. 12.

* `ZMod q` is `Z_q`. The centered lift of `x` is `ZMod.valMinAbs x`, the representative in
  `{−⌈q/2⌉+1, …, ⌊q/2⌋}` (Definition 3.1); `cabs x = |x̃|` is its absolute value, a real number.
* `lpNorm p x = ‖x̃‖_p` for `p ∈ [1, ∞]` (an extended real; `p = ∞` is the maximum, `0` for the
  empty vector). `l1`, `linf` are the cases `p = 1`, `p = ∞`; `l0 x` counts the nonzero entries.
* `(Z_q^n)_t` is `{x | l0 x = t}`; a matrix `A : Matrix (Fin m) (Fin n) (ZMod q)` has k-sparse
  rows (`HasKSparseRows k A`) when every row has exactly `k` nonzero entries.
* A law on `Z_q` is a `PMF (ZMod q)`. `prodProb Ψ e = ∏_i Ψ(e_i)` is the probability of
  `e ∈ Z_q^t` under the product law `Ψ^t`; `tailProb Ψ t D = Pr_{ẽ ∼ Ψ^t}[‖ẽ‖_∞ > D]`.
* Random instance (Definition 3.5): `b` uniform on `Z_q^m`, each value of probability `q^{−m}`.
  Planted instance (Definition 3.6) with secret `s` and noise `Ψ`: `b = A s + e`, `e ∼ Ψ^m`.
-/

/-- The centered absolute value `|x| = |x̃|`, `x̃ ∈ {−⌈q/2⌉+1, …, ⌊q/2⌋}` the centered lift. -/
def cabs {q : ℕ} (x : ZMod q) : ℝ := |((x.valMinAbs : ℤ) : ℝ)|

/-- `‖x‖_∞ = max_j |x_j|` (centered), `0` for the empty vector. -/
def linf {n q : ℕ} (x : Fin n → ZMod q) : ℝ :=
  ((Finset.univ.sup fun j => Real.toNNReal (cabs (x j)) : NNReal) : ℝ)

/-- `‖x‖_1 = Σ_j |x_j|` (centered). -/
def l1 {n q : ℕ} (x : Fin n → ZMod q) : ℝ := ∑ j, cabs (x j)

/-- `‖x‖_p` for `p ∈ [1, ∞]`: `(Σ_j |x_j|^p)^{1/p}` for finite `p`, `‖x‖_∞` for `p = ∞`
(Definition 3.1: the ℓp norm of the centered lift). -/
def lpNorm {n q : ℕ} (p : ENNReal) (x : Fin n → ZMod q) : ℝ :=
  if p = ⊤ then linf x else (∑ j, cabs (x j) ^ p.toReal) ^ (1 / p.toReal)

/-- `‖x‖_0`, the number of nonzero entries (Hamming weight). -/
def l0 {n q : ℕ} (x : Fin n → ZMod q) : ℕ := (Finset.univ.filter fun j => x j ≠ 0).card

/-- Every row of `A` has exactly `k` nonzero entries (rows in `(Z_q^n)_k`). -/
def HasKSparseRows {m n q : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod q)) : Prop :=
  ∀ i, l0 (A i) = k

/-- `Pr_{e ∼ Ψ^t}[e]`: the probability of `e ∈ Z_q^t` under the product law `Ψ^t`. -/
def prodProb {q t : ℕ} (Ψ : PMF (ZMod q)) (e : Fin t → ZMod q) : ℝ := ∏ i, (Ψ (e i)).toReal

/-- `Pr_{ẽ ∼ Ψ^t}[‖ẽ‖_∞ > D]`. -/
def tailProb {q : ℕ} [NeZero q] (Ψ : PMF (ZMod q)) (t : ℕ) (D : ℝ) : ℝ :=
  ∑ e : Fin t → ZMod q, if D < linf e then prodProb Ψ e else 0

/-- The probability of each right-hand side `b ∈ Z_q^m` in a random instance: `q^{−m}`. -/
def unifProb (q m : ℕ) : ℝ := 1 / (q : ℝ) ^ m

/-- The planted right-hand side `b = A s + e`. -/
def plantedRHS {m n q : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q)
    (e : Fin m → ZMod q) : Fin m → ZMod q :=
  A.mulVec s + e

end SmallSecretLWE.Classical
