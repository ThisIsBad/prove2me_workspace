import Mathlib

namespace KatyushaNs

/-- **The finite average `f = (1/n) Σᵢ fᵢ` of Problem (1.1).**
Allen-Zhu, *Katyusha: The First Direct Acceleration of Stochastic Gradient Methods*,
arXiv:1603.05953v6, Problem (1.1), p. 1 (PDF p. 2): "F(x) def= f(x) + ψ(x) def=
(1/n) Σ_{i=1}^n fi(x) + ψ(x)".

`favg fi x = (1/n) Σ_{i} fi i x`.

**Formalization Note.** The paper's index set `{1, …, n}` is `Fin n`. At `n = 0` the value is the
junk `0`; every theorem using `favg` assumes `0 < n`. -/
noncomputable def favg {d n : ℕ} (fi : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x => (n : ℝ)⁻¹ * ∑ i, fi i x

end KatyushaNs
