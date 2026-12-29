import Mathlib

open Matrix

namespace MaxDiagProduct

/-- **Form (1.4).** `A = Pᵀ J P Π_σ` for some permutation matrix `P`, where `J` is a fixed
`n × n` matrix and `σ` a fixed permutation.
Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, (1.4), p. 2 (PDF p. 2), with `J = J_{n,k}`; Corollaries 1.2–1.4 (pp. 2–3) use the same form
with other explicit `J`.

**Formalization Note.** `Π_σ` is Mathlib's `σ.permMatrix ℝ`, whose `(i, j)` entry is `1` if
`σ i = j` and `0` otherwise: the paper's convention (p. 1). `P` ranges over all permutation
matrices `τ.permMatrix ℝ`. Only `P` is existentially quantified; `σ` is given. -/
def HasForm {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ τ : Equiv.Perm (Fin n),
    A = (τ.permMatrix ℝ)ᵀ * J * τ.permMatrix ℝ * σ.permMatrix ℝ

end MaxDiagProduct
