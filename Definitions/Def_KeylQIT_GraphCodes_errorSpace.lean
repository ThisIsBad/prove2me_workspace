import Mathlib

/-!
# Error spaces `𝔈(Z)` and `𝔈` ("corrects `K` errors") — Keyl, arXiv:quant-ph/0202122v1, (4.28), p. 52

Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, Section 4.4, p. 52
(PDF 53): `𝒦 = 𝓗₁^{⊗M}` with `𝓗₁ = ℂ^d`, output vertices `Y = {1 + N, …, M + N}`, and for each
`Z ⊂ Y`
`𝔈(Z) = span{A₁ ⊗ ⋯ ⊗ A_M ∈ 𝓑(𝒦) | A_j ∈ 𝓑(𝓗₁) arbitrary for j + N ∈ Z, A_j = 𝟙 otherwise}` (4.28).
"`𝔈` is now the span of all `𝔈(Z)` with `|Z| ≤ K` (i.e. the length of `Z` is less or equal to `K`)."

Encoding: `(ℂ^d)^{⊗M}` is `(Fin M → Fin d) → ℂ` with product basis `|j₁ … j_M⟩`; operators on it are
`Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ`. The `m`-th tensor factor (`m : Fin M`, 0-based) is
the output vertex `N + m + 1`, so an error configuration `Z ⊂ Y` is a `Finset (Fin M)` of factor
positions and its length is `Z.card`.
-/

namespace KeylQIT.GraphCodes

open Matrix

/-- The tensor product `A₀ ⊗ ⋯ ⊗ A_{M-1}` of `M` operators on `ℂ^d`, as a matrix in the product basis
of `(ℂ^d)^{⊗M}`: `⟨i|A₀ ⊗ ⋯ ⊗ A_{M-1}|j⟩ = ∏_m ⟨i_m|A_m|j_m⟩`. -/
def tensorOp {d M : ℕ} (A : Fin M → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ :=
  fun i j => ∏ m, A m (i m) (j m)

/-- The error space `𝔈(Z)` of (4.28): the span of all tensor products `A₀ ⊗ ⋯ ⊗ A_{M-1}` with
`A_m ∈ 𝓑(ℂ^d)` arbitrary for `m ∈ Z` and `A_m = 𝟙` otherwise. -/
def errorSpace (d M : ℕ) (Z : Finset (Fin M)) :
    Submodule ℂ (Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ) :=
  Submodule.span ℂ
    {T | ∃ A : Fin M → Matrix (Fin d) (Fin d) ℂ, (∀ m, m ∉ Z → A m = 1) ∧ T = tensorOp A}

/-- The error space `𝔈` of "`K` errors" (p. 52): the span of all `𝔈(Z)` with `|Z| ≤ K`. -/
def errorSpaceUpTo (d M K : ℕ) : Submodule ℂ (Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ) :=
  ⨆ (Z : Finset (Fin M)) (_ : Z.card ≤ K), errorSpace d M Z

end KeylQIT.GraphCodes
