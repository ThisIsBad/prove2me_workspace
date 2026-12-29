import Mathlib

namespace WainwrightHDS.NucNorm

/-- **Singular values** `σ₁(Θ) ≥ σ₂(Θ) ≥ ⋯ ≥ σ_{d'}(Θ) ≥ 0` of `Θ ∈ ℝ^{d₁×d₂}`, `d' = min{d₁, d₂}`.
Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge University
Press 2019, §9.2, p. 268 (PDF p. 288), Eqs. (9.17)–(9.18).

`singVal j Θ` is Mathlib's `LinearMap.singularValues` of the linear map `z ↦ Θ z` from
`ℝ^{d₂}` to `ℝ^{d₁}` (Euclidean spaces): the square roots of the eigenvalues of `ΘᵀΘ` in
non-increasing order (`LinearMap.singularValues_antitone`), and `0` from index `rank Θ` on.

Formalization Note: indexing is **0-based**: the book's `σ_j(Θ)`, `j = 1, …, d'`, is
`singVal (j - 1) Θ`. Mathlib lists `d₂` values (the dimension of the domain), of which those with
index `≥ min d₁ d₂` are `0` because `rank Θ ≤ min d₁ d₂`. -/
noncomputable def singVal {d₁ d₂ : ℕ} (j : ℕ) (Θ : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  (Matrix.toEuclideanLin Θ).singularValues j

end WainwrightHDS.NucNorm
