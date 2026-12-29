import Mathlib

namespace NetServicePricing

/-- **Assumption 1.**
Alizamir, Chen, Kim, Manshadi, *Impact of Network Structure on New Service Pricing*, SSRN 3236225, Assumption 1, p.11: "Let λ1 ≥ ... ≥ λn be the ordered eigenvalues of adjacency matrix M,
and δ ∈ (0,1) be the firm's discount factor. We assume: 1. −1 − λn < µ < 1 − λ1.
2. δ ≥ 2 − 1/(λ1+µ)."

Part 1: every eigenvalue `λ` of `M` satisfies `−1 < λ + μ < 1`. Part 2: every eigenvalue `λ`
of `M` satisfies `(2 − δ)(λ + μ) ≤ 1`.

**Formalization Note** An eigenvalue is a real `λ` with `Module.End.HasEigenvalue (toLin' M) λ`.
Stating the bounds for every eigenvalue is equivalent to the ordered form for the extreme
eigenvalues `λ₁` and `λₙ`, so no ordering is needed. Part 2 is in multiplied form: since
`2 − δ > 0` for `δ < 1`, `(2 − δ)(λ₁ + μ) ≤ 1` is equivalent to `δ ≥ 2 − 1/(λ₁ + μ)` when
`λ₁ + μ > 0`; when `λ₁ + μ = 0` (only `M = 0`, `μ = 0`, since a zero-diagonal nonnegative matrix
has `λ₁ ≥ 0`) the printed `1/0` is undefined and the condition is read as satisfied. The constraint
`δ ∈ (0,1)` is carried separately by every statement. -/
def Assumption1 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ δ : ℝ) : Prop :=
  (∀ l : ℝ, Module.End.HasEigenvalue (Matrix.toLin' M) l → -1 < l + μ ∧ l + μ < 1) ∧
  (∀ l : ℝ, Module.End.HasEigenvalue (Matrix.toLin' M) l → (2 - δ) * (l + μ) ≤ 1)

end NetServicePricing
