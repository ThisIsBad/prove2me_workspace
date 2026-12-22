import Definitions.Def_matrix_completion_svd

open MatrixCompletion

namespace CandesTao.Shared

/-- Condition (I.8a) (and, applied to the right singular vectors, (I.8b)) of
Candès–Tao: for an orthonormal family `u₀, …, u_{r-1}` in `ℝ^N` with projection
`P = ∑ₖ uₖ uₖ*`, every entry of `P` deviates from `(r/N)·1_{a=a'}` by at most
`μ √r / N`:
`|⟨e_a, P e_{a'}⟩ - (r/N) 1_{a=a'}| ≤ μ √r / N` for all `a, a'`. -/
def ProjectionIncoherent {N r : ℕ} (u : Fin r → (Fin N → ℝ)) (μ : ℝ) : Prop :=
  ∀ a a' : Fin N,
    |(∑ k : Fin r, u k a * u k a') - (if a = a' then (r : ℝ) / (N : ℝ) else 0)| ≤
      μ * Real.sqrt (r : ℝ) / (N : ℝ)

/-- Strong incoherence property with parameter `μ` (Candès–Tao, assumptions A1–A2,
p. 2055): `μ > 0`, the column-space projection `P_U` obeys (I.8a) and the row-space
projection `P_V` obeys (I.8b) with `μ₁ = μ`, and the sign matrix `E = ∑ₖ uₖ vₖ*`
obeys (I.9), `|E_ab| ≤ μ √(r / (n₁ n₂))`, with `μ₂ = μ` (the platform predicate `A1`). -/
def StrongIncoherence {n₁ n₂ r : ℕ} {M : RealMatrix n₁ n₂} (S : SVD M r) (μ : ℝ) :
    Prop :=
  0 < μ ∧ ProjectionIncoherent S.u μ ∧ ProjectionIncoherent S.v μ ∧ A1 S μ

end CandesTao.Shared
