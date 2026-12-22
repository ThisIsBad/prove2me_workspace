import Definitions.Def_matrix_completion_tangent

open MatrixCompletion

namespace CandesTao.CompletionI

/-- `ρ' := 2ρ - ρ²` with `ρ := r/n` (Candès–Tao, Eq. (III.16)); it equals
`trace(P_T)/n²`, the mean eigenvalue of the tangent projection. -/
noncomputable def rhoPrime (n r : ℕ) : ℝ :=
  2 * ((r : ℝ) / (n : ℝ)) - ((r : ℝ) / (n : ℝ)) ^ 2

/-- The centered tangent projection `Q_T := P_T - ρ' 𝓘` (Candès–Tao, Eq. (III.17)),
acting on `n × n` real matrices. -/
noncomputable def centeredTangentProjection {n r : ℕ} {M : RealMatrix n n}
    (S : SVD M r) (X : RealMatrix n n) : RealMatrix n n :=
  tangentProjection S X - rhoPrime n r • X

/-- The random matrix `A := (Q_Ω Q_T)^k Q_Ω(E)` of Theorems 3.4 and 3.6 of Candès–Tao,
where `Q_Ω := p⁻¹ P_Ω - 𝓘` (Eq. (III.12), the platform's
`centeredSamplingFluctuation Ω p`), `Q_T` is `centeredTangentProjection`, and
`E = signMatrix S`.  `Q_Ω` is applied to `E` first, then the map `X ↦ Q_Ω(Q_T(X))`
is applied `k` times. -/
noncomputable def momentMatrix {n r : ℕ} {M : RealMatrix n n} (S : SVD M r)
    (Ω : Finset (Fin n × Fin n)) (p : ℝ) (k : ℕ) : RealMatrix n n :=
  (fun X => centeredSamplingFluctuation Ω p (centeredTangentProjection S X))^[k]
    (centeredSamplingFluctuation Ω p (signMatrix S))

end CandesTao.CompletionI
