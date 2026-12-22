import Definitions.Def_matrix_completion_bernoulli
import Definitions.Def_CandesTao_Shared_StrongIncoherence
import Definitions.Def_CandesTao_CompletionI_MomentMatrix

open MatrixCompletion

namespace CandesTao.CompletionI

/-- Candès–Tao, Theorem 3.4 (Moment Bound I), square case.  There are absolute constants
`C, c₀ > 0` such that the following holds.  Let `M` be a fixed `n × n` matrix with rank-`r`
SVD `S` obeying strong incoherence with parameter `μ`, let `r_μ := μ² r`, let
`2nr ≤ m ≤ n²` (standing assumption (I.22)), and let `Ω` follow the Bernoulli model with
`p = m/n²`.  For `k ≥ 0` put `A := (Q_Ω Q_T)^k Q_Ω(E)`.  Then for every `j ≥ 1`, if
`m ≥ n r_μ²` and `n ≥ c₀ j (k+1)`,
`𝔼 trace((A*A)^j) ≤ (C j (k+1))^(2j(k+1)) · n · (n r_μ² / m)^(j(k+1))`. -/
theorem moment_bound_i :
    ∃ C : ℝ, 0 < C ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (n r m : ℕ) (M : RealMatrix n n) (S : SVD M r) (μ : ℝ) (k j : ℕ),
        CandesTao.Shared.StrongIncoherence S μ →
        2 * n * r ≤ m →
        m ≤ n * n →
        (n : ℝ) * (μ ^ 2 * (r : ℝ)) ^ 2 ≤ (m : ℝ) →
        c₀ * ((j : ℝ) * ((k : ℝ) + 1)) ≤ (n : ℝ) →
        1 ≤ j →
        bernoulliExpectation ((m : ℝ) / (n : ℝ) ^ 2)
            (fun Ω => Matrix.trace
              ((Matrix.transpose (momentMatrix S Ω ((m : ℝ) / (n : ℝ) ^ 2) k) *
                  momentMatrix S Ω ((m : ℝ) / (n : ℝ) ^ 2) k) ^ j)) ≤
          (C * ((j : ℝ) * ((k : ℝ) + 1))) ^ (2 * j * (k + 1)) * (n : ℝ) *
            ((n : ℝ) * (μ ^ 2 * (r : ℝ)) ^ 2 / (m : ℝ)) ^ (j * (k + 1)) := by sorry

end CandesTao.CompletionI

