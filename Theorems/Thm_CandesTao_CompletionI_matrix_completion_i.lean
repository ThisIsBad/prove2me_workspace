import Definitions.Def_matrix_completion_basic
import Definitions.Def_CandesTao_Shared_StrongIncoherence

open MatrixCompletion

namespace CandesTao.CompletionI

/-- Candès–Tao, Theorem 1.1 (Matrix Completion I) in the general-rank form (I.11),
square case `n₁ = n₂ = n`: there is an absolute constant `C > 0` such that for every
fixed `n × n` real matrix `M` with a rank-`r` SVD `S` obeying the strong incoherence
property with parameter `μ`, if `m` entries are observed uniformly at random
(`m ≤ n²`) and `m ≥ C μ⁴ n r² (log n)²`, then `M` is the unique solution of the
nuclear-norm program (I.3) with probability at least `1 - n⁻³`. -/
theorem matrix_completion_i :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n r m : ℕ) (M : RealMatrix n n) (S : SVD M r) (μ : ℝ),
        CandesTao.Shared.StrongIncoherence S μ →
        m ≤ n * n →
        C * μ ^ 4 * (n : ℝ) * (r : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) →
        1 - 1 / (n : ℝ) ^ 3 ≤ successProb m M := by sorry

end CandesTao.CompletionI

