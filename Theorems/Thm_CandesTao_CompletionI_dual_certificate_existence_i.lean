import Definitions.Def_matrix_completion_tangent
import Definitions.Def_CandesTao_Shared_StrongIncoherence

open MatrixCompletion

namespace CandesTao.CompletionI

/-- Candès–Tao, Corollary 3.5 (Existence of Dual Certificate I), general-rank form
(condition (I.11), as derived from (III.26)), square case.  There is an absolute constant
`C > 0` such that for every fixed `n × n` matrix `M` with rank-`r` SVD `S` obeying strong
incoherence with parameter `μ`, if `m ≤ n²` and `m ≥ C μ⁴ n r² (log n)²`, then under the
Bernoulli model with `p = m/n²`, with probability at least `1 - n⁻³` the restriction of
`P_Ω` to `T` is injective and the least-squares certificate `Y` of (III.10) (the
minimum-Frobenius-norm `Y` with `P_Ω(Y) = Y` and `P_T(Y) = E`) obeys
`‖P_{T⊥}(Y)‖ ≤ 1/2`; in particular `Y` is a dual certificate in the sense of Lemma 3.1. -/
theorem dual_certificate_existence_i :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n r m : ℕ) (M : RealMatrix n n) (S : SVD M r) (μ : ℝ),
        CandesTao.Shared.StrongIncoherence S μ →
        m ≤ n * n →
        C * μ ^ 4 * (n : ℝ) * (r : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) →
        1 - 1 / (n : ℝ) ^ 3 ≤
          bernoulliEventProb ((m : ℝ) / (n : ℝ) ^ 2)
            (fun Ω => SamplingOperatorInjectiveOnT Ω S ∧
              ∃ Y : RealMatrix n n, LeastSquaresDualCertificate Ω S Y ∧
                spectralNorm (normalProjection S Y) ≤ 1 / 2) := by sorry

end CandesTao.CompletionI

