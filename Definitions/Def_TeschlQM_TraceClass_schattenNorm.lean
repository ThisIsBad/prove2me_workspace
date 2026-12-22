import Mathlib

namespace TeschlQM.TraceClass

open scoped ENNReal

/-- The multiplicity `dim Ker(K*K - μ) ∈ ℕ ∪ {∞}` of `μ` as an eigenvalue of `K*K`
(`0` if `μ` is not an eigenvalue). By Teschl, Theorem 6.7, p. 137, the singular values `s_j(K)` of a
compact `K` are the numbers `s_j > 0` such that `s_j²` runs through the nonzero eigenvalues of `K*K`,
counted with this multiplicity. -/
noncomputable def singularMultiplicity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : H →L[ℂ] H) (μ : ℝ) : ℕ∞ :=
  Cardinal.toENat (Module.rank ℂ (Module.End.eigenspace
    ((ContinuousLinearMap.adjoint K ∘L K : H →L[ℂ] H) : H →ₗ[ℂ] H) (μ : ℂ)))

/-- Teschl (6.19), p. 141: the **Schatten `p`-norm** `‖K‖_p = (∑_j s_j(K)^p)^{1/p}`, the sum running
over the singular values of `K` counted with multiplicity. Since `s_j(K)²` runs through the nonzero
(i.e. positive) eigenvalues `μ` of `K*K` with multiplicity `dim Ker(K*K - μ)`, the sum is
`∑_{μ > 0} dim Ker(K*K - μ) · μ^{p/2}`. The value lies in `[0, ∞]`; it is `∞` exactly when the
series diverges. For `p = 2` this is the Hilbert–Schmidt norm (6.15), p. 140. -/
noncomputable def schattenNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (p : ℝ) (K : H →L[ℂ] H) : ℝ≥0∞ :=
  (∑' μ : {μ : ℝ // 0 < μ},
      ((singularMultiplicity K (μ : ℝ) : ℕ∞) : ℝ≥0∞) * ENNReal.ofReal (μ : ℝ) ^ (p / 2)) ^ (1 / p)

end TeschlQM.TraceClass
