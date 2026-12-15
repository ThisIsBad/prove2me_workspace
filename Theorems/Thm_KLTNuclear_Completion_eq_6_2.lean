import Mathlib
import Definitions.Def_KLTNuclear_Completion_Model

open MatrixCompletion MeasureTheory ProbabilityTheory

namespace KLTNuclear.Completion

/-- (6.2), proof of Lemma 1, p. 28: for a random matrix `X` uniformly distributed on the matrix
completion basis `𝒳`, `‖X‖ = 1`, `‖𝔼(X)‖ = √(1/(m₁m₂))` and `σ_X² = 1/(m₁ ∧ m₂)`, where
`σ_X` is the quantity `σ_Z` of Proposition 1 for the single matrix `X` (`n = 1`) and
`‖·‖` is the operator norm. -/
theorem eq_6_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (J : Ω → Fin m₁ × Fin m₂) (hJ : UniformIndex P J) :
    (∀ ω, spectralNorm (coordinateMatrix (J ω).1 (J ω).2) = 1) ∧
    spectralNorm (matrixMean P fun ω => coordinateMatrix (J ω).1 (J ω).2)
        = Real.sqrt (1 / ((m₁ : ℝ) * m₂)) ∧
    sigmaZ P (fun (_ : Fin 1) ω => coordinateMatrix (J ω).1 (J ω).2) ^ 2
        = 1 / ((min m₁ m₂ : ℕ) : ℝ) := by sorry

end KLTNuclear.Completion

