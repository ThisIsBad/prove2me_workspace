import Mathlib
import Definitions.Def_HighDimProb_Concentration_SubgaussianNorm_v2

open MeasureTheory
open scoped ENNReal

namespace HighDimProb.Deviations

/-- The **sub-gaussian norm** `‖X‖_{ψ₂}` of a random vector `X : Ω → EuclideanSpace ℝ (Fin n)`.
Vershynin, *High-Dimensional Probability* (2018), Definition 3.4.1, p. 56 (PDF p. 64): "A random
vector `X` in `ℝⁿ` is called sub-gaussian if the one-dimensional marginals `⟨X,x⟩` are
sub-gaussian random variables for all `x ∈ ℝⁿ`. The sub-gaussian norm of `X` is defined as
`‖X‖_{ψ2} = sup_{x∈S^{n-1}} ‖⟨X,x⟩‖_{ψ2}`." The supremum ranges over the subtype of unit vectors
`{v // ‖v‖ = 1}`, the book's sphere `Sⁿ⁻¹`.

**Corrected version (`_v2`) of `HighDimProb_Deviations_SubgaussianVectorNorm`**, re-issued
because it imports the corrected scalar norm `HighDimProb.Concentration.subgaussianNorm` (now
`ℝ≥0∞`-valued, `⊤` for a non-sub-gaussian marginal). The supremum is taken in `ℝ≥0∞`: it is
`⊤` as soon as one marginal `⟨X,x⟩` is not sub-gaussian (or the marginal norms are unbounded),
and it is finite exactly when `X` is a sub-gaussian random vector in the sense of Definition
3.4.1 (in finite dimension, all marginals sub-gaussian ⇔ the unit-sphere marginal norms are
bounded, by the triangle inequality for `‖·‖_{ψ₂}`). The retired `ℝ`-valued `⨆` returned the
junk value `0` for a heavy-tailed vector, so `‖X‖_{ψ₂} ≤ K` held vacuously. For `n = 0` the
sphere is empty and the norm is `0`, the norm of the zero marginal. -/
noncomputable def subgaussianVectorNorm {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ⨆ x : {v : EuclideanSpace ℝ (Fin n) // ‖v‖ = 1},
    HighDimProb.Concentration.subgaussianNorm P (fun ω => inner (𝕜 := ℝ) (X ω) x.1)

end HighDimProb.Deviations
