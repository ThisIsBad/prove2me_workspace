import Mathlib

namespace SilverRateSC

/-- The contraction factor `χ_i := ∏ (1 − h_t/κ)` over the gap stepsizes, (7). -/
noncomputable def chiGap (κ : ℝ) (hs : List ℝ) : ℝ := (hs.map (fun h => 1 - h / κ)).prod

/-- **Contraction factors** (7): for the gap stepsizes `hs` between two checkpoints,
`χ_i := ∏_{t_{i−1} < t < t_i} (1 − h_t/κ)` and `η_i := χ_i − (1 − χ_i) ℓ_i / D_i`, so that
`χ_i(ℓ_i + D_i) − ℓ_i = D_i η_i`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, §2.2, (7), p. 11.

**Formalization Note** The gap is given by its list of stepsizes; an empty gap has `χ = η = 1`.
Statements using `η_i` assume `D_i > 0`. -/
noncomputable def etaGap (κ : ℝ) (hs : List ℝ) (ℓ D : ℝ) : ℝ :=
  chiGap κ hs - (1 - chiGap κ hs) * ℓ / D

end SilverRateSC
