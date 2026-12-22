import Mathlib
import Definitions.Def_SilverRateSC_arcK
import Definitions.Def_OrabonaOL_OGD_IsEuclideanProj

namespace SilverRateSC

/-- **Lemma A.2 (Gap trajectory).** Fix `κ ≥ 4`, `0 < β ≤ 1/4`, `ℓ_i ≥ 0`, and nonnegative gap
stepsizes `h_1, …, h_{m_gap}` with `s_i/κ ≤ 1/16`, `s_i = ∑ h_j`; let `K` be the convex hull of the
origin and the shorter arc of the circle with center `(β, β)`, radius `R = 1 + β`, joining
`(c_β, 0)` to `(β, −1)`. For every `ρ > 0`, there exist `τ ≥ 1`, points `r_0, …, r_{m_gap}` and
vectors `v_0, …, v_{m_gap}` on the arc satisfying (32),
`r_j + z°/ρ = (1 − h_j/κ)(r_{j−1} + z°/ρ) − ((1 − 1/κ)h_j/2) v_{j−1}` (`1 ≤ j ≤ m_gap`),
`z°/ρ = (ℓ_i/ρ + τ/β, τ)`, such that `r_{m_gap} = v_{m_gap} = (β, −1)`, `r_0` has second
coordinate `−τ`, and `v_j = Π_K(r_j)`, `r_j ∈ [β, ∞) × [−τ, −1]` (`0 ≤ j ≤ m_gap`). Let `P` be
the first coordinate of `((1 − 1/κ)/2) ∑_{j=1}^{m_gap} h_j [∏_{l=j+1}^{m_gap} (1 − h_l/κ)] v_{j−1}`
(33). Then `P ≤ ((1 − 1/κ)/2) c_β s_i`, `τ ≤ 1 + ((1 − 1/κ)/2) s_i`,
`τ ≤ β exp[(√2 R − β)/β]`. Moreover, `τ` and `P` can be chosen as continuous functions of `ρ`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, Lemma A.2, p. 30 (setting §A.1, p. 29).

**Formalization Note** The gap stepsizes are the list `hs`, `h_j = hs.getD (j − 1) 0`,
`m_gap = hs.length`. "Continuous functions of `ρ`" is encoded as functions `τ, P : ℝ → ℝ`
continuous on `(0, ∞)` such that for each `ρ > 0` the points exist with `τ ρ` and `P ρ`. "On the
arc" is membership in `arcPts β`, `Π_K` is `OrabonaOL.OGD.IsEuclideanProj (arcK β)`. The standing
`0 ≤ h_j < κ` of §3 follows from `h_j ≥ 0` and `s_i/κ ≤ 1/16`. -/
theorem lemma_A_2 (κ β ℓ : ℝ) (hs : List ℝ) (hκ : 4 ≤ κ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 4)
    (hℓ : 0 ≤ ℓ) (hh : ∀ h ∈ hs, 0 ≤ h) (hsκ : hs.sum / κ ≤ 1 / 16) :
    ∃ τ P : ℝ → ℝ, ContinuousOn τ (Set.Ioi 0) ∧ ContinuousOn P (Set.Ioi 0) ∧
      ∀ ρ : ℝ, 0 < ρ → 1 ≤ τ ρ ∧
        ∃ r v : ℕ → EuclideanSpace ℝ (Fin 2),
          (∀ j ∈ Finset.Icc 1 hs.length,
            r j + !₂[ℓ / ρ + τ ρ / β, τ ρ] =
              (1 - hs.getD (j - 1) 0 / κ) • (r (j - 1) + !₂[ℓ / ρ + τ ρ / β, τ ρ]) -
                ((1 - 1 / κ) * hs.getD (j - 1) 0 / 2) • v (j - 1)) ∧
          r hs.length = !₂[β, -1] ∧ v hs.length = !₂[β, -1] ∧ r 0 1 = -τ ρ ∧
          (∀ j ≤ hs.length, v j ∈ arcPts β ∧ OrabonaOL.OGD.IsEuclideanProj (arcK β) (r j) (v j) ∧
            β ≤ r j 0 ∧ -τ ρ ≤ r j 1 ∧ r j 1 ≤ -1) ∧
          P ρ = (1 - 1 / κ) / 2 * ∑ j ∈ Finset.Icc 1 hs.length,
            hs.getD (j - 1) 0 * (∏ l ∈ Finset.Ioc j hs.length, (1 - hs.getD (l - 1) 0 / κ)) *
              v (j - 1) 0 ∧
          P ρ ≤ (1 - 1 / κ) / 2 * cBeta β * hs.sum ∧
          τ ρ ≤ 1 + (1 - 1 / κ) / 2 * hs.sum ∧
          τ ρ ≤ β * Real.exp ((Real.sqrt 2 * RBeta β - β) / β) := by sorry

end SilverRateSC

