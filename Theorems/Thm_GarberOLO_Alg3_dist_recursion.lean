import Mathlib
import Definitions.Def_GarberOLO_Alg3_Setting
import Definitions.Def_GarberOLO_Alg3_IsApproxOracle
import Definitions.Def_GarberOLO_Alg3_IsOptimalSelector
import Definitions.Def_GarberOLO_Alg3_alg3Y
import Definitions.Def_GarberOLO_Alg3_alg3Call

open scoped Pointwise

namespace GarberOLO.Alg3

/-- **The per-round distance recursion** (proof of Theorem 1, p. 15, unnumbered display).
Garber, *Efficient Online Linear Optimization with Approximation Algorithms*, arXiv:1709.03093v1, proof of Theorem 1, p. 15: "By Lemma 7, it follows that on any iteration t,
dist²(ỹ_{t+1}, CH(αK)) ≤ dist²(y_{t+1}, CH(αK)) − (k_t − 1)ε² = dist²(ỹ_t − ηf_t, CH(αK)) −
(k_t − 1)ε² ≤ (dist(ỹ_t, CH(αK)) + ηF)² − (k_t − 1)ε² = dist²(ỹ_t, CH(αK)) + 2ηF dist(ỹ_t, CH(αK))
+ η²F² − k_tε² + ε²."

For every positive constant `c` of the procedure, every instance with an oracle satisfying §2.1,
every optimal selector, `s₁ ∈ K`, `η > 0`, `ε ∈ (0, (α+2)R]`, `T ≥ 1` and `f₁, …, f_T ∈ 𝓕`,
every round `t ∈ {1, …, T}` of Algorithm 3 satisfies
`dist²(ỹ_{t+1}) ≤ dist²(ỹ_t) + 2ηF dist(ỹ_t) + η²F² − k_t ε² + ε²`, where dist is the distance
to CH(αK) and `k_t = (alg3Call … t).loops` is the number of loop passes of round t's Algorithm 2
call. This covers both α ≥ 1 (y_{t+1} = ỹ_t − ηf_t) and α < 1 (y_{t+1} = ỹ_t + ηf_t).

**Formalization Note.** The display's endpoints are stated. The paper fixes one universal
constant c; the recursion is stated for every `c > 0` (it uses only termination and the decrease
clause of Lemma 7, which hold for every `N ≥ 1`). -/
theorem dist_recursion :
    ∀ (c : ℝ), 0 < c →
    ∀ {d : ℕ} (S : Setting d) (OK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsApproxOracle S OK →
      ∀ (sel : (N : ℕ) → EuclideanSpace ℝ (Fin d) → (Fin N → EuclideanSpace ℝ (Fin d)) → Fin N → ℝ),
      IsOptimalSelector sel →
      ∀ (s₁ : EuclideanSpace ℝ (Fin d)), s₁ ∈ S.K →
      ∀ (η ε : ℝ), 0 < η → 0 < ε → ε ≤ (S.α + 2) * S.R →
      ∀ (T : ℕ), 1 ≤ T →
      ∀ (f : ℕ → EuclideanSpace ℝ (Fin d)), (∀ t ∈ Finset.Icc 1 T, f t ∈ S.Fset) →
      ∀ t ∈ Finset.Icc 1 T,
        Metric.infDist (alg3Y S OK sel c s₁ η ε f (t + 1)) (convexHull ℝ (S.α • S.K)) ^ 2 ≤
          Metric.infDist (alg3Y S OK sel c s₁ η ε f t) (convexHull ℝ (S.α • S.K)) ^ 2 +
            2 * η * S.F * Metric.infDist (alg3Y S OK sel c s₁ η ε f t) (convexHull ℝ (S.α • S.K)) +
            η ^ 2 * S.F ^ 2 - ((alg3Call S OK sel c s₁ η ε f t).loops : ℝ) * ε ^ 2 + ε ^ 2 := by sorry

end GarberOLO.Alg3

