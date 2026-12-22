import Mathlib
import Definitions.Def_TwoWayCVQKD_rateRR
import Definitions.Def_TwoWayCVQKD_condCov
import Definitions.Def_TwoWayCVQKD_twoWaySourceCov
import Definitions.Def_TwoWayCVQKD_twoWayEve
import Definitions.Def_TwoWayCVQKD_twoWayHetBob
import Definitions.Def_GaussianGLOCC_sympSpec
import Definitions.Def_QAlgorithms_Papers_Independent_Information100_P49
open GaussianGLOCC (sympSpec)
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open Filter
open scoped Topology

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eqs. (82)–(83), p.10: for
`T ≠ 0, 1` and `V ≫ 1` the conditional spectrum is `ν_E|Q_B,P_B → {n₁, n₂, n₃, (1 - T²)V}`, where
`n₁n₂n₃ = [1 + T³ + (1 - T)(1 + T²)W]W / (T(1 + T))`, and it leads to the asymptotic rate (83).

**Formalization Note** The paper gives only the product of `n₁, n₂, n₃`, so the `nᵢ` are existentially
quantified, at that strength. `sympSpec` is sorted ascendingly: its first three entries converge to
the `nᵢ` and the last one, divided by `V`, converges to `1 - T²`. -/
theorem rateRR_het2_limit (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W) :
    ∃ n : Fin 3 → ℝ,
      n 0 * n 1 * n 2 = (1 + T ^ 3 + (1 - T) * (1 + T ^ 2) * W) * W / (T * (1 + T)) ∧
      (∀ i : Fin 3, Tendsto (fun V : ℝ => sympSpec
        (condCov (twoWaySourceCov (V - 1) V W) (twoWayEve T) (twoWayHetBob T)) i.castSucc)
          atTop (𝓝 (n i))) ∧
      Tendsto (fun V : ℝ => sympSpec
        (condCov (twoWaySourceCov (V - 1) V W) (twoWayEve T) (twoWayHetBob T)) 3 / V)
          atTop (𝓝 (1 - T ^ 2)) ∧
      Tendsto (fun V : ℝ => rateRR .het2 V T W) atTop
        (𝓝 (Real.log (2 * T * (1 + T) /
            (Real.exp 1 * (1 - T) * (1 + T ^ 2 + (1 - T ^ 2) * W))) +
          ∑ i, symplecticEntropy (n i) - 2 * symplecticEntropy W)) := by sorry

end TwoWayCVQKD

