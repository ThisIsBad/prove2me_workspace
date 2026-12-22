import Mathlib
import Definitions.Def_ConvexOptAlg_SmoothGD_Defs
import Definitions.Def_KatyushaNs_favg
import Definitions.Def_PrefixVR_Variation
import Definitions.Def_PrefixVR_Assumption3
import Definitions.Def_PrefixVR_step
import Definitions.Def_PrefixVR_Sample
import Definitions.Def_PrefixVR_run

namespace PrefixVR

/-- **Average stationarity under (44).** Jiang, Wang, Yang, Li, Zhang (manuscript, sha256
ed33106a…), App. C, Eqs. (43)–(45), p.16: under Assumptions 2 and 3, whenever
`L_f η + 2nδ²η² ≤ 1` (44), Algorithm 1 satisfies
`(1/T) ∑_{t=1}^T 𝔼‖∇f(x_t)‖² ≤ 2Δ_f/(ηT)` (45), with `Δ_f = f(x₁) − f_*`, `f_* = inf f`.

Stated for every stepsize `η > 0` with (44), every initial point `x₁` and every horizon `T ≥ 1`.

**Formalization Note.** `f = KatyushaNs.favg fi`; Assumption 2 ("f_* := inf f > −∞") is
`BddBelow (Set.range f)` and `f_* = ⨅ x, f x`; Assumption 3 is `Assumption3 fi g Lf δ`, so
`g i x = ∇fᵢ(x)`; `∇f` is Mathlib's `gradient`. Expectations are over `Sample n T`. -/
theorem eq_45 {n d : ℕ} [NeZero n] (fi : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (Lf δ : ℝ)
    (hA3 : Assumption3 fi g Lf δ) (hA2 : BddBelow (Set.range (KatyushaNs.favg fi)))
    (η : ℝ) (hη : 0 < η) (h44 : Lf * η + 2 * n * δ ^ 2 * η ^ 2 ≤ 1)
    (x₁ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
        expect (fun ω : Sample n T => ‖gradient (KatyushaNs.favg fi) (xIter g η x₁ ω t)‖ ^ 2)
      ≤ 2 * (KatyushaNs.favg fi x₁ - ⨅ x, KatyushaNs.favg fi x) / (η * T) := by sorry

end PrefixVR

