import Mathlib
import Definitions.Def_ConvBoundsQA_qPlus
import Definitions.Def_ConvBoundsQA_Lam

open MeasureTheory

namespace ConvBoundsQA

/-- Display (EC.6): for `μ ∈ Mⁿ` and `t ∈ [0, 1)`,
`sup_{ν ∈ Λ(μ)} q⁺_t(ν) = − inf_{ν̃ ∈ Λ(μ̃)} q⁻_{1−t}(ν̃)`, where `μ̃ᵢ` is the law of `−Xᵢ` for
`Xᵢ ∼ μᵢ` (Blanchet, Lam, Liu, Wang, *Convolution Bounds on Quantile Aggregation*,
arXiv:2007.09320v5, (EC.6), p.43).

**Formalization Note** `μ̃ᵢ` is the image of `μᵢ` under `x ↦ −x`. The supremum, infimum and negation
are taken in `EReal`. The page states (EC.6) inside the proof of Theorem 2(iii); it uses no
hypothesis of that case and is stated here for all `μ` and `t ∈ [0, 1)`. -/
theorem eq_EC_6 {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (⨆ ν ∈ Lam μ, qPlus t ν) = -(⨅ ν ∈ Lam (fun i => (μ i).map (fun x => -x)), qMinus (1 - t) ν) := by sorry

end ConvBoundsQA

