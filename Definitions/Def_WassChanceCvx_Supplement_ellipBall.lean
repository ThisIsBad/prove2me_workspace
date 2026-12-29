import Mathlib
import Definitions.Def_WassersteinDRO_StrongDuality_couplings
import Definitions.Def_WassChanceCvx_Supplement_ellipNorm

open MeasureTheory

namespace WassChanceCvx.Supplement

/-- **The Wasserstein ball `𝒫` of Assumption 1 (ellipsoidal transport cost).**
Shen, Jiang, arXiv:2111.02486v2, p.3: "`𝒫 := {ℚ ∈ 𝒫₀ : d_W(ℚ, ℙ) ≤ δ}`" with (1)
"`d_W(ℚ₁, ℚ₂) := inf_{Π} {∫ ‖ξ₁ − ξ₂‖ Π(dξ₁, dξ₂)}`" over couplings `Π` of `ℚ₁, ℚ₂`; Assumption 1, p.10: "(ii) the norm `‖·‖` in `d_W` is an ellipsoidal norm with regard to `Σ^{1/2}`, i.e., `‖·‖ = ‖Σ^{−1/2}(·)‖₂` (or equivalently, `‖·‖_* = ‖Σ^{1/2}(·)‖₂`)."

`ellipBall Sig δ P` is the set of Borel probability measures `ℚ` on `ℝⁿ` with
`inf_{π ∈ Π(ℚ, P)} ∫ ‖Σ^{−1/2}(ξ − ξ')‖₂ dπ ≤ δ`.

**Formalization Note.** The couplings are the published `WassersteinDRO.StrongDuality.couplings`.
The published `ambiguityBall` uses the norm of the underlying space, while Assumption 1 fixes the
transport norm to `ellipNorm Sig`; the ball is therefore written out with that cost. The cost is
integrated as a lower Lebesgue integral in `[0, ∞]` and compared with `ENNReal.ofReal δ`; no
moment condition restricts the ball (`Ξ = ℝⁿ`). -/
def ellipBall {n : ℕ} (Sig : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (P : Measure (Fin n → ℝ)) :
    Set (Measure (Fin n → ℝ)) :=
  {Q | IsProbabilityMeasure Q ∧
    (⨅ π ∈ WassersteinDRO.StrongDuality.couplings Q P,
      ∫⁻ z, ENNReal.ofReal (ellipNorm Sig (z.1 - z.2)) ∂π) ≤ ENNReal.ofReal δ}

end WassChanceCvx.Supplement
