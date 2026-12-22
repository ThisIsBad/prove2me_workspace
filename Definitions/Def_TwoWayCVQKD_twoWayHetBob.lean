import Mathlib
import Definitions.Def_TwoWayCVQKD_twoWayBob

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eqs. (67)–(69), p.9: in `Het²`,
Bob measures `q̂₋ = 2^{-1/2}(Q̂_B₁ - Q̂₀)`, `p̂₊ = 2^{-1/2}(P̂_B₁ + P̂₀)` and
`Q̂₋ = 2^{-1/2}(Q̂_B₂ - Q̂₀')`, `P̂₊ = 2^{-1/2}(P̂_B₂ + P̂₀')`, and decodes `Q_B := Q₋ - T q₋`,
`P_B := P₊ + T p₊`. -/
noncomputable def twoWayHetBob (T : ℝ) : Fin 2 → TwoWaySrc → ℝ :=
  ![(Real.sqrt 2)⁻¹ • (twoWayBob T (1, 0) -
        Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0, 0)))))) 1) -
      T • ((Real.sqrt 2)⁻¹ • (twoWayBob T (0, 0) -
        Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, 0)))))) 1)),
    (Real.sqrt 2)⁻¹ • (twoWayBob T (1, 1) +
        Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0, 1)))))) 1) +
      T • ((Real.sqrt 2)⁻¹ • (twoWayBob T (0, 1) +
        Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, 1)))))) 1))]

end TwoWayCVQKD
