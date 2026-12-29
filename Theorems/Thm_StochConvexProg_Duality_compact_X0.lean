import Mathlib
import Definitions.Def_StochConvexProg_Duality_Problem
import Definitions.Def_StochConvexProg_Duality_Dual

open MeasureTheory

namespace StochConvexProg.Duality

/-- Rockafellar–Wets (1976), pp. 189–190, proof of Theorem 3, (4.9): with `C₁`, `C₂` bounded,
`X₀` is compact in the weak topology induced on `X` by `V`, and `X₀′` is compact in the weak
topology induced on `ℒ^∞_{n₂}` by `ℒ¹_{n₂}`. -/
theorem compact_X0 {S : Type*} [MeasurableSpace S] {σ : Measure S}
    [IsProbabilityMeasure σ] {n₁ n₂ m₁ m₂ : ℕ} (pr : Problem S σ n₁ n₂ m₁ m₂)
    (hC₁ : Bornology.IsBounded pr.C₁) (hC₂ : Bornology.IsBounded pr.C₂) :
    @IsCompact (XSpace σ n₁ n₂) (weakX σ n₁ n₂) pr.X₀ ∧
      @IsCompact (Lp (Fin n₂ → ℝ) ⊤ σ) (weakLinf σ n₂) pr.X₀' := by sorry

end StochConvexProg.Duality

