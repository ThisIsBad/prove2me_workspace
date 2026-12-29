import Mathlib
import Definitions.Def_StochConvexProg_Duality_Problem
import Definitions.Def_StochConvexProg_Duality_Dual

open MeasureTheory

namespace StochConvexProg.Duality

/-- Rockafellar–Wets (1976), p. 183, Proposition 3: `F` on `X × U` is convex, not identically
`+∞`, and lower semicontinuous both for the normable topology and for the weak topology on
`X × U` induced by the pairing with `V × Y` (product of the weak topologies of (2.11) and (1.6)). -/
theorem proposition_3 {S : Type*} [MeasurableSpace S] {σ : Measure S}
    [IsProbabilityMeasure σ] {n₁ n₂ m₁ m₂ : ℕ} (pr : Problem S σ n₁ n₂ m₁ m₂) :
    EConvex (fun p : XSpace σ n₁ n₂ × USpace σ m₁ m₂ => pr.F p.1 p.2) ∧
      (∃ p : XSpace σ n₁ n₂ × USpace σ m₁ m₂, pr.F p.1 p.2 ≠ ⊤) ∧
      LowerSemicontinuous (fun p : XSpace σ n₁ n₂ × USpace σ m₁ m₂ => pr.F p.1 p.2) ∧
      @LowerSemicontinuous (XSpace σ n₁ n₂ × USpace σ m₁ m₂) EReal
        (@instTopologicalSpaceProd _ _ (weakX σ n₁ n₂) (weakU σ m₁ m₂)) _
        (fun p : XSpace σ n₁ n₂ × USpace σ m₁ m₂ => pr.F p.1 p.2) := by sorry

end StochConvexProg.Duality

