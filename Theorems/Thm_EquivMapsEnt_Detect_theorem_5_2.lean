import Definitions.Def_EquivMapsEnt_Detect_Lift

namespace EquivMapsEnt.Detect

open MeasureTheory
open scoped Matrix ComplexOrder

/-- Theorem 5.2, with its explicit witness from equations (21)–(23): the lift is unitarily
equivariant for the unitary representation `regRep`, `t`-positive, and detects every state that
`φ` detects. -/
theorem theorem_5_2 (m t : ℕ) {n N : ℕ}
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (hφ : IsTPositive t φ)
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ))
    [μ.IsMulLeftInvariant] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    (∀ W : Matrix.unitaryGroup (Fin n) ℂ,
      Function.Surjective (regRep (N := N) μ W)) ∧
    (∀ (W : Matrix.unitaryGroup (Fin n) ℂ)
      (X : Matrix (Fin n) (Fin n) ℂ) (ψ χ : LiftSpace n N μ),
      liftForm φ μ ((W : Matrix (Fin n) (Fin n) ℂ) * X * star (W : Matrix (Fin n) (Fin n) ℂ))
        (regRep μ W ψ) (regRep μ W χ) = liftForm φ μ X ψ χ) ∧
    IsTPositiveLift t φ μ ∧
    detectionSetLift m φ μ ⊆ detectionSet m φ := by sorry

end EquivMapsEnt.Detect

