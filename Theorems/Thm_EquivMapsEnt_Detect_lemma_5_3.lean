import Definitions.Def_EquivMapsEnt_Detect_Lift

namespace EquivMapsEnt.Detect

open MeasureTheory
open scoped Matrix ComplexOrder

/-- Lemma 5.3: covariance of the fibrewise lift, and preservation of t-positivity. -/
theorem lemma_5_3 {n N : ℕ}
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ))
    [μ.IsMulLeftInvariant] [IsFiniteMeasure μ] (t : ℕ) :
    (∀ W : Matrix.unitaryGroup (Fin n) ℂ,
      Function.Surjective (regRep (N := N) μ W)) ∧
    (∀ (W₁ W₂ : Matrix.unitaryGroup (Fin n) ℂ) (ψ : LiftSpace n N μ),
      regRep (N := N) μ (W₁ * W₂) ψ =
        regRep (N := N) μ W₁ (regRep (N := N) μ W₂ ψ)) ∧
    (∀ (W : Matrix.unitaryGroup (Fin n) ℂ)
      (X : Matrix (Fin n) (Fin n) ℂ) (ψ χ : LiftSpace n N μ),
      liftForm φ μ ((W : Matrix (Fin n) (Fin n) ℂ) * X * star (W : Matrix (Fin n) (Fin n) ℂ))
        (regRep μ W ψ) (regRep μ W χ) = liftForm φ μ X ψ χ) ∧
    (IsTPositive t φ → IsTPositiveLift t φ μ) := by sorry

end EquivMapsEnt.Detect

