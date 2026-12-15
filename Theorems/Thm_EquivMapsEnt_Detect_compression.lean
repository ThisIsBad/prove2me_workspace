import Definitions.Def_EquivMapsEnt_Detect_Lift

namespace EquivMapsEnt.Detect

open MeasureTheory
open scoped Matrix ComplexOrder

/-- Proof of Theorem 5.1 (pp. 14–15): compressing the lift of equation (23) to a
finite-dimensional subspace invariant under the regular action gives a unitarily
equivariant matrix map, `t`-positive when `φ` is, which detects every state the lift detects. -/
theorem compression {n N d : ℕ}
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ))
    [μ.IsMulLeftInvariant] [IsFiniteMeasure μ] (t m : ℕ)
    (K : Submodule ℂ (LiftSpace n N μ))
    (hK : ∀ (W : Matrix.unitaryGroup (Fin n) ℂ) (ψ : LiftSpace n N μ),
      ψ ∈ K → regRep μ W ψ ∈ K)
    (b : OrthonormalBasis (Fin d) ℂ K) :
    ∃ Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
      (∀ (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin d),
        Ψ X i j = liftForm φ μ X (b i : LiftSpace n N μ) (b j : LiftSpace n N μ)) ∧
      IsUnitarilyEquivariant Ψ ∧
      (IsTPositive t φ → IsTPositive t Ψ) ∧
      detectionSetLift m φ μ ⊆ detectionSet m Ψ := by sorry

end EquivMapsEnt.Detect

