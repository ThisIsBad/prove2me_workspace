import Definitions.Def_QAlgorithms_Defs_MatrixMapPositivity

namespace EquivMapsEnt.Detect

open scoped Matrix ComplexOrder

/-- Positivity after adjoining a `t`-dimensional identity factor. -/
def IsTPositive {n : ℕ} {ι : Type*} [Fintype ι] (t : ℕ)
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop :=
  ∀ X : Matrix (Fin t × Fin n) (Fin t × Fin n) ℂ, X.PosSemidef →
    (QAlgorithms.idTensorSuperop (R := Fin t) (⇑φ) X).PosSemidef

/-- Definition 2.1(ii): one output unitary for each input unitary, valid for all matrices. -/
def IsUnitarilyEquivariant {n N : ℕ}
    (Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ V ∈ Matrix.unitaryGroup (Fin N) ℂ,
    ∀ X, Φ (U * X * star U) = V * Φ X * star V

/-- Density operators on `ℂ^m ⊗ ℂ^n`, with the ancillary factor first. -/
def densityMatrices (m n : ℕ) : Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :=
  {ρ | ρ.PosSemidef ∧ ρ.trace = 1}

/-- Equation (17), with the map acting on the second tensor factor. -/
def detectionSet (m : ℕ) {n : ℕ} {ι : Type*} [Fintype ι]
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Set (Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) :=
  {ρ | ρ ∈ densityMatrices m n ∧
    (QAlgorithms.idTensorSuperop (R := Fin m) (⇑φ) ρ).PosSemidef}

end EquivMapsEnt.Detect
