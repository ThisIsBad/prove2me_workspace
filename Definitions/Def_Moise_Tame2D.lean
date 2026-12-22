import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

/-- A subset `X ⊆ ℝ²` is **tame** in `ℝ²` (Moise, Ch. 9–10) if there exists a homeomorphism
`h : ℝ² ≃ₜ ℝ²` mapping `X` onto the polyhedron of some finite `EuclideanComplex 2`. -/
def IsTameInPlane (X : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) (K : EuclideanComplex 2),
    K.IsFinite ∧ h '' X = K.polyhedron

/-- A point `p ∈ ℝ²` is **accessible** from a subset `U ⊆ ℝ²` (Moise, Ch. 9) if there exists
a topological arc `α : [0, 1] → ℝ²` with `α(1) = p` and `α([0, 1)) ⊆ U`. -/
def IsAccessible (p : EuclideanSpace ℝ (Fin 2)) (U : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ α : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2),
    Continuous α ∧ Function.Injective α ∧
    α ⟨1, by norm_num⟩ = p ∧
    ∀ t : Set.Icc (0 : ℝ) 1, t.1 < 1 → α t ∈ U

end Moise
