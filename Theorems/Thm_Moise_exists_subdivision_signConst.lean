import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

theorem exists_subdivision_signConst {n : ℕ}
    (K₁ : EuclideanComplex n) (h₁ : K₁.IsFinite)
    (Ψ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ)) :
    ∃ K : EuclideanComplex n, K.IsFinite ∧ K.IsSubdivision K₁ ∧
      ∀ σ ∈ K.simplices, ∀ ψ ∈ Ψ,
        (∀ x ∈ σ.carrier, 0 ≤ ψ x) ∨ (∀ x ∈ σ.carrier, ψ x ≤ 0) := by sorry

end Moise

