import Mathlib
import Definitions.Def_RenegingLD_MM1_Variational

namespace RenegingLD.MM1

open MeasureTheory Filter Topology
open scoped ENNReal

theorem lemma_5_2_b (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (γ : ℝ) (hγ : 0 < γ)
    (K : Set ℝ) (hK : IsCompact K) (hK0 : K ⊆ Set.Ici 0) :
    ∀ ε : ℝ, 0 < ε → ∃ T' : ℝ, ∀ T : ℝ, T' ≤ T → ∀ x0 ∈ K, ∀ A : ℝ,
      A < Real.exp (-θ * T) → eq59 lam mu θ γ x0 T A →
        |(1 - A * Real.exp (θ * T)) - z lam mu γ| < ε ∧ |A| < ε ∧
          |1 / (1 - A * Real.exp (θ * T)) - (z lam mu γ)⁻¹| < ε := by sorry

end RenegingLD.MM1

