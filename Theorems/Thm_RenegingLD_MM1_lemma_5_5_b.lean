import Mathlib
import Definitions.Def_RenegingLD_MM1_Variational

namespace RenegingLD.MM1

open MeasureTheory Filter Topology
open scoped ENNReal

theorem lemma_5_5_b (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (γ : ℝ) (hγ : 0 < γ)
    (K : Set ℝ) (hK : IsCompact K) (hK0 : K ⊆ Set.Ici 0) :
    ∃ T0 : ℝ, 0 < T0 ∧ ∀ T : ℝ, T0 ≤ T → ∀ x0 ∈ K, x0 ≠ 0 → ∀ A B : ℝ,
      A < Real.exp (-θ * T) → eq59 lam mu θ γ x0 T A →
      B = 1 / (1 - A * Real.exp (θ * T)) →
        ∃ c0 : ℝ, 0 < c0 ∧ ∀ t ∈ Set.Icc 0 T,
          c0⁻¹ ≤ xiBar lam mu θ x0 A B t ∧ xiBar lam mu θ x0 A B t ≤ c0 ∧
          |deriv (fun s => xiBar lam mu θ x0 A B s) t| ≤ c0 ∧
          c0⁻¹ ≤ deriv (fun s => zetaBar lam mu θ x0 A B s) t ∧
          deriv (fun s => zetaBar lam mu θ x0 A B s) t ≤ c0 := by sorry

end RenegingLD.MM1

