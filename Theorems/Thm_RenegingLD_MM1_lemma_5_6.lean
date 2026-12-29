import Mathlib
import Definitions.Def_RenegingLD_MM1_Variational

namespace RenegingLD.MM1

open MeasureTheory Filter Topology
open scoped ENNReal

theorem lemma_5_6 (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (γ : ℝ) (hγ : 0 < γ)
    (K : Set ℝ) (hK : IsCompact K) (hK0 : K ⊆ Set.Ici 0) :
    (∃ T0 : ℝ, 0 < T0 ∧ ∀ T : ℝ, T0 ≤ T → ∀ x0 ∈ K, ∀ A B : ℝ,
      A < Real.exp (-θ * T) → eq59 lam mu θ γ x0 T A →
      B = 1 / (1 - A * Real.exp (θ * T)) →
        IT lam mu θ x0 T (fun t => xiBar lam mu θ x0 A B t)
            (fun t => zetaBar lam mu θ x0 A B t) ≠ ⊤ ∧
        (IT lam mu θ x0 T (fun t => xiBar lam mu θ x0 A B t)
            (fun t => zetaBar lam mu θ x0 A B t)).toReal =
          (xiBar lam mu θ x0 A B T + γ * T - x0) * Real.log B
            - xiBar lam mu θ x0 A B T * Real.log (1 / (1 - A * Real.exp (θ * T)))
            + x0 * Real.log (1 / (1 - A)) + lam * T + mu * T
            - lam * B / θ * (θ * T - A * (Real.exp (θ * T) - 1))
            + mu / (B * θ) * Real.log ((Real.exp (-θ * T) - A) / (1 - A))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T' : ℝ, ∀ T : ℝ, T' ≤ T → ∀ x0 ∈ K, ∀ A B : ℝ,
      A < Real.exp (-θ * T) → eq59 lam mu θ γ x0 T A →
      B = 1 / (1 - A * Real.exp (θ * T)) →
        IT lam mu θ x0 T (fun t => xiBar lam mu θ x0 A B t)
            (fun t => zetaBar lam mu θ x0 A B t) ≠ ⊤ ∧
        |(IT lam mu θ x0 T (fun t => xiBar lam mu θ x0 A B t)
            (fun t => zetaBar lam mu θ x0 A B t)).toReal / T - C lam mu γ| < ε) := by sorry

end RenegingLD.MM1

