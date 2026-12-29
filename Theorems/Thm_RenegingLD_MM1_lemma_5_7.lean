import Mathlib
import Definitions.Def_RenegingLD_MM1_Variational

namespace RenegingLD.MM1

open MeasureTheory Filter Topology
open scoped ENNReal

theorem lemma_5_7 (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (γ : ℝ) (hγ : 0 < γ)
    (K : Set ℝ) (hK : IsCompact K) (hK0 : K ⊆ Set.Ici 0) :
    ∃ T1 : ℝ, 0 < T1 ∧ ∀ T : ℝ, T1 ≤ T → ∀ x0 ∈ K, x0 ≠ 0 → ∀ A B : ℝ,
      A < Real.exp (-θ * T) → eq59 lam mu θ γ x0 T A →
      B = 1 / (1 - A * Real.exp (θ * T)) →
        Istar lam mu θ x0 γ T =
          IT lam mu θ x0 T (fun t => xiBar lam mu θ x0 A B t)
            (fun t => zetaBar lam mu θ x0 A B t) := by sorry

end RenegingLD.MM1

