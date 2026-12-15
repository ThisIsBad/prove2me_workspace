import Mathlib

open Set

namespace FreePlayPremium.OptimalPolicies

/-- Twice differentiable cost on the nonnegative half-line; at zero derivatives
are right derivatives. No normalization or growth assumption is imposed. -/
def AdvertisingCost (C : ℝ → ℝ) : Prop :=
  ∃ d₁ d₂ : ℝ → ℝ, ∀ a ∈ Ici (0 : ℝ),
    HasDerivWithinAt C (d₁ a) (Ici 0) a ∧
    HasDerivWithinAt d₁ (d₂ a) (Ici 0) a ∧
    0 < d₁ a ∧ 0 < d₂ a

end FreePlayPremium.OptimalPolicies
