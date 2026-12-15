import Mathlib
import Definitions.Def_HZFixp_Main_ReciprocalVI
import Definitions.Def_HZFixp_Main_Gates

namespace HZFixp.Main

/-- **Lemma 3.7.** For every harmonic, reciprocal, or feedback gate, the private-node box condition
implies `sgn h = −sgn(x − x⋆(A))` and `h = 0 ⇔ y = T ⇔ x = x⋆(A)` (12). Each gate's edges carry a
common positive multiplicity factor `μ`, which multiplies both `h` and the private field `G_y`. -/
theorem lemma_3_7 :
    (∀ (μ ρ a₁ b₁ a₂ b₂ ℓ u A B x y : ℝ), 0 < μ → 0 < ρ → ρ < 1 → 0 < a₁ → a₁ < b₁ → b₁ < a₂ →
      a₂ < b₂ → 0 < ℓ → ℓ ≤ harmH ρ a₁ a₂ → harmH ρ b₁ b₂ ≤ u →
      A ∈ Set.Icc a₁ b₁ → B ∈ Set.Icc a₂ b₂ → x ∈ Set.Icc ℓ u →
      BoxCond 0.999 1.001 y (μ * gateGy (-1) x y (harmQ ρ y A B)) →
      SignType.sign (μ * gateH (-1) x y 1) =
          -SignType.sign (x - gateXStar (harmQ ρ 1 A B) 1) ∧
        (μ * gateH (-1) x y 1 = 0 ↔ y = 1) ∧ (y = 1 ↔ x = gateXStar (harmQ ρ 1 A B) 1)) ∧
    (∀ (μ κ c β a b ℓ u : ℝ) (T : ℕ) (A x y : ℝ), 0 < μ → 0 < κ → 0 ≤ c → 0 < a → a ≤ b →
      0 < ℓ → ℓ ≤ recJ κ c β b → recJ κ c β a ≤ u → 1 ≤ T → 20 * (u + |β|) ≤ (T : ℝ) →
      A ∈ Set.Icc a b → x ∈ Set.Icc ℓ u →
      BoxCond (0.999 * T) (1.001 * T) y (μ * gateGy 1 x y (recQ κ c β T y A)) →
      SignType.sign (μ * gateH 1 x y T) =
          -SignType.sign (x - gateXStar (recQ κ c β T T A) T) ∧
        (μ * gateH 1 x y T = 0 ↔ y = T) ∧ (y = T ↔ x = gateXStar (recQ κ c β T T A) T)) ∧
    (∀ (μ β Y x y : ℝ), 0 < μ → 2 ≤ β → 0 < Y → x ∈ Set.Icc (1 : ℝ) 2 →
      BoxCond (0.999 * (2 * β)) (1.001 * (2 * β)) y (μ * gateGy 1 x y (fbQ β y Y)) →
      SignType.sign (μ * gateH 1 x y (2 * β)) =
          -SignType.sign (x - gateXStar (fbQ β (2 * β) Y) (2 * β)) ∧
        (μ * gateH 1 x y (2 * β) = 0 ↔ y = 2 * β) ∧
        (y = 2 * β ↔ x = gateXStar (fbQ β (2 * β) Y) (2 * β))) := by sorry

end HZFixp.Main

