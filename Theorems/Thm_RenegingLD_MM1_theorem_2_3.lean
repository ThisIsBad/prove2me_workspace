import Mathlib
import Definitions.Def_RenegingLD_MM1_Variational

namespace RenegingLD.MM1

open MeasureTheory Filter Topology
open scoped ENNReal

theorem theorem_2_3 (lam mu θ : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hθ : 0 < θ) (hlm : mu ≤ lam) (x0 : ℝ) (hx0 : 0 ≤ x0) :
    (∀ γ : ℝ, 0 ≤ γ →
      Tendsto (fun T => Istar lam mu θ x0 γ T / ENNReal.ofReal T) atTop
        (𝓝 (ENNReal.ofReal (C lam mu γ)))) ∧
    (∀ γ : ℝ, lam - mu ≤ γ →
      Tendsto (fun T => Iup lam mu θ x0 γ T / ENNReal.ofReal T) atTop
        (𝓝 (ENNReal.ofReal (C lam mu γ)))) ∧
    (∀ γ : ℝ, 0 ≤ γ → γ ≤ lam - mu →
      Tendsto (fun T => Idown lam mu θ x0 γ T / ENNReal.ofReal T) atTop
        (𝓝 (ENNReal.ofReal (C lam mu γ)))) := by sorry

end RenegingLD.MM1

