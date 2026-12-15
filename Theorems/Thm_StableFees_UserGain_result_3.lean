import Mathlib
import Definitions.Def_StableFees_UserGain_Model
open MeasureTheory

namespace StableFees.UserGain

theorem result_3 (K : ℕ) (hK : 2 ≤ K) (Vbar : ℝ) (g : ℝ → ℝ) (ε : ℝ)
    (hg : ValueDensity Vbar g ε) :
    (∀ m : ℕ, K ≤ m → ∃ v ∈ Set.Icc 0 Vbar, ∃ b ∈ Set.Icc 0 Vbar,
      ∃ x : Fin m → ℝ, (∀ j, x j ∈ Set.Icc 0 Vbar) ∧
        payoff K v v x < payoff K v b x) ∧
    (∀ η : ℝ, 0 < η → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → K ≤ m →
      ∀ v ∈ Set.Icc 0 Vbar,
        (∀ b ∈ Set.Icc 0 Vbar, Integrable (fun x : Fin m → ℝ => payoff K v b x)
          (Measure.pi fun _ : Fin m => valueLaw Vbar g)) ∧
        |expectedGain K Vbar (valueLaw Vbar g) m v| ≤ η) := by sorry

end StableFees.UserGain

