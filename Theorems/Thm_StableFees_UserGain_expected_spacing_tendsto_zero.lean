import Mathlib
import Definitions.Def_StableFees_UserGain_Model
open MeasureTheory Filter

namespace StableFees.UserGain

theorem expected_spacing_tendsto_zero (K : ℕ) (hK : 2 ≤ K)
    (Vbar : ℝ) (g : ℝ → ℝ) (ε : ℝ) (hg : ValueDensity Vbar g ε) :
    (∀ m : ℕ, K ≤ m →
      Integrable (fun x : Fin m → ℝ => kthHighest x (K - 1) - kthHighest x K)
        (Measure.pi fun _ : Fin m => valueLaw Vbar g)) ∧
    Filter.Tendsto
      (fun m : ℕ => ∫ x : Fin m → ℝ, (kthHighest x (K - 1) - kthHighest x K)
        ∂(Measure.pi fun _ : Fin m => valueLaw Vbar g))
      Filter.atTop (nhds (0 : ℝ)) := by sorry

end StableFees.UserGain

