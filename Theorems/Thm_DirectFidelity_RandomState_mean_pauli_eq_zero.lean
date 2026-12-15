import Mathlib
import Definitions.Def_DirectFidelity_RandomState_Setting

namespace DirectFidelity.RandomState

open MeasureTheory

theorem mean_pauli_eq_zero (n : ℕ) (k : DirectFidelity.State.P n) (hk : k ≠ (fun _ => 0)) :
    Integrable (fun ψ : Metric.sphere (0 : E n) 1 => pauliExp k (ψ : E n)) (unifSphere n) ∧
      ∫ ψ, pauliExp k (ψ : E n) ∂(unifSphere n) = 0 := by sorry
end DirectFidelity.RandomState

