import Mathlib

open MeasureTheory Set

namespace FreePlayPremium.OptimalPolicies

/-- A scalar state driven by two real controls, with arbitrary admissible domains. -/
structure ScalarControlSystem where
  horizon : ℝ
  initial : ℝ
  states : Set ℝ
  controls : Set (ℝ × ℝ)
  drift : ℝ → (ℝ × ℝ) → ℝ

/-- A representative of a control and its state trajectory. -/
structure ControlPath where
  control : ℝ → ℝ × ℝ
  state : ℝ → ℝ

/-- Integral trajectories: integrable drift makes the state absolutely continuous.
Controls need only be measurable for completed Lebesgue measure on the horizon. -/
def ScalarControlSystem.Admissible (M : ScalarControlSystem) (q : ControlPath) : Prop :=
  AEMeasurable q.control (volume.restrict (Icc 0 M.horizon)) ∧
  (∀ t ∈ Icc 0 M.horizon, q.control t ∈ M.controls ∧ q.state t ∈ M.states) ∧
  IntegrableOn (fun t => M.drift (q.state t) (q.control t)) (Icc 0 M.horizon) ∧
  (∀ t ∈ Icc 0 M.horizon,
    q.state t = M.initial + ∫ s in Icc 0 t, M.drift (q.state s) (q.control s))

/-- Optimization identifies controls almost everywhere; states use their continuous representatives. -/
def ControlPath.Equivalent (T : ℝ) (q z : ControlPath) : Prop :=
  q.control =ᵐ[volume.restrict (Icc 0 T)] z.control ∧
  ∀ t ∈ Icc 0 T, q.state t = z.state t

end FreePlayPremium.OptimalPolicies
