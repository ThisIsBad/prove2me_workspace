import Mathlib
import Definitions.Def_ObliviousAdaptive172_Parallel_PrivateTapeExecution
set_option autoImplicit false

namespace ObliviousAdaptive172.Parallel

open MeasureTheory

/-- Definition 1.2, with the primitive's runtime confidence `b` independent of the
desired wrapper confidence. The completeness events are pointwise, not simultaneous.
There is no assertion about the wrapper or an adaptive execution in this contract. -/
def WeakStableCertifying {U W R Q : Type} [MeasurableSpace R]
    (M : HistoryModel U) (exactProperty : List U → Prop) (valid : List U → W → Prop)
    (μ : Measure R) (A : PrivateTapeExecution U W R Q) (n : ℕ) (b : ℝ)
    (T m : ℕ) : Prop :=
  M.Monotone exactProperty ∧
  M.Monotone (fun h => ∃ w, valid h w) ∧
  (∀ h, M.Legal h → exactProperty h → ∃ w, valid h w) ∧
  (∀ h, M.Legal h → h.length ≤ m →
    WithProbability μ (1 - (n : ℝ) ^ (-b)) (fun r => (machineRun A r h).work ≤ T)) ∧
  (∀ r h w, M.Legal h → h.length ≤ m → (machineRun A r h).answer = some w →
    valid h w ∧ M.Stable valid h w) ∧
  (∀ h, M.Legal h → h.length ≤ m → exactProperty h →
    WithProbability μ (1 / 2) (fun r =>
      ∃ w, (machineRun A r h).answer = some w ∧ valid h w))

end ObliviousAdaptive172.Parallel
