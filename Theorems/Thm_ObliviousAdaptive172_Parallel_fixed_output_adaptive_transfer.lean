import Mathlib
import Definitions.Def_ObliviousAdaptive172_Parallel_PrivateTapeExecution
set_option autoImplicit false

namespace ObliviousAdaptive172.Parallel

open MeasureTheory

/-- Claim 3.1, printed p.9 (PDF p.11). History-state generalization permits the
synthetic intermediate property of §3.3; costs/storage are actual machine executions.
The optional deadline includes initialization and covers the whole run if never hit. -/
theorem fixed_output_adaptive_transfer
    {U W R Q : Type}
    [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ]
    (M : HistoryModel U) (A : PrivateTapeExecution U W R Q)
    (P P' P'' : List U → Prop) (valid : List U → W → Prop)
    (n : ℕ) (c : ℝ) (T m : ℕ) (hn : 2 ≤ n) (hc : 0 < c)
    (hmono : M.Monotone P ∧ M.Monotone P' ∧ M.Monotone P'')
    (himp : ∀ h, M.Legal h → (P h → P' h) ∧ (P' h → P'' h))
    (hwitness : ∀ h, M.Legal h → (P'' h ↔ ∃ w, valid h w))
    (hfixed : FixedOutput M A)
    (hoblivious : ∀ h, M.Legal h → h.length ≤ m →
      WithProbability μ (1 - (n : ℝ) ^ (-c)) (fun r =>
        (machineRun A r h).work ≤ T ∧ NoEarly A r P' h ∧ StoredAtHit A r P' valid h)) :
    ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
      (π : OutputPolicy U W Ξ), AdmissiblePolicy M π →
      let H := fun z : R × Ξ =>
        (interact (fun h => (machineRun A z.1 h).observation) π z.2 m).history
      ExecutionEventsMeasurable H
        (fun z h => (machineRun A z.1 h).answer)
        (fun z h => (machineRun A z.1 h).work) P'
        (fun z h => ∃ w, (machineRun A z.1 h).Stored w ∧ valid h w) →
      WithProbability (μ.prod ν) (1 - (n : ℝ) ^ (-c)) (fun z =>
        let h := H z
        (machineRun A z.1 (h.take ((firstHit P' h).getD h.length))).work ≤ T ∧
        NoEarly A z.1 P' h ∧ StoredAtHit A z.1 P' valid h) := by sorry

end ObliviousAdaptive172.Parallel

