import Mathlib
import Definitions.Def_ObliviousAdaptive172_Parallel_parallelWrapper
set_option autoImplicit false

namespace ObliviousAdaptive172.Parallel

open MeasureTheory

/-- Full Theorem 1.1, printed pp.2–3 (PDF pp.4–5). The compiler is Algorithm 2.
Uniform constants precede every instance, primitive, horizon, and adversary. Only the
primitive's original runtime tail is assumed; `b` is never replaced by `c+2`.
There is one joint success event for all outputs and total *executed* work. -/
theorem parallel_repetition_adaptive_framework :
    ∀ (c b : ℝ), 0 < c → 0 < b →
    ∃ Ccopies Cwork : ℝ, 0 < Ccopies ∧ 0 < Cwork ∧
    ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n →
    ∀ (U W R Q : Type)
      [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ]
      (M : HistoryModel U) (exactProperty : List U → Prop) (valid : List U → W → Prop)
      (A : PrivateTapeExecution U W R Q) (T m : ℕ),
      WeakStableCertifying M exactProperty valid μ A n b T m →
      let L := repetitions c n
      (L : ℝ) ≤ Ccopies * Real.log (n : ℝ) ∧
      (∀ (tapes : Fin L → R) (h e : List U) (w : W),
        (parallelWrapper A L T tapes h).answer = some w →
        (parallelWrapper A L T tapes (h ++ e)).answer = some w) ∧
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
        (π : OutputPolicy U W Ξ), AdmissiblePolicy M π →
        let H := fun z : (Fin L → R) × Ξ =>
          (interact (fun h => some (parallelWrapper A L T z.1 h).answer) π z.2 m).history
        ExecutionEventsMeasurable H
          (fun z h => (parallelWrapper A L T z.1 h).answer)
          (fun z h => ((parallelWrapper A L T z.1 h).work : ℕ∞)) exactProperty
          (fun z h => ∃ w, (parallelWrapper A L T z.1 h).answer = some w ∧ valid h w) →
        WithProbability ((Measure.pi (fun _ : Fin L => μ)).prod ν)
          (1 - (n : ℝ) ^ (-c)) (fun z =>
            let h := H z
            ((parallelWrapper A L T z.1 h).work : ℝ) ≤ Cwork * T * Real.log (n : ℝ) ∧
            ∀ t ≤ h.length,
              let hist := h.take t
              let out := (parallelWrapper A L T z.1 hist).answer
              (¬ (∃ w, valid hist w) → out = none) ∧
              (exactProperty hist → ∃ w, out = some w ∧ valid hist w) ∧
              (∀ w, out = some w → valid hist w ∧ M.Stable valid hist w)) := by sorry

end ObliviousAdaptive172.Parallel

