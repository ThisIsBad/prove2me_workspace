import Mathlib
import Definitions.Def_ObliviousAdaptive172_Parallel_WeakStableCertifying
set_option autoImplicit false

namespace ObliviousAdaptive172.Parallel

/-- Hidden per-copy state and cumulative *executed* primitive work. -/
structure CopyState (Q W : Type) where
  config : Configuration Q W
  time : ℕ
  done : Bool

variable {U W R Q : Type}

/-- Algorithm 2, line 8: abort *inside* an update as soon as the cumulative work
exceeds `T`. The extra unit implements the printed strict `> T` test. A return on
the last executed instruction is inspected before the timeout branch, as in lines 9–15.
No validity test or certificate search is granted to the wrapper. -/
def cappedAction (A : PrivateTapeExecution U W R Q) (T : ℕ) (r : R)
    (input : Option U) (s : CopyState Q W) : CopyState Q W × Option W × ℕ :=
  if s.done then (s, none, 0) else
    let entered := s.time + 1
    if entered > T then (⟨s.config, entered, true⟩, none, 1) else
      let z := runFor A r input (T + 1 - entered) s.config
      let time := entered + z.ticks
      let done := z.answer.isSome || !z.returned || decide (time > T)
      (⟨z.config, time, done⟩, z.answer, 1 + z.ticks)

structure Sweep (R Q W : Type) where
  copies : List (R × CopyState Q W)
  stored : Option W
  newlyDone : ℕ
  work : ℕ

/-- Fixed index order. Each visited copy incurs ten control operations (test, read,
write, counter/handle operations, and loop control), in addition to primitive work.
Only previously absent storage is filled. Timeouts count as done but supply no witness. -/
def sweepCopies (A : PrivateTapeExecution U W R Q) (T : ℕ) (input : Option U) :
    List (R × CopyState Q W) → Option W → Sweep R Q W
  | [], stored => ⟨[], stored, 0, 0⟩
  | (r, s) :: rest, stored =>
    let z := cappedAction A T r input s
    let first := stored.or z.2.1
    let tail := sweepCopies A T input rest first
    ⟨(r, z.1) :: tail.copies, tail.stored,
      (if !s.done && z.1.done then 1 else 0) + tail.newlyDone,
      10 + z.2.2 + tail.work⟩

structure WrapperState (R Q W : Type) where
  copies : List (R × CopyState Q W)
  stored : Option W
  doneCount : ℕ
  triggered : Bool
  work : ℕ

/-- No internal witness, timing, or completion count is published. -/
def WrapperState.answer (s : WrapperState R Q W) : Option W :=
  if s.triggered then s.stored else none

/-- Algorithm 2's entire atomic public update. Returning a frozen witness handle costs
one operation. Otherwise, ten final control operations cover threshold, flag, and output.
The completion count is maintained incrementally, rather than rescanning the copies. -/
def wrapperAction (A : PrivateTapeExecution U W R Q) (L T : ℕ) (input : Option U)
    (s : WrapperState R Q W) : WrapperState R Q W :=
  if s.triggered then {s with work := s.work + 1} else
    let z := sweepCopies A T input s.copies s.stored
    let count := s.doneCount + z.newlyDone
    ⟨z.copies, z.stored, count, decide (L ≤ 4 * count) && z.stored.isSome,
      s.work + z.work + 10⟩

/-- The operational compiler, including initialization as action zero. Allocation of
the `L` private-state handles costs `L+1`; primitive initialization is then executed
with the same interruption mechanism as updates. No source property is queried here. -/
def parallelWrapper (A : PrivateTapeExecution U W R Q) (L T : ℕ)
    (tapes : Fin L → R) (h : List U) : WrapperState R Q W :=
  let copies := List.ofFn (fun i : Fin L => (tapes i, (⟨⟨A.boot, fun _ => none⟩, 0, false⟩ : CopyState Q W)))
  let initial := wrapperAction A L T none ⟨copies, none, 0, false, L + 1⟩
  h.foldl (fun s u => wrapperAction A L T (some u) s) initial

/-- Source L=ceil(64 d ln n), with an explicit confidence instantiation `d=c+1`.
For n=0 or 1 this returns zero; the asymptotic theorem has a uniform threshold N≥2. -/
noncomputable def repetitions (c : ℝ) (n : ℕ) : ℕ :=
  ⌈64 * (c + 1) * Real.log (n : ℝ)⌉₊

end ObliviousAdaptive172.Parallel
