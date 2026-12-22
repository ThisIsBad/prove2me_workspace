import Mathlib
import Definitions.Def_HypergraphUnreliability_FPRAS_Machine
import Definitions.Def_IIDMultiItem_TwoPoint_Model
import Definitions.Def_IIDMultiItem_TwoPoint_Counts
import Definitions.Def_IIDMultiItem_TwoPoint_Flow
import Definitions.Def_IIDMultiItem_TwoPoint_CountFlow
import Definitions.Def_IIDMultiItem_TwoPoint_Auction
import Definitions.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.Def_IIDMultiItem_TwoPoint_Computation
import Definitions.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_ResourceFacts
import Definitions.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_TapeLemmas

section Compiler
set_option linter.all false
set_option maxHeartbeats 4000000

/-!
Time-only adaptation of the Apache-2.0 Complexitylib reverse TM2 compiler by Erik Demaine.
Source: https://github.com/cslib-community/cslib-frontier/tree/0ebd4671c2e7278a91f5671c11109bb254ae413c/Complexity/Computability/Machines/Turing/TM2/Reverse
This file uses the archived Prove2Me native model and packaging lemmas. It drops the space
transfer, proves the needed auxiliary storage bound directly from the zipper steps, and
uses a Mathlib natural-coefficient polynomial for the final clock.
License: https://www.apache.org/licenses/LICENSE-2.0
-/


namespace Turing.TM2

/-- Execute one source step, keeping the last configuration after halting. -/
def stepTotal {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Stmt Γ Λ σ) (cfg : Cfg Γ Λ σ) : Cfg Γ Λ σ :=
  cfg.l.elim cfg (fun l => stepAux (M l) cfg.var cfg.stk)

end Turing.TM2
/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/



/-!
# A bounded input zipper for the TM2 compiler

The left stack is reversed and the right stack includes the symbol under the head. A separate
flag distinguishes the left boundary from the first input symbol. An empty right stack with
the flag unset represents the right boundary, including the initial position on empty input.

## Main definitions

* `Turing.MultiTapeTM.ToTM2.Input`: the two stacks and the left-boundary flag.
* `Turing.MultiTapeTM.ToTM2.Input.Represents`: agreement with a native input and head position.

## Main results

* `Turing.MultiTapeTM.ToTM2.Input.represents_init`: initialization represents native position one.
* `Turing.MultiTapeTM.ToTM2.Input.Represents.read_eq_inputSymbol`: reads agree with native reads.
* `Turing.MultiTapeTM.ToTM2.Input.Represents.move`: moves agree, including boundary clamping.
-/


namespace Turing.MultiTapeTM.ToTM2

/-- A read-only input tape represented by two stacks and a left-boundary flag. -/
@[ext]
structure Input (Symbol : Type) where
  /-- Input symbols strictly to the left of the head, in reverse order. -/
  left : List Symbol
  /-- Input symbols from the head onward, in input order. -/
  right : List Symbol
  /-- Whether the head is at the blank before the input. -/
  atLeft : Bool
deriving Inhabited

namespace Input

variable {Symbol : Type}

/-- Start at native position one, also when the input is empty. -/
def init (input : List Symbol) : Input Symbol := ⟨[], input, false⟩

/-- Read the current input symbol, or a blank at either boundary. -/
def read (z : Input Symbol) : Option Symbol :=
  if z.atLeft then none else z.right.head?

/-- Move left, stopping at the blank before the input. -/
def moveLeft (z : Input Symbol) : Input Symbol :=
  if z.atLeft then z else
    match z.left with
    | [] => { z with atLeft := true }
    | a :: l => ⟨l, a :: z.right, false⟩

/-- Move right, stopping at the blank after the input. -/
def moveRight (z : Input Symbol) : Input Symbol :=
  if z.atLeft then { z with atLeft := false } else
    match z.right with
    | [] => z
    | a :: r => ⟨a :: z.left, r, false⟩

/-- Move the input head in the indicated direction. -/
def move (z : Input Symbol) : SignType → Input Symbol
  | .neg => z.moveLeft
  | .zero => z
  | .pos => z.moveRight

/-- The stacks reconstruct the input and locate the head at the native bounded position. -/
structure Represents (z : Input Symbol) (input : List Symbol)
    (pos : Fin (input.length + 2)) : Prop where
  /-- The two stacks hold exactly the original input. -/
  contents : z.left.reverse ++ z.right = input
  /-- No symbols precede the left boundary. -/
  left_nil : z.atLeft = true → z.left = []
  /-- Native positions count the left boundary as zero. -/
  pos_eq : pos.val = if z.atLeft then 0 else z.left.length + 1

/-- Initialization agrees with the native initial head position, including on empty input. -/
theorem represents_init (input : List Symbol) :
    (init input).Represents input ⟨1, by omega⟩ := by
  constructor <;> simp [init]

namespace Represents

variable {z : Input Symbol} {input : List Symbol} {pos : Fin (input.length + 2)}

/-- The stacks retain exactly the number of input symbols. -/
theorem length_eq (h : z.Represents input pos) :
    z.left.length + z.right.length = input.length := by
  simpa only [List.length_append, List.length_reverse] using congrArg List.length h.contents

/-- A zipper read agrees with indexing the original input at the native head position. -/
theorem read_eq_getElem? (h : z.Represents input pos) :
    z.read = if pos.val = 0 then none else input[pos.val - 1]? := by
  rcases z with ⟨l, r, b⟩
  cases b with
  | false =>
    have hp : pos.val = l.length + 1 := h.pos_eq
    have hi : input = l.reverse ++ r := h.contents.symm
    simp [read, hp, hi, List.getElem?_append_right, List.head?_eq_getElem?]
  | true => simp [read, h.pos_eq]

/-- A zipper read agrees with the input symbol of any represented native configuration. -/
theorem read_eq_inputSymbol {k : ℕ} {State : Type*} {cfg : Cfg k Symbol State input}
    (h : z.Represents input cfg.inputPos) : z.read = cfg.inputSymbol := by
  rw [h.read_eq_getElem?]
  unfold Cfg.inputSymbol
  have := cfg.inputPos.isLt
  split_ifs <;> grind

/-- Moving left preserves the representation, with clamping at the left boundary. -/
theorem moveLeft (h : z.Represents input pos) :
    z.moveLeft.Represents input (moveInputPos pos .neg) := by
  have hm := val_moveInputPos_eq pos .neg
  simp only [SignType.cast] at hm
  rcases z with ⟨l, r, b⟩
  cases b with
  | true =>
    refine ⟨h.contents, h.left_nil, ?_⟩
    have hp : pos.val = 0 := h.pos_eq
    change (moveInputPos pos .neg).val = 0
    omega
  | false =>
    cases l with
    | nil =>
      refine ⟨h.contents, ?_, ?_⟩
      · simp [Input.moveLeft]
      · have hp : pos.val = 1 := h.pos_eq
        change (moveInputPos pos .neg).val = 0
        omega
    | cons a l =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [Input.moveLeft, List.reverse_cons, List.append_assoc] using h.contents
      · simp [Input.moveLeft]
      · have hp : pos.val = (a :: l).length + 1 := h.pos_eq
        simp only [List.length_cons] at hp
        change (moveInputPos pos .neg).val = l.length + 1
        omega

/-- Moving right preserves the representation, with clamping at the right boundary. -/
theorem moveRight (h : z.Represents input pos) :
    z.moveRight.Represents input (moveInputPos pos .pos) := by
  have hm := val_moveInputPos_eq pos .pos
  simp only [SignType.cast] at hm
  have hlen := h.length_eq
  rcases z with ⟨l, r, b⟩
  change l.length + r.length = input.length at hlen
  cases b with
  | true =>
    have hl : l = [] := h.left_nil rfl
    subst l
    refine ⟨h.contents, ?_, ?_⟩
    · simp [Input.moveRight]
    · have hp : pos.val = 0 := h.pos_eq
      change (moveInputPos pos .pos).val = 1
      omega
  | false =>
    cases r with
    | nil =>
      refine ⟨h.contents, h.left_nil, ?_⟩
      have hp : pos.val = l.length + 1 := h.pos_eq
      simp only [List.length_nil, Nat.add_zero] at hlen
      change (moveInputPos pos .pos).val = l.length + 1
      omega
    | cons a r =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [Input.moveRight, List.reverse_cons, List.append_assoc] using h.contents
      · simp [Input.moveRight]
      · have hp : pos.val = l.length + 1 := h.pos_eq
        simp only [List.length_cons] at hlen
        change (moveInputPos pos .pos).val = l.length + 1 + 1
        omega

/-- Each zipper move simulates the corresponding native bounded head move. -/
theorem move (h : z.Represents input pos) (d : SignType) :
    (z.move d).Represents input (moveInputPos pos d) := by
  cases d with
  | neg => exact h.moveLeft
  | zero =>
    change z.Represents input (moveInputPos pos 0)
    rwa [moveInputPos_zero]
  | pos => exact h.moveRight

end Represents
end Input
end Turing.MultiTapeTM.ToTM2

/-
Copyright (c) 2026 Erik Demaine, Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Bolton Bailey, Samuel Schlesinger
-/



/-!
# Raw two-stack work tapes

A work tape is stored as its current cell and two lists, nearest cell first. Blanks are retained:
moving beyond the stored interval extends it by one blank cell. Thus storage records the interval
visited by the head, independently of the number of times the machine revisits cells.
The relative read and representation proofs adapt the `BiTape` API of Bolton Bailey and
Samuel Schlesinger to raw lists.

## Main definitions

* `Turing.MultiTapeTM.ToTM2.RawTape`: the current cell and the raw left and right stacks.
* `Turing.MultiTapeTM.ToTM2.RawTape.step`: native optional writing followed by head movement.
* `Turing.MultiTapeTM.ToTM2.RawTape.Represents`: correspondence with an integer-indexed native tape.

## Main results

* `Turing.MultiTapeTM.ToTM2.RawTape.Represents.step`: preservation of native tape semantics.
-/


namespace Turing.MultiTapeTM.ToTM2

/-- A work tape with raw stacks, ordered from the head outwards. Trailing blanks are retained. -/
@[ext] structure RawTape (Symbol : Type*) where
  /-- The cell under the head. -/
  head : Option Symbol
  /-- Cells strictly to the left, nearest first. -/
  left : List (Option Symbol)
  /-- Cells strictly to the right, nearest first. -/
  right : List (Option Symbol)
  deriving DecidableEq

namespace RawTape

variable {Symbol : Type*}

/-- A blank tape, initially storing just the cell at its head. -/
def init : RawTape Symbol := ⟨none, [], []⟩

instance : Inhabited (RawTape Symbol) := ⟨init⟩

/-- Perform an optional native write: `none` preserves the cell and `some none` erases it. -/
def write (t : RawTape Symbol) (w : Option (Option Symbol)) : RawTape Symbol :=
  { t with head := w.getD t.head }

@[simp] theorem write_none (t : RawTape Symbol) : t.write none = t := rfl

@[simp] theorem head_write (t : RawTape Symbol) (w : Option (Option Symbol)) :
    (t.write w).head = w.getD t.head := rfl

/-- Move left, extending the stored interval by a blank when the left stack is empty. -/
def moveLeft (t : RawTape Symbol) : RawTape Symbol :=
  ⟨t.left.headD none, t.left.tail, t.head :: t.right⟩

/-- Move right, extending the stored interval by a blank when the right stack is empty. -/
def moveRight (t : RawTape Symbol) : RawTape Symbol :=
  ⟨t.right.headD none, t.head :: t.left, t.right.tail⟩

/-- Apply a native work-tape action, writing before moving. -/
def step (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) : RawTape Symbol :=
  match a.2 with
  | .neg => (t.write a.1).moveLeft
  | .zero => t.write a.1
  | .pos => (t.write a.1).moveRight

/-- Read at an integer offset relative to the head; unstored cells are blank. -/
def read (t : RawTape Symbol) : ℤ → Option Symbol
  | .ofNat 0 => t.head
  | .ofNat (n + 1) => t.right.getD n none
  | .negSucc n => t.left.getD n none

/-- The raw tape agrees with a native tape whose head is at `pos`. -/
def Represents (t : RawTape Symbol) (native : ℤ → Option Symbol) (pos : ℤ) : Prop :=
  ∀ z, t.read z = native (pos + z)

@[simp] theorem read_zero (t : RawTape Symbol) : t.read 0 = t.head := by simp [read]

@[simp] theorem read_init (z : ℤ) : (init : RawTape Symbol).read z = none := by
  cases z with
  | ofNat n => cases n <;> simp [read, init]
  | negSucc n => simp [read, init]

theorem read_write (t : RawTape Symbol) (w : Option (Option Symbol)) (z : ℤ) :
    (t.write w).read z = if z = 0 then w.getD t.head else t.read z := by
  cases z with
  | ofNat n => cases n <;> simp [read, write, add_eq_zero_iff_eq_neg]
  | negSucc n => simp [read, write]

theorem read_moveLeft (t : RawTape Symbol) (z : ℤ) :
    t.moveLeft.read z = t.read (z - 1) := by
  rcases t with ⟨h, l, r⟩
  cases z with
  | ofNat n =>
    cases n with
    | zero => cases l <;> rfl
    | succ n =>
      have he : (Int.ofNat (n + 1) : ℤ) - 1 = Int.ofNat n := by
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [he]
      cases n <;> rfl
  | negSucc n =>
    have he : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [he]
    cases l <;> rfl

theorem read_moveRight (t : RawTape Symbol) (z : ℤ) :
    t.moveRight.read z = t.read (z + 1) := by
  rcases t with ⟨h, l, r⟩
  cases z with
  | ofNat n =>
    have he : (Int.ofNat n : ℤ) + 1 = Int.ofNat (n + 1) := by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [he]
    cases n <;> cases r <;> rfl
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      have he : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [he]
      rfl

theorem Represents.head {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) : t.head = native pos := by
  simpa using h 0

theorem Represents.init : (init : RawTape Symbol).Represents (fun _ => none) 0 := by
  intro z
  exact read_init z

theorem Represents.write {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) (w : Option (Option Symbol)) :
    (t.write w).Represents (match w with
      | none => native
      | some s => Function.update native pos s) pos := by
  intro z
  rw [read_write]
  cases w with
  | none =>
    by_cases hz : z = 0
    · subst z; simpa using h 0
    · simpa [hz] using h z
  | some s =>
    by_cases hz : z = 0
    · subst z; simp
    · simpa [hz, show pos + z ≠ pos by omega] using h z

theorem Represents.moveLeft {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) : t.moveLeft.Represents native (pos - 1) := by
  intro z
  rw [read_moveLeft, h]
  congr 1
  omega

theorem Represents.moveRight {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) : t.moveRight.Represents native (pos + 1) := by
  intro z
  rw [read_moveRight, h]
  congr 1
  omega

/-- Raw execution preserves a native optional-write-and-move action, including erasing cells. -/
theorem Represents.step {t : RawTape Symbol} {native : ℤ → Option Symbol} {pos : ℤ}
    (h : t.Represents native pos) (a : Option (Option Symbol) × SignType) :
    (t.step a).Represents (match a.1 with
      | none => native
      | some s => Function.update native pos s) (pos + a.2) := by
  rcases a with ⟨w, d⟩
  cases w <;> cases d
  · simpa only [RawTape.step, SignType.cast, add_zero] using h.write none
  · simpa only [RawTape.step, SignType.cast, sub_eq_add_neg] using (h.write none).moveLeft
  · simpa only [RawTape.step, SignType.cast] using (h.write none).moveRight
  · simpa only [RawTape.step, SignType.cast, add_zero] using h.write (some _)
  · simpa only [RawTape.step, SignType.cast, sub_eq_add_neg] using (h.write (some _)).moveLeft
  · simpa only [RawTape.step, SignType.cast] using (h.write (some _)).moveRight

@[simp] theorem left_write (t : RawTape Symbol) (w : Option (Option Symbol)) :
    (t.write w).left = t.left := rfl

@[simp] theorem right_write (t : RawTape Symbol) (w : Option (Option Symbol)) :
    (t.write w).right = t.right := rfl

@[simp] theorem length_left_moveLeft (t : RawTape Symbol) :
    t.moveLeft.left.length = t.left.length - 1 := by simp [moveLeft]

@[simp] theorem length_right_moveLeft (t : RawTape Symbol) :
    t.moveLeft.right.length = t.right.length + 1 := rfl

@[simp] theorem length_left_moveRight (t : RawTape Symbol) :
    t.moveRight.left.length = t.left.length + 1 := rfl

@[simp] theorem length_right_moveRight (t : RawTape Symbol) :
    t.moveRight.right.length = t.right.length - 1 := by simp [moveRight]

/-- The exact left-stack length after an action. -/
theorem length_left_step (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) :
    (t.step a).left.length = match a.2 with
      | .neg => t.left.length - 1
      | .zero => t.left.length
      | .pos => t.left.length + 1 := by
  rcases a with ⟨w, d⟩
  cases d <;> simp only [step, length_left_moveLeft, length_left_moveRight, left_write]

/-- The exact right-stack length after an action. -/
theorem length_right_step (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) :
    (t.step a).right.length = match a.2 with
      | .neg => t.right.length + 1
      | .zero => t.right.length
      | .pos => t.right.length - 1 := by
  rcases a with ⟨w, d⟩
  cases d <;> simp only [step, length_right_moveLeft, length_right_moveRight, right_write]

/-- The number of stored cells, including the current cell and stored blanks. -/
def span (t : RawTape Symbol) : ℕ := t.left.length + t.right.length + 1

@[simp] theorem span_init : (init : RawTape Symbol).span = 1 := rfl

@[simp] theorem span_write (t : RawTape Symbol) (w : Option (Option Symbol)) :
    (t.write w).span = t.span := rfl

/-- Storage grows only when the head moves beyond the previously stored interval. -/
theorem span_step (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) :
    (t.step a).span = t.span +
      if (a.2 = .neg ∧ t.left = []) ∨ (a.2 = .pos ∧ t.right = []) then 1 else 0 := by
  rcases a with ⟨w, d⟩
  cases d <;> cases hl : t.left <;> cases hr : t.right <;>
    simp [span, length_left_step, length_right_step, hl, hr,
      Nat.add_comm, Nat.add_left_comm]

theorem span_step_le (t : RawTape Symbol) (a : Option (Option Symbol) × SignType) :
    (t.step a).span ≤ t.span + 1 := by
  rw [span_step]
  split_ifs <;> omega

end RawTape

end Turing.MultiTapeTM.ToTM2

/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/



/-!
# A finite stack program for deterministic multi-tape machines

The input uses a pair of binary stacks and a flag for the left boundary. Each two-sided work
tape uses two stacks over `Option Bool`, with its current cell in finite control. Output is
accumulated in reverse order. A separate cleanup phase empties all auxiliary stacks before
reversing the output and resetting the control to Mathlib's canonical `haltList` convention.

## Main definitions

* `Turing.TM2.selectList`, `Turing.TM2.select`: finite case analysis in a TM2 statement.
* `Turing.MultiTapeTM.ToTM2.machine`: the finite-alphabet stack machine.
* `Turing.MultiTapeTM.ToTM2.program`: its running, cleanup and output-reversal phases.

## References

* [C. Papadimitriou, *Computational Complexity*, Chapter 2][Papadimitriou94]
-/


namespace Turing.TM2

open Stmt

variable {K : Type} {Γ : K → Type} {Λ State : Type}

/-- Finite case analysis compiles an arbitrary table on finite control to a fixed statement. -/
def selectList [DecidableEq State] (values : List State)
    (table : State → Stmt Γ Λ State) : Stmt Γ Λ State :=
  values.foldr (fun value rest => TM2.Stmt.branch (fun state => decide (state = value)) (table value) rest)
    halt

theorem stepAux_selectList [DecidableEq State] [DecidableEq K]
    (values : List State) (table : State → Stmt Γ Λ State)
    (state : State) (store : ∀ s, List (Γ s)) (h : state ∈ values) :
    stepAux (selectList values table) state store = stepAux (table state) state store := by
  induction values with
  | nil => simp at h
  | cons value values ih =>
    simp only [selectList, List.foldr_cons, stepAux]
    by_cases heq : state = value
    · subst value
      simp
    · simp only [heq, decide_false, Bool.cond_false]
      exact ih (List.mem_of_ne_of_mem heq h)

open scoped Classical in
/-- A table on a finite type uses only finitely many branches. -/
noncomputable def select [Fintype State] (table : State → Stmt Γ Λ State) : Stmt Γ Λ State :=
  selectList (Finset.univ.toList) table

theorem stepAux_select [Fintype State] [DecidableEq K]
    (table : State → Stmt Γ Λ State)
    (state : State) (store : ∀ s, List (Γ s)) :
    stepAux (select table) state store = stepAux (table state) state store := by
  classical
  exact stepAux_selectList _ _ _ _ (by simp)

end Turing.TM2

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

/-- The four binary stacks and the two stacks for every work tape. -/
inductive Stack (k : ℕ) where
  | input | before | output | reversed
  | work (tape : Fin k) (right : Bool)
  deriving DecidableEq, Fintype

/-- Work stacks store blank cells explicitly; the input and output alphabets are binary. -/
abbrev Alphabet : Stack k → Type
  | .work _ _ => Option Bool
  | _ => Bool

instance (s : Stack k) : Fintype (Alphabet s) := by
  cases s <;> unfold Alphabet <;> infer_instance

/-- The three phases have no unbounded counters in their control. -/
inductive Label where
  | run | clean | reverse
  deriving DecidableEq

instance : Fintype Label := ⟨{.run, .clean, .reverse}, by intro l; cases l <;> simp⟩

/-- All unbounded data live on stacks. `symbol` and `busy` are scratch registers. -/
@[ext] structure Control (k : ℕ) (State : Type) where
  /-- The source state, or `none` when its final action has executed. -/
  state : Option State
  /-- Whether the bounded input head is at the blank before the word. -/
  atLeft : Bool
  /-- The current cell on each work tape. -/
  head : Fin k → Option Bool
  /-- A scratch register for input movement and output reversal. -/
  symbol : Option Bool
  /-- Whether the current cleanup round found a nonempty auxiliary stack. -/
  busy : Bool
  deriving Fintype

/-- Initial finite control, also restored before halting. -/
def initialControl (q : State) : Control k State :=
  ⟨some q, false, fun _ => none, none, false⟩

/-- A statement over the compiler's stack alphabets, phases and finite control. -/
abbrev Statement (k : ℕ) (State : Type) :=
  TM2.Stmt (Alphabet (k := k)) Label (Control k State)

open TM2.Stmt

/-- Write the current work cell, retaining the old value when no write is requested. -/
def writeWork (i : Fin k) (write : Option (Option Bool)) (next : Statement k State) :
    Statement k State :=
  load (fun v => { v with head := Function.update v.head i (write.getD (v.head i)) }) next

/-- Moving a work head transfers its old current cell to the opposite stack. -/
def moveWork (i : Fin k) (direction : SignType) (next : Statement k State) :
    Statement k State :=
  match direction with
  | .zero => next
  | .neg => push (.work i true) (fun v => v.head i)
      (pop (.work i false) (fun v a => { v with head := Function.update v.head i (a.getD none) })
        next)
  | .pos => push (.work i false) (fun v => v.head i)
      (pop (.work i true) (fun v a => { v with head := Function.update v.head i (a.getD none) })
        next)

/-- A fixed native work-tape action is a bounded straight-line stack statement. -/
def workAction (i : Fin k) (action : Option (Option Bool) × SignType)
    (next : Statement k State) : Statement k State :=
  writeWork i action.1 (moveWork i action.2 next)

/-- Move the bounded read-only input head. Empty stacks detect the two boundaries. -/
def moveInput (direction : SignType) (next : Statement k State) : Statement k State :=
  match direction with
  | .zero => next
  | .neg => TM2.Stmt.branch (fun v => v.atLeft) next
      (pop .before (fun v a => { v with symbol := a })
        (TM2.Stmt.branch (fun v => v.symbol.isSome)
          (push .input (fun v => v.symbol.getD false) next)
          (load (fun v => { v with atLeft := true }) next)))
  | .pos => TM2.Stmt.branch (fun v => v.atLeft) (load (fun v => { v with atLeft := false }) next)
      (pop .input (fun v a => { v with symbol := a })
        (TM2.Stmt.branch (fun v => v.symbol.isSome)
          (push .before (fun v => v.symbol.getD false) next) next))

/-- A source step updates every work tape, the input head, output and control. -/
def action (a : Turing.Action k Bool State) : Statement k State :=
  (List.finRange k).foldr (fun i next => workAction i (a.workTapes i) next)
    (moveInput a.inputTape
      (a.output.elim id (fun b => push .reversed (fun _ => b))
        (load (fun v => { v with state := a.state, symbol := none, busy := false })
          (goto (fun _ => .run)))))

/-- Stacks discarded before output reversal. -/
def auxiliaries (k : ℕ) : List (Stack k) :=
  [.input, .before] ++ (List.finRange k).flatMap (fun i => [.work i false, .work i true])

/-- Discard one cell from each auxiliary stack and remember whether any was nonempty. -/
def discard (s : Stack k) (next : Statement k State) : Statement k State :=
  pop s (fun v a => { v with busy := v.busy || a.isSome }) next

/-- A cleanup round either reduces auxiliary storage or advances to output reversal. -/
def clean : Statement k State :=
  load (fun v => { v with busy := false })
    ((auxiliaries k).foldr discard
      (TM2.Stmt.branch (fun v => v.busy) (goto (fun _ => .clean)) (goto (fun _ => .reverse))))

/-- The fixed program has finite control and a finite alphabet on every stack. -/
def program [Fintype State] (q₀ : State)
    (transition : State → Option Bool → (Fin k → Option Bool) → Turing.Action k Bool State) :
    Label → Statement k State
  | .run => peek .input (fun v a => { v with symbol := a })
      (TM2.select fun v => match v.state with
        | none => goto (fun _ => .clean)
        | some q => action (transition q (if v.atLeft then none else v.symbol) v.head))
  | .clean => clean
  | .reverse => pop .reversed (fun v a => { v with symbol := a })
      (TM2.Stmt.branch (fun v => v.symbol.isSome)
        (push .output (fun v => v.symbol.getD false) (goto (fun _ => .reverse)))
        (load (fun _ => initialControl q₀) halt))

/-- The actual Mathlib `FinTM2` produced by the reverse compiler. -/
abbrev machine [Fintype State] (q₀ : State)
    (transition : State → Option Bool → (Fin k → Option Bool) → Turing.Action k Bool State) :
    FinTM2 where
  K := Stack k
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .run
  σ := Control k State
  initialState := initialControl q₀
  m := program q₀ transition

end

end Turing.MultiTapeTM.ToTM2

/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/



/-!
# Raw configurations for the multi-tape to TM2 compiler

## Main definitions

* `Turing.MultiTapeTM.ToTM2.Data`: finite stacks representing a binary native configuration.
* `Turing.MultiTapeTM.ToTM2.Data.step`: apply one native action to the raw configuration.
* `Turing.MultiTapeTM.ToTM2.Data.run`: execute a native machine with raw stacks.
* `Turing.MultiTapeTM.ToTM2.Data.Represents`: agreement with a native configuration.

## Main results

* `Turing.MultiTapeTM.ToTM2.Data.represents_run`: raw execution agrees with native execution.
* `Turing.MultiTapeTM.ToTM2.Data.input_length_run`: input storage is exactly the input length.
* `Turing.MultiTapeTM.ToTM2.Data.output_prefix_run`: chronological output grows by extension.
-/


namespace Turing.MultiTapeTM.ToTM2

/-- A native binary configuration stored as finite stacks, with chronological output. -/
@[ext]
structure Data (k : ℕ) (State : Type) where
  /-- The current state, or `none` after halting. -/
  state : Option State
  /-- The bounded read-only input zipper. -/
  input : Input Bool
  /-- The work tapes, retaining all visited cells. -/
  work : Fin k → RawTape Bool
  /-- Symbols emitted so far, in chronological order. -/
  output : List Bool

namespace Data

variable {k : ℕ} {State : Type}

/-- Initialize the input zipper and blank work tapes. -/
def init (q₀ : State) (input : List Bool) : Data k State :=
  ⟨some q₀, Input.init input, fun _ => RawTape.init, []⟩

/-- Apply an action, including the output and movement of its final halting step. -/
def step (d : Data k State) (a : Action k Bool State) : Data k State where
  state := a.state
  input := d.input.move a.inputTape
  work i := (d.work i).step (a.workTapes i)
  output := d.output ++ a.output.toList

/-- Select and apply the native transition, staying put once halted. -/
noncomputable def totalStep (tm : MultiTapeTM k Bool State) (d : Data k State) : Data k State :=
  match d.state with
  | none => d
  | some q => d.step (tm.tr q d.input.read (fun i => (d.work i).head))

/-- Execute a fixed number of total steps from an arbitrary raw configuration. -/
noncomputable def runFrom (tm : MultiTapeTM k Bool State) (d : Data k State) (t : ℕ) :
    Data k State :=
  (totalStep tm)^[t] d

/-- Execute a fixed number of total steps from the initial raw configuration. -/
noncomputable def run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    Data k State :=
  runFrom tm (init tm.q₀ input) t

/-- Raw fields agree with the corresponding native state, heads, tapes and output. -/
structure Represents (d : Data k State) {sourceInput : List Bool}
    (cfg : Cfg k Bool State sourceInput) : Prop where
  /-- The control states agree. -/
  state : d.state = cfg.state
  /-- The input zipper represents the native bounded head. -/
  input : d.input.Represents sourceInput cfg.inputPos
  /-- Each work tape represents its native integer-indexed tape and head. -/
  work : ∀ i, (d.work i).Represents (cfg.workTapes i) (cfg.workTapePos i)
  /-- Output is chronological in both representations. -/
  output : d.output = cfg.output

@[simp]
theorem runFrom_zero (tm : MultiTapeTM k Bool State) (d : Data k State) :
    runFrom tm d 0 = d := by rfl

/-- The next raw configuration is one total step from the preceding configuration. -/
theorem runFrom_succ (tm : MultiTapeTM k Bool State) (d : Data k State) (t : ℕ) :
    runFrom tm d (t + 1) = totalStep tm (runFrom tm d t) := by
  exact Function.iterate_succ_apply' _ _ _

@[simp]
theorem run_zero (tm : MultiTapeTM k Bool State) (input : List Bool) :
    run tm input 0 = init tm.q₀ input := by rfl

/-- The next raw configuration on an input is obtained by one total step. -/
theorem run_succ (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    run tm input (t + 1) = totalStep tm (run tm input t) := by
  exact runFrom_succ _ _ _

/-- Halted raw configurations are fixed by the total step. -/
theorem totalStep_of_halt (tm : MultiTapeTM k Bool State) {d : Data k State}
    (h : d.state = none) : totalStep tm d = d := by
  rw [totalStep, h]

/-- A live raw configuration applies the transition selected from its current reads. -/
theorem totalStep_of_state (tm : MultiTapeTM k Bool State) {d : Data k State} {q : State}
    (h : d.state = some q) :
    totalStep tm d = d.step (tm.tr q d.input.read (fun i => (d.work i).head)) := by
  rw [totalStep, h]

namespace Represents

variable {d : Data k State} {sourceInput : List Bool} {cfg : Cfg k Bool State sourceInput}

/-- Initialization represents the native initial configuration. -/
theorem init (q₀ : State) (input : List Bool) :
    (Data.init (k := k) q₀ input).Represents (Cfg.init q₀ input) :=
  ⟨rfl, Input.represents_init input, fun _ => RawTape.Represents.init, rfl⟩

/-- Applying the same action preserves every field of the representation. -/
theorem step (h : d.Represents cfg) (a : Action k Bool State) :
    (d.step a).Represents (a.apply cfg) :=
  ⟨rfl, h.input.move a.inputTape, fun i => (h.work i).step (a.workTapes i),
    congrArg (· ++ a.output.toList) h.output⟩

/-- Raw and native configurations select the same action and take corresponding total steps. -/
theorem totalStep (h : d.Represents cfg) (tm : MultiTapeTM k Bool State) :
    (Data.totalStep tm d).Represents (tm.step cfg) := by
  cases hs : d.state with
  | none =>
    rw [Data.totalStep_of_halt tm hs, tm.step_of_halt (h.state.symm.trans hs)]
    exact h
  | some q =>
    rw [Data.totalStep_of_state tm hs, tm.step_of_state (h.state.symm.trans hs)]
    have hi : d.input.read = cfg.inputSymbol := h.input.read_eq_inputSymbol
    have hw : (fun i => (d.work i).head) = cfg.workTapeSymbols :=
      funext fun i => (h.work i).head
    rw [hi, hw]
    exact h.step _

/-- Any number of raw total steps represents the same number of native total steps. -/
theorem runFrom (h : d.Represents cfg) (tm : MultiTapeTM k Bool State) (t : ℕ) :
    (Data.runFrom tm d t).Represents (tm.runFrom cfg t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Data.runFrom_succ, MultiTapeTM.runFrom, Function.iterate_succ_apply',
      ← MultiTapeTM.runFrom]
    exact ih.totalStep tm

end Represents

/-- Raw execution from initialization agrees with the native execution, even after halting. -/
theorem represents_run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    (run tm input t).Represents (tm.runFrom (tm.initCfg input) t) :=
  (Represents.init tm.q₀ input).runFrom tm t

/-- At every time, the raw input stacks retain exactly the original input length. -/
theorem input_length_run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    (run tm input t).input.left.length + (run tm input t).input.right.length = input.length :=
  (represents_run tm input t).input.length_eq

/-- The raw output is exactly the native chronological output. -/
theorem output_run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    (run tm input t).output = (tm.runFrom (tm.initCfg input) t).output :=
  (represents_run tm input t).output

/-- The raw control state agrees with the native state at every time. -/
theorem state_run (tm : MultiTapeTM k Bool State) (input : List Bool) (t : ℕ) :
    (run tm input t).state = (tm.runFrom (tm.initCfg input) t).state :=
  (represents_run tm input t).state

/-- Each action only appends to the output. -/
theorem output_prefix_step (d : Data k State) (a : Action k Bool State) :
    d.output <+: (d.step a).output :=
  ⟨a.output.toList, rfl⟩

/-- Total steps only append to the output, including a step which halts. -/
theorem output_prefix_totalStep (tm : MultiTapeTM k Bool State) (d : Data k State) :
    d.output <+: (totalStep tm d).output := by
  cases hs : d.state with
  | none => rw [totalStep_of_halt tm hs]
  | some q => rw [totalStep_of_state tm hs]; exact output_prefix_step _ _

/-- Earlier raw outputs are prefixes of all later raw outputs. -/
theorem output_prefix_run (tm : MultiTapeTM k Bool State) (input : List Bool)
    {t u : ℕ} (h : t ≤ u) : (run tm input t).output <+: (run tm input u).output := by
  induction u, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ u _ ih =>
    rw [run_succ]
    exact ih.trans (output_prefix_totalStep tm _)

/-- The amount of output never decreases. -/
theorem output_length_run_mono (tm : MultiTapeTM k Bool State) (input : List Bool) :
    Monotone (fun t => (run tm input t).output.length) :=
  fun _ _ h => (output_prefix_run tm input h).length_le

/-- Raw execution stays at its final configuration after halting. -/
theorem run_eq_of_halt (tm : MultiTapeTM k Bool State) (input : List Bool) {t u : ℕ}
    (hle : t ≤ u) (hhalt : (run tm input t).state = none) :
    run tm input u = run tm input t := by
  induction u, hle using Nat.le_induction with
  | base => rfl
  | succ u _ ih => rw [run_succ, ih, totalStep_of_halt tm hhalt]

/-- Every intermediate output is bounded by the output of a terminating run. -/
theorem output_length_run_le_of_halt (tm : MultiTapeTM k Bool State) (input : List Bool)
    {t : ℕ} (hhalt : (run tm input t).state = none) (u : ℕ) :
    (run tm input u).output.length ≤ (run tm input t).output.length := by
  rcases le_total u t with h | h
  · exact output_length_run_mono tm input h
  · rw [run_eq_of_halt tm input h hhalt]

/-- Every raw output is a prefix of the complete output of a terminating native computation. -/
theorem output_prefix_run_of_computes {tm : MultiTapeTM k Bool State}
    {input output : List Bool} (h : tm.Computes input output) (t : ℕ) :
    (run tm input t).output <+: output := by
  obtain ⟨u, hhalt, hout⟩ := h
  have hraw : (run tm input u).output = output := (output_run tm input u).trans hout
  rcases le_total t u with h | h
  · exact hraw ▸ output_prefix_run tm input h
  · rw [run_eq_of_halt tm input h ((state_run tm input u).trans hhalt), hraw]

/-- A terminating native output bounds every intermediate raw output, without a time term. -/
theorem output_length_run_le_of_computes {tm : MultiTapeTM k Bool State}
    {input output : List Bool} (h : tm.Computes input output) (t : ℕ) :
    (run tm input t).output.length ≤ output.length :=
  (output_prefix_run_of_computes h t).length_le

end Data
end Turing.MultiTapeTM.ToTM2

/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/



/-!
# Stack representation for the reverse TM2 compiler

Each native transition compiles to one fixed Mathlib stack-machine statement. The finite control
holds the current work cells; raw stacks retain blank cells and preserve the two-sided geometry.

## Main definitions

* `Turing.MultiTapeTM.ToTM2.encode`: represent a raw configuration at a source-step boundary.
-/


namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

/-- Finite control corresponding to raw simulation data, with arbitrary scratch registers. -/
def control (d : Data k State) (symbol : Option Bool := none) (busy : Bool := false) :
    Control k State := ⟨d.state, d.input.atLeft, fun i => (d.work i).head, symbol, busy⟩

/-- The stack representation keeps output in reverse order until cleanup. -/
def store (d : Data k State) : (s : Stack k) → List (Alphabet s)
  | .input => d.input.right
  | .before => d.input.left
  | .output => []
  | .reversed => d.output.reverse
  | .work i false => (d.work i).left
  | .work i true => (d.work i).right

/-- The TM2 configuration at a source-step boundary. -/
def encode (d : Data k State) : TM2.Cfg (Alphabet (k := k)) Label (Control k State) :=
  ⟨some .run, control d, store d⟩

end

end Turing.MultiTapeTM.ToTM2

/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/



/-!
# Compiled input movement and output emission

## Main definitions

* `Turing.MultiTapeTM.ToTM2.inputSymbol`: the scratch symbol after compiled input movement.

## Main results

* `Turing.MultiTapeTM.ToTM2.stepAux_moveInput`: compiled movement agrees with the raw input
  zipper, without a validity assumption.
* `Turing.MultiTapeTM.ToTM2.stepAux_finish`: emit an optional bit and restore boundary control.
-/


namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

/-- Input movement retains scratch at the left boundary and otherwise remembers the popped bit. -/
def inputSymbol (d : Data k State) (direction : SignType) (scratch : Option Bool) : Option Bool :=
  if d.input.atLeft then scratch else
    match direction with
    | .zero => scratch
    | .neg => d.input.left.head?
    | .pos => d.input.right.head?

/-- The compiled input movement agrees with the zipper on every raw configuration. -/
theorem stepAux_moveInput (d : Data k State) (direction : SignType)
    (next : Statement k State) (scratch : Option Bool) (busy : Bool) :
    TM2.stepAux (moveInput direction next) (control d scratch busy) (store d) =
      TM2.stepAux next
        (control { d with input := d.input.move direction } (inputSymbol d direction scratch) busy)
        (store { d with input := d.input.move direction }) := by
  classical
  rcases d with ⟨state, ⟨left, right, atLeft⟩, work, output⟩
  cases direction <;> cases atLeft
  all_goals try rfl
  all_goals cases left <;> cases right
  all_goals
    simp only [moveInput, TM2.stepAux, control, store, inputSymbol, Input.move, Input.moveLeft,
      Input.moveRight]
  all_goals simp only [Alphabet, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
    Option.isSome_none, Option.isSome_some, Bool.cond_true, Bool.cond_false,
    Option.getD_some, Bool.false_eq_true, ↓reduceIte]
  all_goals
    congr 1
    funext s
    cases s with
    | work i side => cases side <;> simp [Function.update, store]
    | output => simp only [Function.update, store]; rfl
    | _ => simp [Function.update, store]

/-- Emitting an optional bit and loading the next source state restores a step boundary. -/
theorem stepAux_finish (d : Data k State) (state : Option State) (output : Option Bool)
    (scratch : Option Bool) (busy : Bool) :
    TM2.stepAux
      (output.elim id (fun b => TM2.Stmt.push .reversed (fun _ => b))
        (TM2.Stmt.load (fun v => { v with state := state, symbol := none, busy := false })
          (TM2.Stmt.goto (fun _ => .run))))
      (control d scratch busy) (store d) =
      encode { d with state := state, output := d.output ++ output.toList } := by
  classical
  cases output with
  | none =>
    simp only [Option.elim, encode, Option.toList_none, List.append_nil]
    congr 1
  | some b =>
    simp only [Option.elim, TM2.stepAux, encode, Option.toList_some]
    congr 1
    funext s
    cases s with
    | work i side => cases side <;> simp [Function.update, store]
    | output => simp only [Function.update, store]; rfl
    | _ => simp [Function.update, store]

end

end Turing.MultiTapeTM.ToTM2

/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/



/-!
# Execution correspondence for the reverse TM2 compiler

Each native transition compiles to one fixed Mathlib stack-machine statement. The finite control
holds the current work cells; raw stacks retain blank cells and preserve the two-sided geometry.

## Main results

* `Turing.MultiTapeTM.ToTM2.stepAux_action`: a compiled action realizes the raw tape update.
-/


namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

private theorem control_write (d : Data k State) (i : Fin k) (w : Option (Option Bool))
    (symbol : Option Bool) (busy : Bool) :
    { control d symbol busy with
      head := (Function.update (control d symbol busy).head i
        (w.getD ((control d symbol busy).head i))) }
      = control { d with work := Function.update d.work i ((d.work i).write w) } symbol busy := by
  apply Control.ext <;> try rfl
  funext j
  by_cases h : j = i <;> simp [Function.update, control, RawTape.write, h]

private theorem store_write (d : Data k State) (i : Fin k) (w : Option (Option Bool)) :
    store { d with work := Function.update d.work i ((d.work i).write w) } = store d := by
  funext s
  cases s with
  | work j side =>
    by_cases h : j = i <;> cases side <;> simp [store, RawTape.write, h]
  | _ => rfl

private theorem stepAux_writeWork (d : Data k State) (i : Fin k) (w : Option (Option Bool))
    (next : Statement k State) (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (writeWork i w next) (control d symbol busy) (store d) =
      TM2.stepAux next
        (control { d with work := Function.update d.work i ((d.work i).write w) } symbol busy)
        (store { d with work := Function.update d.work i ((d.work i).write w) }) := by
  simp only [writeWork, TM2.stepAux, control_write, store_write]

private theorem control_moveLeft (d : Data k State) (i : Fin k)
    (symbol : Option Bool) (busy : Bool) :
    { control d symbol busy with head := (Function.update (control d symbol busy).head i
      (((store d (.work i false)).head?).getD none)) } =
      control { d with work := Function.update d.work i (d.work i).moveLeft } symbol busy := by
  apply Control.ext <;> try rfl
  funext j
  by_cases h : j = i
  · subst j
    simp only [control, store, RawTape.moveLeft, List.headD_eq_head?_getD, Function.update_self]
  · simp only [control, store, RawTape.moveLeft, List.headD_eq_head?_getD, Function.update_of_ne h]

private theorem store_moveLeft (d : Data k State) (i : Fin k) :
    Function.update
      (Function.update (store d) (.work i true) ((d.work i).head :: (d.work i).right))
      (.work i false) (d.work i).left.tail =
      store { d with work := Function.update d.work i (d.work i).moveLeft } := by
  funext s
  cases s with
  | work j side =>
    by_cases h : j = i
    · subst j; cases side <;> simp [Function.update, store, RawTape.moveLeft]
    · cases side <;> simp [Function.update, store, h]
  | _ => rfl

private theorem control_moveRight (d : Data k State) (i : Fin k)
    (symbol : Option Bool) (busy : Bool) :
    { control d symbol busy with head := (Function.update (control d symbol busy).head i
      (((store d (.work i true)).head?).getD none)) } =
      control { d with work := Function.update d.work i (d.work i).moveRight } symbol busy := by
  apply Control.ext <;> try rfl
  funext j
  by_cases h : j = i
  · subst j
    simp only [control, store, RawTape.moveRight, List.headD_eq_head?_getD, Function.update_self]
  · simp only [control, store, RawTape.moveRight, List.headD_eq_head?_getD, Function.update_of_ne h]

private theorem store_moveRight (d : Data k State) (i : Fin k) :
    Function.update
      (Function.update (store d) (.work i false) ((d.work i).head :: (d.work i).left))
      (.work i true) (d.work i).right.tail =
      store { d with work := Function.update d.work i (d.work i).moveRight } := by
  funext s
  cases s with
  | work j side =>
    by_cases h : j = i
    · subst j; cases side <;> simp [Function.update, store, RawTape.moveRight]
    · cases side <;> simp [Function.update, store, h]
  | _ => rfl

private theorem stepAux_moveWork (d : Data k State) (i : Fin k) (direction : SignType)
    (next : Statement k State) (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (moveWork i direction next) (control d symbol busy) (store d) =
      TM2.stepAux next
        (control { d with work := Function.update d.work i ((d.work i).step (none, direction)) }
          symbol busy)
        (store
          { d with work := Function.update d.work i ((d.work i).step (none, direction)) }) := by
  cases direction with
  | zero => simp [moveWork, RawTape.step, RawTape.write, Function.update_eq_self]
  | neg =>
    simp only [moveWork, TM2.stepAux]
    rw [Function.update_of_ne (by simp : Stack.work i false ≠ Stack.work i true)]
    change TM2.stepAux next
      { control d symbol busy with head := (Function.update (control d symbol busy).head i
        (((store d (.work i false)).head?).getD none)) }
      (Function.update
        (Function.update (store d) (.work i true) ((d.work i).head :: (d.work i).right))
        (.work i false) (d.work i).left.tail) = _
    rw [control_moveLeft, store_moveLeft]
    rfl
  | pos =>
    simp only [moveWork, TM2.stepAux]
    rw [Function.update_of_ne (by simp : Stack.work i true ≠ Stack.work i false)]
    change TM2.stepAux next
      { control d symbol busy with head := (Function.update (control d symbol busy).head i
        (((store d (.work i true)).head?).getD none)) }
      (Function.update
        (Function.update (store d) (.work i false) ((d.work i).head :: (d.work i).left))
        (.work i true) (d.work i).right.tail) = _
    rw [control_moveRight, store_moveRight]
    rfl

private theorem stepAux_workAction (d : Data k State) (i : Fin k)
    (a : Option (Option Bool) × SignType) (next : Statement k State)
    (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (workAction i a next) (control d symbol busy) (store d) =
      TM2.stepAux next
        (control { d with work := Function.update d.work i ((d.work i).step a) } symbol busy)
        (store { d with work := Function.update d.work i ((d.work i).step a) }) := by
  rw [workAction, stepAux_writeWork, stepAux_moveWork]
  cases a with | mk w direction =>
    cases direction <;> simp [RawTape.step, RawTape.write, Function.update_idem]

private def applyWorks (d : Data k State)
    (a : Fin k → Option (Option Bool) × SignType) (indices : List (Fin k)) : Data k State :=
  indices.foldl (fun d i => { d with work := Function.update d.work i ((d.work i).step (a i)) }) d

private theorem stepAux_workActions (indices : List (Fin k))
    (a : Fin k → Option (Option Bool) × SignType) (d : Data k State)
    (next : Statement k State) (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (indices.foldr (fun i next => workAction i (a i) next) next)
      (control d symbol busy) (store d) =
      TM2.stepAux next (control (applyWorks d a indices) symbol busy)
        (store (applyWorks d a indices)) := by
  induction indices generalizing d with
  | nil => rfl
  | cons i indices ih =>
    rw [List.foldr_cons, stepAux_workAction, ih]
    rfl

private theorem applyWorks_eq (indices : List (Fin k)) (h : indices.Nodup)
    (a : Fin k → Option (Option Bool) × SignType) (d : Data k State) :
    applyWorks d a indices =
      { d with work := fun i => if i ∈ indices then (d.work i).step (a i) else d.work i } := by
  induction indices generalizing d with
  | nil => simp [applyWorks]
  | cons i indices ih =>
    rw [List.nodup_cons] at h
    change applyWorks { d with work := Function.update d.work i ((d.work i).step (a i)) }
      a indices = _
    rw [ih h.2]
    apply Data.ext <;> try rfl
    funext j
    by_cases hj : j = i
    · subst j
      simp [h.1]
    · by_cases hmem : j ∈ indices <;> simp [hj, hmem]

/-- Each work tape is updated once, in a fixed straight-line statement. -/
private theorem stepAux_allWork (a : Fin k → Option (Option Bool) × SignType) (d : Data k State)
    (next : Statement k State) (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux ((List.finRange k).foldr (fun i next => workAction i (a i) next) next)
      (control d symbol busy) (store d) =
      TM2.stepAux next (control { d with work := fun i => (d.work i).step (a i) } symbol busy)
        (store { d with work := fun i => (d.work i).step (a i) }) := by
  rw [stepAux_workActions, applyWorks_eq _ (List.nodup_finRange k)]
  simp only [List.mem_finRange, ↓reduceIte]

/-- One complete compiled action realizes the native update on finite tape data. -/
theorem stepAux_action (d : Data k State) (a : Turing.Action k Bool State)
    (symbol : Option Bool) (busy : Bool) :
    TM2.stepAux (action a) (control d symbol busy) (store d) = encode (d.step a) := by
  rw [action, stepAux_allWork, stepAux_moveInput, stepAux_finish]
  rfl

/-- One live source transition is exactly one Mathlib stack-machine transition. -/
theorem step_encode [Fintype State] (tm : MultiTapeTM k Bool State) (d : Data k State)
    {q : State} (hq : d.state = some q) :
    TM2.step (program tm.q₀ tm.tr) (encode d) = some (encode (Data.totalStep tm d)) := by
  simp only [encode, TM2.step, program, TM2.stepAux]
  rw [TM2.stepAux_select]
  change some (TM2.stepAux
    (match d.state with
    | none => TM2.Stmt.goto (fun _ => .clean)
    | some q => action (tm.tr q (if d.input.atLeft then none else d.input.right.head?)
        (fun i => (d.work i).head)))
    (control d d.input.right.head? false) (store d)) = _
  rw [hq, stepAux_action, Data.totalStep_of_state tm hq]
  rfl

/-- A halted source starts cleanup on the following target step. -/
theorem step_encode_halt [Fintype State] (tm : MultiTapeTM k Bool State) (d : Data k State)
    (hq : d.state = none) :
    TM2.step (program tm.q₀ tm.tr) (encode d) =
      some ⟨some .clean, control d d.input.right.head? false, store d⟩ := by
  simp only [encode, TM2.step, program, TM2.stepAux]
  rw [TM2.stepAux_select]
  simp only [control, hq, TM2.stepAux, store]

/-- Native initialization already has the stack layout required by the compiler. -/
theorem encode_init [Fintype State] (tm : MultiTapeTM k Bool State) (input : List Bool) :
    encode (Data.init tm.q₀ input) = initList (machine tm.q₀ tm.tr) input := by
  apply congrArg (fun s =>
    (⟨some .run, initialControl tm.q₀, s⟩ : TM2.Cfg (Alphabet (k := k)) Label (Control k State)))
  funext s
  cases s with
  | work i b => cases b <;> rfl
  | _ => rfl

end

end Turing.MultiTapeTM.ToTM2

/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/



/-!
# Whole-run correspondence before cleanup

The compiler executes exactly one source transition per TM2 transition until the first halting
source configuration. Its next transition enters cleanup. These statements include the final
source action, which may write, move heads and emit a bit while halting.

## Main results

* `Turing.MultiTapeTM.ToTM2.iterate_encode`: correspondence of every source execution prefix.
* `Turing.MultiTapeTM.ToTM2.prefixEvals`: the same correspondence with Mathlib's partial clock.
-/


namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type} [Fintype State]

private theorem stepTotal_encode (tm : MultiTapeTM k Bool State) (d : Data k State)
    {q : State} (hq : d.state = some q) :
    TM2.stepTotal (program tm.q₀ tm.tr) (encode d) = encode (Data.totalStep tm d) :=
  Option.some.inj (step_encode tm d hq)

theorem stepTotal_encode_halt (tm : MultiTapeTM k Bool State) (d : Data k State)
    (hq : d.state = none) :
    TM2.stepTotal (program tm.q₀ tm.tr) (encode d) =
      ⟨some .clean, control d d.input.right.head? false, store d⟩ :=
  Option.some.inj (step_encode_halt tm d hq)

/-- Every source prefix through the first halted configuration is reproduced exactly. -/
theorem iterate_encode (tm : MultiTapeTM k Bool State) (input : List Bool) {t : ℕ}
    (ht : tm.HaltsAt (tm.initCfg input) t) {i : ℕ} (hi : i ≤ t) :
    (TM2.stepTotal (program tm.q₀ tm.tr))^[i] (initList (machine tm.q₀ tm.tr) input) =
      encode (Data.run tm input i) := by
  induction i with
  | zero =>
    rw [Data.run_zero]
    exact (encode_init tm input).symm
  | succ i ih =>
    have hstep :
        (TM2.stepTotal (program tm.q₀ tm.tr))^[i + 1] (initList (machine tm.q₀ tm.tr) input) =
          TM2.stepTotal (program tm.q₀ tm.tr)
            ((TM2.stepTotal (program tm.q₀ tm.tr))^[i] (initList (machine tm.q₀ tm.tr) input)) :=
      Function.iterate_succ_apply' _ i _
    rw [hstep, ih (by omega)]
    have hn : (Data.run tm input i).state ≠ none := by
      rw [Data.state_run]
      exact ht.not_halted (by omega)
    cases hq : (Data.run tm input i).state with
    | none => exact False.elim (hn hq)
    | some q => rw [stepTotal_encode tm _ hq, Data.run_succ]

/-- The partial clock retains a successor throughout each source execution prefix. -/
private theorem partial_iterate_encode (tm : MultiTapeTM k Bool State) (input : List Bool)
    {t : ℕ} (ht : tm.HaltsAt (tm.initCfg input) t) {i : ℕ} (hi : i ≤ t) :
    (fun c => c.bind (machine tm.q₀ tm.tr).step)^[i]
      (some (initList (machine tm.q₀ tm.tr) input)) = some (encode (Data.run tm input i)) := by
  induction i with
  | zero =>
    rw [Data.run_zero]
    exact congrArg some (encode_init tm input).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hn : (Data.run tm input i).state ≠ none := by
      rw [Data.state_run]
      exact ht.not_halted (by omega)
    cases hq : (Data.run tm input i).state with
    | none => exact False.elim (hn hq)
    | some q =>
      change TM2.step (program tm.q₀ tm.tr) (encode (Data.run tm input i)) = _
      rw [step_encode tm _ hq, Data.run_succ]

/-- Mathlib's partial execution reaches each source prefix in exactly that many transitions. -/
def prefixEvals (tm : MultiTapeTM k Bool State) (input : List Bool) {t : ℕ}
    (ht : tm.HaltsAt (tm.initCfg input) t) {i : ℕ} (hi : i ≤ t) :
    StateTransition.EvalsToInTime (machine tm.q₀ tm.tr).step
      (initList (machine tm.q₀ tm.tr) input) (some (encode (Data.run tm input i))) i :=
  ⟨⟨i, partial_iterate_encode tm input ht hi⟩, le_rfl⟩

end

end Turing.MultiTapeTM.ToTM2

/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/



/-!
# Canonical cleanup for the multi-tape to TM2 compiler

Cleanup discards the input and work stacks, reverses the accumulated output onto the output
stack, and resets finite control. Existing output is retained as a suffix.

## Main definitions

* `StateTransition.EvalsToInTime.cons`, `.mono`: prepend one transition or enlarge the
  clock of a bounded partial execution.
* `Turing.MultiTapeTM.ToTM2.auxiliaryLength`: storage discarded by cleanup.
* `Turing.MultiTapeTM.ToTM2.totalStackLength`: storage on all stacks, including input and output.

## Main results

* `Turing.MultiTapeTM.ToTM2.cleanupEvals`: canonical halting with an explicit linear clock.

## References

* [C. Papadimitriou, *Computational Complexity*, Chapter 2][Papadimitriou94]
-/


namespace StateTransition.EvalsToInTime

/-- Prepend one transition to a bounded execution. -/
def cons {α : Type} {f : α → Option α} {a b c : α} {n : ℕ}
    (hs : f a = some b) (h : EvalsToInTime f b (some c) n) :
    EvalsToInTime f a (some c) (n + 1) where
  steps := h.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[h.steps] (f a) = some c
    rw [hs]
    exact h.evals_in_steps
  steps_le_m := Nat.add_le_add_right h.steps_le_m 1

/-- Increase the clock of a bounded execution. -/
def mono {α : Type} {f : α → Option α} {a c : α} {m n : ℕ}
    (h : EvalsToInTime f a (some c) m) (hmn : m ≤ n) :
    EvalsToInTime f a (some c) n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩

end StateTransition.EvalsToInTime

namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

/-- Exactly the stacks other than the two output stacks are discarded. -/
@[simp] theorem mem_auxiliaries (s : Stack k) :
    s ∈ auxiliaries k ↔ s ≠ .output ∧ s ≠ .reversed := by
  cases s with
  | work i b => cases b <;> simp [auxiliaries]
  | _ => simp [auxiliaries]

/-- Each auxiliary is popped exactly once in a cleanup round. -/
theorem auxiliaries_nodup (k : ℕ) : (auxiliaries k).Nodup := by
  have hp : List.Pairwise (Function.onFun List.Disjoint
      (fun i : Fin k => [Stack.work i false, Stack.work i true])) (List.finRange k) := by
    apply (List.nodup_finRange k).imp
    intro i j hij
    simp [Function.onFun, List.disjoint_left, hij]
  simpa [auxiliaries, List.nodup_append, List.nodup_flatMap, List.disjoint_left] using hp

/-- Pop each named stack once; the list is assumed duplicate-free when used operationally. -/
private def poppedStore (ss : List (Stack k)) (store : ∀ s : Stack k, List (Alphabet s)) :
    ∀ s : Stack k, List (Alphabet s) :=
  fun s => if s ∈ ss then (store s).tail else store s

private theorem poppedStore_cons (s : Stack k) (ss : List (Stack k))
    (store : ∀ s : Stack k, List (Alphabet s)) (h : s ∉ ss) :
    poppedStore ss (Function.update store s (store s).tail) = poppedStore (s :: ss) store := by
  funext t
  by_cases ht : t = s
  · subst t
    simp [poppedStore, h]
  · simp [poppedStore, ht]

private theorem any_update (s : Stack k) (ss : List (Stack k))
    (store : ∀ s : Stack k, List (Alphabet s)) (h : s ∉ ss) :
    ss.any (fun t => ((Function.update store s (store s).tail) t).head?.isSome) =
      ss.any (fun t => (store t).head?.isSome) := by
  induction ss with
  | nil => rfl
  | cons t ss ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.any_cons, Function.update_of_ne (Ne.symm h.1), ih h.2]

/-- The straight-line discard statement records whether a stack was nonempty before popping. -/
private theorem stepAux_discard (ss : List (Stack k)) (hss : ss.Nodup)
    (next : Statement k State) (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s)) :
    TM2.stepAux (ss.foldr discard next) v store =
      TM2.stepAux next
        { v with busy := v.busy || ss.any (fun s => (store s).head?.isSome) }
        (poppedStore ss store) := by
  induction ss generalizing v store with
  | nil =>
    have hs : poppedStore [] store = store := by funext s; simp [poppedStore]
    simp only [List.foldr_nil, List.any_nil, Bool.or_false, hs]
  | cons s ss ih =>
    rw [List.nodup_cons] at hss
    simp only [List.foldr_cons, discard, TM2.stepAux]
    rw [ih hss.2, poppedStore_cons s ss store hss.1, any_update s ss store hss.1]
    simp [Bool.or_assoc]

/-- Total auxiliary storage before a cleanup round. -/
def auxiliaryLength (store : ∀ s : Stack k, List (Alphabet s)) : ℕ :=
  ∑ s : Stack k, if s ∈ auxiliaries k then (store s).length else 0

/-- Total stack storage, counting both output stacks and all auxiliary stacks. -/
def totalStackLength (cfg : TM2.Cfg (Alphabet (k := k)) Label (Control k State)) : ℕ :=
  ∑ s : Stack k, (cfg.stk s).length

/-- Every stack contributes exactly once to the storage accounting. -/
theorem totalStackLength_eq (cfg : TM2.Cfg (Alphabet (k := k)) Label (Control k State)) :
    totalStackLength cfg = auxiliaryLength cfg.stk +
      (cfg.stk .reversed).length + (cfg.stk .output).length := by
  classical
  calc
    _ = ∑ s : Stack k, ((if s ∈ auxiliaries k then (cfg.stk s).length else 0) +
        (if s = .reversed then (cfg.stk s).length else 0) +
        (if s = .output then (cfg.stk s).length else 0)) := by
      apply Finset.sum_congr rfl
      intro s hs
      cases s <;> simp
    _ = _ := by simp [auxiliaryLength, Finset.sum_add_distrib]

/-- Whether a cleanup round encounters a nonempty auxiliary stack. -/
private def auxiliaryBusy (store : ∀ s : Stack k, List (Alphabet s)) : Bool :=
  (auxiliaries k).any (fun s => (store s).head?.isSome)

/-- A round pops all auxiliaries, preserving both output stacks. -/
private theorem stepAux_clean (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s)) :
    TM2.stepAux clean v store =
      ⟨some (if auxiliaryBusy store then .clean else .reverse),
        { v with busy := auxiliaryBusy store }, poppedStore (auxiliaries k) store⟩ := by
  simp only [clean, TM2.stepAux]
  rw [stepAux_discard _ (auxiliaries_nodup k)]
  simp only [Bool.false_or, TM2.stepAux]
  simp only [auxiliaryBusy]
  by_cases hb : (auxiliaries k).any (fun s => (store s).head?.isSome) = true
  · simp only [hb, Bool.cond_true, ↓reduceIte]
  · have hf := Bool.eq_false_iff.mpr hb
    simp only [hf, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]

/-- No auxiliary is busy precisely when all of them are empty. -/
private theorem auxiliaryBusy_eq_false_iff (store : ∀ s : Stack k, List (Alphabet s)) :
    auxiliaryBusy store = false ↔ ∀ s ∈ auxiliaries k, store s = [] := by
  simp [auxiliaryBusy, List.any_eq_false]

/-- Zero auxiliary storage is equivalent to emptiness of every auxiliary stack. -/
theorem auxiliaryLength_eq_zero_iff (store : ∀ s : Stack k, List (Alphabet s)) :
    auxiliaryLength store = 0 ↔ ∀ s ∈ auxiliaries k, store s = [] := by
  simp [auxiliaryLength, Finset.sum_eq_zero_iff]

/-- Popping auxiliary stacks cannot increase their total length. -/
private theorem auxiliaryLength_popped_le (store : ∀ s : Stack k, List (Alphabet s)) :
    auxiliaryLength (poppedStore (auxiliaries k) store) ≤ auxiliaryLength store := by
  apply Finset.sum_le_sum
  intro s hs
  by_cases h : s ∈ auxiliaries k
  · simp only [poppedStore, h, ↓reduceIte, List.length_tail]
    exact Nat.sub_le _ _
  · simp [h]

/-- A busy round strictly decreases auxiliary storage. -/
private theorem auxiliaryLength_popped_lt (store : ∀ s : Stack k, List (Alphabet s))
    (hb : auxiliaryBusy store = true) :
    auxiliaryLength (poppedStore (auxiliaries k) store) < auxiliaryLength store := by
  have hex : ∃ s, s ∈ auxiliaries k ∧ store s ≠ [] := by
    by_contra! h
    have := (auxiliaryBusy_eq_false_iff store).2 h
    simp [hb] at this
  obtain ⟨s, hs, hne⟩ := hex
  apply Finset.sum_lt_sum
  · intro t ht
    by_cases h : t ∈ auxiliaries k
    · simp only [poppedStore, h, ↓reduceIte, List.length_tail]
      exact Nat.sub_le _ _
    · simp [h]
  · refine ⟨s, Finset.mem_univ s, ?_⟩
    simp only [poppedStore, hs, ↓reduceIte, List.length_tail]
    have : 0 < (store s).length := List.length_pos_iff.mpr hne
    omega

/-- A quiet round leaves every stack unchanged. -/
private theorem poppedStore_eq_of_not_busy (store : ∀ s : Stack k, List (Alphabet s))
    (hb : auxiliaryBusy store = false) : poppedStore (auxiliaries k) store = store := by
  funext s
  by_cases h : s ∈ auxiliaries k
  · simp [poppedStore, h, (auxiliaryBusy_eq_false_iff store).mp hb s h]
  · simp [poppedStore, h]

variable [Fintype State] (q₀ : State)
    (transition : State → Option Bool → (Fin k → Option Bool) → Turing.Action k Bool State)

/-- Reversal transfers one symbol, or resets finite control and halts on the empty stack. -/
private theorem stepAux_reverse (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s)) :
    TM2.stepAux (program q₀ transition .reverse) v store =
      match store .reversed with
      | [] => ⟨none, initialControl q₀, Function.update store .reversed []⟩
      | b :: bs => ⟨some .reverse, { v with symbol := some b },
          Function.update (Function.update store .reversed bs) .output (b :: store .output)⟩ := by
  cases h : store .reversed with
  | nil => simp [program, TM2.stepAux, h, Option.isSome, Option.getD]
  | cons b bs =>
    simp only [program, TM2.stepAux, h, List.head?_cons, List.tail_cons,
      Option.isSome, Bool.cond_true]
    rfl

/-- When the auxiliaries are empty, the last reversal step has the canonical halting shape. -/
private theorem stepAux_reverse_nil (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s))
    (ha : ∀ s ∈ auxiliaries k, store s = []) (hr : store .reversed = []) :
    TM2.stepAux (program q₀ transition .reverse) v store =
      haltList (machine q₀ transition) (store .output) := by
  rw [stepAux_reverse, hr]
  change TM2.Cfg.mk none (initialControl q₀) _ = TM2.Cfg.mk none (initialControl q₀) _
  congr 1
  funext s
  cases s with
  | input => simp [machine, ha .input (by simp)]
  | before => simp [machine, ha .before (by simp)]
  | output => rfl
  | reversed => simp [machine]
  | work i b => simp [machine, ha (.work i b) (by simp)]

/-- Reversal preserves already populated output, which becomes a suffix of the final word. -/
private def reverseEvals (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s))
    (ha : ∀ s ∈ auxiliaries k, store s = []) :
    StateTransition.EvalsToInTime (TM2.step (program q₀ transition))
      ⟨some .reverse, v, store⟩
      (some (haltList (machine q₀ transition)
        (List.append (α := Bool) (store .reversed).reverse (store .output))))
      ((store .reversed).length + 1) := by
  cases hr : store .reversed with
  | nil =>
    have hs : (TM2.step (program q₀ transition)) ⟨some .reverse, v, store⟩ =
        some (haltList (machine q₀ transition) (store .output)) := by
      change some (TM2.stepAux (program q₀ transition .reverse) v store) = _
      exact congrArg some (stepAux_reverse_nil q₀ transition v store ha hr)
    change StateTransition.EvalsToInTime _ _
      (some (haltList (machine q₀ transition) (store .output))) 1
    exact .cons hs (.refl _ _)
  | cons b bs =>
    let store' := Function.update (Function.update store .reversed bs) .output (b :: store .output)
    have ha' : ∀ s ∈ auxiliaries k, store' s = [] := by
      intro s hs
      have hne := (mem_auxiliaries s).mp hs
      simpa only [store', Function.update_of_ne hne.1, Function.update_of_ne hne.2] using ha s hs
    have hs : (TM2.step (program q₀ transition)) ⟨some .reverse, v, store⟩ =
        some ⟨some .reverse, { v with symbol := some b }, store'⟩ := by
      change some (TM2.stepAux (program q₀ transition .reverse) v store) = _
      rw [stepAux_reverse, hr]
    have hrec := reverseEvals { v with symbol := some b } store' ha'
    have hrev : store' .reversed = bs := by simp [store']
    have hout : store' .output = b :: store .output := by
      dsimp only [store']
      exact Function.update_self _ _ _
    rw [hrev, hout] at hrec
    rw [List.reverse_cons]
    have hw : List.append (α := Bool) (bs.reverse ++ [b]) (store .output) =
        List.append (α := Bool) bs.reverse (b :: store .output) :=
      List.append_assoc (α := Bool) bs.reverse [b] (store .output)
    rw [hw]
    change StateTransition.EvalsToInTime _ _ _ (bs.length + 1 + 1)
    exact .cons hs hrec
termination_by (store .reversed).length
decreasing_by simp_wf; rw [hr]; exact Nat.lt_succ_self _

/-- Cleanup reaches the canonical halting configuration within a linear number of TM2 steps. -/
private def cleanEvals (v : Control k State) (store : ∀ s : Stack k, List (Alphabet s)) :
    StateTransition.EvalsToInTime (TM2.step (program q₀ transition))
      ⟨some .clean, v, store⟩
      (some (haltList (machine q₀ transition)
        (List.append (α := Bool) (store .reversed).reverse (store .output))))
      (auxiliaryLength store + (store .reversed).length + 2) := by
  cases hb : auxiliaryBusy store with
  | false =>
    have ha := (auxiliaryBusy_eq_false_iff store).mp hb
    have hs : (TM2.step (program q₀ transition)) ⟨some .clean, v, store⟩ =
        some ⟨some .reverse, { v with busy := false }, store⟩ := by
      change some (TM2.stepAux clean v store) = _
      rw [stepAux_clean, hb, poppedStore_eq_of_not_busy store hb]
      rfl
    exact (StateTransition.EvalsToInTime.cons hs (reverseEvals q₀ transition _ store ha)).mono
      (by omega)
  | true =>
    let store' := poppedStore (auxiliaries k) store
    have hrev : store' .reversed = store .reversed := by simp [store', poppedStore]
    have hout : store' .output = store .output := by simp [store', poppedStore]
    have hs : (TM2.step (program q₀ transition)) ⟨some .clean, v, store⟩ =
        some ⟨some .clean, { v with busy := true }, store'⟩ := by
      change some (TM2.stepAux clean v store) = _
      rw [stepAux_clean, hb]
      rfl
    have hrec := cleanEvals { v with busy := true } store'
    rw [hrev, hout] at hrec
    have hlt := auxiliaryLength_popped_lt store hb
    exact (StateTransition.EvalsToInTime.cons hs hrec).mono (by dsimp only [store'] at *; omega)
termination_by auxiliaryLength store
decreasing_by exact auxiliaryLength_popped_lt store hb

/-- Configuration form of `cleanEvals`, allowing arbitrary finite control and stack contents. -/
def cleanupEvals (cfg : (machine q₀ transition).Cfg) (hl : cfg.l = some .clean) :
    StateTransition.EvalsToInTime (machine q₀ transition).step cfg
      (some (haltList (machine q₀ transition)
        (List.append (α := Bool) (cfg.stk .reversed).reverse (cfg.stk .output))))
      (auxiliaryLength cfg.stk + (cfg.stk .reversed).length + 2) := by
  cases cfg with | mk l v store =>
    cases hl
    exact cleanEvals q₀ transition v store

end
end Turing.MultiTapeTM.ToTM2

/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/



/-!
# Resource bounds for the reverse TM2 compiler

Input storage and the output buffer count toward the target clock. Each source step adds at most
one symbol to the work storage of each simulated tape.

## Main results

* `Turing.MultiTapeTM.ToTM2.outputsInTime`: output correspondence with a linear simulation clock.
-/


namespace Turing.MultiTapeTM.ToTM2

noncomputable section

variable {k : ℕ} {State : Type}

private def stackEquiv (k : ℕ) : Stack k ≃ ((Bool ⊕ Bool) ⊕ Fin k × Bool) where
  toFun
    | .input => .inl (.inl false)
    | .before => .inl (.inl true)
    | .output => .inl (.inr false)
    | .reversed => .inl (.inr true)
    | .work i b => .inr (i, b)
  invFun
    | .inl (.inl false) => .input
    | .inl (.inl true) => .before
    | .inl (.inr false) => .output
    | .inl (.inr true) => .reversed
    | .inr (i, b) => .work i b
  left_inv s := by cases s with | work i b => cases b <;> rfl | _ => rfl
  right_inv s := by
    rcases s with ((b | b) | ⟨i, b⟩) <;> cases b <;> rfl

private theorem sum_stack (f : Stack k → ℕ) :
    ∑ s, f s = f .input + f .before + f .output + f .reversed +
      ∑ i, (f (.work i false) + f (.work i true)) := by
  rw [← (stackEquiv k).symm.sum_comp f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, stackEquiv,
    Equiv.symm_mk, Equiv.coe_fn_mk]
  simp [add_comm, add_assoc]

/-- Stack storage at a source-step boundary, including the input and output. -/
private theorem totalStackLength_encode (d : Data k State) :
    totalStackLength (encode d) = d.input.left.length + d.input.right.length +
      (∑ i, ((d.work i).left.length + (d.work i).right.length)) + d.output.length := by
  rw [totalStackLength, sum_stack]
  simp only [encode, store, List.length_nil, List.length_reverse]
  omega

/-- Auxiliary storage excludes the accumulated output. -/
private theorem auxiliaryLength_store (d : Data k State) :
    auxiliaryLength (store d) = d.input.left.length + d.input.right.length +
      ∑ i, ((d.work i).left.length + (d.work i).right.length) := by
  have h := totalStackLength_encode d
  rw [totalStackLength_eq] at h
  simp only [encode, store, List.length_reverse, List.length_nil, Nat.add_zero] at h
  omega

private theorem auxiliaryLength_run_time_le (tm : MultiTapeTM k Bool State)
    (input : List Bool) (t : ℕ) :
    auxiliaryLength (store (Data.run tm input t)) ≤ input.length + k * (t + 1) := by
  rw [auxiliaryLength_store, Data.input_length_run]
  have hlocal (i : Fin k) : ((Data.run tm input t).work i).left.length +
      ((Data.run tm input t).work i).right.length ≤ t := by
    induction t with
    | zero => simp [Data.run_zero, Data.init, RawTape.init]
    | succ t ih =>
      rw [Data.run_succ]
      let q := Data.run tm input t
      change ((Data.totalStep tm q).work i).left.length +
        ((Data.totalStep tm q).work i).right.length ≤ t + 1
      cases hs : q.state with
      | none =>
        rw [Data.totalStep_of_halt tm hs]
        exact ih.trans (Nat.le_succ t)
      | some st =>
        rw [Data.totalStep_of_state tm hs]
        let a := tm.tr st q.input.read (fun i => (q.work i).head)
        have h := RawTape.span_step_le (q.work i) (a.workTapes i)
        change ((q.work i).step (a.workTapes i)).left.length +
          ((q.work i).step (a.workTapes i)).right.length ≤ t+1
        dsimp only [RawTape.span] at h
        change (q.work i).left.length + (q.work i).right.length ≤ t at ih
        omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_left k (Nat.le_succ t))) _

/-- Once the source has halted, its raw output is the complete computed output. -/
private theorem output_run_of_halt (tm : MultiTapeTM k Bool State) {input output : List Bool}
    (hc : tm.Computes input output) {t : ℕ} (ht : (Data.run tm input t).state = none) :
    (Data.run tm input t).output = output := by
  obtain ⟨u, hu, hout⟩ := hc
  have hou : (Data.run tm input u).output = output := (Data.output_run tm input u).trans hout
  rcases le_total t u with htu | hut
  · rwa [Data.run_eq_of_halt tm input htu ht] at hou
  · rw [Data.run_eq_of_halt tm input hut ((Data.state_run tm input u).trans hu), hou]

/-- A native computation is simulated with a linear clock, including clearing every auxiliary
stack, reversing its output and restoring Mathlib's canonical halting control. -/
def outputsInTime [Fintype State] (tm : MultiTapeTM k Bool State)
    {input output : List Bool} {t : ℕ} (hc : tm.Computes input output)
    (ht : tm.RunsInTime input t) :
    TM2OutputsInTime (machine tm.q₀ tm.tr) input (some output)
      (input.length + (k + 1) * (t + 1) + output.length + 3) := by
  classical
  let hex := exists_haltsAt (runsInTime_iff_halted.mp ht)
  let u := hex.choose
  have hu := hex.choose_spec
  let d := Data.run tm input u
  have hd : d.state = none := (Data.state_run tm input u).trans hu.2.halted
  have ho : d.output = output := output_run_of_halt tm hc hd
  let cfg : (machine tm.q₀ tm.tr).Cfg :=
    ⟨some .clean, control d d.input.right.head? false, store d⟩
  have hstep : (machine tm.q₀ tm.tr).step (encode d) = some cfg := step_encode_halt tm d hd
  have hclean := cleanupEvals tm.q₀ tm.tr cfg rfl
  have htail := StateTransition.EvalsToInTime.cons hstep hclean
  change StateTransition.EvalsToInTime (machine tm.q₀ tm.tr).step (encode d)
    (some (haltList (machine tm.q₀ tm.tr) (d.output.reverse.reverse ++ [])))
    (auxiliaryLength (store d) + d.output.reverse.length + 2 + 1) at htail
  have htail' : StateTransition.EvalsToInTime (machine tm.q₀ tm.tr).step (encode d)
      (some (haltList (machine tm.q₀ tm.tr) output))
      (auxiliaryLength (store d) + d.output.length + 3) := by
    simpa only [cfg, store, List.reverse_reverse, List.append_nil, List.length_reverse,
      Nat.add_assoc, Nat.reduceAdd, ho] using htail
  have hresult := StateTransition.EvalsToInTime.trans (machine tm.q₀ tm.tr).step
    u (auxiliaryLength (store d) + d.output.length + 3) _ _ _
    (prefixEvals tm input hu.2 le_rfl) htail'
  refine hresult.mono ?_
  have ha := auxiliaryLength_run_time_le tm input u
  have hm : k * (u + 1) ≤ k * (t + 1) := Nat.mul_le_mul_left k (by omega)
  dsimp only [d] at *
  rw [ho]
  simp only [Nat.add_mul, Nat.one_mul]
  omega

/-- Terminating native computation yields terminating canonical TM2 computation. -/
def outputs [Fintype State] (tm : MultiTapeTM k Bool State) {input output : List Bool}
    (hc : tm.Computes input output) : TM2Outputs (machine tm.q₀ tm.tr) input (some output) :=
  (outputsInTime tm hc (runsInTime_iff_halted.mpr hc.choose_spec.1)).toTM2Outputs

end

end Turing.MultiTapeTM.ToTM2

namespace Turing.MultiTapeTM

open Polynomial

/-- A native polynomial-time binary multi-tape computation gives a Mathlib TM2
certificate, all of whose stack alphabets are finite. -/
theorem _root_.finite_tm2_inline {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (h : ComputableInPolyTime f encIn encOut) :
    ∃ c : TM2ComputableInPolyTime encIn encOut f, ∀ k, Finite (c.tm.Γ k) := by
  obtain ⟨t, s, ht, _, k, State, hfinite, tm, htm⟩ := h
  obtain ⟨c, d, ht⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  let : Fintype State := Fintype.ofFinite State
  let p : Polynomial ℕ := X + C (k+2) * (C c * (X + 1)^d + 1) + C 3
  refine ⟨{ tm := ToTM2.machine tm.q₀ tm.tr
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := p
            outputsFun := ?_ }, fun s => (inferInstance : Finite (ToTM2.Alphabet s))⟩
  intro a
  let n := (encIn a).length
  have hOut : (encOut (f a)).length ≤ t n := by
    have h := (htm a).length_output_le
    exact h
  have hrun := ToTM2.outputsInTime tm (htm a).1 (htm a).2.1
  have htime : n + (k+1) * (t n + 1) + (encOut (f a)).length + 3 ≤ p.eval n := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    have hlinear := Nat.mul_le_mul_left (k+2) (Nat.succ_le_succ (ht n))
    simp only [Nat.add_mul, Nat.succ_eq_add_one, Nat.one_mul] at hlinear ⊢
    omega
  change TM2OutputsInTime (ToTM2.machine tm.q₀ tm.tr) (List.map id (encIn a))
    (some (List.map id (encOut (f a)))) (p.eval n)
  rw [List.map_id, List.map_id]
  exact hrun.mono htime

end Turing.MultiTapeTM
end Compiler

section PartC
namespace TPAlg
open Turing.MultiTapeTM

abbrev PT {α β : Type} (f : α → β) (e : α ↪ List Bool) (e' : β ↪ List Bool) : Prop :=
  ComputableInPolyTime f e e'
abbrev rE : ℚ ↪ List Bool := Encoding.encRat
abbrev uE : ℕ ↪ List Bool := encUnary
abbrev nE : ℕ ↪ List Bool := encNat

open ComputableInPolyTime

/-! ### Closure lemmas -/
section closure
variable {γ : Type} {e : γ ↪ List Bool}

lemma pf {δ : Type} {e' : δ ↪ List Bool} : PT (fun p : γ × δ => p.1) (encPair e e') e := fst _ _
lemma ps {δ : Type} {e' : δ ↪ List Bool} : PT (fun p : γ × δ => p.2) (encPair e e') e' := snd _ _

lemma pt_map {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool} {l : γ → List α}
    {f : γ → α → β} (hl : PT l e (encList eA))
    (hf : PT (fun p : γ × α => f p.1 p.2) (encPair e eA) eB) :
    PT (fun x => (l x).map (f x)) e (encList eB) :=
  .of_tidy (ComputableTidilyInPolyTime.mapWithInput hl.tidy hf.tidy)

lemma pt_rng {K : γ → ℕ} (hK : PT K e uE) : PT (fun x => List.range (K x)) e (encList uE) :=
  unary_range' hK

lemma pt_ub {n : γ → ℕ} (hn : PT n e uE) : PT n e nE := unary_to_binary.comp hn
lemma pt_uq {n : γ → ℕ} (hn : PT n e uE) : PT (fun x => (n x : ℚ)) e rE := rat_natCast' (pt_ub hn)
lemma pt_uadd {m n : γ → ℕ} (hm : PT m e uE) (hn : PT n e uE) : PT (fun x => m x + n x) e uE :=
  unary_add' hm hn
lemma pt_usub {m n : γ → ℕ} (hm : PT m e uE) (hn : PT n e uE) : PT (fun x => m x - n x) e uE :=
  unary_sub' hm hn
lemma pt_umul {m n : γ → ℕ} (hm : PT m e uE) (hn : PT n e uE) : PT (fun x => m x * n x) e uE :=
  unary_mul' hm hn
lemma pt_c {n : ℕ} : PT (fun _ : γ => n) e uE := const n
lemma pt_succ {n : γ → ℕ} (hn : PT n e uE) : PT (fun x => n x + 1) e uE := pt_uadd hn pt_c
lemma pt_ule {m n : γ → ℕ} (hm : PT m e uE) (hn : PT n e uE) :
    PT (fun x => decide (m x ≤ n x)) e encBool := unary_le' hm hn
lemma pt_ult {m n : γ → ℕ} (hm : PT m e uE) (hn : PT n e uE) :
    PT (fun x => decide (m x < n x)) e encBool := unary_lt' hm hn
lemma pt_and {p q : γ → Bool} (hp : PT p e encBool) (hq : PT q e encBool) :
    PT (fun x => p x && q x) e encBool := bool_and' hp hq
lemma pt_not {p : γ → Bool} (hp : PT p e encBool) : PT (fun x => !p x) e encBool := bool_not.comp hp
lemma pt_or {p q : γ → Bool} (hp : PT p e encBool) (hq : PT q e encBool) :
    PT (fun x => p x || q x) e encBool := by
  have := pt_not (pt_and (pt_not hp) (pt_not hq))
  refine this.of_enc_eq fun x => congrArg encBool ?_
  cases p x <;> cases q x <;> rfl
lemma pt_ueq {m n : γ → ℕ} (hm : PT m e uE) (hn : PT n e uE) :
    PT (fun x => decide (m x = n x)) e encBool := by
  refine (pt_and (pt_ule hm hn) (pt_ule hn hm)).of_enc_eq fun x => congrArg encBool ?_
  rw [← Bool.decide_and, decide_eq_decide]; omega

lemma pt_ite {α : Type} {eA : α ↪ List Bool} {c : γ → Bool} {f g : γ → α} (hc : PT c e encBool)
    (hf : PT f e eA) (hg : PT g e eA) : PT (fun x => if c x then f x else g x) e eA := ite' hc hf hg

lemma pt_bmul {m n : γ → ℕ} (hm : PT m e nE) (hn : PT n e nE) : PT (fun x => m x * n x) e nE :=
  .of_tidy (ComputableTidilyInPolyTime.binary_mul' hm.tidy hn.tidy)
lemma pt_badd {m n : γ → ℕ} (hm : PT m e nE) (hn : PT n e nE) : PT (fun x => m x + n x) e nE :=
  .of_tidy (ComputableTidilyInPolyTime.binary_add' hm.tidy hn.tidy)
lemma pt_bsub {m n : γ → ℕ} (hm : PT m e nE) (hn : PT n e nE) : PT (fun x => m x - n x) e nE :=
  binary_sub' hm hn
lemma pt_bdiv {m n : γ → ℕ} (hm : PT m e nE) (hn : PT n e nE) : PT (fun x => m x / n x) e nE :=
  .of_tidy (ComputableTidilyInPolyTime.binary_div' hm.tidy hn.tidy)
lemma pt_bmod {m n : γ → ℕ} (hm : PT m e nE) (hn : PT n e nE) : PT (fun x => m x % n x) e nE :=
  .of_tidy (ComputableTidilyInPolyTime.binary_mod' hm.tidy hn.tidy)
lemma pt_bpow {m n : γ → ℕ} (hm : PT m e nE) (hn : PT n e uE) : PT (fun x => m x ^ n x) e nE :=
  binary_pow' hm hn

lemma pt_qpow {f : γ → ℚ} {n : γ → ℕ} (hf : PT f e rE) (hn : PT n e uE) :
    PT (fun x => f x ^ n x) e rE := by
  have h1 : PT (fun x => (f x).num ^ n x) e encIntBin :=
    .of_tidy (ComputableTidilyInPolyTime.intBin_pow' (rat_num' hf).tidy hn.tidy)
  have h2 : PT (fun x => (f x).den ^ n x) e nE := binary_pow' (rat_den' hf) hn
  refine rat_of_numDen (h1.prod h2) fun x => ?_
  rw [Rat.num_pow, Rat.den_pow]

/-- sums over a range -/
def qs (K : ℕ) (f : ℕ → ℚ) : ℚ := ((List.range K).map f).sum
def ns (K : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range K).map f).sum

lemma pt_qs {K : γ → ℕ} {f : γ → ℕ → ℚ} (hK : PT K e uE)
    (hf : PT (fun p : γ × ℕ => f p.1 p.2) (encPair e uE) rE) :
    PT (fun x => qs (K x) (f x)) e rE := rat_sum' (pt_map (pt_rng hK) hf)
lemma pt_ns {K : γ → ℕ} {f : γ → ℕ → ℕ} (hK : PT K e uE)
    (hf : PT (fun p : γ × ℕ => f p.1 p.2) (encPair e uE) nE) :
    PT (fun x => ns (K x) (f x)) e nE :=
  (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.binary_sum).comp (pt_map (pt_rng hK) hf)

lemma pt_any {K : γ → ℕ} {f : γ → ℕ → Bool} (hK : PT K e uE)
    (hf : PT (fun p : γ × ℕ => f p.1 p.2) (encPair e uE) encBool) :
    PT (fun x => (List.range (K x)).any (f x)) e encBool := anyWithInput (pt_rng hK) hf
lemma pt_cnt {K : γ → ℕ} {f : γ → ℕ → Bool} (hK : PT K e uE)
    (hf : PT (fun p : γ × ℕ => f p.1 p.2) (encPair e uE) encBool) :
    PT (fun x => (List.range (K x)).countP (f x)) e uE := countPWithInput (pt_rng hK) hf

/-- factorial -/
lemma pt_fact {k : γ → ℕ} (hk : PT k e uE) : PT (fun x => (k x).factorial) e nE := by
  have h1 : PT (fun x => ((List.range (k x)).map fun i => ((i + 1 : ℕ) : ℚ)).prod) e rE :=
    rat_prod' (pt_map (f := fun _ i => ((i + 1 : ℕ) : ℚ)) (pt_rng hk) (pt_uq (pt_succ ps)))
  have h2 : ∀ n : ℕ, ((List.range n).map fun i => ((i + 1 : ℕ) : ℚ)).prod = (n.factorial : ℚ) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Nat.factorial_succ]
      push_cast; simp; ring
  have h3 : PT (fun x => (((List.range (k x)).map fun i => ((i + 1 : ℕ) : ℚ)).prod).num.natAbs)
      e nE :=
    (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.intBin_natAbs).comp (rat_num' h1)
  refine h3.of_enc_eq fun x => congrArg nE ?_
  rw [h2]; simp
end closure

/-! ### The rational functions -/

def binQ (N : ℕ) (q : ℚ) (k : ℕ) : ℚ :=
  ((N.factorial : ℕ) : ℚ) / ((k.factorial : ℕ) * ((N - k).factorial : ℕ)) * q ^ k * (1 - q) ^ (N - k)

def phiQ (a b p : ℚ) (c r : ℕ) : ℚ :=
  a - (b - a) * qs (c + r + 1) (fun k => if decide (r < k) then binQ (c + r) (1 - p) k else 0) /
    (c * binQ (c + r) (1 - p) r)

def gE (m B x : ℕ) : ℕ :=
  ns (m + 1) fun k => m.factorial / k.factorial * B ^ k * x ^ k
def eE (m A K x : ℕ) : ℕ :=
  ns K fun k => m.factorial / k.factorial * A ^ k * x ^ k
def hE (n m A B K x : ℕ) : ℕ := gE m B x * eE m A K x ^ n
/-- the coefficient of `x^j`, by evaluation at a large base -/
def cE (n m A B K j : ℕ) : ℕ :=
  hE n m A B K (1 + hE n m A B K 1) / (1 + hE n m A B K 1) ^ j % (1 + hE n m A B K 1)

def aN (n P N : ℕ) : ℕ := (N - P) * P ^ (n - 1)
def bN (n P N : ℕ) : ℕ := N ^ n - P ^ n - n * aN n P N

def varQ (n m P N c r : ℕ) : ℚ :=
  (m.factorial : ℕ) * ((P ^ n : ℕ) : ℚ) ^ c / ((c.factorial : ℕ) * ((N ^ n : ℕ) : ℚ) ^ c) *
    (((cE n m (aN n P N) (bN n P N) (r + 1) (m - c) : ℕ) : ℚ) -
      (cE n m (aN n P N) (bN n P N) r (m - c) : ℕ)) /
    (((m.factorial : ℕ) : ℚ) ^ (n + 1) * ((N ^ n : ℕ) : ℚ) ^ (m - c))

def valQ (n m : ℕ) (a b : ℚ) (P N : ℕ) : ℚ :=
  m * b * (1 - ((P : ℚ) / N) ^ n) +
    qs m fun c => qs (m - c) fun r =>
      ((c + 1 : ℕ) : ℚ) * varQ n m P N (c + 1) r * max (phiQ a b ((P : ℚ) / N) (c + 1) r) 0

section ptrat
variable {γ : Type} {e : γ ↪ List Bool}

lemma pt_binQ {N k : γ → ℕ} {q : γ → ℚ} (hN : PT N e uE) (hq : PT q e rE) (hk : PT k e uE) :
    PT (fun x => binQ (N x) (q x) (k x)) e rE :=
  rat_mul' (rat_mul' (rat_div' (rat_natCast' (pt_fact hN))
    (rat_mul' (rat_natCast' (pt_fact hk)) (rat_natCast' (pt_fact (pt_usub hN hk)))))
    (pt_qpow hq hk)) (pt_qpow (rat_sub' (const 1) hq) (pt_usub hN hk))

lemma pt_phiQ {a b p : γ → ℚ} {c r : γ → ℕ} (ha : PT a e rE) (hb : PT b e rE) (hp : PT p e rE)
    (hc : PT c e uE) (hr : PT r e uE) : PT (fun x => phiQ (a x) (b x) (p x) (c x) (r x)) e rE := by
  have hq : PT (fun x => 1 - p x) e rE := rat_sub' (const 1) hp
  have hN := pt_uadd hc hr
  refine rat_sub' ha (rat_div' (rat_mul' (rat_sub' hb ha) (pt_qs (pt_succ hN) ?_))
    (rat_mul' (pt_uq hc) (pt_binQ hN hq hr)))
  exact pt_ite (pt_ult (hr.comp pf) ps) (pt_binQ (hN.comp pf) (hq.comp pf) ps) (const 0)

lemma pt_gE {m B x : γ → ℕ} (hm : PT m e uE) (hB : PT B e nE) (hx : PT x e nE) :
    PT (fun y => gE (m y) (B y) (x y)) e nE :=
  pt_ns (pt_succ hm) (pt_bmul (pt_bmul (pt_bdiv (pt_fact (hm.comp pf)) (pt_fact ps))
    (pt_bpow (hB.comp pf) ps)) (pt_bpow (hx.comp pf) ps))

lemma pt_eE {m A K x : γ → ℕ} (hm : PT m e uE) (hA : PT A e nE) (hK : PT K e uE) (hx : PT x e nE) :
    PT (fun y => eE (m y) (A y) (K y) (x y)) e nE :=
  pt_ns hK (pt_bmul (pt_bmul (pt_bdiv (pt_fact (hm.comp pf)) (pt_fact ps))
    (pt_bpow (hA.comp pf) ps)) (pt_bpow (hx.comp pf) ps))

lemma pt_hE {n m A B K x : γ → ℕ} (hn : PT n e uE) (hm : PT m e uE) (hA : PT A e nE)
    (hB : PT B e nE) (hK : PT K e uE) (hx : PT x e nE) :
    PT (fun y => hE (n y) (m y) (A y) (B y) (K y) (x y)) e nE :=
  pt_bmul (pt_gE hm hB hx) (pt_bpow (pt_eE hm hA hK hx) hn)

lemma pt_cE {n m A B K j : γ → ℕ} (hn : PT n e uE) (hm : PT m e uE) (hA : PT A e nE)
    (hB : PT B e nE) (hK : PT K e uE) (hj : PT j e uE) :
    PT (fun y => cE (n y) (m y) (A y) (B y) (K y) (j y)) e nE := by
  have hM : PT (fun y => 1 + hE (n y) (m y) (A y) (B y) (K y) 1) e nE :=
    pt_badd (const 1) (pt_hE hn hm hA hB hK (const 1))
  exact pt_bmod (pt_bdiv (pt_hE hn hm hA hB hK hM) (pt_bpow hM hj)) hM

lemma pt_aN {n P N : γ → ℕ} (hn : PT n e uE) (hP : PT P e nE) (hN : PT N e nE) :
    PT (fun y => aN (n y) (P y) (N y)) e nE :=
  pt_bmul (pt_bsub hN hP) (pt_bpow hP (pt_usub hn pt_c))

lemma pt_bN {n P N : γ → ℕ} (hn : PT n e uE) (hP : PT P e nE) (hN : PT N e nE) :
    PT (fun y => bN (n y) (P y) (N y)) e nE :=
  pt_bsub (pt_bsub (pt_bpow hN hn) (pt_bpow hP hn)) (pt_bmul (pt_ub hn) (pt_aN hn hP hN))

lemma pt_varQ {n m P N c r : γ → ℕ} (hn : PT n e uE) (hm : PT m e uE) (hP : PT P e nE)
    (hN : PT N e nE) (hc : PT c e uE) (hr : PT r e uE) :
    PT (fun y => varQ (n y) (m y) (P y) (N y) (c y) (r y)) e rE := by
  have hA := pt_aN hn hP hN
  have hB := pt_bN hn hP hN
  have hj := pt_usub hm hc
  have hf : PT (fun y => (((m y).factorial : ℕ) : ℚ)) e rE := rat_natCast' (pt_fact hm)
  have hNn : PT (fun y => ((N y ^ n y : ℕ) : ℚ)) e rE := rat_natCast' (pt_bpow hN hn)
  refine rat_div' (rat_mul' (rat_div' (rat_mul' hf (pt_qpow (rat_natCast' (pt_bpow hP hn)) hc))
    (rat_mul' (rat_natCast' (pt_fact hc)) (pt_qpow hNn hc))) (rat_sub' (rat_natCast' ?_)
      (rat_natCast' ?_))) (rat_mul' (pt_qpow hf (pt_succ hn)) (pt_qpow hNn hj))
  · exact pt_cE hn hm hA hB (pt_succ hr) hj
  · exact pt_cE hn hm hA hB hr hj

lemma pt_valQ {n m P N : γ → ℕ} {a b : γ → ℚ} (hn : PT n e uE) (hm : PT m e uE)
    (ha : PT a e rE) (hb : PT b e rE) (hP : PT P e nE) (hN : PT N e nE) :
    PT (fun y => valQ (n y) (m y) (a y) (b y) (P y) (N y)) e rE := by
  have hp : PT (fun y => (P y : ℚ) / N y) e rE := rat_div' (rat_natCast' hP) (rat_natCast' hN)
  refine rat_add' (rat_mul' (rat_mul' (pt_uq hm) hb) (rat_sub' (const 1) (pt_qpow hp hn)))
    (pt_qs hm (pt_qs (pt_usub (hm.comp pf) ps) ?_))
  have h1 : PT (fun q : (γ × ℕ) × ℕ => q.1.1) (encPair (encPair e uE) uE) e := pf.comp pf
  have h2 : PT (fun q : (γ × ℕ) × ℕ => q.1.2 + 1) (encPair (encPair e uE) uE) uE :=
    pt_succ (ps.comp pf)
  have h3 : PT (fun q : (γ × ℕ) × ℕ => q.2) (encPair (encPair e uE) uE) uE := ps
  exact rat_mul' (rat_mul' (pt_uq h2)
    (pt_varQ (hn.comp h1) (hm.comp h1) (hP.comp h1) (hN.comp h1) h2 h3))
    (rat_max' (pt_phiQ (ha.comp h1) (hb.comp h1) (hp.comp h1) h2 h3) (const 0))

end ptrat

/-! ### Parsing -/

def ones (w : List Bool) : ℕ := w.idxOf false
def aft (w : List Bool) : List Bool := w.drop (ones w + 1)
def natV (w : List Bool) : ℕ := ofBits ((aft w).take (ones w))
def natR (w : List Bool) : List Bool := (aft w).drop (ones w)

def nI (w : List Bool) : ℕ := ones w
def mI (w : List Bool) : ℕ := ones (aft w)
def w2 (w : List Bool) : List Bool := aft (aft w)
def aI (w : List Bool) : ℚ := (natV (w2 w) : ℚ) / natV (natR (w2 w))
def w3 (w : List Bool) : List Bool := natR (natR (w2 w))
def bI (w : List Bool) : ℚ := (natV (w3 w) : ℚ) / natV (natR (w3 w))
def w4 (w : List Bool) : List Bool := natR (natR (w3 w))
def PI (w : List Bool) : ℕ := natV (w4 w)
def NI (w : List Bool) : ℕ := natV (natR (w4 w))
def w5 (w : List Bool) : List Bool := natR (natR (w4 w))
def bitI (w : List Bool) (i j : ℕ) : Bool := (w5 w).getD (i * mI w + j) false

section ptparse
variable {γ : Type} {e : γ ↪ List Bool}
abbrev bE : List Bool ↪ List Bool := encBits

lemma pt_ones {w : γ → List Bool} (hw : PT w e bE) : PT (fun x => ones (w x)) e uE := by
  have h1 : PT w e (encList encBool) := (bits_encList_polyTime encBool).1.comp hw
  exact .of_tidy (ComputableTidilyInPolyTime.idxOfWithInput h1.tidy
    (ComputableTidilyInPolyTime.const false))
lemma pt_drop {w : γ → List Bool} {k : γ → ℕ} (hw : PT w e bE) (hk : PT k e uE) :
    PT (fun x => (w x).drop (k x)) e bE := bitsDropWithInput hw hk
lemma pt_aft {w : γ → List Bool} (hw : PT w e bE) : PT (fun x => aft (w x)) e bE :=
  pt_drop hw (pt_succ (pt_ones hw))
lemma pt_natV {w : γ → List Bool} (hw : PT w e bE) : PT (fun x => natV (w x)) e nE :=
  (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.bitsToNat).comp
    (bitsTakeWithInput (pt_aft hw) (pt_ones hw))
lemma pt_natR {w : γ → List Bool} (hw : PT w e bE) : PT (fun x => natR (w x)) e bE :=
  pt_drop (pt_aft hw) (pt_ones hw)

variable {w : γ → List Bool} (hw : PT w e bE)
include hw
lemma pt_nI : PT (fun x => nI (w x)) e uE := pt_ones hw
lemma pt_mI : PT (fun x => mI (w x)) e uE := pt_ones (pt_aft hw)
lemma pt_w2 : PT (fun x => w2 (w x)) e bE := pt_aft (pt_aft hw)
lemma pt_aI : PT (fun x => aI (w x)) e rE :=
  rat_div' (rat_natCast' (pt_natV (pt_w2 hw))) (rat_natCast' (pt_natV (pt_natR (pt_w2 hw))))
lemma pt_w3 : PT (fun x => w3 (w x)) e bE := pt_natR (pt_natR (pt_w2 hw))
lemma pt_bI : PT (fun x => bI (w x)) e rE :=
  rat_div' (rat_natCast' (pt_natV (pt_w3 hw))) (rat_natCast' (pt_natV (pt_natR (pt_w3 hw))))
lemma pt_w4 : PT (fun x => w4 (w x)) e bE := pt_natR (pt_natR (pt_w3 hw))
lemma pt_PI : PT (fun x => PI (w x)) e nE := pt_natV (pt_w4 hw)
lemma pt_NI : PT (fun x => NI (w x)) e nE := pt_natV (pt_natR (pt_w4 hw))
lemma pt_w5 : PT (fun x => w5 (w x)) e bE := pt_natR (pt_natR (pt_w4 hw))
lemma pt_bitI {i j : γ → ℕ} (hi : PT i e uE) (hj : PT j e uE) :
    PT (fun x => bitI (w x) (i x) (j x)) e encBool :=
  bitsGetDWithInput (pt_w5 hw) (pt_uadd (pt_umul hi (pt_mI hw)) hj) false
end ptparse

/-! ### The auction, on lists -/

def lowB (w : List Bool) (j : ℕ) : Bool := !(List.range (nI w)).any fun l => bitI w l j
def exB (w : List Bool) (i j : ℕ) : Bool :=
  bitI w i j && !(List.range (nI w)).any fun l => (!decide (l = i)) && bitI w l j
def exI (w : List Bool) (i : ℕ) : ℕ := (List.range (mI w)).countP (exB w i)
def loI (w : List Bool) : ℕ := (List.range (mI w)).countP (lowB w)
def phB (w : List Bool) (d k : ℕ) : Bool :=
  decide (k < d) && decide (0 < phiQ (aI w) (bI w) ((PI w : ℚ) / NI w) (d - k) k)
def thB (w : List Bool) (i t : ℕ) : Bool :=
  (decide (loI w + exI w i ≤ t) || (List.range (t + 1)).any (phB w (loI w + exI w i))) &&
    !(List.range (nI w)).any fun l => (!decide (l = i)) &&
      !decide (exI w l + (if decide (l < i) then 1 else 0) ≤ t)
def rkB (w : List Bool) (l i : ℕ) : Bool :=
  decide (exI w i < exI w l) || (decide (exI w l = exI w i) && decide (l < i))
def alB (w : List Bool) (i j : ℕ) : Bool :=
  (bitI w i j && !(List.range (nI w)).any fun l => rkB w l i && bitI w l j) ||
    (thB w i (exI w i) && lowB w j)
def payQ (w : List Bool) (i : ℕ) : ℚ :=
  aI w * ((List.range (mI w)).countP (alB w i) : ℕ) +
    (bI w - aI w) * ((List.range (mI w)).countP fun j => alB w i j && bitI w i j : ℕ) -
    (bI w - aI w) * ((List.range (exI w i)).countP (thB w i) : ℕ)

section ptauc
variable {γ : Type} {e : γ ↪ List Bool} {w : γ → List Bool} (hw : PT w e bE)
include hw

lemma pt_lowB {j : γ → ℕ} (hj : PT j e uE) : PT (fun x => lowB (w x) (j x)) e encBool :=
  pt_not (pt_any (pt_nI hw) (pt_bitI (hw.comp pf) ps (hj.comp pf)))

lemma pt_exB {i j : γ → ℕ} (hi : PT i e uE) (hj : PT j e uE) :
    PT (fun x => exB (w x) (i x) (j x)) e encBool :=
  pt_and (pt_bitI hw hi hj) (pt_not (pt_any (pt_nI hw)
    (pt_and (pt_not (pt_ueq ps (hi.comp pf))) (pt_bitI (hw.comp pf) ps (hj.comp pf)))))

lemma pt_exI {i : γ → ℕ} (hi : PT i e uE) : PT (fun x => exI (w x) (i x)) e uE :=
  pt_cnt (pt_mI hw) (pt_exB (hw.comp pf) (hi.comp pf) ps)

lemma pt_loI : PT (fun x => loI (w x)) e uE :=
  pt_cnt (pt_mI hw) (pt_lowB (hw.comp pf) ps)

lemma pt_phB {d k : γ → ℕ} (hd : PT d e uE) (hk : PT k e uE) :
    PT (fun x => phB (w x) (d x) (k x)) e encBool :=
  pt_and (pt_ult hk hd) (rat_lt' (const 0) (pt_phiQ (pt_aI hw) (pt_bI hw)
    (rat_div' (rat_natCast' (pt_PI hw)) (rat_natCast' (pt_NI hw))) (pt_usub hd hk) hk))

lemma pt_thB {i t : γ → ℕ} (hi : PT i e uE) (ht : PT t e uE) :
    PT (fun x => thB (w x) (i x) (t x)) e encBool := by
  have hd := pt_uadd (pt_loI hw) (pt_exI hw hi)
  refine pt_and (pt_or (pt_ule hd ht) (pt_any (pt_succ ht) (pt_phB (hw.comp pf) (hd.comp pf) ps)))
    (pt_not (pt_any (pt_nI hw) (pt_and (pt_not (pt_ueq ps (hi.comp pf))) (pt_not (pt_ule
      (pt_uadd (pt_exI (hw.comp pf) ps) (pt_ite (pt_ult ps (hi.comp pf)) pt_c pt_c))
      (ht.comp pf))))))

lemma pt_rkB {l i : γ → ℕ} (hl : PT l e uE) (hi : PT i e uE) :
    PT (fun x => rkB (w x) (l x) (i x)) e encBool :=
  pt_or (pt_ult (pt_exI hw hi) (pt_exI hw hl))
    (pt_and (pt_ueq (pt_exI hw hl) (pt_exI hw hi)) (pt_ult hl hi))

lemma pt_alB {i j : γ → ℕ} (hi : PT i e uE) (hj : PT j e uE) :
    PT (fun x => alB (w x) (i x) (j x)) e encBool :=
  pt_or (pt_and (pt_bitI hw hi hj) (pt_not (pt_any (pt_nI hw)
    (pt_and (pt_rkB (hw.comp pf) ps (hi.comp pf)) (pt_bitI (hw.comp pf) ps (hj.comp pf))))))
    (pt_and (pt_thB hw hi (pt_exI hw hi)) (pt_lowB hw hj))

end ptauc
end TPAlg
end PartC

section PartD
namespace TPAlg
open Turing.MultiTapeTM
open ComputableInPolyTime

section ptauc
variable {γ : Type} {e : γ ↪ List Bool} {w : γ → List Bool} (hw : PT w e bE)
include hw

lemma pt_payQ {i : γ → ℕ} (hi : PT i e uE) : PT (fun x => payQ (w x) (i x)) e rE := by
  have ha := pt_aI hw
  have hd : PT (fun x => bI (w x) - aI (w x)) e rE := rat_sub' (pt_bI hw) ha
  have h1 : PT (fun x => (((List.range (mI (w x))).countP (alB (w x) (i x)) : ℕ) : ℚ)) e rE :=
    pt_uq (pt_cnt (pt_mI hw) (pt_alB (hw.comp pf) (hi.comp pf) ps))
  have h2 : PT (fun x => (((List.range (mI (w x))).countP
      (fun j => alB (w x) (i x) j && bitI (w x) (i x) j) : ℕ) : ℚ)) e rE :=
    pt_uq (pt_cnt (f := fun x j => alB (w x) (i x) j && bitI (w x) (i x) j) (pt_mI hw)
      (pt_and (pt_alB (hw.comp pf) (hi.comp pf) ps) (pt_bitI (hw.comp pf) (hi.comp pf) ps)))
  have h3 : PT (fun x => (((List.range (exI (w x) (i x))).countP (thB (w x) (i x)) : ℕ) : ℚ))
      e rE := pt_uq (pt_cnt (pt_exI hw hi) (pt_thB (hw.comp pf) (hi.comp pf) ps))
  have h4 := rat_mul' ha h1
  have h5 := rat_mul' hd h2
  have h6 := rat_mul' hd h3
  have h7 := rat_sub' (rat_add' h4 h5) h6
  unfold payQ
  exact h7
end ptauc

/-! ### Output -/
open IIDMultiItem.TwoPoint HypergraphUnreliability.FPRAS

section ptout
variable {γ : Type} {e : γ ↪ List Bool}

lemma pt_natCode {x : γ → ℕ} (hx : PT x e nE) : PT (fun y => natCode (x y)) e bE := by
  have h : PT (fun y => (x y).bits) e bE :=
    (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.natBits).comp hx
  exact bitsAppend (bitsAppend ((bitsReplicate true).comp (length_bits_comp h)) (const [false])) h

lemma pt_ratCode {q : γ → ℚ} (hq : PT q e rE) : PT (fun y => ratCode (q y)) e bE := by
  have h0 : PT (fun y => if decide (q y < 0) then [true] else [false]) e bE :=
    pt_ite (rat_lt' hq (const 0)) (const _) (const _)
  have h1 : PT (fun y => [decide (q y < 0)]) e bE := by
    refine h0.of_enc_eq fun y => congrArg bE ?_
    cases decide (q y < 0) <;> rfl
  exact bitsAppend (bitsAppend h1 (pt_natCode
    ((ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.intBin_natAbs).comp (rat_num' hq))))
    (pt_natCode (rat_den' hq))

def valF (w : List Bool) : List Bool := ratCode (valQ (nI w) (mI w) (aI w) (bI w) (PI w) (NI w))
def outF (w : List Bool) : List Bool :=
  (List.range (nI w)).flatMap fun i => (List.range (mI w)).map (alB w i) ++ ratCode (payQ w i)

lemma pt_valF : PT valF bE bE :=
  pt_ratCode (pt_valQ (pt_nI id') (pt_mI id') (pt_aI id') (pt_bI id') (pt_PI id') (pt_NI id'))

lemma pt_outF : PT outF bE bE :=
  flatMapToBitsWithInput (pt_rng (pt_nI id'))
    (bitsAppend (mapToBitsWithInput (pt_rng (pt_mI pf)) (pt_alB (pf.comp pf) (ps.comp pf) ps))
      (pt_ratCode (pt_payQ pf ps)))
end ptout

end TPAlg
end PartD

section PartA
open scoped BigOperators
open IIDMultiItem.TwoPoint

theorem wd_identity {T : Type} [Fintype T] {m : ℕ} (Ts : TypeSpace T m) (hTs : Ts.IsPrior)
    (lam : Flow T) (hlam : lam.IsFlow Ts) (x : T → Fin m → ℝ) (s : T → ℝ) (u : T → ℝ)
    (hu : ∀ t, u t = (∑ j, Ts.val t j * x t j) - s t) :
    ((∑ t, Ts.pmf t * ∑ j, lam.virtualValue Ts t j * x t j) - ∑ t, Ts.pmf t * s t =
        (∑ t', ∑ t, lam.ic t' t * (u t' - u t - ∑ j, (Ts.val t' j - Ts.val t j) * x t j)) +
          ∑ t, lam.ir t * u t) := by
  have h1 : ∀ t, Ts.pmf t * ∑ j, lam.virtualValue Ts t j * x t j =
      Ts.pmf t * (u t + s t) -
        ∑ t', lam.ic t' t * ∑ j, (Ts.val t' j - Ts.val t j) * x t j := by
    intro t
    have hf : Ts.pmf t ≠ 0 := (hTs.1 t).ne'
    rw [hu t, sub_add_cancel, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold Flow.virtualValue
    have : ∑ t', lam.ic t' t * ((Ts.val t' j - Ts.val t j) * x t j) =
        (∑ t', lam.ic t' t * (Ts.val t' j - Ts.val t j)) * x t j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    field_simp
  have h2 : ∀ t, Ts.pmf t * u t =
      (∑ t'', lam.ic t t'') * u t + lam.ir t * u t - (∑ t', lam.ic t' t) * u t := by
    intro t
    have := hlam.2.2 t
    linear_combination (-u t) * this
  simp_rw [h1, mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib, h2,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun t t' => lam.ic t' t * u t),
    Finset.sum_comm (f := fun t t' => lam.ic t' t * ∑ j, (Ts.val t' j - Ts.val t j) * x t j)]
  ring

theorem lemma22 {T : Type} [Fintype T] {n m : ℕ} (Ts : TypeSpace T m) (hTs : Ts.IsPrior)
    (lam : Flow T) (hlam : lam.IsFlow Ts) (M : Mechanism T n m) (hM : M.Feasible)
    (i : Fin n) (v : Fin n → T) :
    let x : T → Fin m → ℝ := fun t => M.x (Function.update v i t) i
    let s : T → ℝ := fun t => M.s (Function.update v i t) i
    let u : T → ℝ := M.util Ts i v
    ((∑ t, Ts.pmf t * ∑ j, lam.virtualValue Ts t j * x t j) - ∑ t, Ts.pmf t * s t =
        (∑ t', ∑ t, lam.ic t' t * (u t' - u t - ∑ j, (Ts.val t' j - Ts.val t j) * x t j)) +
          ∑ t, lam.ir t * u t) ∧
    (M.DSIC_IR Ts →
      (∑ t, Ts.pmf t * s t ≤ ∑ t, Ts.pmf t * ∑ j, lam.virtualValue Ts t j * x t j) ∧
      ((∑ t, Ts.pmf t * s t = ∑ t, Ts.pmf t * ∑ j, lam.virtualValue Ts t j * x t j) ↔
        M.TightOn Ts i v lam)) := by
  intro x s u
  have key := wd_identity Ts hTs lam hlam x s u (fun t => rfl)
  refine ⟨key, fun hIC => ?_⟩
  have hp : ∀ t' t, u t' - u t - ∑ j, (Ts.val t' j - Ts.val t j) * x t j =
      M.util Ts i v t' - M.payoff Ts i v t' t := by
    intro t' t
    have : ∑ j, (Ts.val t' j - Ts.val t j) * x t j =
        ∑ j, Ts.val t' j * x t j - ∑ j, Ts.val t j * x t j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    simp only [u, Mechanism.util, Mechanism.payoff, x]
    ring
  simp_rw [hp] at key
  have n1 : ∀ t' t, 0 ≤ lam.ic t' t * (M.util Ts i v t' - M.payoff Ts i v t' t) :=
    fun t' t => mul_nonneg (hlam.1 t' t) (sub_nonneg.2 (hIC.1 i v t t'))
  have n2 : ∀ t, 0 ≤ lam.ir t * u t := fun t => mul_nonneg (hlam.2.1 t) (hIC.2 i v t)
  have N1 : 0 ≤ ∑ t', ∑ t, lam.ic t' t * (M.util Ts i v t' - M.payoff Ts i v t' t) :=
    Finset.sum_nonneg fun t' _ => Finset.sum_nonneg fun t _ => n1 t' t
  have N2 : 0 ≤ ∑ t, lam.ir t * u t := Finset.sum_nonneg fun t _ => n2 t
  refine ⟨by linarith, ?_, ?_⟩
  · intro h
    have z1 : ∑ t', ∑ t, lam.ic t' t * (M.util Ts i v t' - M.payoff Ts i v t' t) = 0 := by
      linarith
    have z2 : ∑ t, lam.ir t * u t = 0 := by linarith
    refine ⟨fun t' t ht => ?_, fun t ht => ?_⟩
    · have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun t' _ => Finset.sum_nonneg fun t _ => n1 t' t)).1 z1 t' (Finset.mem_univ _)
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => n1 t' t)).1 this t (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ht.ne'
      · linarith
    · have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => n2 t)).1 z2 t (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ht.ne'
      · exact h
  · rintro ⟨h1, h2⟩
    have z1 : ∑ t', ∑ t, lam.ic t' t * (M.util Ts i v t' - M.payoff Ts i v t' t) = 0 := by
      refine Finset.sum_eq_zero fun t' _ => Finset.sum_eq_zero fun t _ => ?_
      rcases (hlam.1 t' t).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [h1 t' t h, sub_self, mul_zero]
    have z2 : ∑ t, lam.ir t * u t = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      rcases (hlam.2.1 t).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [show u t = 0 from h2 t h, mul_zero]
    linarith

theorem avg {T : Type} [Fintype T] {n : ℕ} (f : T → ℝ) (hf : ∑ t, f t = 1) (i : Fin n)
    (g : (Fin n → T) → ℝ) :
    ∑ v : Fin n → T, (∏ k, f (v k)) * g v =
      ∑ v : Fin n → T, (∏ k, f (v k)) * ∑ t, f t * g (Function.update v i t) := by
  have h1 : ∑ v : Fin n → T, (∏ k, f (v k)) * g v =
      ∑ q : (Fin n → T) × T, (∏ k, f (q.1 k)) * f q.2 * g q.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only
    rw [← Finset.sum_mul, ← Finset.mul_sum, hf, mul_one]
  have hinv : Function.Involutive
      (fun q : (Fin n → T) × T => (Function.update q.1 i q.2, q.1 i)) := by
    rintro ⟨v, t⟩; simp
  rw [h1, ← Equiv.sum_comp hinv.toPerm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Function.Involutive.coe_toPerm]
  have e1 : ∏ k, f (Function.update v i t k) = f t * ∏ k ∈ Finset.univ.erase i, f (v k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [e1, ← Finset.mul_prod_erase _ (fun k => f (v k)) (Finset.mem_univ i)]
  ring

theorem posMax_nonneg {n : ℕ} (g : Fin n → ℝ) : 0 ≤ posMax g :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem le_posMax {n : ℕ} (g : Fin n → ℝ) (i : Fin n) : g i ≤ posMax g :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem cor24 {T : Type} [Fintype T] {n m : ℕ} (Ts : TypeSpace T m) (hTs : Ts.IsPrior)
    (M : Mechanism T n m) (hM : M.Feasible) (hIC : M.DSIC_IR Ts)
    (lam : Fin n → (Fin n → T) → Flow T) (hflow : ∀ i v, (lam i v).IsFlow Ts)
    (hothers : ∀ i v t, lam i (Function.update v i t) = lam i v) :
    let Φ : (Fin n → T) → Fin n → Fin m → ℝ := fun v i j => (lam i v).virtualValue Ts (v i) j
    M.Rev Ts ≤ ∑ v : Fin n → T, (∏ i, Ts.pmf (v i)) * ∑ j, posMax (fun i => Φ v i j) ∧
    ((∀ i v, M.TightOn Ts i v (lam i v)) →
      (∀ v j, ∑ i, Φ v i j * M.x v i j = posMax (fun i => Φ v i j)) →
      M.Rev Ts = ∑ v : Fin n → T, (∏ i, Ts.pmf (v i)) * ∑ j, posMax (fun i => Φ v i j)) := by
  intro Φ
  have hP : ∀ v : Fin n → T, 0 ≤ ∏ i, Ts.pmf (v i) := fun v =>
    Finset.prod_nonneg fun i _ => (hTs.1 _).le
  have hRev : M.Rev Ts = ∑ i, ∑ v : Fin n → T, (∏ k, Ts.pmf (v k)) *
      ∑ t, Ts.pmf t * M.s (Function.update v i t) i := by
    unfold Mechanism.Rev
    simp_rw [Finset.mul_sum (s := Finset.univ) (f := fun i => M.s _ i)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => avg Ts.pmf hTs.2 i (fun v => M.s v i)
  have hVir : ∑ v : Fin n → T, (∏ i, Ts.pmf (v i)) * ∑ j, ∑ i, Φ v i j * M.x v i j =
      ∑ i, ∑ v : Fin n → T, (∏ k, Ts.pmf (v k)) *
        ∑ t, Ts.pmf t * ∑ j, (lam i v).virtualValue Ts t j * M.x (Function.update v i t) i j := by
    have : ∀ v : Fin n → T, ∑ j, ∑ i, Φ v i j * M.x v i j = ∑ i, ∑ j, Φ v i j * M.x v i j :=
      fun v => Finset.sum_comm
    simp_rw [this]
    simp_rw [Finset.mul_sum (s := Finset.univ) (f := fun i => ∑ j, Φ _ i j * M.x _ i j)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [avg Ts.pmf hTs.2 i (fun v => ∑ j, Φ v i j * M.x v i j)]
    simp only [Φ, hothers, Function.update_self]
  refine ⟨?_, fun hT hx => ?_⟩
  · calc M.Rev Ts ≤ ∑ v : Fin n → T, (∏ i, Ts.pmf (v i)) * ∑ j, ∑ i, Φ v i j * M.x v i j := by
          rw [hRev, hVir]
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left ?_ (hP v)
          exact ((lemma22 Ts hTs (lam i v) (hflow i v) M hM i v).2 hIC).1
      _ ≤ _ := by
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hP v)
          refine Finset.sum_le_sum fun j _ => ?_
          calc ∑ i, Φ v i j * M.x v i j
              ≤ ∑ i, posMax (fun i => Φ v i j) * M.x v i j :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
                  (le_posMax (fun i => Φ v i j) i) (hM.1 v i j).1
            _ = posMax (fun i => Φ v i j) * ∑ i, M.x v i j := by rw [Finset.mul_sum]
            _ ≤ posMax (fun i => Φ v i j) * 1 :=
                mul_le_mul_of_nonneg_left (hM.2 v j) (posMax_nonneg _)
            _ = _ := mul_one _
  · simp_rw [← hx]
    rw [hRev, hVir]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
    congr 1
    exact ((lemma22 Ts hTs (lam i v) (hflow i v) M hM i v).2 hIC).2.2 (hT i v)

section F37
variable {m : ℕ}

theorem binPmf_nonneg (N : ℕ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (k : ℕ) : 0 ≤ binPmf N q k := by
  unfold binPmf
  have : 0 ≤ 1 - q := by linarith
  positivity

theorem binGe_nonneg (N : ℕ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (k : ℕ) : 0 ≤ binGe N q k :=
  Finset.sum_nonneg fun _ _ => binPmf_nonneg N q h0 h1 _

theorem binGt_eq (N : ℕ) (q : ℝ) (r : ℕ) : binGt N q r = binGe N q (r + 1) := rfl

theorem binGe_zero (N : ℕ) (q : ℝ) : binGe N q 0 = 1 := by
  unfold binGe binPmf
  have h := add_pow q (1 - q) N
  rw [add_sub_cancel, one_pow] at h
  refine Eq.trans ?_ h.symm
  simp only [Nat.zero_le, Finset.filter_true]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem binGe_succ (N : ℕ) (q : ℝ) (r : ℕ) (hr : r ≤ N) :
    binGe N q r = binPmf N q r + binGe N q (r + 1) := by
  unfold binGe
  have : (Finset.range (N + 1)).filter (fun k => r ≤ k) =
      insert r ((Finset.range (N + 1)).filter (fun k => r + 1 ≤ k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp)]

theorem binGe_top (N : ℕ) (q : ℝ) : binGe N q (N + 1) = 0 := by
  unfold binGe
  rw [Finset.filter_false_of_mem, Finset.sum_empty]
  intro k hk
  have := Finset.mem_range.1 hk
  omega

theorem ic_insert (p : ℝ) (H S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S) :
    countIC p H (insert j S) S =
      if j ∉ H then weightD p H (insert j S)
      else if S ⊆ H then mass p H (insert j S) / ((insert j S).card : ℝ) else 0 := by
  have h1 : insert j S \ S = {j} := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h2⟩
      · exact h
      · exact absurd h h2
    · rintro rfl; exact ⟨Or.inl rfl, hj⟩
  unfold countIC
  rw [if_pos ⟨Finset.subset_insert _ _, by rw [h1, Finset.card_singleton]⟩, h1]
  by_cases hH : j ∈ H
  · rw [if_neg (show ¬ Disjoint {j} H by simpa using hH), if_neg (not_not.2 hH)]
    by_cases hS : S ⊆ H
    · rw [if_pos hS, if_pos (Finset.insert_subset hH hS)]
    · rw [if_neg hS, if_neg (fun h => hS ((Finset.subset_insert _ _).trans h))]
  · rw [if_pos (by simpa using hH), if_pos hH]

theorem ic_erase (p : ℝ) (H S : Finset (Fin m)) (j : Fin m) (hj : j ∈ S) :
    countIC p H S (S.erase j) =
      if j ∉ H then weightD p H S
      else if S ⊆ H then mass p H S / (S.card : ℝ) else 0 := by
  have := ic_insert p H (S.erase j) j (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at this
  rw [this]
  by_cases hH : j ∈ H
  · rw [if_neg (not_not.2 hH), if_neg (not_not.2 hH)]
    by_cases hS : S ⊆ H
    · rw [if_pos hS, if_pos ((Finset.erase_subset _ _).trans hS)]
    · rw [if_neg hS, if_neg]
      intro h
      apply hS
      rw [← Finset.insert_erase hj]
      exact Finset.insert_subset hH h
  · rw [if_pos hH, if_pos hH]

theorem ic_ne_zero (p : ℝ) (H S' S : Finset (Fin m)) (h : countIC p H S' S ≠ 0) :
    ∃ j, j ∉ S ∧ S' = insert j S := by
  unfold countIC at h
  by_cases hc : S ⊆ S' ∧ (S' \ S).card = 1
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hc.2
    have hjm : j ∈ S' \ S := by rw [hj]; exact Finset.mem_singleton_self j
    refine ⟨j, (Finset.mem_sdiff.1 hjm).2, ?_⟩
    rw [Finset.insert_eq, ← hj, Finset.sdiff_union_of_subset hc.1]
  · rw [if_neg hc] at h; exact absurd rfl h

theorem in_sum (p : ℝ) (H S : Finset (Fin m)) (g : Finset (Fin m) → ℝ) :
    ∑ S', countIC p H S' S * g S' =
      ∑ j ∈ Finset.univ \ S, countIC p H (insert j S) S * g (insert j S) := by
  have hinj : Set.InjOn (fun j => insert j S) ((Finset.univ \ S : Finset (Fin m)) : Set (Fin m)) := by
    intro j hj k hk h
    have hj' : j ∉ S := by simpa using hj
    have : j ∈ insert k S := by
      have h' : insert j S = insert k S := h
      rw [← h']; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 this with h | h
    · exact h
    · exact absurd h hj'
  rw [← Finset.sum_image (f := fun S' => countIC p H S' S * g S') hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S' _ hS' => ?_
  by_contra hne
  obtain ⟨j, hj, rfl⟩ := ic_ne_zero p H S' S (left_ne_zero_of_mul hne)
  exact hS' (Finset.mem_image.2 ⟨j, by simpa using hj, rfl⟩)

theorem out_sum (p : ℝ) (H S : Finset (Fin m)) :
    ∑ S', countIC p H S S' = ∑ j ∈ S, countIC p H S (S.erase j) := by
  have hinj : Set.InjOn (fun j => S.erase j) (S : Set (Fin m)) := Finset.erase_injOn S
  rw [← Finset.sum_image (f := fun S' => countIC p H S S') hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S' _ hS' => ?_
  by_contra hne
  obtain ⟨j, hj, rfl⟩ := ic_ne_zero p H S S' hne
  exact hS' (Finset.mem_image.2 ⟨j, Finset.mem_insert_self _ _, Finset.erase_insert hj⟩)

theorem fH_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H Q : Finset (Fin m)) : 0 < fH p H Q := by
  unfold fH
  have : 0 < 1 - p := by linarith
  positivity

theorem massAux_nonneg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H : Finset (Fin m)) (k : ℕ) :
    ∀ Q, 0 ≤ massAux p H k Q := by
  induction k with
  | zero => intro Q; exact (fH_pos p hp0 hp1 H Q).le
  | succ k ih =>
    intro Q
    unfold massAux
    exact add_nonneg (fH_pos p hp0 hp1 H Q).le
      (Finset.sum_nonneg fun j _ => div_nonneg (ih _) (Nat.cast_nonneg _))

theorem mass_eq (p : ℝ) (H Q : Finset (Fin m)) :
    mass p H Q = fH p H Q + ∑ j ∈ H \ Q, mass p H (insert j Q) / ((insert j Q).card : ℝ) := by
  unfold mass
  rcases h : (H \ Q).card with _ | k
  · rw [Finset.card_eq_zero.1 h, Finset.sum_empty, add_zero]; rfl
  · rw [massAux]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have : (H \ insert j Q).card = k := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem hj, h]; rfl
    rw [this]

theorem weightD_nonneg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H S : Finset (Fin m)) :
    0 ≤ weightD p H S := by
  unfold weightD
  exact div_nonneg (mul_nonneg (fH_pos p hp0 hp1 _ _).le
    (binGe_nonneg _ _ (by linarith) (by linarith) _)) (by positivity)

theorem ic_nonneg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H S' S : Finset (Fin m)) :
    0 ≤ countIC p H S' S := by
  unfold countIC
  split_ifs
  · exact weightD_nonneg p hp0 hp1 H S'
  · exact div_nonneg (massAux_nonneg p hp0 hp1 H _ _) (Nat.cast_nonneg _)
  · exact le_rfl
  · exact le_rfl

theorem pmf_split (p : ℝ) (H S : Finset (Fin m)) :
    setPmf p m S = fH p H (S ∩ H) *
      ((1 - p) ^ (S \ H).card * p ^ ((Finset.univ \ H).card - (S \ H).card)) := by
  have h1 : (S ∩ H).card + (S \ H).card = S.card := Finset.card_inter_add_card_sdiff S H
  have h2 : H.card + (Finset.univ \ H).card = m := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have h3 : (S ∩ H).card ≤ H.card := Finset.card_le_card Finset.inter_subset_right
  have h4 : (S \ H).card ≤ (Finset.univ \ H).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
  unfold setPmf fH
  rw [show m - S.card = (H.card - (S ∩ H).card) + ((Finset.univ \ H).card - (S \ H).card) by omega,
    ← h1, pow_add, pow_add]
  ring

theorem weightD_insert (p : ℝ) (H S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S) (hH : j ∉ H) :
    ((Finset.univ \ H).card - (S \ H).card : ℕ) * weightD p H (insert j S) =
      fH p H (S ∩ H) * binGe (Finset.univ \ H).card (1 - p) ((S \ H).card + 1) /
        ((Finset.univ \ H).card.choose (S \ H).card : ℝ) := by
  have h1 : insert j S ∩ H = S ∩ H := Finset.insert_inter_of_notMem hH
  have h2 : (insert j S \ H).card = (S \ H).card + 1 := by
    rw [Finset.insert_sdiff_of_notMem _ hH, Finset.card_insert_of_notMem]
    exact fun h => hj (Finset.mem_sdiff.1 h).1
  have h4 : (S \ H).card + 1 ≤ (Finset.univ \ H).card := by
    rw [← h2]
    exact Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
  unfold weightD
  rw [h1, h2]
  set d := (Finset.univ \ H).card
  set r := (S \ H).card
  have hc := Nat.choose_succ_right_eq d r
  have hc' : ((d.choose (r + 1) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) =
      (d.choose r : ℝ) * ((d - r : ℕ) : ℝ) := by exact_mod_cast hc
  have p1 : (0 : ℝ) < (d.choose (r + 1) : ℕ) := by exact_mod_cast Nat.choose_pos h4
  have p2 : (0 : ℝ) < (d.choose r : ℕ) := by exact_mod_cast Nat.choose_pos (by omega : r ≤ d)
  have p3 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  rw [mul_comm ((r + 1 : ℕ) : ℝ), hc']
  have p4 : (0 : ℝ) < ((d - r : ℕ) : ℝ) := by
    have : 0 < d - r := by omega
    exact_mod_cast this
  field_simp

theorem in_total (p : ℝ) (H S : Finset (Fin m)) :
    ∑ S', countIC p H S' S =
      fH p H (S ∩ H) * binGe (Finset.univ \ H).card (1 - p) ((S \ H).card + 1) /
        ((Finset.univ \ H).card.choose (S \ H).card : ℝ) +
      if S ⊆ H then ∑ j ∈ H \ S, mass p H (insert j S) / ((insert j S).card : ℝ) else 0 := by
  have h0 := in_sum p H S (fun _ => 1)
  simp only [mul_one] at h0
  rw [h0]
  have hsplit : (Finset.univ \ S : Finset (Fin m)) =
      ((Finset.univ \ H) \ (S \ H)) ∪ (H \ S) := by
    ext j; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
  have hdis : Disjoint ((Finset.univ \ H) \ (S \ H)) (H \ S) := by
    rw [Finset.disjoint_left]; intro j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  rw [hsplit, Finset.sum_union hdis]
  have hsub : S \ H ⊆ Finset.univ \ H := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
  congr 1
  · rcases ((Finset.univ \ H) \ (S \ H)).eq_empty_or_nonempty with he | ⟨j0, hj0⟩
    · rw [he, Finset.sum_empty]
      have : (S \ H).card = (Finset.univ \ H).card := by
        rw [Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.1 he)]
      rw [this, binGe_top]; simp
    · have hmem : ∀ j ∈ (Finset.univ \ H) \ (S \ H), j ∉ S ∧ j ∉ H := by
        intro j; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      have hconst : ∀ j ∈ (Finset.univ \ H) \ (S \ H),
          countIC p H (insert j S) S = weightD p H (insert j0 S) := by
        intro j hj
        obtain ⟨a1, a2⟩ := hmem j hj
        obtain ⟨b1, b2⟩ := hmem j0 hj0
        rw [ic_insert p H S j a1, if_pos a2]
        unfold weightD
        rw [Finset.insert_inter_of_notMem a2, Finset.insert_inter_of_notMem b2,
          Finset.insert_sdiff_of_notMem _ a2, Finset.insert_sdiff_of_notMem _ b2,
          Finset.card_insert_of_notMem (fun h => a1 (Finset.mem_sdiff.1 h).1),
          Finset.card_insert_of_notMem (fun h => b1 (Finset.mem_sdiff.1 h).1)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff_of_subset hsub]
      obtain ⟨b1, b2⟩ := hmem j0 hj0
      exact weightD_insert p H S j0 b1 b2
  · split_ifs with hS
    · refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hj
      rw [ic_insert p H S j a2, if_neg (not_not.2 a1), if_pos hS]
    · refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hj
      rw [ic_insert p H S j a2, if_neg (not_not.2 a1), if_neg hS]

theorem out_total (p : ℝ) (H S : Finset (Fin m)) (hS : S ≠ ∅) :
    ∑ S', countIC p H S S' =
      if S ⊆ H then mass p H S else
        fH p H (S ∩ H) * binGe (Finset.univ \ H).card (1 - p) (S \ H).card /
          ((Finset.univ \ H).card.choose (S \ H).card : ℝ) := by
  rw [out_sum]
  split_ifs with h
  · have : ∀ j ∈ S, countIC p H S (S.erase j) = mass p H S / (S.card : ℝ) := by
      intro j hj
      rw [ic_erase p H S j hj, if_neg (not_not.2 (h hj)), if_pos h]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have : (S.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hS))
    field_simp
  · have hne : (S \ H).card ≠ 0 := by
      rw [Finset.card_ne_zero, Finset.nonempty_iff_ne_empty]
      exact fun h' => h (Finset.sdiff_eq_empty_iff_subset.1 h')
    have hne' : ((S \ H).card : ℝ) ≠ 0 := by exact_mod_cast hne
    rw [← Finset.sum_inter_add_sum_sdiff S H]
    rw [Finset.sum_eq_zero, zero_add]
    · have : ∀ j ∈ S \ H, countIC p H S (S.erase j) = weightD p H S := by
        intro j hj
        obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hj
        rw [ic_erase p H S j a1, if_pos a2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      unfold weightD
      have hsub : S \ H ⊆ Finset.univ \ H :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      have p2 : (((Finset.univ \ H).card.choose (S \ H).card : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Finset.card_le_card hsub)).ne'
      field_simp
    · intro j hj
      obtain ⟨a1, a2⟩ := Finset.mem_inter.1 hj
      rw [ic_erase p H S j a1, if_neg (not_not.2 a2), if_neg h]

theorem flow_cons (p : ℝ) (H S : Finset (Fin m)) (hS : S ≠ ∅) :
    ∑ S', countIC p H S S' = setPmf p m S + ∑ S', countIC p H S' S := by
  have hsub : S \ H ⊆ Finset.univ \ H := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
  have hle := Finset.card_le_card hsub
  have p2 : (((Finset.univ \ H).card.choose (S \ H).card : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hle).ne'
  have hb := binGe_succ (Finset.univ \ H).card (1 - p) (S \ H).card hle
  unfold binPmf at hb
  rw [sub_sub_cancel] at hb
  rw [out_total p H S hS, in_total, pmf_split p H S]
  split_ifs with h
  · have h0 : (S \ H).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact h
    have h1 : S ∩ H = S := Finset.inter_eq_left.2 h
    rw [h0, binGe_zero] at hb
    rw [h0, h1, mass_eq p H S]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero, div_one]
      at hb ⊢
    linear_combination (fH p H S) * hb
  · rw [hb, add_zero]
    field_simp

theorem flow37 (a b p : ℝ) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (H : Finset (Fin m)) :
    (countFlow p m H).IsFlow (twoPoint a b p m) ∧
    ∀ (S : Finset (Fin m)) (j : Fin m),
      (j ∈ S → (countFlow p m H).virtualValue (twoPoint a b p m) S j = b) ∧
      (j ∉ S → j ∉ H → (countFlow p m H).virtualValue (twoPoint a b p m) S j =
        phi a b p ((Finset.univ \ H).card - (S \ H).card) (S \ H).card) ∧
      (j ∉ S → j ∈ H → (countFlow p m H).virtualValue (twoPoint a b p m) S j ≤ a) := by
  have hq : 0 < 1 - p := by linarith
  have hpmf : ∀ S : Finset (Fin m), 0 < setPmf p m S := by
    intro S; unfold setPmf; positivity
  refine ⟨⟨fun S' S => ic_nonneg p hp0 hp1 H S' S, ?_, ?_⟩, ?_⟩
  · intro S
    simp only [countFlow]
    split_ifs
    · exact add_nonneg (hpmf _).le (Finset.sum_nonneg fun j _ => ic_nonneg p hp0 hp1 H _ _)
    · exact le_rfl
  · intro S
    simp only [countFlow, twoPoint]
    by_cases hS : S = ∅
    · subst hS
      rw [if_pos rfl, out_sum, Finset.sum_empty, zero_add]
      congr 1
      have h0 := in_sum p H ∅ (fun _ => 1)
      simp only [mul_one, Finset.sdiff_empty, insert_empty_eq] at h0
      exact h0.symm
    · rw [if_neg hS, add_zero]
      exact flow_cons p H S hS
  · intro S j
    have hv : (countFlow p m H).virtualValue (twoPoint a b p m) S j =
        setVal a b S j - 1 / setPmf p m S *
          ∑ k ∈ Finset.univ \ S, countIC p H (insert k S) S *
            (setVal a b (insert k S) j - setVal a b S j) := by
      unfold Flow.virtualValue
      simp only [countFlow, twoPoint]
      rw [in_sum p H S (fun S' => setVal a b S' j - setVal a b S j)]
    have hout : j ∉ S → (countFlow p m H).virtualValue (twoPoint a b p m) S j =
        a - 1 / setPmf p m S * (countIC p H (insert j S) S * (b - a)) := by
      intro hj
      rw [hv, Finset.sum_eq_single_of_mem j (by simpa using hj)]
      · simp [setVal, hj]
      · intro k _ hk
        simp [setVal, hj, Ne.symm hk]
    refine ⟨fun hj => ?_, fun hj hH => ?_, fun hj hH => ?_⟩
    · rw [hv, Finset.sum_eq_zero]
      · simp [setVal, hj]
      · intro k _
        simp [setVal, hj]
    · rw [hout hj, ic_insert p H S j hj, if_pos hH, pmf_split p H S]
      have key := weightD_insert p H S j hj hH
      have hF := fH_pos p hp0 hp1 H (S ∩ H)
      have h2 : (S \ H).card + 1 ≤ (Finset.univ \ H).card := by
        rw [← Finset.card_insert_of_notMem (a := j) (s := S \ H)
          (fun h => hj (Finset.mem_sdiff.1 h).1)]
        refine Finset.card_le_card (Finset.insert_subset (by simpa using hH) ?_)
        exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      set d := (Finset.univ \ H).card
      set r := (S \ H).card
      have p2 : (0 : ℝ) < (d.choose r : ℕ) := by
        exact_mod_cast Nat.choose_pos (by omega : r ≤ d)
      have p4 : (0 : ℝ) < ((d - r : ℕ) : ℝ) := by
        have : 0 < d - r := by omega
        exact_mod_cast this
      unfold phi binPmf
      rw [if_neg (by omega : d - r ≠ 0), Nat.sub_add_cancel (by omega : r ≤ d), binGt_eq,
        sub_sub_cancel]
      have hw : weightD p H (insert j S) =
          fH p H (S ∩ H) * binGe d (1 - p) (r + 1) / (d.choose r : ℝ) / ((d - r : ℕ) : ℝ) := by
        rw [← key]; field_simp
      rw [hw]
      field_simp
    · rw [hout hj]
      have h1 := ic_nonneg p hp0 hp1 H (insert j S) S
      have h2 := hpmf S
      have h3 : 0 < b - a := sub_pos.2 hab
      have : 0 ≤ 1 / setPmf p m S * (countIC p H (insert j S) S * (b - a)) := by positivity
      linarith

end F37

section Pmf
variable {n m : ℕ}

theorem setPmf_prod (p : ℝ) (m : ℕ) (S : Finset (Fin m)) :
    setPmf p m S = ∏ j, (if j ∈ S then 1 - p else p) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff,
    Finset.card_compl, Fintype.card_fin]
  unfold setPmf
  ring

theorem setPmf_sum (p : ℝ) (m : ℕ) : ∑ S : Finset (Fin m), setPmf p m S = 1 := by
  have h := Fin.sum_pow_mul_eq_add_pow (n := m) (1 - p) p
  rw [sub_add_cancel, one_pow] at h
  rw [← h]
  exact Finset.sum_congr rfl fun S _ => by unfold setPmf; ring

end Pmf

section L34
variable {n m : ℕ}

theorem posMax_le {n : ℕ} (g : Fin n → ℝ) (z : ℝ) (h0 : 0 ≤ z) (h : ∀ i, g i ≤ z) :
    posMax g ≤ z := by
  unfold posMax
  refine Finset.max'_le _ _ _ fun y hy => ?_
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact h0
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    exact h i

theorem binPmf_succ (N : ℕ) (q : ℝ) (k : ℕ) :
    binPmf (N + 1) q (k + 1) = ((N : ℝ) + 1) * q / ((k : ℝ) + 1) * binPmf N q k := by
  unfold binPmf
  have h : (((N + 1).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) = ((N : ℝ) + 1) * (N.choose k : ℕ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq N k).symm
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.add_sub_add_right, pow_succ]
  field_simp
  linear_combination (1 - q) ^ (N - k) * q ^ k * q * h

theorem binPmf_pos (N : ℕ) (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (k : ℕ) (hk : k ≤ N) :
    0 < binPmf N q k := by
  unfold binPmf
  have h2 : 0 < 1 - q := by linarith
  have h3 : (0 : ℝ) < (N.choose k : ℕ) := by exact_mod_cast Nat.choose_pos hk
  positivity

theorem binGt_succ_le (N : ℕ) (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (r : ℕ) :
    binGt (N + 1) q (r + 1) ≤ ((N : ℝ) + 1) * q / ((r : ℝ) + 1) * binGt N q r := by
  unfold binGt
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ', if_neg (by omega), add_zero,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : r < k
  · rw [if_pos (by omega), if_pos hk, binPmf_succ]
    refine mul_le_mul_of_nonneg_right ?_ (binPmf_nonneg N q h0.le h1.le k)
    have : (r : ℝ) ≤ k := by exact_mod_cast hk.le
    gcongr
  · rw [if_neg (by omega), if_neg hk, mul_zero]

theorem phi_le (a b p : ℝ) (ha : 0 < a) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1) (c r : ℕ) :
    phi a b p c r ≤ a := by
  unfold phi
  split_ifs
  · exact ha.le
  · have h1 : 0 ≤ binGt (c + r) (1 - p) r := binGe_nonneg _ _ (by linarith) (by linarith) _
    have h2 := binPmf_nonneg (c + r) (1 - p) (by linarith) (by linarith) r
    have h3 : 0 < b - a := sub_pos.2 hab
    have : 0 ≤ (b - a) * binGt (c + r) (1 - p) r / ((c : ℝ) * binPmf (c + r) (1 - p) r) := by
      positivity
    linarith

theorem phi_mono (a b p : ℝ) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1) (c : ℕ) :
    Monotone (phi a b p c) := by
  refine monotone_nat_of_le_succ fun r => ?_
  unfold phi
  split_ifs with hc
  · exact le_rfl
  · have hq0 : 0 < 1 - p := by linarith
    have hq1 : 1 - p < 1 := by linarith
    have hc' : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
    have h1 := binGt_succ_le (c + r) (1 - p) hq0 hq1 r
    have h2 := binPmf_succ (c + r) (1 - p) r
    have h3 := binPmf_pos (c + r) (1 - p) hq0 hq1 r (by omega)
    have h5 : 0 < b - a := sub_pos.2 hab
    rw [← add_assoc, h2]
    set K : ℝ := (((c + r : ℕ) : ℝ) + 1) * (1 - p) / ((r : ℝ) + 1) with hK
    have hKpos : 0 < K := by rw [hK]; positivity
    refine sub_le_sub_left ?_ a
    calc (b - a) * binGt (c + r + 1) (1 - p) (r + 1) / (↑c * (K * binPmf (c + r) (1 - p) r))
        ≤ (b - a) * (K * binGt (c + r) (1 - p) r) / (↑c * (K * binPmf (c + r) (1 - p) r)) := by
          gcongr
      _ = _ := by field_simp

theorem prob_low (p : ℝ) (j : Fin m) :
    ∑ S : Finset (Fin m), (if j ∈ S then 0 else setPmf p m S) = p := by
  have h1 : ∀ S : Finset (Fin m), (if j ∈ S then 0 else setPmf p m S) =
      ∏ k, (if k ∈ S then (if k = j then 0 else 1 - p) else p) := by
    intro S
    split_ifs with h
    · rw [Finset.prod_eq_zero (Finset.mem_univ j)]
      rw [if_pos h, if_pos rfl]
    · rw [setPmf_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k ∈ S
      · rw [if_pos hk, if_pos hk, if_neg (fun h' : k = j => h (h' ▸ hk))]
      · rw [if_neg hk, if_neg hk]
  simp_rw [h1]
  have h2 := Finset.prod_add (fun k : Fin m => if k = j then (0 : ℝ) else 1 - p) (fun _ => p)
    Finset.univ
  rw [Finset.powerset_univ] at h2
  have h3 : ∀ S : Finset (Fin m), ∏ k, (if k ∈ S then (if k = j then 0 else 1 - p) else p) =
      (∏ k ∈ S, if k = j then (0 : ℝ) else 1 - p) * ∏ _k ∈ Finset.univ \ S, p := by
    intro S
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_notMem_eq_sdiff]
  simp_rw [h3]
  rw [← h2, Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro k _ hk
    simp [hk]

theorem expect_low (n m : ℕ) (p : ℝ) :
    ∑ S : Fin n → Finset (Fin m), (∏ i, setPmf p m (S i)) * (numLow S : ℝ) = m * p ^ n := by
  have h1 : ∀ S : Fin n → Finset (Fin m), (∏ i, setPmf p m (S i)) * (numLow S : ℝ) =
      ∑ j, ∏ i, (if j ∈ S i then 0 else setPmf p m (S i)) := by
    intro S
    have : (numLow S : ℝ) = ∑ j : Fin m, if ∀ i, j ∉ S i then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      unfold numLow
      congr 2
      ext j; simp [allLow]
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [mul_one]
      exact Finset.prod_congr rfl fun i _ => (if_neg (h i)).symm
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [mul_zero]
      exact (Finset.prod_eq_zero (f := fun i => if j ∈ S i then 0 else setPmf p m (S i))
        (Finset.mem_univ i) (if_pos hi)).symm
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ j : Fin m, ∑ S : Fin n → Finset (Fin m),
      ∏ i, (if j ∈ S i then 0 else setPmf p m (S i)) = p ^ n := by
    intro j
    have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Finset (Fin m))))
      (fun _ S => if j ∈ S then 0 else setPmf p m S)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp_rw [prob_low p j]
    simp
  simp_rw [h2]
  simp

theorem profile_sum (n m : ℕ) (p : ℝ) :
    ∑ S : Fin n → Finset (Fin m), ∏ i, setPmf p m (S i) = 1 := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Finset (Fin m))))
      (fun _ S => setPmf p m S)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp_rw [setPmf_sum]
  simp

def oppH (S : Fin n → Finset (Fin m)) (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.erase i).biUnion S

theorem oppH_update (S : Fin n → Finset (Fin m)) (i : Fin n) (t : Finset (Fin m)) :
    oppH (Function.update S i t) i = oppH S i := by
  unfold oppH
  refine Finset.biUnion_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem low_card (S : Fin n → Finset (Fin m)) (i : Fin n) :
    (Finset.univ \ oppH S i).card - (S i \ oppH S i).card = numLow S := by
  rw [← Finset.card_sdiff_of_subset
    (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)]
  unfold numLow
  congr 1
  ext j
  simp only [oppH, allLow, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_erase, and_true, not_exists, not_and, not_forall, not_not]
  constructor
  · rintro ⟨h1, h2⟩ k hk
    by_cases hki : k = i
    · subst hki
      obtain ⟨x, hx, hx'⟩ := h2 hk
      exact h1 x hx hx'
    · exact h1 k hki hk
  · intro h
    exact ⟨fun k _ => h k, fun h' => absurd h' (h i)⟩

theorem lem34 (n m : ℕ) (a b p : ℝ) (ha : 0 < a) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1)
    (M : Mechanism (Finset (Fin m)) n m) (hM : M.Feasible) (hIC : M.DSIC_IR (twoPoint a b p m)) :
    M.Rev (twoPoint a b p m) ≤ revFormula a b p n m := by
  have hq : 0 < 1 - p := by linarith
  have hpos : ∀ S : Finset (Fin m), 0 < setPmf p m S := by
    intro S; unfold setPmf; positivity
  have hprior : (twoPoint a b p m).IsPrior := ⟨hpos, setPmf_sum p m⟩
  have h := (cor24 (twoPoint a b p m) hprior M hM hIC
    (fun i S => countFlow p m (oppH S i))
    (fun i S => (flow37 a b p hab hp0 hp1 m _).1)
    (fun i S t => by simp only [oppH_update])).1
  refine h.trans ?_
  have hb : 0 < b := ha.trans hab
  have key : ∀ S : Fin n → Finset (Fin m),
      ∑ j, posMax (fun i => (countFlow p m (oppH S i)).virtualValue (twoPoint a b p m) (S i) j) ≤
        ((m : ℝ) - numLow S) * b + (numLow S : ℝ) * max (phi a b p (numLow S) (maxExcl S)) 0 := by
    intro S
    have hj : ∀ j, posMax (fun i =>
        (countFlow p m (oppH S i)).virtualValue (twoPoint a b p m) (S i) j) ≤
        b + (if j ∈ allLow S then (max (phi a b p (numLow S) (maxExcl S)) 0 - b) else 0) := by
      intro j
      split_ifs with hL
      · rw [add_sub_cancel]
        refine posMax_le _ _ (le_max_right _ _) fun i => ?_
        have hL' : ∀ k, j ∉ S k := by simpa [allLow] using hL
        have hH : j ∉ oppH S i := by
          simp only [oppH, Finset.mem_biUnion, not_exists, not_and]
          exact fun k _ => hL' k
        rw [((flow37 a b p hab hp0 hp1 m (oppH S i)).2 (S i) j).2.1 (hL' i) hH, low_card]
        refine (phi_mono a b p hab hp0 hp1 (numLow S) ?_).trans (le_max_left _ _)
        exact Finset.le_sup (f := exclCount S) (Finset.mem_univ i)
      · rw [add_zero]
        refine posMax_le _ _ hb.le fun i => ?_
        have hf := (flow37 a b p hab hp0 hp1 m (oppH S i)).2 (S i) j
        by_cases h1 : j ∈ S i
        · exact (hf.1 h1).le
        · by_cases h2 : j ∈ oppH S i
          · exact (hf.2.2 h1 h2).trans hab.le
          · rw [hf.2.1 h1 h2]
            exact (phi_le a b p ha hab hp0 hp1 _ _).trans hab.le
    refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    unfold numLow
    ring
  calc _ ≤ ∑ S : Fin n → Finset (Fin m), (∏ i, setPmf p m (S i)) *
        (((m : ℝ) - numLow S) * b +
          (numLow S : ℝ) * max (phi a b p (numLow S) (maxExcl S)) 0) :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (key S)
          (Finset.prod_nonneg fun i _ => (hpos _).le)
    _ = revFormula a b p n m := by
        unfold revFormula
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        have e : ∀ S : Fin n → Finset (Fin m), (∏ i, setPmf p m (S i)) *
            (((m : ℝ) - numLow S) * b) = m * b * (∏ i, setPmf p m (S i)) -
              b * ((∏ i, setPmf p m (S i)) * (numLow S : ℝ)) := fun S => by ring
        simp_rw [e]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, profile_sum, expect_low]
        ring

end L34

section L32
variable {n m : ℕ}

theorem mem_oppHigh (S : Fin n → Finset (Fin m)) (i : Fin n) (j : Fin m) :
    j ∈ oppHigh S i ↔ ∃ ℓ, ℓ ≠ i ∧ j ∈ S ℓ := by
  simp [oppHigh]

theorem mem_oppLow (S : Fin n → Finset (Fin m)) (i : Fin n) (j : Fin m) :
    j ∈ oppLow S i ↔ ∀ ℓ, ℓ ≠ i → j ∉ S ℓ := by
  simp [oppLow, oppHigh]

theorem mem_excl (S : Fin n → Finset (Fin m)) (i : Fin n) (j : Fin m) :
    j ∈ excl S i ↔ j ∈ S i ∧ ∀ ℓ, ℓ ≠ i → j ∉ S ℓ := by
  simp [excl]

theorem mem_allLow (S : Fin n → Finset (Fin m)) (j : Fin m) :
    j ∈ allLow S ↔ ∀ ℓ, j ∉ S ℓ := by
  simp [allLow]

theorem excl_eq (S : Fin n → Finset (Fin m)) (i : Fin n) (Q T : Finset (Fin m))
    (hQ : Q ⊆ oppHigh S i) (hT : T ⊆ oppLow S i) :
    excl (Function.update S i (Q ∪ T)) i = T := by
  ext j
  rw [mem_excl, Function.update_self, Finset.mem_union]
  constructor
  · rintro ⟨h | h, h2⟩
    · obtain ⟨ℓ, hℓ, hj⟩ := (mem_oppHigh S i j).1 (hQ h)
      have := h2 ℓ hℓ
      rw [Function.update_of_ne hℓ] at this
      exact absurd hj this
    · exact h
  · intro h
    refine ⟨Or.inr h, fun ℓ hℓ => ?_⟩
    rw [Function.update_of_ne hℓ]
    exact (mem_oppLow S i j).1 (hT h) ℓ hℓ

theorem allLow_eq (S : Fin n → Finset (Fin m)) (i : Fin n) (Q T : Finset (Fin m))
    (hQ : Q ⊆ oppHigh S i) :
    allLow (Function.update S i (Q ∪ T)) = oppLow S i \ T := by
  ext j
  rw [mem_allLow, Finset.mem_sdiff, mem_oppLow]
  constructor
  · intro h
    refine ⟨fun ℓ hℓ => ?_, fun hj => ?_⟩
    · have := h ℓ
      rwa [Function.update_of_ne hℓ] at this
    · have := h i
      rw [Function.update_self] at this
      exact this (Finset.mem_union_right _ hj)
  · rintro ⟨h1, h2⟩ ℓ
    by_cases hℓ : ℓ = i
    · subst hℓ
      rw [Function.update_self, Finset.mem_union, not_or]
      refine ⟨fun hj => ?_, h2⟩
      obtain ⟨k, hk, hj'⟩ := (mem_oppHigh S ℓ j).1 (hQ hj)
      exact h1 k hk hj'
    · rw [Function.update_of_ne hℓ]
      exact h1 ℓ hℓ

theorem excl_opp (S : Fin n → Finset (Fin m)) (i : Fin n) (Q T : Finset (Fin m))
    (hT : T ⊆ oppLow S i) (ℓ : Fin n) (hℓ : ℓ ≠ i) :
    excl (Function.update S i (Q ∪ T)) ℓ = onlyOpp S i ℓ \ Q := by
  ext j
  rw [mem_excl, Function.update_of_ne hℓ]
  simp only [onlyOpp, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
    and_true, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun k hk hj => ?_⟩, fun hj => ?_⟩
    · have := h2 k hk.1
      rw [Function.update_of_ne hk.2] at this
      exact this hj
    · have := h2 i hℓ.symm
      rw [Function.update_self] at this
      exact this (Finset.mem_union_left _ hj)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun k hk => ?_⟩
    by_cases hki : k = i
    · subst hki
      rw [Function.update_self, Finset.mem_union, not_or]
      exact ⟨h3, fun hj => (mem_oppLow S k j).1 (hT hj) ℓ hℓ h1⟩
    · rw [Function.update_of_ne hki]
      exact h2 k ⟨hk, hki⟩

theorem low_add (S : Fin n → Finset (Fin m)) (i : Fin n) (Q T : Finset (Fin m))
    (hQ : Q ⊆ oppHigh S i) (hT : T ⊆ oppLow S i) :
    numLow (Function.update S i (Q ∪ T)) + exclCount (Function.update S i (Q ∪ T)) i =
      (oppLow S i).card := by
  unfold numLow exclCount
  rw [allLow_eq S i Q T hQ, excl_eq S i Q T hQ hT]
  exact Finset.card_sdiff_add_card_eq_card hT

theorem Theta_eq (θ : ℕ → ℤ) (S : Fin n → Finset (Fin m)) (i : Fin n) (Q T : Finset (Fin m))
    (hQ : Q ⊆ oppHigh S i) (hT : T ⊆ oppLow S i) :
    Theta θ (Function.update S i (Q ∪ T)) i = ThetaQ θ S i Q := by
  unfold Theta ThetaQ
  congr 1
  rw [low_add S i Q T hQ hT]
  congr 1
  refine Finset.image_congr fun ℓ hℓ => ?_
  have hℓ' : ℓ ≠ i := by simpa using hℓ
  simp only [exclCount]
  rw [excl_opp S i Q T hT ℓ hℓ']

theorem Theta_le_iff (θ : ℕ → ℤ) (S : Fin n → Finset (Fin m)) (i : Fin n) (z : ℤ) :
    Theta θ S i ≤ z ↔ θ (numLow S + exclCount S i) ≤ z ∧
      ∀ ℓ, ℓ ≠ i → (exclCount S ℓ : ℤ) + (if ℓ < i then 1 else 0) ≤ z := by
  unfold Theta
  rw [Finset.max'_le_iff]
  simp

theorem getsLow_iff (θ : ℕ → ℤ) (S : Fin n → Finset (Fin m)) (i : Fin n) :
    GetsLow θ S i ↔ Theta θ S i ≤ exclCount S i := by
  rw [Theta_le_iff, GetsLow, and_comm]
  refine and_congr_right fun _ => ?_
  unfold IsFirst RankedBefore
  refine forall_congr' fun ℓ => ?_
  constructor
  · intro h hℓ
    push Not at h
    obtain ⟨h1, h2⟩ := h
    split_ifs with hl
    · have : exclCount S ℓ ≠ exclCount S i := fun he => absurd hl (not_lt.2 (h2 he))
      omega
    · omega
  · intro h
    by_cases hℓ : ℓ = i
    · subst hℓ; simp
    · have := h hℓ
      rintro (h1 | ⟨h1, h2⟩)
      · split_ifs at this <;> omega
      · rw [if_pos h2] at this; omega

theorem sum_setVal_sub (a b : ℝ) (S A : Finset (Fin m)) :
    ∑ j ∈ A, setVal a b S j = a * A.card + (b - a) * (A ∩ S).card := by
  unfold setVal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_mem_eq_inter]
  ring

theorem lem32 (a b : ℝ) (θ : ℕ → ℤ)
    (S : Fin n → Finset (Fin m)) (i : Fin n) :
    (∀ Q T : Finset (Fin m), Q ⊆ oppHigh S i → T ⊆ oppLow S i →
      let S' := Function.update S i (Q ∪ T)
      ((T.card : ℤ) < ThetaQ θ S i Q →
        alloc θ S' i = T ∪ (Q ∩ unclaimed S' i) ∧
        payment a b θ S' i = b * (alloc θ S' i).card) ∧
      (ThetaQ θ S i Q ≤ (T.card : ℤ) →
        alloc θ S' i = oppLow S i ∪ Q ∧
        payment a b θ S' i =
          a * (oppLow S i).card + b * Q.card + (b - a) * (ThetaQ θ S i Q : ℝ))) ∧
    ∀ Q Q' : Finset (Fin m), Q ⊆ oppHigh S i → Q' ⊆ oppHigh S i →
      ThetaQ θ S i Q ≤ ThetaQ θ S i Q' + ((Q' \ Q).card : ℤ) := by
  constructor
  · intro Q T hQ hT S'
    have hTh : Theta θ S' i = ThetaQ θ S i Q := Theta_eq θ S i Q T hQ hT
    have hE : exclCount S' i = T.card := by
      simp only [exclCount, S']; rw [excl_eq S i Q T hQ hT]
    have hSi : S' i = Q ∪ T := Function.update_self ..
    have hG := getsLow_iff θ S' i
    rw [hTh, hE] at hG
    constructor
    · intro hlt
      have hA : alloc θ S' i = T ∪ (Q ∩ unclaimed S' i) := by
        unfold alloc
        rw [if_neg (fun h => absurd (hG.1 h) (not_le.2 hlt)), Finset.union_empty, hSi,
          Finset.union_inter_distrib_right, Finset.union_comm]
        congr 1
        rw [Finset.inter_eq_left]
        intro j hj
        simp only [unclaimed, Finset.mem_filter, Finset.mem_univ, true_and]
        intro ℓ hℓ
        have hne : ℓ ≠ i := by
          rintro rfl
          simp [RankedBefore] at hℓ
        simp only [S']
        rw [Function.update_of_ne hne]
        exact (mem_oppLow S i j).1 (hT hj) ℓ hne
      refine ⟨hA, ?_⟩
      unfold payment
      rw [hTh, hE, max_eq_right (by omega), sum_setVal_sub]
      have hsub : alloc θ S' i ∩ S' i = alloc θ S' i := by
        rw [Finset.inter_eq_left, hA, hSi]
        exact Finset.union_subset Finset.subset_union_right
          (Finset.inter_subset_left.trans Finset.subset_union_left)
      rw [hsub]
      push_cast
      ring
    · intro hle
      have hg : GetsLow θ S' i := hG.2 hle
      have hU : unclaimed S' i = Finset.univ := by
        ext j
        simp only [unclaimed, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact fun ℓ hℓ => absurd hℓ (hg.1 ℓ)
      have hA : alloc θ S' i = oppLow S i ∪ Q := by
        unfold alloc
        rw [if_pos hg, hU, Finset.inter_univ, hSi]
        simp only [S']
        rw [allLow_eq S i Q T hQ]
        rw [Finset.union_assoc, Finset.union_sdiff_of_subset hT, Finset.union_comm]
      refine ⟨hA, ?_⟩
      have hdis : Disjoint (oppLow S i) Q :=
        Finset.disjoint_of_subset_right hQ Finset.sdiff_disjoint
      have hdisT : Disjoint Q T := (Finset.disjoint_of_subset_left hT hdis).symm
      unfold payment
      rw [hTh, hE, max_eq_left (by omega), sum_setVal_sub, hA, hSi]
      have hint : (oppLow S i ∪ Q) ∩ (Q ∪ T) = Q ∪ T := by
        rw [Finset.inter_eq_right]
        exact Finset.union_subset Finset.subset_union_right (hT.trans Finset.subset_union_left)
      rw [hint, Finset.card_union_of_disjoint hdis, Finset.card_union_of_disjoint hdisT]
      push_cast
      ring
  · intro Q Q' _ _
    unfold ThetaQ
    rw [Finset.max'_le_iff]
    intro y hy
    rw [Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨ℓ, hℓ, rfl⟩
    · have := Finset.le_max' _ _ (Finset.mem_insert_self (θ (oppLow S i).card)
        ((Finset.univ.erase i).image
          (fun ℓ => ((onlyOpp S i ℓ \ Q').card : ℤ) + if ℓ < i then 1 else 0)))
      have h0 : (0 : ℤ) ≤ ((Q' \ Q).card : ℤ) := by positivity
      linarith
    · have := Finset.le_max' _ _ (Finset.mem_insert_of_mem (b := θ (oppLow S i).card)
        (Finset.mem_image_of_mem
          (fun ℓ => ((onlyOpp S i ℓ \ Q').card : ℤ) + if ℓ < i then 1 else 0) hℓ))
      have hc : (onlyOpp S i ℓ \ Q).card ≤ (onlyOpp S i ℓ \ Q').card + (Q' \ Q).card := by
        refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
        intro j hj
        simp only [Finset.mem_union, Finset.mem_sdiff] at hj ⊢
        tauto
      have hc' : ((onlyOpp S i ℓ \ Q).card : ℤ) ≤
        (onlyOpp S i ℓ \ Q').card + (Q' \ Q).card := by exact_mod_cast hc
      linarith


theorem ranked_total (S : Fin n → Finset (Fin m)) (i i' : Fin n) (h : i ≠ i') :
    RankedBefore S i i' ∨ RankedBefore S i' i := by
  unfold RankedBefore
  rcases lt_trichotomy (exclCount S i) (exclCount S i') with h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · rcases lt_or_gt_of_ne h with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inl (Or.inl h1)

theorem alloc_disj (θ : ℕ → ℤ) (S : Fin n → Finset (Fin m)) (i i' : Fin n) (j : Fin m)
    (h : RankedBefore S i i') (h1 : j ∈ alloc θ S i) (h2 : j ∈ alloc θ S i') : False := by
  unfold alloc at h1 h2
  rw [Finset.mem_union, Finset.mem_inter] at h1 h2
  rcases h2 with ⟨h2, h3⟩ | h2
  · simp only [unclaimed, Finset.mem_filter, Finset.mem_univ, true_and] at h3
    rcases h1 with ⟨h1, -⟩ | h1
    · exact h3 i h h1
    · split_ifs at h1 with hg
      · exact (mem_allLow S j).1 h1 i' h2
      · simp at h1
  · split_ifs at h2 with hg
    · exact hg.1 i h
    · simp at h2

theorem sum_alloc (a b : ℝ) (w A : Finset (Fin m)) :
    ∑ j, setVal a b w j * (if j ∈ A then (1 : ℝ) else 0) =
      a * A.card + (b - a) * (A ∩ w).card := by
  rw [← sum_setVal_sub]
  simp

theorem split_type (S : Fin n → Finset (Fin m)) (i : Fin n) (w : Finset (Fin m)) :
    (w ∩ oppHigh S i) ⊆ oppHigh S i ∧ (w ∩ oppLow S i) ⊆ oppLow S i ∧
      (w ∩ oppHigh S i) ∪ (w ∩ oppLow S i) = w := by
  refine ⟨Finset.inter_subset_right, Finset.inter_subset_right, ?_⟩
  rw [← Finset.inter_union_distrib_left, oppLow,
    Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.inter_univ]

theorem payoff_eq (a b p : ℝ) (θ : ℕ → ℤ) (S : Fin n → Finset (Fin m)) (i : Fin n)
    (w t : Finset (Fin m)) :
    (auction a b θ : Mechanism (Finset (Fin m)) n m).payoff (twoPoint a b p m) i S w t =
      a * (alloc θ (Function.update S i t) i).card +
        (b - a) * (alloc θ (Function.update S i t) i ∩ w).card -
        payment a b θ (Function.update S i t) i := by
  unfold Mechanism.payoff
  simp only [auction, twoPoint]
  rw [sum_alloc]

theorem payoff_le (a b p : ℝ) (hab : a < b) (θ : ℕ → ℤ)
    (S : Fin n → Finset (Fin m)) (i : Fin n) (w t : Finset (Fin m)) :
    (auction a b θ : Mechanism (Finset (Fin m)) n m).payoff (twoPoint a b p m) i S w t ≤
      max ((b - a) * (((w ∩ oppLow S i).card : ℝ) - (ThetaQ θ S i (w ∩ oppHigh S i) : ℝ))) 0 := by
  obtain ⟨h1, h2, h3⟩ := split_type S i t
  have key := (lem32 a b θ S i).1 _ _ h1 h2
  rw [h3] at key
  rw [payoff_eq]
  set Q' := t ∩ oppHigh S i
  set T' := t ∩ oppLow S i
  have hba : 0 < b - a := sub_pos.2 hab
  rcases lt_or_ge (T'.card : ℤ) (ThetaQ θ S i Q') with hlt | hge
  · refine le_max_of_le_right ?_
    rw [(key.1 hlt).2]
    have : ((alloc θ (Function.update S i t) i ∩ w).card : ℝ) ≤
        (alloc θ (Function.update S i t) i).card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    nlinarith
  · refine le_max_of_le_left ?_
    rw [(key.2 hge).2, (key.2 hge).1]
    have hdis : Disjoint (oppLow S i) (oppHigh S i) := Finset.sdiff_disjoint
    have c1 : (oppLow S i ∪ Q').card = (oppLow S i).card + Q'.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right h1 hdis)
    have c2 : ((oppLow S i ∪ Q') ∩ w).card = (w ∩ oppLow S i).card + (Q' ∩ w).card := by
      rw [Finset.union_inter_distrib_right, Finset.inter_comm (oppLow S i)]
      refine Finset.card_union_of_disjoint ?_
      exact Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right (Finset.inter_subset_left.trans h1) hdis)
    have c3 : (Q' ∩ w).card + (Q' \ (w ∩ oppHigh S i)).card = Q'.card := by
      rw [← Finset.card_inter_add_card_sdiff Q' w]
      congr 2
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨x, y⟩; exact ⟨x, fun z => y ⟨z, h1 x⟩⟩
      · rintro ⟨x, y⟩; exact ⟨x, fun z => y z.1⟩
    have c4 := (lem32 a b θ S i).2 (w ∩ oppHigh S i) Q' Finset.inter_subset_right h1
    have c4' : (ThetaQ θ S i (w ∩ oppHigh S i) : ℝ) ≤
        ThetaQ θ S i Q' + ((Q' \ (w ∩ oppHigh S i)).card : ℝ) := by exact_mod_cast c4
    have c3' : ((Q' ∩ w).card : ℝ) + ((Q' \ (w ∩ oppHigh S i)).card : ℝ) = Q'.card := by
      exact_mod_cast c3
    rw [c1, c2]
    push_cast
    nlinarith

theorem util_eq (a b p : ℝ) (hab : a < b) (θ : ℕ → ℤ)
    (S : Fin n → Finset (Fin m)) (i : Fin n) (w : Finset (Fin m)) :
    (auction a b θ : Mechanism (Finset (Fin m)) n m).util (twoPoint a b p m) i S w =
      max ((b - a) * (((w ∩ oppLow S i).card : ℝ) - (ThetaQ θ S i (w ∩ oppHigh S i) : ℝ))) 0 := by
  obtain ⟨h1, h2, h3⟩ := split_type S i w
  have key := (lem32 a b θ S i).1 _ _ h1 h2
  rw [h3] at key
  unfold Mechanism.util
  rw [payoff_eq]
  set Q := w ∩ oppHigh S i
  set T := w ∩ oppLow S i
  have hba : 0 < b - a := sub_pos.2 hab
  rcases lt_or_ge (T.card : ℤ) (ThetaQ θ S i Q) with hlt | hge
  · have hr : (T.card : ℝ) < ThetaQ θ S i Q := by exact_mod_cast hlt
    rw [max_eq_right (by nlinarith), (key.1 hlt).2]
    have : alloc θ (Function.update S i w) i ∩ w = alloc θ (Function.update S i w) i := by
      rw [Finset.inter_eq_left, (key.1 hlt).1]
      exact Finset.union_subset Finset.inter_subset_left
        (Finset.inter_subset_left.trans Finset.inter_subset_left)
    rw [this]; ring
  · have hr : (ThetaQ θ S i Q : ℝ) ≤ T.card := by exact_mod_cast hge
    rw [max_eq_left (mul_nonneg hba.le (sub_nonneg.2 hr)), (key.2 hge).2, (key.2 hge).1]
    have hdis : Disjoint (oppLow S i) (oppHigh S i) := Finset.sdiff_disjoint
    have c1 : (oppLow S i ∪ Q).card = (oppLow S i).card + Q.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right h1 hdis)
    have c2 : (oppLow S i ∪ Q) ∩ w = T ∪ Q := by
      rw [Finset.union_inter_distrib_right, Finset.inter_comm (oppLow S i)]
      congr 1
      exact Finset.inter_eq_left.2 Finset.inter_subset_left
    have c3 : (T ∪ Q).card = T.card + Q.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left h2
        (Finset.disjoint_of_subset_right h1 hdis))
    rw [c1, c2, c3]
    push_cast
    ring

theorem prop35 (n m : ℕ) (a b p : ℝ) (ha : 0 < a) (hab : a < b) (θ : ℕ → ℤ) (hθ0 : θ 0 = 0)
    (hθ : ∀ d : ℕ, 1 ≤ d → d ≤ m → 0 ≤ θ d ∧ θ d ≤ (d : ℤ)) :
    (auction a b θ : Mechanism (Finset (Fin m)) n m).Deterministic ∧
    (auction a b θ : Mechanism (Finset (Fin m)) n m).Feasible ∧
    (auction a b θ : Mechanism (Finset (Fin m)) n m).DSIC_IR (twoPoint a b p m) ∧
    ∀ (S : Fin n → Finset (Fin m)) (i : Fin n),
      0 ≤ (auction a b θ : Mechanism (Finset (Fin m)) n m).s S i := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro S i j
    simp only [auction]
    split_ifs <;> simp
  · intro S i j
    simp only [auction]
    split_ifs <;> simp
  · intro S j
    simp only [auction]
    rw [Finset.sum_boole]
    have : (Finset.univ.filter (fun i => j ∈ alloc θ S i)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi i' hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      by_contra hne
      rcases ranked_total S i i' hne with h | h
      · exact alloc_disj θ S i i' j h hi hi'
      · exact alloc_disj θ S i' i j h hi' hi
    exact_mod_cast this
  · intro i S t t'
    rw [util_eq a b p hab]
    exact payoff_le a b p hab θ S i t' t
  · intro i S t
    rw [util_eq a b p hab]
    exact le_max_right _ _
  · intro S i
    simp only [auction]
    obtain ⟨h1, h2, h3⟩ := split_type S i (S i)
    have key := (lem32 a b θ S i).1 _ _ h1 h2
    rw [h3, Function.update_eq_self] at key
    have hb : 0 < b := ha.trans hab
    have hba : 0 < b - a := sub_pos.2 hab
    rcases lt_or_ge ((S i ∩ oppLow S i).card : ℤ) (ThetaQ θ S i (S i ∩ oppHigh S i)) with hlt | hge
    · rw [(key.1 hlt).2]; positivity
    · rw [(key.2 hge).2]
      have hd : (oppLow S i).card ≤ m := by simpa using Finset.card_le_univ (oppLow S i)
      have h0 : 0 ≤ θ (oppLow S i).card := by
        rcases Nat.eq_zero_or_pos (oppLow S i).card with h | h
        · rw [h, hθ0]
        · exact (hθ _ h hd).1
      have hT : 0 ≤ ThetaQ θ S i (S i ∩ oppHigh S i) :=
        h0.trans (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
      have hT' : (0 : ℝ) ≤ ThetaQ θ S i (S i ∩ oppHigh S i) := by exact_mod_cast hT
      positivity

end L32

section B4
open PowerSeries

theorem ps_deriv_prod {C : Type} [DecidableEq C] (s : Finset C) (f : C → PowerSeries ℝ) :
    d⁄dX ℝ (∏ c ∈ s, f c) = ∑ c ∈ s, d⁄dX ℝ (f c) * ∏ c' ∈ s.erase c, f c' := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, add_comm]
    congr 1
    · rw [mul_comm]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hac : a ≠ c := fun h => ha (h ▸ hc)
      rw [Finset.erase_insert_of_ne hac,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

/-- The exponential generating function of weights `u` with parameter `π`. -/
noncomputable def egf (π : ℝ) (u : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => u k * (π ^ k / (k.factorial : ℝ))

theorem egf_deriv (π : ℝ) (u : ℕ → ℝ) :
    d⁄dX ℝ (egf π u) = PowerSeries.C π * egf π (fun k => u (1 + k)) := by
  ext k
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  unfold egf
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  beta_reduce
  rw [add_comm 1 k, Nat.factorial_succ]
  have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  push_cast
  field_simp
  ring

theorem multinomial_egf {X C : Type} [Fintype X] [Fintype C] [DecidableEq C] (g : X → ℝ)
    (cat : X → C) (m : ℕ) : ∀ w : C → ℕ → ℝ,
    ∑ A : Fin m → X, (∏ j, g (A j)) * ∏ c, w c (∑ j, if cat (A j) = c then 1 else 0) =
      (m.factorial : ℝ) * PowerSeries.coeff m
        (∏ c, egf (∑ x, if cat x = c then g x else 0) (w c)) := by
  induction m with
  | zero =>
    intro w
    rw [Fintype.sum_unique]
    simp [egf, map_prod]
  | succ m ih =>
    intro w
    have hR : ((m + 1).factorial : ℝ) * PowerSeries.coeff (m + 1)
        (∏ c, egf (∑ x, if cat x = c then g x else 0) (w c)) =
        ∑ c0, (∑ x, if cat x = c0 then g x else 0) * ((m.factorial : ℝ) * PowerSeries.coeff m
          (∏ c, egf (∑ x, if cat x = c then g x else 0)
            (fun k => w c ((if c0 = c then 1 else 0) + k)))) := by
      have h1 := PowerSeries.coeff_derivative
        (∏ c, egf (∑ x, if cat x = c then g x else 0) (w c)) m
      rw [ps_deriv_prod, map_sum] at h1
      rw [Nat.factorial_succ]
      push_cast
      rw [show ((m : ℝ) + 1) * m.factorial * PowerSeries.coeff (m + 1)
        (∏ c, egf (∑ x, if cat x = c then g x else 0) (w c)) = m.factorial *
        (PowerSeries.coeff (m + 1)
        (∏ c, egf (∑ x, if cat x = c then g x else 0) (w c)) * ((m : ℝ) + 1)) by ring, ← h1,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c0 _ => ?_
      rw [egf_deriv, mul_assoc, PowerSeries.coeff_C_mul,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0)]
      have : ∏ c ∈ Finset.univ.erase c0, egf (∑ x, if cat x = c then g x else 0) (w c) =
          ∏ c ∈ Finset.univ.erase c0, egf (∑ x, if cat x = c then g x else 0)
            (fun k => w c ((if c0 = c then 1 else 0) + k)) := by
        refine Finset.prod_congr rfl fun c hc => ?_
        rw [if_neg (Finset.ne_of_mem_erase hc).symm]
        simp
      rw [this, if_pos rfl]
      ring
    rw [hR]
    simp_rw [← ih]
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => X)).sum_comp, Fintype.sum_prod_type]
    have hx : ∀ x : X, ∑ A : Fin m → X,
        (∏ j, g ((Fin.consEquiv (fun _ : Fin (m + 1) => X)) (x, A) j)) *
          ∏ c, w c (∑ j, if cat ((Fin.consEquiv (fun _ : Fin (m + 1) => X)) (x, A) j) = c
            then 1 else 0) =
        g x * ∑ A : Fin m → X, (∏ j, g (A j)) *
          ∏ c, w c ((if cat x = c then 1 else 0) + ∑ j, if cat (A j) = c then 1 else 0) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      ring
    refine (Finset.sum_congr rfl fun x _ => hx x).trans ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ (cat x), if_pos (Finset.mem_univ _)]

open Classical in
/-- Category of an item reported high by the buyers `A`: nobody, exactly one buyer, several. -/
noncomputable def cat {n : ℕ} (A : Finset (Fin n)) : Option (Option (Fin n)) :=
  if A = ∅ then none else if h : ∃ i, A = {i} then some (some h.choose) else some none

theorem cat_none {n : ℕ} (A : Finset (Fin n)) : cat A = none ↔ A = ∅ := by
  unfold cat; split_ifs <;> simp_all

theorem cat_single {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    cat A = some (some i) ↔ A = {i} := by
  unfold cat
  split_ifs with h1 h2
  · subst h1
    simp only [reduceCtorEq, false_iff]
    exact (Finset.singleton_ne_empty i).symm
  · have := h2.choose_spec
    constructor
    · intro h
      rw [Option.some_inj, Option.some_inj] at h
      rw [h] at this; exact this
    · intro h
      rw [Option.some_inj, Option.some_inj]
      exact (Finset.singleton_injective (h.symm.trans this)).symm
  · simp only [Option.some_inj, reduceCtorEq, false_iff]
    exact fun h => h2 ⟨i, h⟩

/-- Transposition: a profile as the family of sets of buyers reporting each item. -/
def flipEquiv (n m : ℕ) : (Fin m → Finset (Fin n)) ≃ (Fin n → Finset (Fin m)) where
  toFun A i := Finset.univ.filter (fun j => i ∈ A j)
  invFun S j := Finset.univ.filter (fun i => j ∈ S i)
  left_inv A := by ext; simp
  right_inv S := by ext; simp

theorem flip_pmf (p : ℝ) (n m : ℕ) (A : Fin m → Finset (Fin n)) :
    ∏ i, setPmf p m (flipEquiv n m A i) = ∏ j, setPmf p n (A j) := by
  simp_rw [setPmf_prod]
  rw [Finset.prod_comm]
  simp [flipEquiv]

theorem flip_low (n m : ℕ) (A : Fin m → Finset (Fin n)) :
    numLow (flipEquiv n m A) = ∑ j, if cat (A j) = none then 1 else 0 := by
  rw [← Finset.card_filter]
  unfold numLow
  congr 1
  ext j
  simp [allLow, flipEquiv, cat_none, Finset.eq_empty_iff_forall_notMem]

theorem flip_excl (n m : ℕ) (A : Fin m → Finset (Fin n)) (i : Fin n) :
    exclCount (flipEquiv n m A) i = ∑ j, if cat (A j) = some (some i) then 1 else 0 := by
  rw [← Finset.card_filter]
  unfold exclCount
  congr 1
  ext j
  simp only [excl, flipEquiv, Equiv.coe_fn_mk, cat_single, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_erase, and_true, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    ext k
    rw [Finset.mem_singleton]
    constructor
    · intro hk; by_contra hne; exact h2 k hne hk
    · rintro rfl; exact h1
  · intro h
    rw [h]
    exact ⟨Finset.mem_singleton_self _, fun k hk hk' => hk (Finset.mem_singleton.1 hk')⟩

theorem mass_none (p : ℝ) (n : ℕ) :
    ∑ A : Finset (Fin n), (if cat A = none then setPmf p n A else 0) = p ^ n := by
  simp_rw [cat_none]
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  simp [setPmf]

theorem mass_single (p : ℝ) (n : ℕ) (i : Fin n) :
    ∑ A : Finset (Fin n), (if cat A = some (some i) then setPmf p n A else 0) =
      (1 - p) * p ^ (n - 1) := by
  simp_rw [cat_single]
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  simp [setPmf]
  ring

theorem mass_many (p : ℝ) (n : ℕ) :
    ∑ A : Finset (Fin n), (if cat A = some none then setPmf p n A else 0) =
      1 - p ^ n - n * (1 - p) * p ^ (n - 1) := by
  have h : ∑ c : Option (Option (Fin n)), ∑ A : Finset (Fin n),
      (if cat A = c then setPmf p n A else 0) = 1 := by
    rw [Finset.sum_comm, ← setPmf_sum p n]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (cat A), if_pos (Finset.mem_univ _)]
  rw [Fintype.sum_option, Fintype.sum_option, mass_none] at h
  simp_rw [mass_single] at h
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

theorem egf_trunc (π : ℝ) (K : ℕ) :
    egf π (fun k => if k < K then 1 else 0) = ((expTrunc π K : Polynomial ℝ) : PowerSeries ℝ) := by
  ext k
  unfold egf expTrunc
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs <;> simp

theorem egf_point (π : ℝ) (c : ℕ) :
    egf π (fun k => if k = c then 1 else 0) =
      PowerSeries.C (π ^ c / (c.factorial : ℝ)) * PowerSeries.X ^ c := by
  ext k
  unfold egf
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases h : k = c
  · subst h; simp
  · simp [h]

/-- `Pr[|L| = c, e_i < K for all i]`. -/
theorem joint_lt (p : ℝ) (n m c K : ℕ) (hc : c ≤ m) :
    ∑ S : Fin n → Finset (Fin m), (∏ i, setPmf p m (S i)) *
      (if numLow S = c ∧ ∀ i, exclCount S i < K then 1 else 0) =
      ((m.factorial : ℝ) * (p ^ n) ^ c / (c.factorial : ℝ)) *
        (expTrunc (1 - p ^ n - n * (1 - p) * p ^ (n - 1)) (m + 1) *
          expTrunc ((1 - p) * p ^ (n - 1)) K ^ n).coeff (m - c) := by
  let w : Option (Option (Fin n)) → ℕ → ℝ := fun o => match o with
    | none => fun k => if k = c then 1 else 0
    | some none => fun k => if k < m + 1 then 1 else 0
    | some (some _) => fun k => if k < K then 1 else 0
  have h := multinomial_egf (setPmf p n) (cat (n := n)) m w
  rw [Fintype.prod_option, Fintype.prod_option] at h
  simp only [w, mass_none, mass_many, mass_single, egf_trunc, egf_point] at h
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc (PowerSeries.C _),
    PowerSeries.coeff_C_mul, ← Polynomial.coe_pow, ← Polynomial.coe_mul,
    PowerSeries.coeff_X_pow_mul', if_pos hc, Polynomial.coeff_coe] at h
  rw [← (flipEquiv n m).sum_comp]
  refine Eq.trans ?_ (h.trans (by ring))
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [flip_pmf, flip_low]
  simp_rw [flip_excl]
  congr 1
  rw [Fintype.prod_option, Fintype.prod_option]
  simp only [w]
  have hlt : (∑ j, if cat (A j) = some none then 1 else 0) < m + 1 := by
    rw [← Finset.card_filter]
    have := Finset.card_le_univ (Finset.univ.filter (fun j => cat (A j) = some none))
    rw [Fintype.card_fin] at this
    omega
  rw [if_pos hlt, one_mul]
  by_cases h1 : (∑ j, if cat (A j) = none then 1 else 0) = c
  · by_cases h2 : ∀ i, (∑ j, if cat (A j) = some (some i) then 1 else 0) < K
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, one_mul, Finset.prod_eq_one fun i _ => if_pos (h2 i)]
    · rw [if_neg (fun h => h2 h.2)]
      push Not at h2
      obtain ⟨i, hi⟩ := h2
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (not_lt.2 hi)), mul_zero]
  · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]

theorem partB3 (n m : ℕ) (hn : 1 ≤ n) (p : ℝ) (c r : ℕ) (hc : c ≤ m) :
    lowMaxProb p n m c r =
        ((m.factorial : ℝ) * (p ^ n) ^ c / (c.factorial : ℝ)) *
          (expTrunc (1 - p ^ n - n * (1 - p) * p ^ (n - 1)) (m + 1) *
            (expTrunc ((1 - p) * p ^ (n - 1)) (r + 1) ^ n -
              expTrunc ((1 - p) * p ^ (n - 1)) r ^ n)).coeff (m - c) := by
  rw [mul_sub, Polynomial.coeff_sub, mul_sub, ← joint_lt p n m c (r + 1) hc,
    ← joint_lt p n m c r hc, ← Finset.sum_sub_distrib]
  unfold lowMaxProb
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← mul_sub]
  have a1 : (∀ i, exclCount S i < r + 1) ↔ maxExcl S ≤ r := by
    unfold maxExcl
    rw [Finset.sup_le_iff]
    simp [Nat.lt_succ_iff]
  have a2 : (∀ i, exclCount S i < r) ↔ maxExcl S < r := by
    unfold maxExcl
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp only [Nat.not_lt_zero, iff_false, not_forall, not_false_eq_true]
      exact ⟨⟨0, hn⟩, trivial⟩
    · rw [Finset.sup_lt_iff (by simpa using h)]
      simp
  simp only [a1, a2]
  by_cases h1 : numLow S = c
  · rcases lt_trichotomy (maxExcl S) r with h | h | h
    · rw [if_neg (fun h' => h.ne h'.2), if_pos ⟨h1, h.le⟩, if_pos ⟨h1, h⟩]; ring
    · rw [if_pos ⟨h1, h⟩, if_pos ⟨h1, h.le⟩, if_neg (fun h' => absurd h'.2 (by omega))]; ring
    · rw [if_neg (fun h' => absurd h'.2 (by omega)), if_neg (fun h' => absurd h'.2 (by omega)),
        if_neg (fun h' => absurd h'.2 (by omega))]; ring
  · rw [if_neg (fun h' => h1 h'.1), if_neg (fun h' => h1 h'.1), if_neg (fun h' => h1 h'.1)]; ring

theorem low_excl_le {n m : ℕ} (S : Fin n → Finset (Fin m)) : numLow S + maxExcl S ≤ m := by
  have hL : numLow S ≤ m := by
    unfold numLow
    simpa using Finset.card_le_univ (allLow S)
  have : maxExcl S ≤ m - numLow S := by
    unfold maxExcl
    refine Finset.sup_le fun i _ => ?_
    have hd : Disjoint (allLow S) (excl S i) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [allLow, excl, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
        not_exists] at h1 h2
      exact h1 i h2.1
    have := Finset.card_le_univ (allLow S ∪ excl S i)
    rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at this
    unfold exclCount
    unfold numLow
    omega
  omega

theorem partB2 (n m : ℕ) (a b p : ℝ) :
    revFormula a b p n m =
      m * b * (1 - p ^ n) +
        ∑ c ∈ Finset.Icc 1 m, ∑ r ∈ Finset.range (m - c + 1),
          (c : ℝ) * lowMaxProb p n m c r * max (phi a b p c r) 0 := by
  unfold revFormula
  congr 1
  unfold lowMaxProb
  have h1 : ∀ c r : ℕ, (c : ℝ) * (∑ S : Fin n → Finset (Fin m),
      if numLow S = c ∧ maxExcl S = r then ∏ i, setPmf p m (S i) else 0) *
        max (phi a b p c r) 0 =
      ∑ S : Fin n → Finset (Fin m), if numLow S = c ∧ maxExcl S = r then
        (∏ i, setPmf p m (S i)) * ((c : ℝ) * max (phi a b p c r) 0) else 0 := by
    intro c r
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> ring
  simp_rw [h1]
  have h2 : ∀ c, ∑ r ∈ Finset.range (m - c + 1), ∑ S : Fin n → Finset (Fin m),
      (if numLow S = c ∧ maxExcl S = r then
        (∏ i, setPmf p m (S i)) * ((c : ℝ) * max (phi a b p c r) 0) else 0) =
      ∑ S : Fin n → Finset (Fin m), ∑ r ∈ Finset.range (m - c + 1),
      (if numLow S = c ∧ maxExcl S = r then
        (∏ i, setPmf p m (S i)) * ((c : ℝ) * max (phi a b p c r) 0) else 0) :=
    fun c => Finset.sum_comm
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hle := low_excl_le S
  rcases Nat.eq_zero_or_pos (numLow S) with h0 | h0
  · rw [h0, Finset.sum_eq_zero]
    · simp
    · intro c hc
      have := (Finset.mem_Icc.1 hc).1
      exact Finset.sum_eq_zero fun r _ => if_neg (fun h => by omega)
  · rw [Finset.sum_eq_single_of_mem (numLow S) (Finset.mem_Icc.2 ⟨h0, by omega⟩),
      Finset.sum_eq_single_of_mem (maxExcl S) (Finset.mem_range.2 (by omega)),
      if_pos ⟨rfl, rfl⟩]
    · intro r _ hr
      exact if_neg (fun h => hr h.2.symm)
    · intro c _ hc
      exact Finset.sum_eq_zero fun r _ => if_neg (fun h => hc h.1.symm)

end B4
end PartA

section PartB
open scoped BigOperators
open IIDMultiItem.TwoPoint

section RevB
variable {n m : ℕ}

theorem binPmf_ratio (N : ℕ) (p : ℝ) (k : ℕ) (hk : k ≤ N) :
    binPmf N (1 - p) (k + 1) * (((k : ℝ) + 1) * p) =
      binPmf N (1 - p) k * (((N : ℝ) - k) * (1 - p)) := by
  unfold binPmf
  rw [sub_sub_cancel]
  rcases hk.eq_or_lt with rfl | hlt
  · simp
  · have h : ((N.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) = (N.choose k : ℕ) * ((N - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N k
    rw [Nat.cast_sub hk] at h
    rw [show N - k = (N - (k + 1)) + 1 by omega, pow_succ, pow_succ]
    linear_combination ((1 - p) ^ k * (1 - p) * p ^ (N - (k + 1)) * p) * h

theorem phi_step (a b p : ℝ) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1) (c r : ℕ) (hc : 1 ≤ c) :
    phi a b p (c + 1) r ≤ phi a b p c (r + 1) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  unfold phi
  rw [if_neg (by omega), if_neg (by omega), show c + 1 + r = c + (r + 1) by ring]
  set N := c + (r + 1) with hN
  have hNr : (N : ℝ) = c + r + 1 := by rw [hN]; push_cast; ring
  set s : ℝ := (c : ℝ) * (1 - p) / (((r : ℝ) + 1) * p) with hs
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hPr := binPmf_pos N (1 - p) hq0 hq1 r (by omega)
  have hP1 : binPmf N (1 - p) (r + 1) =
      binPmf N (1 - p) r * (((c : ℝ) + 1) * (1 - p)) / (((r : ℝ) + 1) * p) := by
    have := binPmf_ratio N p r (by omega)
    rw [eq_div_iff (by positivity), this, hNr]; ring
  have hGt : binGt N (1 - p) (r + 1) ≤ s * binGt N (1 - p) r := by
    unfold binGt
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ', if_neg (by omega), add_zero,
      Finset.sum_range_succ, mul_add, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_) (le_add_of_nonneg_right ?_)
    · have hkN : k < N := Finset.mem_range.1 hk
      by_cases h : r < k
      · rw [if_pos (by omega), if_pos h]
        have h1 := binPmf_ratio N p k hkN.le
        have h2 := binPmf_pos N (1 - p) hq0 hq1 k hkN.le
        have h3 : (r : ℝ) + 1 ≤ k := by exact_mod_cast h
        have h4 : binPmf N (1 - p) (k + 1) =
            binPmf N (1 - p) k * (((N : ℝ) - k) * (1 - p)) / (((k : ℝ) + 1) * p) := by
          rw [eq_div_iff (by positivity), h1]
        rw [h4, hs, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : ((N : ℝ) - k) * ((r : ℝ) + 1) ≤ c * ((k : ℝ) + 1) := by
          have : (N : ℝ) - k ≤ c := by rw [hNr]; linarith
          nlinarith
        calc binPmf N (1 - p) k * (((N : ℝ) - k) * (1 - p)) * (((r : ℝ) + 1) * p)
            = (binPmf N (1 - p) k * (1 - p) * p) * (((N : ℝ) - k) * ((r : ℝ) + 1)) := by ring
          _ ≤ (binPmf N (1 - p) k * (1 - p) * p) * (c * ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = _ := by ring
      · rw [if_neg (by omega), if_neg h, mul_zero]
    · have : 0 ≤ s := by rw [hs]; positivity
      refine mul_nonneg this ?_
      split_ifs
      · exact binPmf_nonneg _ _ hq0.le hq1.le _
      · exact le_rfl
  have h5 : 0 < b - a := sub_pos.2 hab
  refine sub_le_sub_left ?_ a
  have hP1pos : 0 < binPmf N (1 - p) (r + 1) := binPmf_pos N (1 - p) hq0 hq1 _ (by omega)
  calc (b - a) * binGt N (1 - p) (r + 1) / (↑c * binPmf N (1 - p) (r + 1))
      ≤ (b - a) * (s * binGt N (1 - p) r) / (↑c * binPmf N (1 - p) (r + 1)) := by gcongr
    _ = _ := by
        rw [hP1, hs]
        push_cast
        field_simp

theorem phi_chain (a b p : ℝ) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1) (d k : ℕ) :
    ∀ j, k + j < d → phi a b p (d - k) k ≤ phi a b p (d - (k + j)) (k + j) := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    intro h
    refine (ih (by omega)).trans ?_
    have := phi_step a b p hab hp0 hp1 (d - (k + (j + 1))) (k + j) (by omega)
    rw [show d - (k + (j + 1)) + 1 = d - (k + j) by omega] at this
    exact this

theorem reserve_nonneg (a b p : ℝ) (d : ℕ) : 0 ≤ reserveStar a b p d := by
  unfold reserveStar; positivity

theorem reserve_le_self (a b p : ℝ) (d : ℕ) : reserveStar a b p d ≤ (d : ℤ) := by
  unfold reserveStar
  exact_mod_cast Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem reserve_le_iff' (a b p : ℝ) (d t : ℕ) :
    reserveStar a b p d ≤ (t : ℤ) ↔ d ≤ t ∨ ∃ k, k ≤ t ∧ k < d ∧ 0 < phi a b p (d - k) k := by
  unfold reserveStar
  rw [Nat.cast_le]
  constructor
  · intro h
    have hm := Finset.min'_mem (insert d ((Finset.range d).filter
      (fun k => 0 < phi a b p (d - k) k))) (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.1 hm with h1 | h1
    · left; rw [h1] at h; exact h
    · right
      rw [Finset.mem_filter, Finset.mem_range] at h1
      exact ⟨_, h, h1.1, h1.2⟩
  · rintro (h | ⟨k, h1, h2, h3⟩)
    · exact (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans h
    · exact (Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, h3⟩))).trans h1

theorem reserve_le_iff (a b p : ℝ) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1) (c e : ℕ)
    (hc : 1 ≤ c) : reserveStar a b p (c + e) ≤ (e : ℤ) ↔ 0 < phi a b p c e := by
  rw [reserve_le_iff']
  constructor
  · rintro (h | ⟨k, h1, h2, h3⟩)
    · omega
    · refine h3.trans_le ?_
      have := phi_chain a b p hab hp0 hp1 (c + e) k (e - k) (by omega)
      rwa [show k + (e - k) = e by omega, Nat.add_sub_cancel] at this
  · intro h
    exact Or.inr ⟨e, le_rfl, by omega, by rwa [Nat.add_sub_cancel]⟩

theorem first_exists (S : Fin n → Finset (Fin m)) (R : Finset (Fin n)) (hR : R.Nonempty) :
    ∃ i ∈ R, ∀ ℓ ∈ R, ¬ RankedBefore S ℓ i := by
  obtain ⟨i0, h0, hmax⟩ := Finset.exists_max_image R (exclCount S) hR
  have hne : (R.filter (fun i => exclCount S i = exclCount S i0)).Nonempty :=
    ⟨i0, Finset.mem_filter.2 ⟨h0, rfl⟩⟩
  have hm := Finset.min'_mem _ hne
  have hm' := Finset.mem_filter.1 hm
  refine ⟨_, hm'.1, fun ℓ hℓ h => ?_⟩
  rcases h with h | ⟨h1, h2⟩
  · rw [hm'.2] at h
    exact absurd (hmax ℓ hℓ) (not_le.2 h)
  · rw [hm'.2] at h1
    exact absurd (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hℓ, h1⟩)) (not_le.2 h2)

theorem ThetaQ_nonneg (θ : ℕ → ℤ) (hθ : ∀ d, 0 ≤ θ d) (S : Fin n → Finset (Fin m)) (i : Fin n)
    (Q : Finset (Fin m)) : 0 ≤ ThetaQ θ S i Q :=
  (hθ _).trans (Finset.le_max' _ _ (Finset.mem_insert_self _ _))

theorem tight (a b p : ℝ) (hab : a < b) (θ : ℕ → ℤ) (hθ : ∀ d, 0 ≤ θ d) (i : Fin n)
    (S : Fin n → Finset (Fin m)) :
    (auction a b θ : Mechanism (Finset (Fin m)) n m).TightOn (twoPoint a b p m) i S
      (countFlow p m (oppHigh S i)) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hdis : Disjoint (oppLow S i) (oppHigh S i) := Finset.sdiff_disjoint
  have hlow : ∀ j, j ∈ oppLow S i ↔ j ∉ oppHigh S i := fun j => by simp [oppLow]
  constructor
  · intro t' t ht
    simp only [countFlow] at ht
    obtain ⟨j, hj, rfl⟩ := ic_ne_zero p _ t' t ht.ne'
    rw [ic_insert p _ t j hj] at ht
    obtain ⟨h1, h2, h3⟩ := split_type S i t
    have key := (lem32 a b θ S i).1 _ _ h1 h2
    rw [h3] at key
    rw [util_eq a b p hab, payoff_eq]
    by_cases hH : j ∈ oppHigh S i
    · rw [if_neg (not_not.2 hH)] at ht
      have hS : t ⊆ oppHigh S i := by
        by_contra h; rw [if_neg h] at ht; exact lt_irrefl _ ht
      have e1 : t ∩ oppHigh S i = t := Finset.inter_eq_left.2 hS
      have e2 : t ∩ oppLow S i = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left hS hdis.symm)
      have e3 : insert j t ∩ oppLow S i = ∅ := Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left (Finset.insert_subset hH hS) hdis.symm)
      rw [e1, e2, Finset.card_empty] at key
      rw [e3, Finset.card_empty]
      have hT := ThetaQ_nonneg θ hθ S i (insert j t ∩ oppHigh S i)
      have hT' : (0 : ℝ) ≤ ThetaQ θ S i (insert j t ∩ oppHigh S i) := by exact_mod_cast hT
      rw [max_eq_right (by push_cast; nlinarith)]
      rcases lt_or_ge (0 : ℤ) (ThetaQ θ S i t) with hlt | hge
      · have k1 := key.1 (by simpa using hlt)
        rw [k1.2]
        have : alloc θ (Function.update S i t) i ∩ insert j t = alloc θ (Function.update S i t) i := by
          rw [Finset.inter_eq_left, k1.1, Finset.empty_union]
          exact Finset.inter_subset_left.trans (Finset.subset_insert _ _)
        rw [this]; ring
      · have k1 := key.2 (by simpa using hge)
        have h0 : ThetaQ θ S i t = 0 := le_antisymm hge (ThetaQ_nonneg θ hθ S i t)
        rw [k1.2, h0, k1.1]
        have c1 : (oppLow S i ∪ t).card = (oppLow S i).card + t.card :=
          Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hS hdis)
        have c2 : (oppLow S i ∪ t) ∩ insert j t = t := by
          ext k
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ⟨h | h, h' | h'⟩
            · subst h'; exact absurd hH ((hlow k).1 h)
            · exact h'
            · exact h
            · exact h
          · exact fun h => ⟨Or.inr h, Or.inr h⟩
        rw [c1, c2]; push_cast; ring
    · have hjD : j ∈ oppLow S i := (hlow j).2 hH
      have e1 : insert j t ∩ oppHigh S i = t ∩ oppHigh S i := Finset.insert_inter_of_notMem hH
      have e2 : (insert j t ∩ oppLow S i).card = (t ∩ oppLow S i).card + 1 := by
        rw [Finset.insert_inter_of_mem hjD, Finset.card_insert_of_notMem]
        exact fun h => hj (Finset.mem_inter.1 h).1
      rw [e1, e2]
      rcases lt_or_ge ((t ∩ oppLow S i).card : ℤ) (ThetaQ θ S i (t ∩ oppHigh S i)) with hlt | hge
      · have k1 := key.1 hlt
        have hr : ((t ∩ oppLow S i).card : ℝ) + 1 ≤ ThetaQ θ S i (t ∩ oppHigh S i) := by
          exact_mod_cast hlt
        rw [max_eq_right (by push_cast; nlinarith), k1.2]
        have : alloc θ (Function.update S i t) i ∩ insert j t = alloc θ (Function.update S i t) i := by
          rw [Finset.inter_eq_left, k1.1]
          refine (Finset.union_subset Finset.inter_subset_left
            (Finset.inter_subset_left.trans Finset.inter_subset_left)).trans
            (Finset.subset_insert _ _)
        rw [this]; ring
      · have k1 := key.2 hge
        have hr : (ThetaQ θ S i (t ∩ oppHigh S i) : ℝ) ≤ (t ∩ oppLow S i).card := by
          exact_mod_cast hge
        rw [max_eq_left (mul_nonneg hba.le (by push_cast; linarith)), k1.2, k1.1]
        have c1 : (oppLow S i ∪ t ∩ oppHigh S i).card =
            (oppLow S i).card + (t ∩ oppHigh S i).card :=
          Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right h1 hdis)
        have c2 : (oppLow S i ∪ t ∩ oppHigh S i) ∩ insert j t =
            (insert j t ∩ oppLow S i) ∪ (t ∩ oppHigh S i) := by
          rw [← e1, Finset.union_inter_distrib_right, Finset.inter_comm (oppLow S i)]
          congr 1
          exact Finset.inter_eq_left.2 Finset.inter_subset_left
        have c3 : ((insert j t ∩ oppLow S i) ∪ (t ∩ oppHigh S i)).card =
            (t ∩ oppLow S i).card + 1 + (t ∩ oppHigh S i).card := by
          rw [Finset.card_union_of_disjoint, e2]
          exact Finset.disjoint_of_subset_left Finset.inter_subset_right
            (Finset.disjoint_of_subset_right h1 hdis)
        rw [c1, c2, c3]; push_cast; ring
  · intro t ht
    simp only [countFlow] at ht
    by_cases h : t = ∅
    · subst h
      rw [util_eq a b p hab]
      refine max_eq_right ?_
      have hT' : (0 : ℝ) ≤ ThetaQ θ S i (∅ ∩ oppHigh S i) := by
        exact_mod_cast ThetaQ_nonneg θ hθ S i _
      simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero] at hT' ⊢
      nlinarith
    · rw [if_neg h] at ht; exact absurd ht (lt_irrefl _)

theorem slack (hn : 1 ≤ n) (a b p : ℝ) (ha : 0 < a) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1)
    (S : Fin n → Finset (Fin m)) (j : Fin m) :
    (∑ i, (countFlow p m (oppH S i)).virtualValue (twoPoint a b p m) (S i) j *
        (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).x S i j =
      posMax (fun i => (countFlow p m (oppH S i)).virtualValue (twoPoint a b p m) (S i) j)) ∧
    posMax (fun i => (countFlow p m (oppH S i)).virtualValue (twoPoint a b p m) (S i) j) =
      b + (if j ∈ allLow S then (max (phi a b p (numLow S) (maxExcl S)) 0 - b) else 0) := by
  have hb : 0 < b := ha.trans hab
  have hvv := fun i => (flow37 a b p hab hp0 hp1 m (oppH S i)).2 (S i) j
  simp only [auction]
  by_cases hL : j ∈ allLow S
  · rw [if_pos hL, add_sub_cancel]
    have hL' : ∀ k, j ∉ S k := by simpa [allLow] using hL
    have hH : ∀ i, j ∉ oppH S i := by
      intro i
      simp only [oppH, Finset.mem_biUnion, not_exists, not_and]
      exact fun k _ => hL' k
    have hv : ∀ i, (countFlow p m (oppH S i)).virtualValue (twoPoint a b p m) (S i) j =
        phi a b p (numLow S) (exclCount S i) := by
      intro i
      rw [(hvv i).2.1 (hL' i) (hH i), low_card]; rfl
    simp_rw [hv]
    obtain ⟨i0, -, hi0⟩ := first_exists S Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hfirst : IsFirst S i0 := fun ℓ => hi0 ℓ (Finset.mem_univ _)
    have hmax : maxExcl S = exclCount S i0 := by
      refine le_antisymm (Finset.sup_le fun ℓ _ => ?_)
        (Finset.le_sup (f := exclCount S) (Finset.mem_univ i0))
      by_contra h
      exact hfirst ℓ (Or.inl (not_le.1 h))
    have hpm : posMax (fun i => phi a b p (numLow S) (exclCount S i)) =
        max (phi a b p (numLow S) (maxExcl S)) 0 := by
      refine le_antisymm (posMax_le _ _ (le_max_right _ _) fun i => ?_) (max_le ?_ (posMax_nonneg _))
      · exact (phi_mono a b p hab hp0 hp1 (numLow S)
          (Finset.le_sup (f := exclCount S) (Finset.mem_univ i))).trans (le_max_left _ _)
      · rw [hmax]; exact le_posMax (fun i => phi a b p (numLow S) (exclCount S i)) i0
    refine ⟨?_, hpm⟩
    rw [hpm, hmax]
    have hc : 1 ≤ numLow S := Finset.card_pos.2 ⟨j, hL⟩
    have hal : ∀ i, j ∈ alloc (reserveStar a b p) S i ↔ GetsLow (reserveStar a b p) S i := by
      intro i
      unfold alloc
      rw [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (h | h)
        · exact absurd h.1 (hL' i)
        · by_contra h'; rw [if_neg h'] at h; simp at h
      · intro h; right; rw [if_pos h]; exact hL
    have hothers : ∀ i, i ≠ i0 → j ∉ alloc (reserveStar a b p) S i := by
      intro i hi h
      rcases ranked_total S i i0 hi with h' | h'
      · exact hfirst i h'
      · exact ((hal i).1 h).1 i0 h'
    rw [Finset.sum_eq_single i0 (fun i _ hi => by rw [if_neg (hothers i hi), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hg : GetsLow (reserveStar a b p) S i0
    · rw [if_pos ((hal i0).2 hg), mul_one, max_eq_left]
      exact ((reserve_le_iff a b p hab hp0 hp1 _ _ hc).1 hg.2).le
    · rw [if_neg (fun h => hg ((hal i0).1 h)), mul_zero, max_eq_right]
      by_contra h
      exact hg ⟨hfirst, (reserve_le_iff a b p hab hp0 hp1 _ _ hc).2 (not_le.1 h)⟩
  · rw [if_neg hL, add_zero]
    have hR : (Finset.univ.filter (fun i => j ∈ S i)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      exact hL ((mem_allLow S j).2 fun ℓ => h (Finset.mem_univ ℓ))
    obtain ⟨i0, hi0, hf⟩ := first_exists S _ hR
    have hj0 : j ∈ S i0 := (Finset.mem_filter.1 hi0).2
    have hpm : posMax (fun i => (countFlow p m (oppH S i)).virtualValue (twoPoint a b p m) (S i) j)
        = b := by
      refine le_antisymm (posMax_le _ _ hb.le fun i => ?_) ?_
      · have hf := hvv i
        by_cases h1 : j ∈ S i
        · exact (hf.1 h1).le
        · by_cases h2 : j ∈ oppH S i
          · exact (hf.2.2 h1 h2).trans hab.le
          · rw [hf.2.1 h1 h2]
            exact (phi_le a b p ha hab hp0 hp1 _ _).trans hab.le
      · exact ((hvv i0).1 hj0).symm.le.trans (le_posMax (fun i =>
          (countFlow p m (oppH S i)).virtualValue (twoPoint a b p m) (S i) j) i0)
    refine ⟨?_, hpm⟩
    rw [hpm]
    have hal0 : j ∈ alloc (reserveStar a b p) S i0 := by
      unfold alloc
      refine Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hj0, ?_⟩)
      simp only [unclaimed, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun ℓ hℓ hjℓ => hf ℓ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjℓ⟩) hℓ
    have hothers : ∀ i, i ≠ i0 → j ∉ alloc (reserveStar a b p) S i := by
      intro i hi h
      rcases ranked_total S i i0 hi with h' | h'
      · exact alloc_disj _ S i i0 j h' h hal0
      · exact alloc_disj _ S i0 i j h' hal0 h
    rw [Finset.sum_eq_single i0 (fun i _ hi => by rw [if_neg (hothers i hi), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), if_pos hal0, mul_one]
    exact (hvv i0).1 hj0

theorem rev_eq (n m : ℕ) (hn : 1 ≤ n) (a b p : ℝ) (ha : 0 < a) (hab : a < b) (hp0 : 0 < p)
    (hp1 : p < 1) :
    (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).Rev (twoPoint a b p m) =
      revFormula a b p n m := by
  have hq : 0 < 1 - p := by linarith
  have hpos : ∀ S : Finset (Fin m), 0 < setPmf p m S := by
    intro S; unfold setPmf; positivity
  have hprior : (twoPoint a b p m).IsPrior := ⟨hpos, setPmf_sum p m⟩
  have h35 := prop35 n m a b p ha hab (reserveStar a b p)
    (le_antisymm (by simpa using reserve_le_self a b p 0) (reserve_nonneg a b p 0))
    (fun d _ _ => ⟨reserve_nonneg a b p d, reserve_le_self a b p d⟩)
  have h := (cor24 (twoPoint a b p m) hprior _ h35.2.1 h35.2.2.1
    (fun i S => countFlow p m (oppH S i))
    (fun i S => (flow37 a b p hab hp0 hp1 m _).1)
    (fun i S t => by simp only [oppH_update])).2
    (fun i S => tight a b p hab _ (reserve_nonneg a b p) i S)
    (fun S j => (slack hn a b p ha hab hp0 hp1 S j).1)
  rw [h]
  have key : ∀ S : Fin n → Finset (Fin m),
      ∑ j, posMax (fun i => (countFlow p m (oppH S i)).virtualValue (twoPoint a b p m) (S i) j) =
        ((m : ℝ) - numLow S) * b + (numLow S : ℝ) * max (phi a b p (numLow S) (maxExcl S)) 0 := by
    intro S
    rw [Finset.sum_congr rfl fun j _ => (slack hn a b p ha hab hp0 hp1 S j).2]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    unfold numLow
    ring
  simp_rw [key]
  unfold revFormula
  simp only [twoPoint]
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  have e : ∀ S : Fin n → Finset (Fin m), (∏ i, setPmf p m (S i)) *
      (((m : ℝ) - numLow S) * b) = m * b * (∏ i, setPmf p m (S i)) -
        b * ((∏ i, setPmf p m (S i)) * (numLow S : ℝ)) := fun S => by ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, profile_sum, expect_low]
  ring

theorem partA (n m : ℕ) (hn : 1 ≤ n) (a b p : ℝ) (ha : 0 < a) (hab : a < b) (hp0 : 0 < p)
    (hp1 : p < 1) :
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).Deterministic ∧
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).Feasible ∧
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).DSIC_IR
        (twoPoint a b p m) ∧
      (∀ (S : Fin n → Finset (Fin m)) (i : Fin n),
        0 ≤ (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).s S i) ∧
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).Rev (twoPoint a b p m) =
        revFormula a b p n m ∧
      IsGreatest (Mechanism.admissibleRevenues (twoPoint a b p m) n) (revFormula a b p n m) := by
  have h35 := prop35 n m a b p ha hab (reserveStar a b p)
    (le_antisymm (by simpa using reserve_le_self a b p 0) (reserve_nonneg a b p 0))
    (fun d _ _ => ⟨reserve_nonneg a b p d, reserve_le_self a b p d⟩)
  have hr := rev_eq n m hn a b p ha hab hp0 hp1
  refine ⟨h35.1, h35.2.1, h35.2.2.1, h35.2.2.2, hr, ⟨_, h35.2.1, h35.2.2.1, hr⟩, ?_⟩
  rintro x ⟨M, hM, hIC, rfl⟩
  exact lem34 n m a b p ha hab hp0 hp1 M hM hIC

end RevB
end PartB

section PartE
open scoped BigOperators
open IIDMultiItem.TwoPoint HypergraphUnreliability.FPRAS

namespace TPAlg

/-! ### From a list function to a bit machine -/

theorem poly_of_pt {α : Type} {dom : α → Prop} {inp out : α → List Bool}
    {F : List Bool → List Bool} (hF : PT F bE bE) (h : ∀ x, dom x → F (inp x) = out x) :
    PolyComputesIn dom inp out (fun x => (inp x).length) := by
  obtain ⟨c, hc⟩ := _root_.finite_tm2_inline hF
  refine ⟨⟨c.toTM2ComputableAux, hc⟩, c.time, fun x hx => ⟨?_⟩⟩
  have := c.outputsFun (inp x)
  rw [show F (inp x) = out x from h x hx] at this
  exact this

theorem realRatCode_cast (q : ℚ) : realRatCode (q : ℝ) = ratCode q := by
  unfold realRatCode
  have h : ∃ r : ℚ, (r : ℝ) = (q : ℝ) := ⟨q, rfl⟩
  rw [dif_pos h]
  congr 1
  exact_mod_cast Classical.choose_spec h

/-! ### Parsing -/

theorem ones_rep (k : ℕ) (r : List Bool) : ones (List.replicate k true ++ false :: r) = k := by
  unfold ones
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, List.idxOf_cons_ne _ (by simp), ih]

theorem aft_rep (k : ℕ) (r : List Bool) : aft (List.replicate k true ++ false :: r) = r := by
  unfold aft
  rw [ones_rep, show List.replicate k true ++ false :: r = (List.replicate k true ++ [false]) ++ r
    by simp]
  exact List.drop_left' (by simp)

theorem ones_unary (k : ℕ) (r : List Bool) : ones (unaryCode k ++ r) = k := by
  unfold unaryCode; simpa using ones_rep k r
theorem aft_unary (k : ℕ) (r : List Bool) : aft (unaryCode k ++ r) = r := by
  unfold unaryCode; simpa using aft_rep k r

theorem natCode_app (x : ℕ) (r : List Bool) : natCode x ++ r =
    List.replicate (Nat.bits x).length true ++ false :: (Nat.bits x ++ r) := by
  unfold natCode; simp

theorem natV_code (x : ℕ) (r : List Bool) : natV (natCode x ++ r) = x := by
  unfold natV
  rw [natCode_app, ones_rep, aft_rep, List.take_left]
  exact Nat.foldr_bit_bits x
theorem natR_code (x : ℕ) (r : List Bool) : natR (natCode x ++ r) = r := by
  unfold natR
  rw [natCode_app, ones_rep, aft_rep, List.drop_left]

section parse
variable (x : ValueInput) (r : List Bool)

theorem enc_eq : x.encode ++ r = unaryCode x.n ++ (unaryCode x.m ++ (natCode x.a.num ++
    (natCode x.a.den ++ (natCode x.b.num ++ (natCode x.b.den ++ (natCode x.p.num ++
      (natCode x.p.den ++ r))))))) := by
  simp only [ValueInput.encode, fracCode, List.append_assoc]

theorem p_n : nI (x.encode ++ r) = x.n := by rw [enc_eq, nI, ones_unary]
theorem p_m : mI (x.encode ++ r) = x.m := by rw [enc_eq, mI, aft_unary, ones_unary]
theorem p_w2 : w2 (x.encode ++ r) = natCode x.a.num ++
    (natCode x.a.den ++ (natCode x.b.num ++ (natCode x.b.den ++ (natCode x.p.num ++
      (natCode x.p.den ++ r))))) := by rw [enc_eq, w2, aft_unary, aft_unary]
theorem p_w3 : w3 (x.encode ++ r) = natCode x.b.num ++ (natCode x.b.den ++ (natCode x.p.num ++
      (natCode x.p.den ++ r))) := by rw [w3, p_w2, natR_code, natR_code]
theorem p_w4 : w4 (x.encode ++ r) = natCode x.p.num ++ (natCode x.p.den ++ r) := by
  rw [w4, p_w3, natR_code, natR_code]
theorem p_w5 : w5 (x.encode ++ r) = r := by rw [w5, p_w4, natR_code, natR_code]
theorem p_a : aI (x.encode ++ r) = x.a.val := by
  rw [aI, p_w2, natV_code, natR_code, natV_code]; rfl
theorem p_b : bI (x.encode ++ r) = x.b.val := by
  rw [bI, p_w3, natV_code, natR_code, natV_code]; rfl
theorem p_P : PI (x.encode ++ r) = x.p.num := by rw [PI, p_w4, natV_code]
theorem p_N : NI (x.encode ++ r) = x.p.den := by rw [NI, p_w4, natR_code, natV_code]
end parse

theorem flat_getD (m : ℕ) : ∀ (l : List (List Bool)), (∀ row ∈ l, row.length = m) →
    ∀ i j, j < m → l.flatten.getD (i * m + j) false = (l.getD i []).getD j false := by
  intro l
  induction l with
  | nil => intro _ i j _; simp
  | cons a l ih =>
    intro h i j hj
    have ha : a.length = m := h a (by simp)
    cases i with
    | zero =>
      rw [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getD_append _ _ _ _ (by omega)]
      simp
    | succ i =>
      rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by rw [ha]; nlinarith), ha,
        show (i + 1) * m + j - m = i * m + j by
          rw [Nat.succ_mul]; omega, ih (fun row hr => h row (by simp [hr])) i j hj]
      simp

/-! ### Casting the rational formulas -/

theorem qs_cast (K : ℕ) (f : ℕ → ℚ) : ((qs K f : ℚ) : ℝ) = ∑ k ∈ Finset.range K, (f k : ℝ) := by
  unfold qs
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, Rat.cast_add, ih]
    simp

theorem ns_eq (K : ℕ) (f : ℕ → ℕ) : ns K f = ∑ k ∈ Finset.range K, f k := by
  unfold ns
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

theorem binQ_cast (N k : ℕ) (q : ℚ) (hk : k ≤ N) : ((binQ N q k : ℚ) : ℝ) = binPmf N (q : ℝ) k := by
  unfold binQ binPmf
  rw [Nat.cast_choose ℝ hk]
  push_cast
  rfl

theorem phiQ_cast (a b p : ℚ) (c r : ℕ) (hc : 1 ≤ c) :
    ((phiQ a b p c r : ℚ) : ℝ) = phi (a : ℝ) b p c r := by
  unfold phiQ phi binGt
  rw [if_neg (by omega), Finset.sum_filter]
  push_cast
  rw [qs_cast, binQ_cast _ _ _ (by omega)]
  push_cast
  congr 3
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ c + r := by have := Finset.mem_range.1 hk; omega
  by_cases h : r < k
  · simp only [h, decide_true, if_true]
    rw [binQ_cast _ _ _ hk']; push_cast; rfl
  · simp [h]

/-! ### Coefficients through one evaluation -/
open Polynomial

theorem coeff_le_eval_one (f : ℕ[X]) (j : ℕ) : f.coeff j ≤ f.eval 1 := by
  rw [Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases h : j ∈ Finset.range (f.natDegree + 1)
  · exact Finset.single_le_sum (f := fun i => f.coeff i) (fun _ _ => Nat.zero_le _) h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using h)]; exact Nat.zero_le _

theorem digit (M : ℕ) : ∀ (j : ℕ) (f : ℕ[X]), (∀ i, f.coeff i < M) →
    f.eval M / M ^ j % M = f.coeff j := by
  intro j
  induction j with
  | zero =>
    intro f hf
    have h := congrArg (Polynomial.eval M) (Polynomial.divX_mul_X_add f)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at h
    rw [pow_zero, Nat.div_one, ← h, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hf 0)]
  | succ j ih =>
    intro f hf
    have hM : 0 < M := (Nat.zero_le _).trans_lt (hf 0)
    have h := congrArg (Polynomial.eval M) (Polynomial.divX_mul_X_add f)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at h
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have h2 : f.eval M / M = f.divX.eval M := by
      rw [← h, mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt (hf 0), add_zero]
    rw [h2, ih f.divX (fun i => by rw [Polynomial.coeff_divX]; exact hf _),
      Polynomial.coeff_divX]

noncomputable def eP (m A K : ℕ) : ℕ[X] :=
  ∑ k ∈ Finset.range K, C (m.factorial / k.factorial * A ^ k) * X ^ k

theorem eP_eval (m A K x : ℕ) : (eP m A K).eval x = eE m A K x := by
  unfold eP eE
  rw [ns_eq, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

theorem hP_eval (n m A B K x : ℕ) :
    (eP m B (m + 1) * eP m A K ^ n).eval x = hE n m A B K x := by
  rw [Polynomial.eval_mul, Polynomial.eval_pow, eP_eval, eP_eval]; rfl

theorem cE_eq (n m A B K j : ℕ) : cE n m A B K j = (eP m B (m + 1) * eP m A K ^ n).coeff j := by
  unfold cE
  rw [← hP_eval, ← hP_eval]
  refine digit _ j _ fun i => ?_
  have := coeff_le_eval_one (eP m B (m + 1) * eP m A K ^ n) i
  omega

theorem trunc_eq (m A D K : ℕ) (hK : K ≤ m + 1) :
    expTrunc ((A : ℝ) / D) K = C (1 / (m.factorial : ℝ)) *
      ((eP m A K).map (Nat.castRingHom ℝ)).comp (C (1 / (D : ℝ)) * X) := by
  unfold expTrunc eP
  rw [Polynomial.map_sum, ← Polynomial.coe_compRingHom_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := by have := Finset.mem_range.1 hk; omega
  have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hk0 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  simp only [Polynomial.coe_compRingHom_apply, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C,
    Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [mul_pow, ← C_pow, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2
  simp only [Nat.coe_castRingHom]
  rw [Nat.cast_mul, Nat.cast_div (Nat.factorial_dvd_factorial hkm) hk0, Nat.cast_pow]
  field_simp
  rw [← mul_pow, mul_one_div]

theorem coef_real (n m A B D K j : ℕ) (hK : K ≤ m + 1) :
    (expTrunc ((B : ℝ) / D) (m + 1) * expTrunc ((A : ℝ) / D) K ^ n).coeff j =
      (cE n m A B K j : ℝ) / ((m.factorial : ℝ) ^ (n + 1) * (D : ℝ) ^ j) := by
  rw [trunc_eq m B D (m + 1) le_rfl, trunc_eq m A D K hK, cE_eq]
  have : C (1 / (m.factorial : ℝ)) * ((eP m B (m + 1)).map (Nat.castRingHom ℝ)).comp
        (C (1 / (D : ℝ)) * X) * (C (1 / (m.factorial : ℝ)) *
          ((eP m A K).map (Nat.castRingHom ℝ)).comp (C (1 / (D : ℝ)) * X)) ^ n =
      C ((1 / (m.factorial : ℝ)) ^ (n + 1)) *
        ((eP m B (m + 1) * eP m A K ^ n).map (Nat.castRingHom ℝ)).comp (C (1 / (D : ℝ)) * X) := by
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.mul_comp, Polynomial.pow_comp, C_pow]
    ring
  rw [this, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map]
  simp only [Nat.coe_castRingHom]
  rw [one_div, one_div, inv_pow, inv_pow]
  field_simp

theorem bern (P Q : ℕ) : ∀ n, P ^ n + n * (Q * P ^ (n - 1)) ≤ (P + Q) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (P + Q)]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      have : 0 ≤ (n + 1) * (Q * P ^ n) * Q := Nat.zero_le _
      push_cast
      ring_nf
      ring_nf at this
      nlinarith

theorem aN_real (n P N : ℕ) (hn : 1 ≤ n) (hN : 0 < N) (hPN : P ≤ N) :
    (1 - (P : ℝ) / N) * ((P : ℝ) / N) ^ (n - 1) = (aN n P N : ℝ) / ((N ^ n : ℕ) : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold aN
  rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_sub hPN]
  push_cast
  rw [div_pow, pow_succ]
  field_simp

theorem bN_real (n P N : ℕ) (hn : 1 ≤ n) (hN : 0 < N) (hPN : P ≤ N) :
    1 - ((P : ℝ) / N) ^ n - n * (1 - (P : ℝ) / N) * ((P : ℝ) / N) ^ (n - 1) =
      (bN n P N : ℝ) / ((N ^ n : ℕ) : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hb := bern P (N - P) n
  rw [Nat.add_sub_cancel' hPN] at hb
  have hb' : P ^ n + n * aN n P N ≤ N ^ n := hb
  unfold bN
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), mul_assoc, aN_real n P N hn hN hPN]
  push_cast
  rw [div_pow]
  field_simp

theorem varQ_cast (n m P N c r : ℕ) (hn : 1 ≤ n) (hN : 0 < N) (hPN : P ≤ N) (hc : c ≤ m)
    (hr : r ≤ m - c) (hc1 : 1 ≤ c) :
    ((varQ n m P N c r : ℚ) : ℝ) = lowMaxProb ((P : ℝ) / N) n m c r := by
  rw [partB3 n m hn _ c r hc, bN_real n P N hn hN hPN, aN_real n P N hn hN hPN, mul_sub,
    Polynomial.coeff_sub, coef_real _ _ _ _ _ _ _ (by omega), coef_real _ _ _ _ _ _ _ (by omega)]
  unfold varQ
  push_cast
  rw [div_pow, div_pow]
  ring

theorem valQ_cast (n m P N : ℕ) (a b : ℚ) (hn : 1 ≤ n) (hN : 0 < N) (hPN : P ≤ N) :
    ((valQ n m a b P N : ℚ) : ℝ) = revFormula (a : ℝ) b ((P : ℝ) / N) n m := by
  rw [partB2]
  unfold valQ
  push_cast
  rw [qs_cast]
  congr 1
  refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; have := Finset.mem_range.1 hk; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro k hk; have := Finset.mem_Icc.1 hk; exact Finset.mem_range.2 (by omega)
  · intro k _; exact Nat.add_sub_cancel _ _
  · intro k hk; have := Finset.mem_Icc.1 hk; exact Nat.sub_add_cancel this.1
  · intro k hk
    have hkm := Finset.mem_range.1 hk
    rw [qs_cast, show m - (k + 1) + 1 = m - k by omega]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.1 hr
    have h1 := varQ_cast n m P N (k + 1) r hn hN hPN (by omega) (by omega) (by omega)
    have h2 := phiQ_cast a b ((P : ℚ) / N) (k + 1) r (by omega)
    push_cast at h1 h2 ⊢
    rw [h1, h2]

theorem valF_ok (x : ValueInput) (hx : x.Valid) : valF x.encode = x.answer := by
  obtain ⟨hn, hm, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  have hN : x.p.num ≤ x.p.den := by
    have h3' : (0 : ℚ) < x.p.den := by exact_mod_cast h3
    have : (x.p.num : ℚ) / x.p.den < 1 := h7
    rw [div_lt_one h3'] at this
    exact_mod_cast this.le
  have e := List.append_nil x.encode
  unfold valF ValueInput.answer
  rw [← e, p_n, p_m, p_a, p_b, p_P, p_N, ← realRatCode_cast, valQ_cast _ _ _ _ _ _ hn h3 hN]
  congr 2
  unfold Frac.val
  push_cast
  rfl

/-! ### The outcome -/

theorem any_fin (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).any f = true) ↔ ∃ i : Fin n, f i = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨⟨i, List.mem_range.1 hi⟩, h⟩
  · rintro ⟨i, h⟩; exact ⟨i, List.mem_range.2 i.2, h⟩

theorem cnt_range (m : ℕ) (f : ℕ → Bool) :
    (List.range m).countP f = ((Finset.range m).filter (fun j => f j = true)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : f m = true
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]; simp [h]
    · rw [if_neg h]; simp [h]

theorem cnt_fin {m : ℕ} (f : ℕ → Bool) (A : Finset (Fin m)) (h : ∀ j : Fin m, f j = true ↔ j ∈ A) :
    (List.range m).countP f = A.card := by
  rw [cnt_range]
  refine (Finset.card_bij (fun (j : Fin m) _ => (j : ℕ)) ?_ ?_ ?_).symm
  · intro j hj; exact Finset.mem_filter.2 ⟨Finset.mem_range.2 j.2, (h j).2 hj⟩
  · intro i _ j _ hij; exact Fin.ext hij
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    exact ⟨⟨k, hk.1⟩, (h ⟨k, hk.1⟩).1 hk.2, rfl⟩

section outcome
variable {w : List Bool} {n m : ℕ} {S : Fin n → Finset (Fin m)} {a b p : ℚ}
  (hn : nI w = n) (hm : mI w = m)
  (hS : ∀ (i : Fin n) (j : Fin m), bitI w i j = true ↔ j ∈ S i)
include hn hm hS

omit hm in
theorem lowB_iff (j : Fin m) : lowB w j = true ↔ j ∈ allLow S := by
  unfold lowB
  rw [Bool.not_eq_true', ← Bool.not_eq_true, any_fin, hn, mem_allLow]
  simp only [hS, not_exists]

omit hm in
theorem exB_iff (i : Fin n) (j : Fin m) : exB w i j = true ↔ j ∈ excl S i := by
  unfold exB
  rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, any_fin, hn, mem_excl, hS]
  simp only [Bool.and_eq_true, hS, Bool.not_eq_true', decide_eq_false_iff_not, not_exists,
    not_and, Fin.val_inj, ne_eq]

theorem exI_eq (i : Fin n) : exI w i = exclCount S i := by
  unfold exI
  rw [hm]; exact cnt_fin _ _ (exB_iff hn hS i)

theorem loI_eq : loI w = numLow S := by
  unfold loI
  rw [hm]; exact cnt_fin _ _ (lowB_iff hn hS)

theorem rkB_iff (l i : Fin n) : rkB w l i = true ↔ RankedBefore S l i := by
  unfold rkB RankedBefore
  rw [exI_eq hn hm hS, exI_eq hn hm hS]
  simp [Bool.or_eq_true]

variable (ha : aI w = a) (hb : bI w = b) (hp : (PI w : ℚ) / NI w = p)
include ha hb hp

theorem thB_iff (i : Fin n) (t : ℕ) :
    thB w i t = true ↔ Theta (reserveStar (a : ℝ) b p) S i ≤ (t : ℤ) := by
  rw [Theta_le_iff, reserve_le_iff']
  unfold thB
  rw [Bool.and_eq_true, Bool.or_eq_true, exI_eq hn hm hS, loI_eq hn hm hS, decide_eq_true_iff,
    List.any_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, any_fin, hn]
  refine and_congr (or_congr Iff.rfl ?_) ?_
  · refine exists_congr fun k => ?_
    unfold phB
    rw [List.mem_range, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, ha, hb, hp,
      Nat.lt_succ_iff]
    refine and_congr_right fun _ => and_congr_right fun hk => ?_
    rw [← phiQ_cast a b p _ k (by omega)]
    exact Rat.cast_pos.symm
  · rw [not_exists]
    refine forall_congr' fun l => ?_
    rw [exI_eq hn hm hS]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      Fin.val_inj, not_and, not_not, Fin.val_fin_lt]
    refine imp_congr Iff.rfl ?_
    split_ifs <;> omega

theorem alB_iff (i : Fin n) (j : Fin m) :
    alB w i j = true ↔ j ∈ alloc (reserveStar (a : ℝ) b p) S i := by
  unfold alB alloc
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Finset.mem_union, Finset.mem_inter,
    thB_iff hn hm hS ha hb hp, lowB_iff hn hS, hS, Bool.not_eq_true', ← Bool.not_eq_true, any_fin,
    hn, exI_eq hn hm hS, ← getsLow_iff]
  refine or_congr (and_congr Iff.rfl ?_) ?_
  · simp only [unclaimed, Finset.mem_filter, Bool.and_eq_true, rkB_iff hn hm hS, hS, Finset.mem_univ, true_and, not_exists,
      not_and]
  · by_cases h : GetsLow (reserveStar (a : ℝ) b p) S i
    · simp [h]
    · simp [h]

theorem payQ_eq (i : Fin n) :
    ((payQ w i : ℚ) : ℝ) = payment (a : ℝ) b (reserveStar (a : ℝ) b p) S i := by
  unfold payQ payment
  rw [sum_setVal_sub, ha, hb, hm, cnt_fin (alB w i) _ (alB_iff hn hm hS ha hb hp i),
    cnt_fin (fun j => alB w i j && bitI w i j)
      (alloc (reserveStar (a : ℝ) b p) S i ∩ S i) (fun j => by
        rw [Bool.and_eq_true, alB_iff hn hm hS ha hb hp i j, hS, Finset.mem_inter]),
    cnt_range, exI_eq hn hm hS]
  have h0 : 0 ≤ Theta (reserveStar (a : ℝ) b p) S i :=
    (reserve_nonneg _ _ _ _).trans ((Theta_le_iff _ S i _).1 le_rfl).1
  have hc : ((((Finset.range (exclCount S i)).filter (fun t => thB w i t = true)).card : ℕ) : ℤ) =
      max ((exclCount S i : ℤ) - Theta (reserveStar (a : ℝ) b p) S i) 0 := by
    have : (Finset.range (exclCount S i)).filter (fun t => thB w i t = true) =
        Finset.Ico (Theta (reserveStar (a : ℝ) b p) S i).toNat (exclCount S i) := by
      ext t
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, thB_iff hn hm hS ha hb hp]
      omega
    rw [this, Nat.card_Ico]
    omega
  rw [← hc]
  push_cast
  ring
end outcome

theorem flatMap_fin {β : Type} (n : ℕ) (f : ℕ → List β) :
    (List.range n).flatMap f = (List.finRange n).flatMap (fun i : Fin n => f i) := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem map_fin {β : Type} (n : ℕ) (f : ℕ → β) :
    (List.range n).map f = (List.finRange n).map (fun i : Fin n => f i) := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl

open Classical in
theorem outF_gen {w : List Bool} {n m : ℕ} {S : Fin n → Finset (Fin m)} {a b p : ℚ}
    (hn : nI w = n) (hm : mI w = m)
    (hS : ∀ (i : Fin n) (j : Fin m), bitI w i j = true ↔ j ∈ S i)
    (ha : aI w = a) (hb : bI w = b) (hp : (PI w : ℚ) / NI w = p) :
    outF w = (List.finRange n).flatMap (fun i =>
      (List.finRange m).map (fun j =>
        decide (j ∈ alloc (reserveStar (a : ℝ) b p) S i)) ++
      realRatCode (payment (a : ℝ) b (reserveStar (a : ℝ) b p) S i)) := by
  unfold outF
  rw [hn, hm, flatMap_fin]
  refine List.flatMap_congr fun i _ => ?_
  rw [map_fin, ← payQ_eq hn hm hS ha hb hp i, realRatCode_cast]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [Bool.eq_iff_iff, alB_iff hn hm hS ha hb hp i j, decide_eq_true_iff]

theorem outF_ok (x : OutcomeInput) (hx : x.Valid) : outF x.encode = x.answer := by
  obtain ⟨hv, hl, hrow⟩ := hx
  have h0 : x.encode = x.toValueInput.encode ++ x.prof.flatten := rfl
  have hn : nI x.encode = x.n := by rw [h0]; exact p_n _ _
  have hm : mI x.encode = x.m := by rw [h0]; exact p_m _ _
  have ha : aI x.encode = x.a.val := by rw [h0]; exact p_a _ _
  have hb : bI x.encode = x.b.val := by rw [h0]; exact p_b _ _
  have hp : (PI x.encode : ℚ) / NI x.encode = x.p.val := by rw [h0, p_P, p_N]; rfl
  have h5 : w5 x.encode = x.prof.flatten := by rw [h0]; exact p_w5 _ _
  have hS : ∀ (i : Fin x.n) (j : Fin x.m), bitI x.encode i j = true ↔ j ∈ x.profile i := by
    intro i j
    unfold bitI
    rw [hm, h5, flat_getD x.m _ hrow _ _ j.2]
    simp [OutcomeInput.profile]
  exact outF_gen hn hm hS ha hb hp

theorem goal :
    (∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ (a b p : ℝ), 0 < a → a < b → 0 < p → p < 1 →
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).Deterministic ∧
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).Feasible ∧
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).DSIC_IR
        (twoPoint a b p m) ∧
      (∀ (S : Fin n → Finset (Fin m)) (i : Fin n),
        0 ≤ (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).s S i) ∧
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).Rev (twoPoint a b p m) =
        revFormula a b p n m ∧
      IsGreatest (Mechanism.admissibleRevenues (twoPoint a b p m) n) (revFormula a b p n m)) ∧
    PolyComputesIn OutcomeInput.Valid OutcomeInput.encode OutcomeInput.answer
      (fun x => x.encode.length) ∧
    PolyComputesIn ValueInput.Valid ValueInput.encode ValueInput.answer
      (fun x => x.encode.length) :=
  ⟨fun n m hn _ a b p ha hab hp0 hp1 => partA n m hn a b p ha hab hp0 hp1,
    poly_of_pt pt_outF outF_ok, poly_of_pt pt_valF valF_ok⟩

end TPAlg
end PartE

open HypergraphUnreliability.FPRAS
open IIDMultiItem.TwoPoint

theorem solution :
    (∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ (a b p : ℝ), 0 < a → a < b → 0 < p → p < 1 →
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).Deterministic ∧
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).Feasible ∧
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).DSIC_IR
        (twoPoint a b p m) ∧
      (∀ (S : Fin n → Finset (Fin m)) (i : Fin n),
        0 ≤ (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).s S i) ∧
      (auction a b (reserveStar a b p) : Mechanism (Finset (Fin m)) n m).Rev (twoPoint a b p m) =
        revFormula a b p n m ∧
      IsGreatest (Mechanism.admissibleRevenues (twoPoint a b p m) n) (revFormula a b p n m)) ∧
    PolyComputesIn OutcomeInput.Valid OutcomeInput.encode OutcomeInput.answer
      (fun x => x.encode.length) ∧
    PolyComputesIn ValueInput.Valid ValueInput.encode ValueInput.answer
      (fun x => x.encode.length) :=
  TPAlg.goal
