import Definitions.Def_TCS500_B_Geometry
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Combinatorics.Colex
import Mathlib.Computability.PartrecBasis

section

open Atlas500.B Turing StateTransition

namespace Fd29

section Wrap
variable {Γ : Type} [Inhabited Γ] [Fintype Γ]
variable {Λ : Type} [Inhabited Λ] [DecidableEq Λ]

noncomputable def phi (g1 g2 : Γ) (i : Fin (Fintype.card Γ + 3)) : Γ :=
  if h0 : i.val = 0 then default else if h1 : i.val = 1 then g1 else if h2 : i.val = 2 then g2 else
    (Fintype.equivFin Γ).symm ⟨i.val - 3, by have := i.isLt; omega⟩

noncomputable def psi (a : Γ) : Fin (Fintype.card Γ + 3) :=
  ⟨(Fintype.equivFin Γ a).val + 3, by have := (Fintype.equivFin Γ a).isLt; omega⟩

theorem phi_psi (g1 g2 a : Γ) : phi g1 g2 (psi a) = a := by
  unfold phi psi
  simp only [show ¬ ((Fintype.equivFin Γ a).val + 3 = 0) by omega,
    show ¬ ((Fintype.equivFin Γ a).val + 3 = 1) by omega,
    show ¬ ((Fintype.equivFin Γ a).val + 3 = 2) by omega, dite_false]
  simp

theorem phi_zero (g1 g2 : Γ) : phi g1 g2 (0 : Fin (Fintype.card Γ + 3)) = default := by
  simp [phi]

theorem phi_one (g1 g2 : Γ) : phi g1 g2 (1 : Fin (Fintype.card Γ + 3)) = g1 := by
  unfold phi
  have : (1 : Fin (Fintype.card Γ + 3)).val = 1 := by simp <;> exact Nat.mod_eq_of_lt (by omega)
  rw [dif_neg (by rw [this]; omega), dif_pos this]

theorem phi_two (g1 g2 : Γ) : phi g1 g2 (2 : Fin (Fintype.card Γ + 3)) = g2 := by
  unfold phi
  have : (2 : Fin (Fintype.card Γ + 3)).val = 2 := by simp <;> exact Nat.mod_eq_of_lt (by omega)
  rw [dif_neg (by rw [this]; omega), dif_neg (by rw [this]; omega), dif_pos this]

variable (S : Finset Λ)

noncomputable def idx (q : Λ) : Fin (S.card + 4 + 1) :=
  if h : q ∈ S then ⟨(S.equivFin ⟨q, h⟩).val + 5, by have := (S.equivFin ⟨q, h⟩).isLt; omega⟩
  else ⟨4, by omega⟩

noncomputable def st (q : Fin (S.card + 4 + 1)) (h : 5 ≤ q.val) : Λ :=
  (S.equivFin.symm ⟨q.val - 5, by have := q.isLt; omega⟩).1

theorem idx_ge (q : Λ) (hq : q ∈ S) : 5 ≤ (idx S q).val := by
  simp [idx, hq]

theorem st_idx (q : Λ) (hq : q ∈ S) (h : 5 ≤ (idx S q).val) : st S (idx S q) h = q := by
  unfold st
  have e : (⟨(idx S q).val - 5, by have := (idx S q).isLt; omega⟩ : Fin S.card) = S.equivFin ⟨q, hq⟩ := by
    ext; simp [idx, hq]
  rw [e]; simp

variable (M0 : TM0.Machine Γ Λ) (g1 g2 p1 p2 : Γ) (q0 : Λ) (rdF : Γ → Bool)

abbrev Act := Action (Fin (S.card + 4 + 1)) (Fin (Fintype.card Γ + 3)) (Fin (0+1))

noncomputable def act (q' : Λ) (s : TM0.Stmt Γ) (r : Fin (Fintype.card Γ + 3)) : Act (Γ := Γ) S :=
  match s with
  | .move .left => .step (idx S q') (fun _ => r) (fun _ => .left) none
  | .move .right => .step (idx S q') (fun _ => r) (fun _ => .right) none
  | .write a => .step (idx S q') (fun _ => psi a) (fun _ => .stay) none

noncomputable def body (o : Option (Λ × TM0.Stmt Γ)) (r : Fin (Fintype.card Γ + 3)) : Act (Γ := Γ) S :=
  match o with
  | none => .step ⟨3, by omega⟩ (fun _ => r) (fun _ => .right) none
  | some (q', s) => act S q' s r

noncomputable def tbl (q : Fin (S.card + 4 + 1)) (rd : Fin (0+1) → Fin (Fintype.card Γ + 3)) (_ : Bool) :
    Act (Γ := Γ) S :=
  if h : 5 ≤ q.val then body S (M0 (st S q h) (phi g1 g2 (rd 0))) (rd 0)
  else if q.val = 0 then .step ⟨1, by omega⟩ (fun _ => rd 0) (fun _ => .left) none
  else if q.val = 1 then .step ⟨2, by omega⟩ (fun _ => psi p1) (fun _ => .left) none
  else if q.val = 2 then .step (idx S q0) (fun _ => psi p2) (fun _ => .stay) none
  else if q.val = 3 then .step ⟨4, by omega⟩ (fun _ => rd 0) (fun _ => .stay)
    (some (rdF (phi g1 g2 (rd 0))))
  else .halt

noncomputable def W : TM := ⟨S.card + 4, Fintype.card Γ, 0, tbl S M0 g1 g2 p1 p2 q0 rdF⟩

theorem tbl_idx (q : Λ) (hq : q ∈ S) (rd b) :
    tbl S M0 g1 g2 p1 p2 q0 rdF (idx S q) rd b = body S (M0 q (phi g1 g2 (rd 0))) (rd 0) := by
  unfold tbl
  rw [dif_pos (idx_ge S q hq), st_idx S q hq]

end Wrap

/-! generic facts about `sim` -/

theorem sim_step {M : TM} (c : Config M) (t : ℕ) {next wr mv out}
    (h : M.table c.q (fun i => c.cells i (c.head i)) false = Action.step next wr mv out) :
    sim M (t+1) (fun _ => false) c = sim M t (fun _ => false)
      { q := next
        head := fun i => match mv i with
          | .left => c.head i - 1 | .stay => c.head i | .right => c.head i + 1
        cells := fun i j => if j = c.head i then wr i else c.cells i j
        revOutput := out.toList ++ c.revOutput } := by
  simp only [sim, h]; rfl

theorem sim_halt {M : TM} (c : Config M) (t : ℕ)
    (h : M.table c.q (fun i => c.cells i (c.head i)) false = Action.halt) :
    sim M (t+1) (fun _ => false) c = some c.revOutput.reverse := by
  simp only [sim, h]


def mvHead (m : Move) (x : ℤ) : ℤ :=
  match m with
  | .left => x - 1
  | .stay => x
  | .right => x + 1

def newC {M : TM} (c : Config M) (next : Fin (M.states + 1)) (wr : Fin (M.tapes + 1) → Fin (M.symbols + 3))
    (mv : Fin (M.tapes + 1) → Move) (out : Option Bool) : Config M :=
  ⟨next, fun i => mvHead (mv i) (c.head i), fun i j => if j = c.head i then wr i else c.cells i j,
    out.toList ++ c.revOutput⟩

theorem sim_stepC {M : TM} (c : Config M) (t : ℕ) {next wr mv out}
    (h : M.table c.q (fun i => c.cells i (c.head i)) false = Action.step next wr mv out) :
    sim M (t+1) (fun _ => false) c = sim M t (fun _ => false) (newC c next wr mv out) := by
  rw [sim_step c t h]; rfl

def initCell (Γ : Type) [Fintype Γ] (w : Word) (j : ℤ) : Fin (Fintype.card Γ + 3) :=
  if j ≥ 0 then (match w[j.toNat]? with | none => 0 | some false => 1 | some true => 2) else 0

noncomputable def frontCell {Γ : Type} [Fintype Γ] (p1 p2 : Γ) (w : Word) (j : ℤ) :
    Fin (Fintype.card Γ + 3) :=
  if j = -2 then psi p2 else if j = -1 then psi p1 else initCell Γ w j

section Wrap2
variable {Γ : Type} [Inhabited Γ] [Fintype Γ]
variable {Λ : Type} [Inhabited Λ] [DecidableEq Λ]
variable (S : Finset Λ) (M0 : TM0.Machine Γ Λ) (g1 g2 p1 p2 : Γ) (q0 : Λ) (rdF : Γ → Bool)

theorem W_table : (W S M0 g1 g2 p1 p2 q0 rdF).table = tbl S M0 g1 g2 p1 p2 q0 rdF := rfl

theorem tbl_0 (h) (rd b) : tbl S M0 g1 g2 p1 p2 q0 rdF ⟨0, h⟩ rd b =
    .step ⟨1, by omega⟩ (fun _ => rd 0) (fun _ => .left) none := by
  simp [tbl]

theorem tbl_1 (h) (rd b) : tbl S M0 g1 g2 p1 p2 q0 rdF ⟨1, h⟩ rd b =
    .step ⟨2, by omega⟩ (fun _ => psi p1) (fun _ => .left) none := by
  simp [tbl]

theorem tbl_2 (h) (rd b) : tbl S M0 g1 g2 p1 p2 q0 rdF ⟨2, h⟩ rd b =
    .step (idx S q0) (fun _ => psi p2) (fun _ => .stay) none := by
  simp [tbl]

theorem tbl_3 (h) (rd b) : tbl S M0 g1 g2 p1 p2 q0 rdF ⟨3, h⟩ rd b =
    .step ⟨4, by omega⟩ (fun _ => rd 0) (fun _ => .stay) (some (rdF (phi g1 g2 (rd 0)))) := by
  simp [tbl]

theorem tbl_4 (h) (rd b) : tbl S M0 g1 g2 p1 p2 q0 rdF ⟨4, h⟩ rd b = .halt := by
  simp [tbl]

def Rel (c : Config (W S M0 g1 g2 p1 p2 q0 rdF)) (d : TM0.Cfg Γ Λ) : Prop :=
  d.q ∈ S ∧ c.q = idx S d.q ∧ c.revOutput = [] ∧
    ∀ i : ℤ, phi g1 g2 (c.cells 0 (c.head 0 + i)) = d.Tape.nth i

theorem rel_step (hS : ∀ {q a q' s}, (q', s) ∈ M0 q a → q ∈ S → q' ∈ S)
    {c : Config (W S M0 g1 g2 p1 p2 q0 rdF)} {d d' : TM0.Cfg Γ Λ}
    (hr : Rel S M0 g1 g2 p1 p2 q0 rdF c d) (hs : d' ∈ TM0.step M0 d) :
    ∃ c', (∀ t, sim (W S M0 g1 g2 p1 p2 q0 rdF) (t+1) (fun _ => false) c =
      sim (W S M0 g1 g2 p1 p2 q0 rdF) t (fun _ => false) c') ∧
      Rel S M0 g1 g2 p1 p2 q0 rdF c' d' := by
  obtain ⟨hq, hcq, hout, hcell⟩ := hr
  obtain ⟨q, T⟩ := d
  simp only [TM0.step, Option.mem_def, Option.map_eq_some_iff] at hs
  obtain ⟨⟨q', s⟩, hM, rfl⟩ := hs
  dsimp only at hq hcq hcell
  have h0 : phi g1 g2 (c.cells 0 (c.head 0)) = T.head := by simpa using hcell 0
  have hq' : q' ∈ S := hS hM hq
  have htbl : (W S M0 g1 g2 p1 p2 q0 rdF).table c.q (fun i => c.cells i (c.head i)) false =
      act S q' s (c.cells 0 (c.head 0)) := by
    rw [W_table, hcq]
    refine (tbl_idx S M0 g1 g2 p1 p2 q0 rdF q hq _ false).trans ?_
    show body S (M0 q (phi g1 g2 (c.cells 0 (c.head 0)))) (c.cells 0 (c.head 0)) = _
    rw [h0, hM]; rfl
  have ecell : ∀ j, (if j = c.head 0 then c.cells 0 (c.head 0) else c.cells 0 j) = c.cells 0 j := by
    intro j; split_ifs with hj <;> simp [hj]
  rcases s with dir | a
  · rcases dir with _ | _
    · simp only [act] at htbl
      refine ⟨_, fun t => sim_stepC c t htbl, ?_⟩
      simp only [newC, mvHead]
      refine ⟨hq', rfl, by simp [hout], fun i => ?_⟩
      simp only [Tape.move_left_nth]
      rw [show c.head 0 - 1 + i = c.head 0 + (i - 1) by ring]
      simp only [ecell]
      exact hcell (i - 1)
    · simp only [act] at htbl
      refine ⟨_, fun t => sim_stepC c t htbl, ?_⟩
      simp only [newC, mvHead]
      refine ⟨hq', rfl, by simp [hout], fun i => ?_⟩
      simp only [Tape.move_right_nth]
      rw [show c.head 0 + 1 + i = c.head 0 + (i + 1) by ring]
      simp only [ecell]
      exact hcell (i + 1)
  · simp only [act] at htbl
    refine ⟨_, fun t => sim_stepC c t htbl, ?_⟩
    simp only [newC, mvHead]
    refine ⟨hq', rfl, by simp [hout], fun i => ?_⟩
    simp only [Tape.write_nth]
    by_cases hi : i = 0
    · subst hi; simp [phi_psi]
    · have : c.head 0 + i ≠ c.head 0 := by omega
      simp only [this, if_false, hi]
      exact hcell i

theorem rel_reaches (hS : ∀ {q a q' s}, (q', s) ∈ M0 q a → q ∈ S → q' ∈ S)
    {c : Config (W S M0 g1 g2 p1 p2 q0 rdF)} {d d' : TM0.Cfg Γ Λ}
    (hr : Rel S M0 g1 g2 p1 p2 q0 rdF c d) (h : Reaches (TM0.step M0) d d') :
    ∃ n c', (∀ t, sim (W S M0 g1 g2 p1 p2 q0 rdF) (t+n) (fun _ => false) c =
      sim (W S M0 g1 g2 p1 p2 q0 rdF) t (fun _ => false) c') ∧
      Rel S M0 g1 g2 p1 p2 q0 rdF c' d' := by
  induction h with
  | refl => exact ⟨0, c, fun t => rfl, hr⟩
  | tail _ hs ih =>
    obtain ⟨n, c1, h1, r1⟩ := ih
    obtain ⟨c2, h2, r2⟩ := rel_step S M0 g1 g2 p1 p2 q0 rdF hS r1 hs
    refine ⟨n+1, c2, fun t => ?_, r2⟩
    rw [show t + (n+1) = (t+1) + n by omega, h1, h2]

theorem rel_halt {c : Config (W S M0 g1 g2 p1 p2 q0 rdF)} {d : TM0.Cfg Γ Λ}
    (hr : Rel S M0 g1 g2 p1 p2 q0 rdF c d) (hn : M0 d.q d.Tape.head = none) (t : ℕ) :
    sim (W S M0 g1 g2 p1 p2 q0 rdF) (t+3) (fun _ => false) c = some [rdF (d.Tape.nth 1)] := by
  obtain ⟨hq, hcq, hout, hcell⟩ := hr
  have h0 : phi g1 g2 (c.cells 0 (c.head 0)) = d.Tape.head := by simpa using hcell 0
  have htbl : (W S M0 g1 g2 p1 p2 q0 rdF).table c.q (fun i => c.cells i (c.head i)) false =
      .step ⟨3, by show 3 < S.card + 4 + 1; omega⟩ (fun _ => c.cells 0 (c.head 0)) (fun _ => .right) none := by
    rw [W_table, hcq]
    refine (tbl_idx S M0 g1 g2 p1 p2 q0 rdF d.q hq _ false).trans ?_
    show body S (M0 d.q (phi g1 g2 (c.cells 0 (c.head 0)))) (c.cells 0 (c.head 0)) = _
    rw [h0, hn]; rfl
  rw [show t + 3 = (t + 2) + 1 by omega, sim_stepC c _ htbl]
  rw [show t + 2 = (t + 1) + 1 by omega, sim_stepC _ _ (by rw [W_table]; exact tbl_3 S M0 g1 g2 p1 p2 q0 rdF _ _ _)]
  rw [sim_halt _ _ (by rw [W_table]; exact tbl_4 S M0 g1 g2 p1 p2 q0 rdF _ _ _)]
  simp only [newC, mvHead]
  have e1 : ∀ x : ℤ, (x + 1 = x) ↔ False := fun x => ⟨fun h => by omega, False.elim⟩
  simp only [e1, if_false, hout, Option.toList, List.nil_append, List.append_nil,
    List.reverse_cons, List.reverse_nil]
  exact congrArg (fun x => some [rdF x]) (hcell 1)


theorem tbl_v0 (q : Fin (S.card + 4 + 1)) (hq : q.val = 0) (rd b) : tbl S M0 g1 g2 p1 p2 q0 rdF q rd b =
    .step ⟨1, by omega⟩ (fun _ => rd 0) (fun _ => .left) none := by
  simp [tbl, hq]

theorem tbl_v1 (q : Fin (S.card + 4 + 1)) (hq : q.val = 1) (rd b) : tbl S M0 g1 g2 p1 p2 q0 rdF q rd b =
    .step ⟨2, by omega⟩ (fun _ => psi p1) (fun _ => .left) none := by
  simp [tbl, hq]

theorem tbl_v2 (q : Fin (S.card + 4 + 1)) (hq : q.val = 2) (rd b) : tbl S M0 g1 g2 p1 p2 q0 rdF q rd b =
    .step (idx S q0) (fun _ => psi p2) (fun _ => .stay) none := by
  simp [tbl, hq]

theorem initial_cells (w : Word) (j : ℤ) :
    (initial (W S M0 g1 g2 p1 p2 q0 rdF) w).cells 0 j = initCell Γ w j := by
  simp only [initial, initCell, true_and]
  rfl

theorem front (w : Word) : ∃ c3 : Config (W S M0 g1 g2 p1 p2 q0 rdF),
    (∀ t, sim (W S M0 g1 g2 p1 p2 q0 rdF) (t+3) (fun _ => false) (initial (W S M0 g1 g2 p1 p2 q0 rdF) w)
      = sim (W S M0 g1 g2 p1 p2 q0 rdF) t (fun _ => false) c3) ∧
    c3.q = idx S q0 ∧ c3.revOutput = [] ∧ c3.head 0 = -2 ∧
    ∀ j, c3.cells 0 j = frontCell p1 p2 w j := by
  let c0 := initial (W S M0 g1 g2 p1 p2 q0 rdF) w
  have h1 : (W S M0 g1 g2 p1 p2 q0 rdF).table c0.q (fun i => c0.cells i (c0.head i)) false =
      .step ⟨1, by show 1 < S.card + 4 + 1; omega⟩ (fun _ => c0.cells 0 (c0.head 0)) (fun _ => .left) none := by
    rw [W_table]; exact tbl_v0 S M0 g1 g2 p1 p2 q0 rdF c0.q (by simp [c0, initial]) _ false
  let c1 := newC c0 ⟨1, by show 1 < S.card + 4 + 1; omega⟩ (fun _ => c0.cells 0 (c0.head 0)) (fun _ => .left) none
  have h2 : (W S M0 g1 g2 p1 p2 q0 rdF).table c1.q (fun i => c1.cells i (c1.head i)) false =
      .step ⟨2, by show 2 < S.card + 4 + 1; omega⟩ (fun _ => psi p1) (fun _ => .left) none := by
    rw [W_table]; exact tbl_v1 S M0 g1 g2 p1 p2 q0 rdF c1.q rfl _ false
  let c2 := newC c1 ⟨2, by show 2 < S.card + 4 + 1; omega⟩ (fun _ => psi p1) (fun _ => .left) none
  have h3 : (W S M0 g1 g2 p1 p2 q0 rdF).table c2.q (fun i => c2.cells i (c2.head i)) false =
      .step (idx S q0) (fun _ => psi p2) (fun _ => .stay) none := by
    rw [W_table]; exact tbl_v2 S M0 g1 g2 p1 p2 q0 rdF c2.q rfl _ false
  let c3 := newC c2 (idx S q0) (fun _ => psi p2) (fun _ => .stay) none
  have hh0 : c0.head 0 = 0 := rfl
  have hh1 : c1.head 0 = -1 := by simp [c1, newC, mvHead, hh0]
  have hh2 : c2.head 0 = -2 := by simp [c2, newC, mvHead, hh1]
  refine ⟨c3, fun t => ?_, rfl, ?_, ?_, fun j => ?_⟩
  · rw [show t + 3 = ((t + 1) + 1) + 1 from rfl, sim_stepC c0 _ h1, sim_stepC c1 _ h2, sim_stepC c2 _ h3]
  · simp [c3, c2, c1, c0, newC, initial]
  · simp [c3, newC, mvHead, hh2]
  · show (if j = c2.head 0 then psi p2 else (if j = c1.head 0 then psi p1 else
      (if j = c0.head 0 then c0.cells 0 (c0.head 0) else c0.cells 0 j))) = _
    rw [hh2, hh1, hh0, frontCell, ← initial_cells S M0 g1 g2 p1 p2 q0 rdF w j]
    by_cases e0 : j = 0
    · subst e0; simp [c0] <;> rfl
    · simp [e0, c0]

theorem wrap_run (hS : ∀ {q a q' s}, (q', s) ∈ M0 q a → q ∈ S → q' ∈ S) (hq0 : q0 ∈ S)
    (w : Word) (T0 : Tape Γ)
    (hT0 : ∀ i : ℤ, phi g1 g2 (frontCell p1 p2 w (-2 + i)) = T0.nth i)
    (d' : TM0.Cfg Γ Λ) (hreach : Reaches (TM0.step M0) ⟨q0, T0⟩ d')
    (hn : M0 d'.q d'.Tape.head = none) :
    ∃ t, det (W S M0 g1 g2 p1 p2 q0 rdF) w t = some [rdF (d'.Tape.nth 1)] := by
  obtain ⟨c3, hs3, hq3, ho3, hh3, hc3⟩ := front S M0 g1 g2 p1 p2 q0 rdF w
  have hr : Rel S M0 g1 g2 p1 p2 q0 rdF c3 ⟨q0, T0⟩ :=
    ⟨hq0, hq3, ho3, fun i => by rw [hh3, hc3]; exact hT0 i⟩
  obtain ⟨n, c', hsim, hr'⟩ := rel_reaches S M0 g1 g2 p1 p2 q0 rdF hS hr hreach
  refine ⟨(3 + n) + 3, ?_⟩
  unfold det
  rw [hs3, hsim, ← rel_halt S M0 g1 g2 p1 p2 q0 rdF hr' hn 0]

end Wrap2

end Fd29

end

section

open Atlas500.B Turing StateTransition Turing.PartrecToTM2 Turing.ToPartrec

namespace Fd29

instance instFintypeK' : Fintype K' :=
  ⟨{K'.main, K'.rev, K'.aux, K'.stack}, by intro x; cases x <;> simp⟩

abbrev G0 := TM2to1.Γ' K' (fun _ => Γ')

noncomputable def upd (a : Γ') : ∀ _ : K', Option Γ' := Function.update (fun _ => none) K'.main (some a)

noncomputable def gg1 : G0 := (false, upd Γ'.bit0)
noncomputable def gg2 : G0 := (false, upd Γ'.bit1)
noncomputable def pp1 : G0 := (false, upd Γ'.bit1)
noncomputable def pp2 : G0 := (true, upd Γ'.cons)
def rdG (a : G0) : Bool := decide (a.2 K'.main = some Γ'.bit1)

def bitOf (b : Bool) : Γ' := if b then Γ'.bit1 else Γ'.bit0

/-- the number whose binary expansion is `1 w₀ w₁ … w_{n-1}` -/
def nOf (w : Word) : ℕ := w.foldl (fun acc b => Nat.bit b acc) 1

theorem trNat_bit (b : Bool) (n : ℕ) (hn : 1 ≤ n) :
    trNat (Nat.bit b n) = bitOf b :: trNat n := by
  unfold trNat
  rw [← Num.ofNat'_eq, ← Num.ofNat'_eq, Num.ofNat'_bit]
  rcases h : Num.ofNat' n with _ | p
  · exfalso
    have h1 := Num.ofNat'_eq n
    rw [h] at h1
    have h2 := congrArg (fun x : Num => (x : ℕ)) h1
    simp only [Num.to_of_nat] at h2
    simp at h2
    omega
  · cases b <;> rfl

theorem trNat_one : trNat 1 = [Γ'.bit1] := by
  simp [trNat]; rfl

theorem foldl_bit_pos (w : Word) (acc : ℕ) (h : 1 ≤ acc) :
    1 ≤ w.foldl (fun acc b => Nat.bit b acc) acc := by
  induction w generalizing acc with
  | nil => simpa
  | cons b w ih =>
    simp only [List.foldl_cons]
    apply ih
    cases b <;> simp [Nat.bit] <;> omega

theorem trNat_foldl (w : Word) (acc : ℕ) (h : 1 ≤ acc) :
    trNat (w.foldl (fun acc b => Nat.bit b acc) acc) = w.reverse.map bitOf ++ trNat acc := by
  induction w generalizing acc with
  | nil => simp
  | cons b w ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by cases b <;> simp [Nat.bit] <;> omega), trNat_bit b acc h]
    simp

theorem trNat_nOf (w : Word) : trNat (nOf w) = w.reverse.map bitOf ++ [Γ'.bit1] := by
  rw [nOf, trNat_foldl w 1 le_rfl, trNat_one]

theorem trInit_nOf (w : Word) :
    TM2to1.trInit K'.main (trList [nOf w]) =
      pp2 :: pp1 :: w.map (fun b => if b then gg2 else gg1) := by
  simp only [TM2to1.trInit, trList, trNat_nOf]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.map_reverse, List.reverse_reverse]
  show ((true, upd Γ'.cons) : G0) :: List.map (fun a => ((false, upd a) : G0)) (Γ'.bit1 :: List.map bitOf w) = _
  rw [List.map_cons, List.map_map]
  congr 2
  apply List.map_congr_left
  intro b _
  cases b <;> rfl


theorem front_tape {Γ : Type} [Inhabited Γ] [Fintype Γ]
    (g1 g2 p1 p2 : Γ) (w : Word) (i : ℤ) :
    phi g1 g2 (frontCell p1 p2 w (-2 + i)) =
    (Tape.mk₁ (p2 :: p1 :: w.map (fun b => if b then g2 else g1))).nth i := by
  unfold frontCell
  rcases i with k | k
  · rcases k with _ | _ | k
    · simp [phi_psi, Tape.mk₁, Tape.mk₂]
    · split_ifs with h1 h2
      · exfalso; simp at h1 <;> omega
      · rw [phi_psi]
        show p1 = (Tape.mk₁ (p2 :: p1 :: w.map (fun b => if b then g2 else g1))).nth ((1 : ℕ) : ℤ)
        rw [Tape.mk₁, Tape.mk₂, Tape.mk'_nth_nat]
        simp
      · exfalso; apply h2; simp
    · split_ifs with h1 h2
      · exfalso; simp at h1 <;> omega
      · exfalso; simp at h2 <;> omega
      have e : (-2 : ℤ) + Int.ofNat (k + 1 + 1) = (k : ℤ) := by simp; omega
      rw [e]
      show _ = (Tape.mk₁ (p2 :: p1 :: w.map (fun b => if b then g2 else g1))).nth ((k + 2 : ℕ) : ℤ)
      rw [Tape.mk₁, Tape.mk₂, Tape.mk'_nth_nat, ListBlank.nth_mk]
      simp only [initCell, Int.toNat_natCast, ge_iff_le, Nat.cast_nonneg, if_true]
      rw [List.getI_cons_succ, List.getI_cons_succ]
      rcases h : w[k]? with _ | b
      · rw [List.getI_eq_default]
        · exact phi_zero g1 g2
        · simp only [List.length_map]
          exact List.getElem?_eq_none_iff.1 h
      · have hk : k < w.length := (List.getElem?_eq_some_iff.1 h).1
        rw [List.getI_eq_getElem _ (by simpa using hk), List.getElem_map]
        have hb : w[k] = b := (List.getElem?_eq_some_iff.1 h).2
        rw [hb]
        cases b
        · exact phi_one g1 g2
        · exact phi_two g1 g2
  · have e1 : ¬ ((-2 : ℤ) + Int.negSucc k = -2) := by omega
    have e2 : ¬ ((-2 : ℤ) + Int.negSucc k = -1) := by omega
    have e3 : ¬ ((-2 : ℤ) + Int.negSucc k ≥ 0) := by omega
    simp only [e1, e2, if_false, initCell, e3]
    rw [phi_zero]
    show default = (ListBlank.mk ([] : List Γ)).nth k
    simp

theorem readout (r : ℕ) (hr : r ≤ 1) (L : ListBlank (∀ k : K', Option Γ'))
    (hL : ∀ k, L.map (proj k) = ListBlank.mk ((K'.elim (trList [r]) [] [] [] k).map some).reverse) :
    rdG ((Tape.mk' ∅ (TM2to1.addBottom L)).nth 1) = decide (r = 1) := by
  have h1 : (Tape.mk' ∅ (TM2to1.addBottom L)).nth 1 = (TM2to1.addBottom L).nth 1 :=
    Tape.mk'_nth_nat _ _ 1
  rw [h1]
  unfold rdG
  rw [TM2to1.addBottom_nth_snd]
  have h2 := congrArg (fun l => ListBlank.nth l 1) (hL K'.main)
  simp only [ListBlank.nth_map] at h2
  change decide ((proj K'.main).f (L.nth 1) = some Γ'.bit1) = _
  rw [h2]
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · simp [K'.elim]
  · simp [K'.elim, trNat_one]

theorem exists_tm (c : Code) : ∃ M : TM, ∀ w r, c.eval [nOf w] = pure [r] → r ≤ 1 →
    ∃ t, det M w t = some [decide (r = 1)] := by
  classical
  letI : Inhabited PartrecToTM2.Λ' := ⟨trNormal c Cont'.halt⟩
  let M1 := TM2to1.tr (K := K') (Γ := fun _ => Γ') PartrecToTM2.tr
  have hs1 : TM1.Supports M1 (TM2to1.trSupp PartrecToTM2.tr (codeSupp c Cont'.halt)) :=
    TM2to1.tr_supports PartrecToTM2.tr (PartrecToTM2.tr_supports c Cont'.halt)
  have hs0 := TM1to0.tr_supports M1 hs1
  refine ⟨W (TM1to0.trStmts M1 (TM2to1.trSupp PartrecToTM2.tr (codeSupp c Cont'.halt)))
    (TM1to0.tr M1) gg1 gg2 pp1 pp2 default rdG, fun w r hr hr1 => ?_⟩
  have h2 : PartrecToTM2.halt [r] ∈ eval (TM2.step PartrecToTM2.tr) (PartrecToTM2.init c [nOf w]) := by
    rw [PartrecToTM2.tr_eval, hr]; simp; exact Part.mem_some _
  obtain ⟨hreach2, -⟩ := mem_eval.1 h2
  have hinit : PartrecToTM2.init c [nOf w] = (TM2.init K'.main (trList [nOf w]) : Cfg') := by
    unfold PartrecToTM2.init TM2.init
    congr 1
    funext k; cases k <;> rfl
  rw [hinit] at hreach2
  obtain ⟨b1, hb1, hreach1⟩ := tr_reaches (TM2to1.tr_respects PartrecToTM2.tr)
    (TM2to1.trCfg_init K'.main (trList [nOf w])) hreach2
  obtain ⟨b0, hb0, hreach0⟩ := tr_reaches (TM1to0.tr_respects M1)
    (a₂ := TM1to0.trCfg M1 (TM1.init (TM2to1.trInit K'.main (trList [nOf w])))) rfl hreach1
  obtain ⟨L, hL⟩ := hb1
  subst hb0
  obtain ⟨t, ht⟩ := wrap_run (TM1to0.trStmts M1 (TM2to1.trSupp PartrecToTM2.tr (codeSupp c Cont'.halt)))
    (TM1to0.tr M1) gg1 gg2 pp1 pp2 default rdG
    (fun h hq => Finset.mem_coe.1 (hs0.2 h (Finset.mem_coe.2 hq))) (Finset.mem_coe.1 hs0.1) w
    (Tape.mk₁ (TM2to1.trInit K'.main (trList [nOf w])))
    (fun i => by rw [trInit_nOf]; exact front_tape _ _ _ _ w i) _ hreach0 rfl
  exact ⟨t, by rw [ht]; congr; exact readout r hr1 L hL⟩

end Fd29

end

section

open Atlas500.B

namespace Fd29

def oddC (K : SC) : ℕ := (K.filter (fun A => A.card % 2 = 1)).card
def evenC (K : SC) : ℕ := (K.filter (fun A => A.card ≠ 0 ∧ A.card % 2 = 0)).card

theorem card_filter_erase' (K : SC) (A : Finset ℕ) (hA : A ∈ K) (p : Finset ℕ → Prop) [DecidablePred p] :
    (K.filter p).card = ((K.erase A).filter p).card + if p A then 1 else 0 := by
  rw [Finset.filter_erase]
  split_ifs with h
  · have : A ∈ K.filter p := Finset.mem_filter.2 ⟨hA, h⟩
    rw [Finset.card_erase_of_mem this]
    have := Finset.card_pos.2 ⟨A, this⟩
    omega
  · have : A ∉ K.filter p := fun h' => h (Finset.mem_filter.1 h').2
    rw [Finset.erase_eq_of_notMem this]; rfl

theorem collapse_counts {K L : SC} (h : collapse K L) :
    oddC K = oddC L + 1 ∧ evenC K = evenC L + 1 := by
  obtain ⟨F, hF, hne, T, hT, hFT, hc, -, rfl⟩ := h
  have hTF : T ≠ F := fun e => by rw [e] at hc; omega
  have hT' : T ∈ K.erase F := Finset.mem_erase.2 ⟨hTF, hT⟩
  have hF0 : F.card ≠ 0 := by have := hne.card_pos; omega
  unfold oddC evenC
  rw [card_filter_erase' K F hF, card_filter_erase' (K.erase F) T hT',
    card_filter_erase' K F hF, card_filter_erase' (K.erase F) T hT']
  constructor
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem relabel_counts {K L : SC} (h : relabel K L) : oddC K = oddC L ∧ evenC K = evenC L := by
  obtain ⟨f, rfl⟩ := h
  have hinj : Function.Injective (fun A : Finset ℕ => A.map f.toEmbedding) :=
    Finset.map_injective _
  unfold oddC evenC
  rw [Finset.filter_image, Finset.filter_image, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinj]
  simp [Finset.card_map]

def Mv (A B : SC) : Prop := collapse A B ∨ collapse B A ∨ relabel A B

theorem mv_inv {A B : SC} (h : Mv A B) : (oddC A = evenC A + 1 ↔ oddC B = evenC B + 1) := by
  rcases h with h | h | h
  · have := collapse_counts h; omega
  · have := collapse_counts h; omega
  · have := relabel_counts h; omega

theorem rtg_inv {A B : SC} (h : Relation.ReflTransGen Mv A B) :
    (oddC A = evenC A + 1 ↔ oddC B = evenC B + 1) := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hs ih => exact ih.trans (mv_inv hs)

theorem simplePoint_counts {K : SC} (h : simplePoint K) : oddC K = evenC K + 1 := by
  obtain ⟨v, hv⟩ := h
  have hv' : Relation.ReflTransGen Mv K {∅, {v}} := hv
  have := rtg_inv hv'
  apply this.2
  unfold oddC evenC
  have hne : (∅ : Finset ℕ) ≠ {v} := by simp
  rw [Finset.filter_insert, Finset.filter_insert]
  simp [Finset.filter_singleton]

/-! moves -/

theorem exp_step (A : SC) (F T : Finset ℕ) (hF : F.Nonempty) (hFT : F ⊂ T)
    (hc : T.card = F.card + 1) (hFA : F ∉ A) (hTA : T ∉ A) (hfree : ∀ U ∈ A, ¬ F ⊂ U) :
    collapse (insert F (insert T A)) A := by
  have hFT' : F ≠ T := hFT.ne
  refine ⟨F, Finset.mem_insert_self _ _, hF, T, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
    hFT, hc, ?_, ?_⟩
  · intro U hU hFU
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact absurd hFU (lt_irrefl _)
    rcases Finset.mem_insert.1 hU with rfl | hU
    · rfl
    · exact absurd hFU (hfree U hU)
  · rw [Finset.erase_insert (by simp [hFA, hFT']), Finset.erase_insert hTA]


abbrev Eqv := Relation.ReflTransGen Mv

theorem eqv_exp {A B : SC} (h : collapse B A) : Eqv A B := Relation.ReflTransGen.single (Or.inr (Or.inl h))
theorem eqv_col {A B : SC} (h : collapse A B) : Eqv A B := Relation.ReflTransGen.single (Or.inl h)

theorem ss_card {X Y : Finset ℕ} (h : X ⊂ Y) : X.card < Y.card := Finset.card_lt_card h

theorem ss_of {X Y : Finset ℕ} (h : X ⊆ Y) (hc : X.card < Y.card) : X ⊂ Y :=
  Finset.ssubset_iff_subset_ne.2 ⟨h, fun e => by rw [e] at hc; omega⟩

theorem stepA (K : SC) (T : Finset ℕ) (hT : T ∈ K) (hmax : ∀ U ∈ K, ¬ T ⊂ U)
    (a b c : ℕ) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (q : ℕ) (hq : ∀ U ∈ K, q ∉ U) :
    ∃ P : Finset ℕ, P.card + 2 = T.card ∧ q ∈ P ∧ Eqv K (insert P (K.erase T)) := by
  have hqT : q ∉ T := hq T hT
  obtain ⟨P, hP⟩ : ∃ P, P = insert q (((T.erase a).erase b).erase c) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = insert q ((T.erase b).erase c) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1, F1 = insert q (T.erase b) := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = insert q T := ⟨_, rfl⟩
  have hqP : q ∈ P := by rw [hP]; exact Finset.mem_insert_self _ _
  have hqQ : q ∈ Q := by rw [hQ]; exact Finset.mem_insert_self _ _
  have hqF1 : q ∈ F1 := by rw [hF1]; exact Finset.mem_insert_self _ _
  have hqT1 : q ∈ T1 := by rw [hT1]; exact Finset.mem_insert_self _ _
  have hb' : b ∈ T.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have hc' : c ∈ (T.erase a).erase b := Finset.mem_erase.2 ⟨hbc.symm, Finset.mem_erase.2 ⟨hac.symm, hc⟩⟩
  have hcb : c ∈ T.erase b := Finset.mem_erase.2 ⟨hbc.symm, hc⟩
  have k1 := Finset.card_erase_of_mem ha
  have k2 := Finset.card_erase_of_mem hb'
  have k3 := Finset.card_erase_of_mem hc'
  have k4 := Finset.card_erase_of_mem hb
  have k5 := Finset.card_erase_of_mem hcb
  have p3 := Finset.card_pos.2 ⟨c, hc'⟩
  have cP : P.card + 2 = T.card := by
    rw [hP, Finset.card_insert_of_notMem (fun h => hqT (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))))]
    omega
  have cQ : Q.card + 1 = T.card := by
    rw [hQ, Finset.card_insert_of_notMem (fun h => hqT (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase h)))]
    omega
  have cF1 : F1.card = T.card := by
    rw [hF1, Finset.card_insert_of_notMem (fun h => hqT (Finset.mem_of_mem_erase h))]
    omega
  have cT1 : T1.card = T.card + 1 := by
    rw [hT1, Finset.card_insert_of_notMem hqT]
  have sPQ : P ⊂ Q := ss_of (by
    rw [hP, hQ]; apply Finset.insert_subset_insert
    exact Finset.erase_subset_erase _ (Finset.erase_subset_erase _ (Finset.erase_subset _ _))) (by omega)
  have sF1T1 : F1 ⊂ T1 := ss_of (by
    rw [hF1, hT1]; exact Finset.insert_subset_insert _ (Finset.erase_subset _ _)) (by omega)
  have sTT1 : T ⊂ T1 := ss_of (by rw [hT1]; exact Finset.subset_insert _ _) (by omega)
  have sQF1 : Q ⊂ F1 := ss_of (by
    rw [hQ, hF1]; exact Finset.insert_subset_insert _ (Finset.erase_subset _ _)) (by omega)
  have nK : ∀ X, q ∈ X → X ∉ K := fun X hX hXK => hq X hXK hX
  have nsK : ∀ X, q ∈ X → ∀ U ∈ K, ¬ X ⊂ U := fun X hX U hU hXU => hq U hU (hXU.1 hX)
  have hTne : T.Nonempty := ⟨a, ha⟩
  -- move 1
  have m1 : Eqv K (insert P (insert Q K)) := eqv_exp (exp_step K P Q ⟨q, hqP⟩ sPQ (by omega)
    (nK P hqP) (nK Q hqQ) (nsK P hqP))
  -- move 2
  have m2 : Eqv (insert P (insert Q K)) (insert F1 (insert T1 (insert P (insert Q K)))) := by
    apply eqv_exp
    apply exp_step _ F1 T1 ⟨q, hqF1⟩ sF1T1 (by omega)
    · simp only [Finset.mem_insert, not_or]
      exact ⟨fun e => by rw [e] at cF1; omega, fun e => by rw [e] at cF1; omega, nK F1 hqF1⟩
    · simp only [Finset.mem_insert, not_or]
      exact ⟨fun e => by rw [e] at cT1; omega, fun e => by rw [e] at cT1; omega, nK T1 hqT1⟩
    · intro U hU hFU
      have := ss_card hFU
      simp only [Finset.mem_insert] at hU
      rcases hU with rfl | rfl | hU
      · omega
      · omega
      · exact nsK F1 hqF1 U hU hFU
  -- move 3
  set K2 := insert F1 (insert T1 (insert P (insert Q K))) with hK2
  have m3 : Eqv K2 ((K2.erase T).erase T1) := by
    apply eqv_col
    refine ⟨T, by simp [K2, hT], hTne, T1, by simp [K2], sTT1, by omega, ?_, rfl⟩
    intro U hU hTU
    have := ss_card hTU
    simp only [K2, Finset.mem_insert] at hU
    rcases hU with rfl | rfl | rfl | rfl | hU
    · omega
    · rfl
    · omega
    · omega
    · exact absurd hTU (hmax U hU)
  -- move 4
  set K3 := (K2.erase T).erase T1 with hK3
  have hQT : Q ≠ T := fun e => hqT (e ▸ hqQ)
  have hF1T : F1 ≠ T := fun e => hqT (e ▸ hqF1)
  have m4 : Eqv K3 ((K3.erase Q).erase F1) := by
    apply eqv_col
    refine ⟨Q, ?_, ⟨q, hqQ⟩, F1, ?_, sQF1, by omega, ?_, rfl⟩
    · simp only [K3, K2, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun e => by rw [e] at cQ; omega, hQT, by simp⟩
    · simp only [K3, K2, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun e => by rw [e] at cF1; omega, hF1T, by simp⟩
    · intro U hU hQU
      have := ss_card hQU
      simp only [K3, K2, Finset.mem_erase, Finset.mem_insert] at hU
      obtain ⟨hU1, hU2, hU⟩ := hU
      rcases hU with rfl | rfl | rfl | rfl | hU
      · rfl
      · exact absurd rfl hU1
      · omega
      · omega
      · exact absurd hQU (nsK Q hqQ U hU)
  have e : (K3.erase Q).erase F1 = insert P (K.erase T) := by
    ext X
    simp only [K3, K2, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hX1, hX2, hX3, hX4, hX⟩
      rcases hX with h | h | h | h | h
      · exact absurd h hX1
      · exact absurd h hX3
      · exact Or.inl h
      · exact absurd h hX2
      · exact Or.inr ⟨hX4, h⟩
    · rintro (rfl | ⟨hXT, hX⟩)
      · refine ⟨fun e => by rw [e] at cP; omega, fun e => by rw [e] at cP; omega,
          fun e => by rw [e] at cP; omega, fun e => hqT (e ▸ hqP), Or.inr (Or.inr (Or.inl rfl))⟩
      · refine ⟨fun e => nK F1 hqF1 (e ▸ hX), fun e => nK Q hqQ (e ▸ hX),
          fun e => nK T1 hqT1 (e ▸ hX), hXT, Or.inr (Or.inr (Or.inr (Or.inr hX)))⟩
  refine ⟨P, cP, hqP, ?_⟩
  rw [← e]
  exact m1.trans (m2.trans (m3.trans m4))


theorem stepB2 (K : SC) (v : ℕ) (hv : {v} ∈ K) (hvmax : ∀ U ∈ K, ¬ {v} ⊂ U) (T : Finset ℕ)
    (hT : T ∈ K) (hT2 : T.card = 2) (hle : ∀ U ∈ K, U.card ≤ 2) (a : ℕ) (ha : a ∈ T) :
    Eqv K ((K.erase T).erase {v}) := by
  have hvT : v ∉ T := fun h => hvmax T hT (ss_of (by simpa using h) (by simp [hT2]))
  obtain ⟨F1, hF1⟩ : ∃ F1, F1 = insert v (T.erase a) := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = insert v T := ⟨_, rfl⟩
  have cF1 : F1.card = 2 := by
    rw [hF1, Finset.card_insert_of_notMem (fun h => hvT (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem ha]; omega
  have cT1 : T1.card = 3 := by rw [hT1, Finset.card_insert_of_notMem hvT]; omega
  have hvF1 : v ∈ F1 := by rw [hF1]; exact Finset.mem_insert_self _ _
  have sF1T1 : F1 ⊂ T1 := ss_of (by
    rw [hF1, hT1]; exact Finset.insert_subset_insert _ (Finset.erase_subset _ _)) (by omega)
  have sTT1 : T ⊂ T1 := ss_of (by rw [hT1]; exact Finset.subset_insert _ _) (by omega)
  have svF1 : ({v} : Finset ℕ) ⊂ F1 := ss_of (by simpa using hvF1) (by simp [cF1])
  have hF1K : F1 ∉ K := fun h => hvmax F1 h svF1
  have hT1K : T1 ∉ K := fun h => by have := hle T1 h; omega
  have m1 : Eqv K (insert F1 (insert T1 K)) := eqv_exp (exp_step K F1 T1 ⟨v, hvF1⟩ sF1T1 (by omega)
    hF1K hT1K (fun U hU h => by have := ss_card h; have := hle U hU; omega))
  set K1 := insert F1 (insert T1 K) with hK1
  have m2 : Eqv K1 ((K1.erase T).erase T1) := by
    apply eqv_col
    refine ⟨T, by simp [K1, hT], ⟨a, ha⟩, T1, by simp [K1], sTT1, by omega, ?_, rfl⟩
    intro U hU hTU
    have := ss_card hTU
    simp only [K1, Finset.mem_insert] at hU
    rcases hU with rfl | rfl | hU
    · omega
    · rfl
    · have := hle U hU; omega
  set K2 := (K1.erase T).erase T1 with hK2
  have hF1T : F1 ≠ T := fun e => hvT (e ▸ hvF1)
  have m3 : Eqv K2 ((K2.erase {v}).erase F1) := by
    apply eqv_col
    refine ⟨{v}, ?_, by simp, F1, ?_, svF1, by simp [cF1], ?_, rfl⟩
    · simp only [K2, K1, Finset.mem_erase, Finset.mem_insert]
      refine ⟨fun e => by rw [← e] at cT1; simp at cT1, fun e => by rw [← e] at hT2; simp at hT2,
        Or.inr (Or.inr hv)⟩
    · simp only [K2, K1, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun e => by rw [e] at cF1; omega, hF1T, by simp⟩
    · intro U hU hvU
      simp only [K2, K1, Finset.mem_erase, Finset.mem_insert] at hU
      obtain ⟨hU1, hU2, hU⟩ := hU
      rcases hU with rfl | rfl | hU
      · rfl
      · exact absurd rfl hU1
      · exact absurd hvU (hvmax U hU)
  have e : (K2.erase {v}).erase F1 = (K.erase T).erase {v} := by
    ext X
    simp only [K2, K1, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hX1, hX2, hX3, hX4, hX⟩
      rcases hX with h | h | h
      · exact absurd h hX1
      · exact absurd h hX3
      · exact ⟨hX2, hX4, h⟩
    · rintro ⟨hX2, hX4, h⟩
      exact ⟨fun e => hF1K (e ▸ h), hX2, fun e => hT1K (e ▸ h), hX4, Or.inr (Or.inr h)⟩
  rw [← e]
  exact m1.trans (m2.trans m3)

def mu (K : SC) : ℕ := ∑ A ∈ K, A.card

theorem mu_erase (K : SC) (A : Finset ℕ) (h : A ∈ K) : mu (K.erase A) + A.card = mu K :=
  Finset.sum_erase_add _ _ h

theorem mu_insert (K : SC) (A : Finset ℕ) (h : A ∉ K) : mu (insert A K) = A.card + mu K :=
  Finset.sum_insert h


theorem good_singleton (K : SC)
    (hcount : (K.filter (fun A => A.card = 1)).card = (K.filter (fun A => A.card = 2)).card + 1) :
    ∃ v, {v} ∈ K ∧
      ((K.filter (fun A => A.card = 2)).filter (fun e => ({v} : Finset ℕ) ⊂ e)).card ≤ 1 := by
  set S := K.filter (fun A => A.card = 1) with hSdef
  set E := K.filter (fun A => A.card = 2) with hEdef
  by_contra hcon
  push_neg at hcon
  have h1 : ∀ s ∈ S, 2 ≤ (E.filter (fun e => s ⊂ e)).card := by
    intro s hs
    obtain ⟨hsK, hs1⟩ := Finset.mem_filter.1 hs
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs1
    exact hcon v hsK
  have h2 : ∀ e ∈ E, (S.filter (fun s => s ⊂ e)).card ≤ 2 := by
    intro e he
    have he2 := (Finset.mem_filter.1 he).2
    calc (S.filter (fun s => s ⊂ e)).card ≤ (e.powersetCard 1).card := by
          apply Finset.card_le_card
          intro s hs
          obtain ⟨hsS, hse⟩ := Finset.mem_filter.1 hs
          exact Finset.mem_powersetCard.2 ⟨hse.1, (Finset.mem_filter.1 hsS).2⟩
      _ = 2 := by rw [Finset.card_powersetCard, he2]; rfl
  have hsum : ∑ s ∈ S, (E.filter (fun e => s ⊂ e)).card =
      ∑ e ∈ E, (S.filter (fun s => s ⊂ e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlo : S.card • 2 ≤ ∑ s ∈ S, (E.filter (fun e => s ⊂ e)).card :=
    Finset.card_nsmul_le_sum S _ 2 h1
  have hhi : ∑ e ∈ E, (S.filter (fun s => s ⊂ e)).card ≤ E.card • 2 :=
    Finset.sum_le_card_nsmul E _ 2 h2
  simp only [smul_eq_mul] at hlo hhi
  omega

theorem reduce (n : ℕ) : ∀ K : SC, mu K = n → ∅ ∈ K → oddC K = evenC K + 1 →
    ∃ v, Eqv K {∅, {v}} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K hn h0 hc
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_max_image K Finset.card ⟨∅, h0⟩
  have hmaxss : ∀ U ∈ K, ¬ T ⊂ U := fun U hU h => by
    have := ss_card h; have := hTmax U hU; omega
  have cont : ∀ K', Eqv K K' → mu K' < n → ∅ ∈ K' → ∃ v, Eqv K {∅, {v}} := by
    intro K' hK' hmu h0'
    obtain ⟨v, hv⟩ := ih (mu K') hmu K' rfl h0' ((rtg_inv hK').1 hc)
    exact ⟨v, hK'.trans hv⟩
  by_cases h3 : 3 ≤ T.card
  · obtain ⟨a, b, c, ha, hb, hc3, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 h3
    obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset (K.biUnion id)
    have hq' : ∀ U ∈ K, q ∉ U := fun U hU hqU => hq (Finset.mem_biUnion.2 ⟨U, hU, hqU⟩)
    obtain ⟨P, hPc, hqP, hE⟩ := stepA K T hT hmaxss a b c ha hb hc3 hab hac hbc q hq'
    have hPK : P ∉ K.erase T := fun h => hq' P (Finset.mem_of_mem_erase h) hqP
    refine cont _ hE ?_ ?_
    · rw [mu_insert _ _ hPK]
      have := mu_erase K T hT
      omega
    · exact Finset.mem_insert_of_mem
        (Finset.mem_erase.2 ⟨fun e => by rw [← e] at h3; simp at h3, h0⟩)
  · have hle2 : ∀ U ∈ K, U.card ≤ 2 := fun U hU => by have := hTmax U hU; omega
    by_cases h2 : T.card = 2
    · have hodd : oddC K = (K.filter (fun A => A.card = 1)).card := by
        unfold oddC; congr 1; apply Finset.filter_congr; intro A hA; have := hle2 A hA; omega
      have hev : evenC K = (K.filter (fun A => A.card = 2)).card := by
        unfold evenC; congr 1; apply Finset.filter_congr; intro A hA; have := hle2 A hA; omega
      obtain ⟨v, hvK, hdeg⟩ := good_singleton K (by rw [← hodd, ← hev]; exact hc)
      have hsup : ∀ U ∈ K, {v} ⊂ U →
          U ∈ (K.filter (fun A => A.card = 2)).filter (fun e => ({v} : Finset ℕ) ⊂ e) := by
        intro U hU hvU
        have := ss_card hvU
        simp only [Finset.card_singleton] at this
        have := hle2 U hU
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hU, by omega⟩, hvU⟩
      have hv1 : ({v} : Finset ℕ).card = 1 := Finset.card_singleton v
      have hvT : {v} ≠ T := fun e => by rw [← e] at h2; simp at h2
      have hT0 : T ≠ ∅ := fun e => by rw [e] at h2; simp at h2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdeg with h0' | h1'
      · have hvmax : ∀ U ∈ K, ¬ {v} ⊂ U := fun U hU hvU => by
          have := hsup U hU hvU
          rw [Finset.card_eq_zero] at h0'
          rw [h0'] at this; simp at this
        obtain ⟨a, ha⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
        refine cont _ (stepB2 K v hvK hvmax T hT h2 hle2 a ha) ?_ ?_
        · have e1 := mu_erase K T hT
          have e2 := mu_erase (K.erase T) {v} (Finset.mem_erase.2 ⟨hvT, hvK⟩)
          omega
        · exact Finset.mem_erase.2 ⟨by simp, Finset.mem_erase.2 ⟨hT0.symm, h0⟩⟩
      · obtain ⟨e, he⟩ := Finset.card_eq_one.1 h1'
        have heE : e ∈ (K.filter (fun A => A.card = 2)).filter
            (fun e => ({v} : Finset ℕ) ⊂ e) := by rw [he]; simp
        obtain ⟨heK', hve⟩ := Finset.mem_filter.1 heE
        obtain ⟨heK, he2⟩ := Finset.mem_filter.1 heK'
        have hcol : collapse K ((K.erase {v}).erase e) := ⟨{v}, hvK, by simp, e, heK, hve,
          by rw [he2, hv1], fun U hU hvU => by
            have := hsup U hU hvU; rw [he] at this; simpa using this, rfl⟩
        have hev' : e ≠ {v} := fun h => by rw [h] at he2; simp at he2
        have he0 : e ≠ ∅ := fun h => by rw [h] at he2; simp at he2
        refine cont _ (eqv_col hcol) ?_ ?_
        · have e1 := mu_erase K {v} hvK
          have e2 := mu_erase (K.erase {v}) e (Finset.mem_erase.2 ⟨hev', heK⟩)
          omega
        · exact Finset.mem_erase.2 ⟨he0.symm, Finset.mem_erase.2 ⟨by simp, h0⟩⟩
    · have hle1 : ∀ U ∈ K, U.card ≤ 1 := fun U hU => by have := hTmax U hU; omega
      have hev0 : evenC K = 0 := by
        unfold evenC; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A hA; have := hle1 A hA; omega
      rw [hev0] at hc
      unfold oddC at hc
      obtain ⟨S, hS⟩ := Finset.card_eq_one.1 hc
      have hSm : S ∈ K.filter (fun A => A.card % 2 = 1) := by rw [hS]; simp
      obtain ⟨hSK, hS1⟩ := Finset.mem_filter.1 hSm
      have hS1' : S.card = 1 := by have := hle1 S hSK; omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hS1'
      refine ⟨v, ?_⟩
      have : K = {∅, {v}} := by
        ext X
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hX
          have := hle1 X hX
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h
          · left; exact Finset.card_eq_zero.1 h
          · right
            have : X ∈ K.filter (fun A => A.card % 2 = 1) := Finset.mem_filter.2 ⟨hX, by omega⟩
            rw [hS] at this; simpa using this
        · rintro (rfl | rfl)
          · exact h0
          · exact hSK
      rw [this]

theorem simplePoint_iff (F : List (List ℕ)) (h : ∃ A ∈ faces F, A.Nonempty) :
    simplePoint (faces F) ↔ oddC (faces F) = evenC (faces F) + 1 := by
  constructor
  · exact simplePoint_counts
  · intro hc
    have h0 : ∅ ∈ faces F := by
      obtain ⟨A, hA, -⟩ := h
      unfold faces at hA ⊢
      obtain ⟨G, hG, -⟩ := Finset.mem_biUnion.1 hA
      exact Finset.mem_biUnion.2 ⟨G, hG, Finset.empty_mem_powerset _⟩
    obtain ⟨v, hv⟩ := reduce _ (faces F) rfl h0 hc
    exact ⟨v, hv⟩

end Fd29

end

section

open Atlas500.B

namespace Fd29

section
variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem pr_filter {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  have h : Primrec₂ (fun a b => bif p a b then some b else none) :=
    Primrec.cond hp (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  refine (Primrec.listFilterMap hf h).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons x l ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases p a x <;> simp [ih]

theorem pr_any {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).any (p a) := by
  refine (Primrec.list_foldr (h := fun a q => p a q.1 || q.2) hf (Primrec.const false)
    (Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons x l ih => simp [List.any_cons, ih]

theorem pr_all {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).all (p a) := by
  refine (Primrec.list_foldr (h := fun a q => p a q.1 && q.2) hf (Primrec.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons x l ih => simp [List.all_cons, ih]

end

theorem pr_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem pr_testBit : Primrec₂ Nat.testBit := by
  refine (Primrec.beq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
    (pr_pow.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 2)) (Primrec.const 1)).of_eq
    fun q => ?_
  rw [Nat.testBit_eq_decide_div_mod_eq]
  exact Bool.eq_iff_iff.2 (by simp)

theorem pr_le : Primrec₂ (fun a b : ℕ => decide (a ≤ b)) := Primrec.nat_le.decide

def lg (m : ℕ) : ℕ := Nat.findGreatest (fun k => 2 ^ k ≤ m) m

theorem pr_lg : Primrec lg :=
  Primrec.nat_findGreatest Primrec.id
    (Primrec₂.primrecRel (pr_le.comp₂ (pr_pow.comp₂ (Primrec₂.const 2) Primrec₂.right)
      Primrec₂.left))

theorem lg_eq (m : ℕ) (hm : m ≠ 0) : lg m = m.log2 := by
  unfold lg
  rw [Nat.findGreatest_eq_iff]
  refine ⟨Nat.log2_le_self m, fun _ => Nat.log2_self_le hm, fun k hk _ hle => ?_⟩
  have := Nat.lt_log2_self (n := m)
  have : 2 ^ (m.log2 + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

theorem pr_natBits : Primrec natBits := by
  have h : Primrec fun n : ℕ => (List.range (lg (n + 1) + 1)).reverse.map (fun i => (n+1).testBit i) :=
    Primrec.list_map (Primrec.list_reverse.comp (Primrec.list_range.comp
      (Primrec.succ.comp (pr_lg.comp Primrec.succ))))
      (pr_testBit.comp₂ (Primrec.succ.comp₂ Primrec₂.left) Primrec₂.right)
  refine h.of_eq fun n => ?_
  unfold natBits
  rw [lg_eq _ (Nat.succ_ne_zero n)]

theorem pr_frame : Primrec frame := by
  have h : Primrec fun x : List Bool => x.map (fun _ => true) ++ (false :: x) :=
    Primrec.list_append.comp (Primrec.list_map Primrec.id (Primrec₂.const true))
      (Primrec.list_cons.comp (Primrec.const false) Primrec.id)
  refine h.of_eq fun x => ?_
  unfold frame
  simp [List.map_const']

theorem pr_encNat : Primrec encNat := (pr_frame.comp pr_natBits).of_eq fun n => rfl

theorem pr_codeL : Primrec fun G : List ℕ => encNat G.length ++ G.flatMap encNat :=
  Primrec.list_append.comp (pr_encNat.comp Primrec.list_length)
    (Primrec.list_flatMap Primrec.id (pr_encNat.comp₂ Primrec₂.right))

theorem pr_faceCode : Primrec faceCode := by
  have h : Primrec fun F : List (List ℕ) => encNat F.length ++
      F.flatMap (fun G => encNat G.length ++ G.flatMap encNat) :=
    Primrec.list_append.comp (pr_encNat.comp Primrec.list_length)
      (Primrec.list_flatMap Primrec.id (pr_codeL.comp₂ Primrec₂.right))
  exact h.of_eq fun F => rfl

theorem pr_nOf : Primrec nOf := by
  have hh : Primrec₂ (fun (_ : List Bool) (q : ℕ × Bool) => bif q.2 then 2 * q.1 + 1 else 2 * q.1) :=
    Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.nat_double_succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_double.comp (Primrec.fst.comp Primrec.snd))
  refine (Primrec.list_foldl Primrec.id (Primrec.const 1) hh).of_eq fun w => ?_
  unfold nOf
  congr 1


/-! injectivity -/

theorem rep_inj : ∀ (m n : ℕ) (x y : List Bool),
    List.replicate m true ++ false :: x = List.replicate n true ++ false :: y → m = n ∧ x = y
  | 0, 0, x, y, h => by simpa using h
  | 0, n+1, x, y, h => by simp [List.replicate_succ] at h
  | m+1, 0, x, y, h => by simp [List.replicate_succ] at h
  | m+1, n+1, x, y, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    have := rep_inj m n x y h
    exact ⟨by omega, this.2⟩

theorem natBits_rev (n : ℕ) :
    (natBits n).reverse = (List.range ((n+1).log2 + 1)).map (n+1).testBit := by
  unfold natBits
  rw [List.map_reverse, List.reverse_reverse]

theorem natBits_inj {a b : ℕ} (h : natBits a = natBits b) : a = b := by
  have hl : (a+1).log2 = (b+1).log2 := by
    have := congrArg List.length h
    simp [natBits] at this
    exact this
  have h2 := congrArg List.reverse h
  rw [natBits_rev, natBits_rev, hl] at h2
  have h3 := List.map_inj_left.1 h2
  suffices a + 1 = b + 1 by omega
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < (b+1).log2 + 1
  · exact h3 i (List.mem_range.2 hi)
  · have ha := Nat.lt_log2_self (n := a + 1)
    have hb := Nat.lt_log2_self (n := b + 1)
    have hp : 2 ^ ((b+1).log2 + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by rw [hl] at ha; omega),
      Nat.testBit_eq_false_of_lt (by omega)]

theorem enc_prefix {a b : ℕ} {s t : List Bool} (h : encNat a ++ s = encNat b ++ t) :
    a = b ∧ s = t := by
  unfold encNat frame at h
  simp only [List.append_assoc, List.singleton_append, List.cons_append] at h
  obtain ⟨hl, h2⟩ := rep_inj _ _ _ _ h
  rw [List.nil_append, List.nil_append] at h2
  obtain ⟨h3, h4⟩ := List.append_inj h2 hl
  exact ⟨natBits_inj h3, h4⟩

theorem flat_prefix : ∀ (xs ys : List ℕ) (s t : List Bool), xs.length = ys.length →
    xs.flatMap encNat ++ s = ys.flatMap encNat ++ t → xs = ys ∧ s = t
  | [], [], s, t, _, h => ⟨rfl, by simpa using h⟩
  | [], _::_, _, _, hl, _ => by simp at hl
  | _::_, [], _, _, hl, _ => by simp at hl
  | x::xs, y::ys, s, t, hl, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, h2⟩ := enc_prefix h
    obtain ⟨rfl, h3⟩ := flat_prefix xs ys s t (by simpa using hl) h2
    exact ⟨rfl, h3⟩

def cL (G : List ℕ) : List Bool := encNat G.length ++ G.flatMap encNat

theorem cL_prefix {G H : List ℕ} {s t : List Bool} (h : cL G ++ s = cL H ++ t) : G = H ∧ s = t := by
  unfold cL at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hl, h2⟩ := enc_prefix h
  exact flat_prefix G H s t hl h2

theorem flatL_prefix : ∀ (xs ys : List (List ℕ)) (s t : List Bool), xs.length = ys.length →
    xs.flatMap cL ++ s = ys.flatMap cL ++ t → xs = ys ∧ s = t
  | [], [], s, t, _, h => ⟨rfl, by simpa using h⟩
  | [], _::_, _, _, hl, _ => by simp at hl
  | _::_, [], _, _, hl, _ => by simp at hl
  | x::xs, y::ys, s, t, hl, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, h2⟩ := cL_prefix h
    obtain ⟨rfl, h3⟩ := flatL_prefix xs ys s t (by simpa using hl) h2
    exact ⟨rfl, h3⟩

theorem faceCode_inj {F F' : List (List ℕ)} (h : faceCode F = faceCode F') : F = F' := by
  change encNat F.length ++ F.flatMap cL = encNat F'.length ++ F'.flatMap cL at h
  have h' : encNat F.length ++ (F.flatMap cL ++ []) = encNat F'.length ++ (F'.flatMap cL ++ []) := by
    rw [List.append_nil, List.append_nil]; exact h
  obtain ⟨hl, h2⟩ := enc_prefix h'
  exact (flatL_prefix F F' [] [] hl h2).1

theorem nOf_inj {w w' : Word} (h : nOf w = nOf w') : w = w' := by
  have h1 := congrArg Turing.PartrecToTM2.trNat h
  rw [trNat_nOf, trNat_nOf] at h1
  have h2 := List.append_cancel_right h1
  have hb : Function.Injective bitOf := by
    intro a b hab; cases a <;> cases b <;> simp_all [bitOf]
  exact List.reverse_injective (List.map_injective_iff.2 hb h2)

/-! the Euler characteristic test -/

def bnd (F : List (List ℕ)) : ℕ := F.flatten.sum + 1
def bset (s : ℕ) : Finset ℕ := s.bitIndices.toFinset
def memL (G : List ℕ) (i : ℕ) : Bool := G.any (fun j => j == i)
def isF (F : List (List ℕ)) (s : ℕ) : Bool :=
  F.any (fun G => (List.range (bnd F)).all (fun i => !(s.testBit i) || memL G i))
def pc (F : List (List ℕ)) (s : ℕ) : ℕ := ((List.range (bnd F)).filter (fun i => s.testBit i)).length
def oddN (F : List (List ℕ)) : ℕ :=
  ((List.range (2 ^ bnd F)).filter (fun s => isF F s && (pc F s % 2 == 1))).length
def evenN (F : List (List ℕ)) : ℕ :=
  ((List.range (2 ^ bnd F)).filter (fun s => isF F s && (!(pc F s == 0) && (pc F s % 2 == 0)))).length
def chiB (F : List (List ℕ)) : ℕ := bif oddN F == evenN F + 1 then 1 else 0

theorem pr_sum : Primrec (List.sum : List ℕ → ℕ) :=
  (Primrec.list_foldr (h := fun _ q => q.1 + q.2) Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).of_eq
    fun _ => rfl

theorem pr_bnd : Primrec bnd := Primrec.succ.comp (pr_sum.comp Primrec.list_flatten)

theorem pr_memL : Primrec₂ memL :=
  pr_any (f := fun p : List ℕ × ℕ => p.1) (p := fun p j => j == p.2) Primrec.fst
    (Primrec.beq.comp₂ Primrec₂.right (Primrec.snd.comp₂ Primrec₂.left))

theorem pr_isF : Primrec₂ isF := by
  have hin : Primrec₂ (fun (q : (List (List ℕ) × ℕ)) (G : List ℕ) =>
      (List.range (bnd q.1)).all (fun i => !(q.2.testBit i) || memL G i)) := by
    refine pr_all (f := fun r : (List (List ℕ) × ℕ) × List ℕ => List.range (bnd r.1.1))
      (p := fun r i => !(r.1.2.testBit i) || memL r.2 i)
      (Primrec.list_range.comp (pr_bnd.comp (Primrec.fst.comp Primrec.fst))) ?_
    exact Primrec.or.comp₂ (Primrec.not.comp₂ (pr_testBit.comp₂
      ((Primrec.snd.comp Primrec.fst).comp₂ Primrec₂.left) Primrec₂.right))
      (pr_memL.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  exact pr_any (f := fun q : List (List ℕ) × ℕ => q.1) Primrec.fst hin

theorem pr_pc : Primrec₂ pc :=
  Primrec.list_length.comp (pr_filter (f := fun q : List (List ℕ) × ℕ => List.range (bnd q.1))
    (p := fun q i => q.2.testBit i) (Primrec.list_range.comp (pr_bnd.comp Primrec.fst))
    (pr_testBit.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right))

theorem pr_oddN : Primrec oddN :=
  Primrec.list_length.comp (pr_filter (f := fun F => List.range (2 ^ bnd F))
    (p := fun F s => isF F s && (pc F s % 2 == 1))
    (Primrec.list_range.comp (pr_pow.comp (Primrec.const 2) pr_bnd))
    (Primrec.and.comp₂ pr_isF (Primrec.beq.comp₂ (Primrec.nat_mod.comp₂ pr_pc (Primrec₂.const 2))
      (Primrec₂.const 1))))

theorem pr_evenN : Primrec evenN :=
  Primrec.list_length.comp (pr_filter (f := fun F => List.range (2 ^ bnd F))
    (p := fun F s => isF F s && (!(pc F s == 0) && (pc F s % 2 == 0)))
    (Primrec.list_range.comp (pr_pow.comp (Primrec.const 2) pr_bnd))
    (Primrec.and.comp₂ pr_isF (Primrec.and.comp₂
      (Primrec.not.comp₂ (Primrec.beq.comp₂ pr_pc (Primrec₂.const 0)))
      (Primrec.beq.comp₂ (Primrec.nat_mod.comp₂ pr_pc (Primrec₂.const 2)) (Primrec₂.const 0)))))

theorem pr_chiB : Primrec chiB :=
  Primrec.cond (Primrec.beq.comp pr_oddN (Primrec.succ.comp pr_evenN)) (Primrec.const 1)
    (Primrec.const 0)


/-! correctness of the test -/

theorem mem_faces (F : List (List ℕ)) (A : Finset ℕ) :
    A ∈ faces F ↔ ∃ G ∈ F, A ⊆ G.toFinset := by
  unfold faces
  simp [Finset.mem_biUnion, Finset.mem_powerset]

theorem bound_faces (F : List (List ℕ)) : ∀ A ∈ faces F, ∀ a ∈ A, a < bnd F := by
  intro A hA a ha
  obtain ⟨G, hG, hAG⟩ := (mem_faces F A).1 hA
  have h1 : a ∈ G := List.mem_toFinset.1 (hAG ha)
  have h2 : a ∈ F.flatten := List.mem_flatten.2 ⟨G, hG, h1⟩
  have := List.le_sum_of_mem h2
  unfold bnd; omega

theorem mem_bset (s i : ℕ) : i ∈ bset s ↔ s.testBit i = true := by
  simp [bset, Nat.mem_bitIndices]

theorem bset_lt {s m : ℕ} (hs : s < 2 ^ m) {i : ℕ} (hi : i ∈ bset s) : i < m := by
  have h := Nat.ge_two_pow_of_testBit ((mem_bset s i).1 hi)
  by_contra hc
  have : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem len_filter_range (N : ℕ) (p : ℕ → Bool) :
    ((List.range N).filter p).length = ((Finset.range N).filter (fun i => p i = true)).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp [List.mem_filter, Finset.mem_filter]

theorem pc_eq (F : List (List ℕ)) (s : ℕ) (hs : s < 2 ^ bnd F) : pc F s = (bset s).card := by
  unfold pc
  rw [len_filter_range]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact (mem_bset s i).2 h
  · intro h; exact ⟨bset_lt hs h, (mem_bset s i).1 h⟩

theorem isF_eq (F : List (List ℕ)) (s : ℕ) (hs : s < 2 ^ bnd F) :
    isF F s = decide (bset s ∈ faces F) := by
  apply Bool.eq_iff_iff.2
  rw [decide_eq_true_iff, mem_faces]
  unfold isF memL
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun i hi => ?_⟩
    have hi' := (mem_bset s i).1 hi
    rcases h i (bset_lt hs hi) with h | ⟨j, hj, rfl⟩
    · rw [h] at hi'; exact absurd hi' (by simp)
    · exact List.mem_toFinset.2 hj
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun i _ => ?_⟩
    by_cases hb : s.testBit i = true
    · right; exact ⟨i, List.mem_toFinset.1 (h ((mem_bset s i).2 hb)), rfl⟩
    · left; simpa using hb

theorem count_eq (F : List (List ℕ)) (q : Finset ℕ → Prop) [DecidablePred q] :
    ((List.range (2 ^ bnd F)).filter (fun s => isF F s && decide (q (bset s)))).length =
      ((faces F).filter q).card := by
  rw [len_filter_range]
  symm
  apply Finset.card_nbij' (fun A => ∑ i ∈ A, 2 ^ i) bset
  · intro A hA
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hA
    obtain ⟨hAK, hqA⟩ := hA
    have hb : bset (∑ i ∈ A, 2 ^ i) = A := Finset.toFinset_bitIndices_sum_two_pow A
    have hlt : ∑ i ∈ A, 2 ^ i < 2 ^ bnd F := Nat.geomSum_lt le_rfl (bound_faces F A hAK)
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    refine ⟨hlt, ?_⟩
    rw [isF_eq F _ hlt, hb]
    simp [hAK, hqA]
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hs
    obtain ⟨hlt, h⟩ := hs
    rw [isF_eq F _ hlt] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    exact h
  · intro A _
    exact Finset.toFinset_bitIndices_sum_two_pow A
  · intro s _
    exact Finset.sum_toFinset_bitIndices_two_pow s

theorem oddN_eq (F : List (List ℕ)) : oddN F = oddC (faces F) := by
  unfold oddN oddC
  rw [← count_eq F (fun A => A.card % 2 = 1)]
  congr 1
  apply List.filter_congr
  intro s hs
  rw [List.mem_range] at hs
  rw [pc_eq F s hs]
  congr 1

theorem evenN_eq (F : List (List ℕ)) : evenN F = evenC (faces F) := by
  unfold evenN evenC
  rw [← count_eq F (fun A => A.card ≠ 0 ∧ A.card % 2 = 0)]
  congr 1
  apply List.filter_congr
  intro s hs
  rw [List.mem_range] at hs
  rw [pc_eq F s hs]
  congr 1
  exact Bool.eq_iff_iff.2 (by simp)

theorem chiB_le (F : List (List ℕ)) : chiB F ≤ 1 := by
  unfold chiB; cases (oddN F == evenN F + 1) <;> simp

theorem chiB_iff (F : List (List ℕ)) : chiB F = 1 ↔ oddN F = evenN F + 1 := by
  unfold chiB
  by_cases h : oddN F = evenN F + 1
  · simp [h]
  · have : (oddN F == evenN F + 1) = false := by simpa using h
    simp [this, h]

/-! the code -/

def fsearch (m k : ℕ) : Option ℕ :=
  (Encodable.decode (α := List (List ℕ)) k).bind
    (fun F => bif nOf (faceCode F) == m then some (chiB F) else none)

theorem pr_fsearch : Primrec₂ fsearch :=
  Primrec.option_bind (Primrec.decode.comp Primrec.snd)
    (Primrec.cond (Primrec.beq.comp (pr_nOf.comp (pr_faceCode.comp Primrec.snd))
      (Primrec.fst.comp Primrec.fst)) (Primrec.option_some.comp (pr_chiB.comp Primrec.snd))
      (Primrec.const none))

theorem rfind_val (F : List (List ℕ)) :
    Nat.rfindOpt (fsearch (nOf (faceCode F))) = Part.some (chiB F) := by
  have h0 : chiB F ∈ fsearch (nOf (faceCode F)) (Encodable.encode F) := by
    unfold fsearch
    rw [Encodable.encodek]
    show (bif nOf (faceCode F) == nOf (faceCode F) then some (chiB F) else none) = some (chiB F)
    rw [beq_self_eq_true, cond_true]
  have hdom : (Nat.rfindOpt (fsearch (nOf (faceCode F)))).Dom :=
    Nat.rfindOpt_dom.2 ⟨Encodable.encode F, chiB F, h0⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  rw [Part.eq_some_iff]
  have key : (Nat.rfindOpt (fsearch (nOf (faceCode F)))).get hdom = chiB F := by
    generalize (Nat.rfindOpt (fsearch (nOf (faceCode F)))).get hdom = a at hn
    unfold fsearch at hn
    rcases hd : (Encodable.decode (α := List (List ℕ)) n) with _ | F'
    · rw [hd] at hn; exact absurd hn (by simp)
    · rw [hd] at hn
      change (bif nOf (faceCode F') == nOf (faceCode F) then some (chiB F') else none) = some a at hn
      by_cases he : nOf (faceCode F') = nOf (faceCode F)
      · have hF : F' = F := faceCode_inj (nOf_inj he)
        have hb : (nOf (faceCode F') == nOf (faceCode F)) = true := by rw [he]; exact beq_self_eq_true _
        rw [hb, cond_true, hF] at hn
        exact (Option.some.inj hn).symm
      · have hb : (nOf (faceCode F') == nOf (faceCode F)) = false := by simpa using he
        rw [hb, cond_false] at hn
        exact absurd hn (by simp)
  rw [← key]
  exact Part.get_mem hdom

theorem code_exists : ∃ c : Turing.ToPartrec.Code, ∀ F : List (List ℕ),
    c.eval [nOf (faceCode F)] = pure [chiB F] := by
  have hg : Partrec fun m => Nat.rfindOpt (fsearch m) := Partrec.rfindOpt pr_fsearch.to_comp
  have hg' := Nat.Partrec'.part_iff₁.2 hg
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code hg'
  refine ⟨c, fun F => ?_⟩
  let v : List.Vector ℕ 1 := ⟨[nOf (faceCode F)], rfl⟩
  have h1 := hc v
  have e : v.head = nOf (faceCode F) := rfl
  have e2 : v.1 = [nOf (faceCode F)] := rfl
  rw [e, rfind_val, e2] at h1
  rw [h1]
  rfl

end Fd29

end

open Atlas500.B in
theorem solution : Atlas500.B.tcs6199 := by
  obtain ⟨c, hc⟩ := Fd29.code_exists
  obtain ⟨M, hM⟩ := Fd29.exists_tm c
  refine ⟨M, fun F hne _ => ?_⟩
  obtain ⟨t, ht⟩ := hM (faceCode F) (Fd29.chiB F) (hc F) (Fd29.chiB_le F)
  refine ⟨t, _, ht, ?_⟩
  rw [decide_eq_true_iff, Fd29.simplePoint_iff F hne, Fd29.chiB_iff, Fd29.oddN_eq, Fd29.evenN_eq]
