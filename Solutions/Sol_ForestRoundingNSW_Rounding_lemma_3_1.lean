import Mathlib
import Definitions.Def_NonmonotoneSubmod_Shared_F
import Definitions.Def_ForestRoundingNSW_Rounding_SetFunctions
import Definitions.Def_ForestRoundingNSW_Rounding_Allocation
import Definitions.Def_ForestRoundingNSW_Rounding_Machine
import Definitions.Def_ForestRoundingNSW_Rounding_BalancedRounding

section -- FA
open MeasureTheory NonmonotoneSubmod.Shared ForestRoundingNSW.Rounding SmaleNinth

namespace FR

/-- abstract state -/
structure St (n m : ℕ) where
  r : ℕ → ℝ
  a : ℕ → Fin n
  j : ℕ → Fin m
  M : Fin 5 → Fin n → Fin m → ℝ
  tape : ℕ → unitInterval

inductive Op
  | const (d : ℕ) (q : ℚ)
  | add (d a b : ℕ)
  | sub (d a b : ℕ)
  | mul (d a b : ℕ)
  | div (d a b : ℕ)
  | ld (d : ℕ) (k : Fin 5) (a j : ℕ)
  | st (k : Fin 5) (a j : ℕ) (s : ℕ)
  | evalD (d a j : ℕ)
  | unif (d : ℕ)
  | movA (d s : ℕ)
  | movJ (d s : ℕ)

inductive Cond
  | le (k : ℕ)
  | leA (a b : ℕ)
  | leJ (a b : ℕ)

inductive Cmd
  | op (o : Op)
  | seq (a b : Cmd)
  | ite (c : Cond) (t e : Cmd)
  | forA (k : ℕ) (b : Cmd)
  | forJ (k : ℕ) (b : Cmd)

variable {n m : ℕ}

def upd2 (M : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m) (v : ℝ) : Fin n → Fin m → ℝ :=
  fun i' j' => if i' = i ∧ j' = j then v else M i' j'

noncomputable def Op.exec (g : Oracle n m) (o : Op) (s : St n m) : St n m :=
  match o with
  | .const d q => { s with r := Function.update s.r d (q : ℝ) }
  | .add d a b => { s with r := Function.update s.r d (s.r a + s.r b) }
  | .sub d a b => { s with r := Function.update s.r d (s.r a - s.r b) }
  | .mul d a b => { s with r := Function.update s.r d (s.r a * s.r b) }
  | .div d a b => { s with r := Function.update s.r d (s.r a / s.r b) }
  | .ld d k a j => { s with r := Function.update s.r d (s.M k (s.a a) (s.j j)) }
  | .st k a j v => { s with M := Function.update s.M k (upd2 (s.M k) (s.a a) (s.j j) (s.r v)) }
  | .evalD d a j => 
      { s with r := (Function.update s.r d (partialDeriv (F (g (s.a a))) (s.j j) (s.M 0 (s.a a)))) }
  | .unif d => { s with r := Function.update s.r d (s.tape 0 : ℝ), tape := fun t => s.tape (t+1) }
  | .movA d a => { s with a := Function.update s.a d (s.a a) }
  | .movJ d a => { s with j := Function.update s.j d (s.j a) }

def Cond.holds (c : Cond) (s : St n m) : Prop :=
  match c with
  | .le k => s.r k ≤ 0
  | .leA a b => s.a a ≤ s.a b
  | .leJ a b => s.j a ≤ s.j b

open Classical in
noncomputable def exec [NeZero n] [NeZero m] (g : Oracle n m) : Cmd → St n m → St n m
  | .op o, s => o.exec g s
  | .seq a b, s => exec g b (exec g a s)
  | .ite c t e, s => if c.holds s then exec g t s else exec g e s
  | .forA k b, s =>
      let s' := (List.finRange n).foldl
        (fun s i => exec g b { s with a := Function.update s.a k i }) s
      { s' with a := Function.update s'.a k 0 }
  | .forJ k b, s =>
      let s' := (List.finRange m).foldl
        (fun s i => exec g b { s with j := Function.update s.j k i }) s
      { s' with j := Function.update s'.j k 0 }

/-! ### compilation -/

abbrev jmp (t : ℕ) : Instr := .core (.pjle 2 2 t)

def addrC (k : Fin 5) (a j : ℕ) : List Instr :=
  if k = 4 then [.pointerSub 8 7 (11+4*a), .pointerSub 8 8 (12+4*j)]
  else [.pointerAdd 8 (3+k) (11+4*a), .pointerAdd 8 8 (12+4*j)]

def Op.comp : Op → List Instr
  | .const d q => [.core (.const d (q:ℝ))]
  | .add d a b => [.core (.add d a b)]
  | .sub d a b => [.core (.sub d a b)]
  | .mul d a b => [.core (.mul d a b)]
  | .div d a b => [.core (.div d a b)]
  | .ld d k a j => addrC k a j ++ [.core (.load d 8)]
  | .st k a j s => addrC k a j ++ [.core (.store 8 s)]
  | .evalD d a j => [.evalD d (10+4*a) (12+4*j) (11+4*a)]
  | .unif d => [.unif d]
  | .movA d s => [.core (.pcopy (10+4*d) (10+4*s)), .core (.pcopy (11+4*d) (11+4*s))]
  | .movJ d s => [.core (.pcopy (12+4*d) (12+4*s))]

def Cond.comp : Cond → ℕ → Instr
  | .le k, t => .core (.jle k t)
  | .leA a b, t => .core (.pjle (10+4*a) (10+4*b) t)
  | .leJ a b, t => .core (.pjle (12+4*a) (12+4*b) t)

def len : Cmd → ℕ
  | .op o => o.comp.length
  | .seq a b => len a + len b
  | .ite _ t e => len e + len t + 2
  | .forA _ b => len b + 10
  | .forJ _ b => len b + 6

def comp : Cmd → ℕ → ℕ → List Instr
  | .op o, _, _ => o.comp
  | .seq a b, d, o => comp a d o ++ comp b d (o + len a)
  | .ite c t e, d, o => [c.comp (o + 1 + len e + 1)] ++ (comp e d (o+1) ++
      ([jmp (o + 1 + len e + 1 + len t)] ++ comp t d (o + 1 + len e + 1)))
  | .forA k b, d, o => [.core (.pset (13+4*(2*d)) 0), .core (.pset (13+4*(2*d+1)) 0),
      .core (.pjle 0 (13+4*(2*d)) (o + 5 + len b + 3)),
      .core (.pcopy (10+4*k) (13+4*(2*d))), .core (.pcopy (11+4*k) (13+4*(2*d+1)))] ++
      (comp b (d+1) (o+5) ++
      [.core (.pinc (13+4*(2*d))), .pointerAdd (13+4*(2*d+1)) (13+4*(2*d+1)) 1, jmp (o+2),
       .core (.pset (10+4*k) 0), .core (.pset (11+4*k) 0)])
  | .forJ k b, d, o => [.core (.pset (13+4*(2*d)) 0),
      .core (.pjle 1 (13+4*(2*d)) (o + 3 + len b + 2)),
      .core (.pcopy (12+4*k) (13+4*(2*d)))] ++
      (comp b (d+1) (o+3) ++
      [.core (.pinc (13+4*(2*d))), jmp (o+1), .core (.pset (12+4*k) 0)])

lemma len_comp : ∀ c d o, (comp c d o).length = len c
  | .op _, _, _ => rfl
  | .seq a b, d, o => by simp [comp, len, len_comp a, len_comp b]
  | .ite c t e, d, o => by simp [comp, len, len_comp t, len_comp e]; omega
  | .forA k b, d, o => by simp [comp, len, len_comp b]
  | .forJ k b, d, o => by simp [comp, len, len_comp b]

def CodeAt (P : Program) (o : ℕ) (code : List Instr) : Prop :=
  ∀ i, i < code.length → P[o+i]? = code[i]?

lemma CodeAt.left {P o a b} (h : CodeAt P o (a ++ b)) : CodeAt P o a := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]

lemma CodeAt.right {P o a b} (h : CodeAt P o (a ++ b)) : CodeAt P (o + a.length) b := by
  intro i hi
  have := h (a.length + i) (by simp; omega)
  rw [List.getElem?_append_right (by omega)] at this
  simpa [add_assoc] using this

lemma CodeAt.at {P o a} (h : CodeAt P o a) (i : ℕ) (hi : i < a.length) :
    P[o+i]? = some a[i] := by
  rw [h i hi]; simp [hi]

/-! ### machine steps -/

def Rch (P : Program) (g : Oracle n m) (ν : Tape) (t : ℕ) (c : RAMConfig) (u : ℕ)
    (c' : RAMConfig) (u' : ℕ) : Prop :=
  ∀ w, run P g ν ⟨c, u, w, false, false⟩ t = ⟨c', u', w + t, false, false⟩

lemma Rch.refl (P : Program) (g : Oracle n m) (ν : Tape) (c u) : Rch P g ν 0 c u c u := by
  intro w; rfl

lemma Rch.trans {P : Program} {g : Oracle n m} {ν : Tape} {t t' c u c' u' c'' u''}
    (h : Rch P g ν t c u c' u') (h' : Rch P g ν t' c' u' c'' u'') :
    Rch P g ν (t + t') c u c'' u'' := by
  intro w
  have := h w
  have h2 := h' (w + t)
  unfold run at *
  rw [add_comm t t', Function.iterate_add_apply, this, h2]
  congr 1; omega

lemma Rch.one {P : Program} {g : Oracle n m} {ν : Tape} {c u c' u'}
    (h : ∀ w, step P g ν ⟨c, u, w, false, false⟩ = ⟨c', u', w + 1, false, false⟩) :
    Rch P g ν 1 c u c' u' := by
  intro w; exact h w

/-- effect of a core instruction -/
noncomputable def ceff (i : RAMInstr) (c : RAMConfig) : RAMConfig :=
  RAMStep (List.replicate (c.pc+1) i) c

lemma Rch.core {P : Program} {g : Oracle n m} {ν : Tape} {c u} {i : RAMInstr}
    (h : P[c.pc]? = some (.core i)) : Rch P g ν 1 c u (ceff i c) u := by
  apply Rch.one
  intro w
  have h2 : RAMStep (P.map Instr.coreOf) c = ceff i c := by
    unfold ceff RAMStep
    simp [h, Instr.coreOf]
  simp [step, h, h2]

lemma Rch.padd {P : Program} {g : Oracle n m} {ν : Tape} {c u} {d a b}
    (h : P[c.pc]? = some (.pointerAdd d a b)) : Rch P g ν 1 c u
      ⟨c.pc+1, c.regs, Function.update c.ptrs d (c.ptrs a + c.ptrs b), c.mem⟩ u := by
  apply Rch.one; intro w; simp [step, h]

lemma Rch.psub {P : Program} {g : Oracle n m} {ν : Tape} {c u} {d a b}
    (h : P[c.pc]? = some (.pointerSub d a b)) : Rch P g ν 1 c u
      ⟨c.pc+1, c.regs, Function.update c.ptrs d (c.ptrs a - c.ptrs b), c.mem⟩ u := by
  apply Rch.one; intro w; simp [step, h]

/-! ### representation -/

def base (n m : ℕ) (k : Fin 5) : ℤ :=
  match k with
  | 0 => 0 | 1 => n*m+m | 2 => 2*(n*m)+m | 3 => 3*(n*m)+m | 4 => -1

def adr (k : Fin 5) (i : Fin n) (j : Fin m) : ℤ :=
  if k = 4 then -1 - (i*m) - j else base n m k + i*m + j

structure Rep (ν : Tape) (s : St n m) (c : RAMConfig) (u : ℕ) : Prop where
  regs : c.regs = s.r
  p0 : c.ptrs 0 = n
  p1 : c.ptrs 1 = m
  p2 : c.ptrs 2 = 0
  pb : ∀ k : Fin 5, c.ptrs (3+k) = base n m k
  pa : ∀ k, c.ptrs (10+4*k) = (s.a k : ℕ)
  pr : ∀ k, c.ptrs (11+4*k) = (s.a k : ℕ) * m
  pj : ∀ k, c.ptrs (12+4*k) = (s.j k : ℕ)
  mem : ∀ k i j, c.mem (adr k i j) = s.M k i j
  tape : ∀ t, s.tape t = ν (u + t)

lemma rc_lt (i : Fin n) (j : Fin m) : ((i:ℕ):ℤ) * m + (j:ℕ) < n * m ∧ (0:ℤ) ≤ (i:ℕ) * m := by
  constructor
  · have h1 : (i:ℕ) + 1 ≤ n := i.2
    have h2 : ((i:ℕ)+1) * m ≤ n * m := Nat.mul_le_mul_right _ h1
    have h3 := j.2
    have : (i:ℕ) * m + j < n * m := by nlinarith
    exact_mod_cast this
  · positivity

lemma rc_inj {i i' : Fin n} {j j' : Fin m}
    (h : ((i:ℕ):ℤ) * m + (j:ℕ) = (i':ℕ) * m + (j':ℕ)) : i = i' ∧ j = j' := by
  have h' : (i:ℕ) * m + j = i' * m + j' := by exact_mod_cast h
  have hm : 0 < m := j.pos
  have h1 : (i:ℕ) = i' := by
    have := congrArg (· / m) h'
    simpa [Nat.add_div_of_dvd_right, Nat.mul_div_cancel _ hm, Nat.div_eq_of_lt j.2,
      Nat.div_eq_of_lt j'.2, Nat.mul_add_div hm, mul_comm _ m] using this
  have h2 : (j:ℕ) = j' := by rw [h1] at h'; omega
  exact ⟨Fin.ext h1, Fin.ext h2⟩

lemma adr_inj {k k' : Fin 5} {i i' : Fin n} {j j' : Fin m} (h : adr k i j = adr k' i' j') :
    k = k' ∧ i = i' ∧ j = j' := by
  have h1 := rc_lt i j
  have h2 := rc_lt i' j'
  have h3 := j.2
  have h4 := j'.2
  have key : k = k' ∧ ((i:ℕ):ℤ) * m + (j:ℕ) = (i':ℕ) * m + (j':ℕ) := by
    unfold adr base at h
    generalize ((i:ℕ):ℤ) * m = A at *
    generalize ((i':ℕ):ℤ) * m = A' at *
    generalize (n:ℤ) * m = N at *
    fin_cases k <;> fin_cases k' <;> simp at h ⊢ <;> omega
  exact ⟨key.1, rc_inj key.2⟩

end FR
end -- FA

section -- FB
open MeasureTheory NonmonotoneSubmod.Shared ForestRoundingNSW.Rounding SmaleNinth

namespace FR
variable {n m : ℕ}

@[simp] lemma ceff_const (d q) (c : RAMConfig) : ceff (.const d q) c =
  ⟨c.pc+1, Function.update c.regs d q, c.ptrs, c.mem⟩ := by simp [ceff, RAMStep]
@[simp] lemma ceff_add (d i j) (c : RAMConfig) : ceff (.add d i j) c =
  ⟨c.pc+1, Function.update c.regs d (c.regs i + c.regs j), c.ptrs, c.mem⟩ := by simp [ceff, RAMStep]
@[simp] lemma ceff_sub (d i j) (c : RAMConfig) : ceff (.sub d i j) c =
  ⟨c.pc+1, Function.update c.regs d (c.regs i - c.regs j), c.ptrs, c.mem⟩ := by simp [ceff, RAMStep]
@[simp] lemma ceff_mul (d i j) (c : RAMConfig) : ceff (.mul d i j) c =
  ⟨c.pc+1, Function.update c.regs d (c.regs i * c.regs j), c.ptrs, c.mem⟩ := by simp [ceff, RAMStep]
@[simp] lemma ceff_div (d i j) (c : RAMConfig) : ceff (.div d i j) c =
  ⟨c.pc+1, Function.update c.regs d (c.regs i / c.regs j), c.ptrs, c.mem⟩ := by simp [ceff, RAMStep]
@[simp] lemma ceff_load (d q) (c : RAMConfig) : ceff (.load d q) c =
  ⟨c.pc+1, Function.update c.regs d (c.mem (c.ptrs q)), c.ptrs, c.mem⟩ := by simp [ceff, RAMStep]
@[simp] lemma ceff_store (q i) (c : RAMConfig) : ceff (.store q i) c =
  ⟨c.pc+1, c.regs, c.ptrs, Function.update c.mem (c.ptrs q) (c.regs i)⟩ := by simp [ceff, RAMStep]
@[simp] lemma ceff_pset (q i) (c : RAMConfig) : ceff (.pset q i) c =
  ⟨c.pc+1, c.regs, Function.update c.ptrs q i, c.mem⟩ := by simp [ceff, RAMStep]
@[simp] lemma ceff_pcopy (q i) (c : RAMConfig) : ceff (.pcopy q i) c =
  ⟨c.pc+1, c.regs, Function.update c.ptrs q (c.ptrs i), c.mem⟩ := by simp [ceff, RAMStep]
@[simp] lemma ceff_pinc (q) (c : RAMConfig) : ceff (.pinc q) c =
  ⟨c.pc+1, c.regs, Function.update c.ptrs q (c.ptrs q + 1), c.mem⟩ := by simp [ceff, RAMStep]
@[simp] lemma ceff_pdec (q) (c : RAMConfig) : ceff (.pdec q) c =
  ⟨c.pc+1, c.regs, Function.update c.ptrs q (c.ptrs q - 1), c.mem⟩ := by simp [ceff, RAMStep]
lemma ceff_jle (i t) (c : RAMConfig) : ceff (.jle i t) c =
  ⟨if c.regs i ≤ 0 then t else c.pc+1, c.regs, c.ptrs, c.mem⟩ := by
  by_cases h : c.regs i ≤ 0 <;> simp [ceff, RAMStep, h]
lemma ceff_pjle (i j t) (c : RAMConfig) : ceff (.pjle i j t) c =
  ⟨if c.ptrs i ≤ c.ptrs j then t else c.pc+1, c.regs, c.ptrs, c.mem⟩ := by
  by_cases h : c.ptrs i ≤ c.ptrs j <;> simp [ceff, RAMStep, h]
@[simp] lemma ceff_jmp (t) (c : RAMConfig) : ceff (.pjle 2 2 t) c =
  ⟨t, c.regs, c.ptrs, c.mem⟩ := by simp [ceff_pjle]

section rep
variable {ν : Tape} {s : St n m} {pc : ℕ} {R : ℕ → ℝ} {p : ℕ → ℤ} {M : ℤ → ℝ} {u : ℕ}

lemma Rep.pc' (h : Rep ν s ⟨pc, R, p, M⟩ u) (pc') : Rep ν s ⟨pc', R, p, M⟩ u :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩

lemma Rep.setReg (h : Rep ν s ⟨pc, R, p, M⟩ u) (pc' d v) :
    Rep ν { s with r := Function.update s.r d v } ⟨pc', Function.update R d v, p, M⟩ u :=
  ⟨by have := h.1; simp only at this ⊢; rw [this], h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩

lemma Rep.setPtr (h : Rep ν s ⟨pc, R, p, M⟩ u) (pc' x v) (hx : x = 8 ∨ ∃ e, x = 13+4*e) :
    Rep ν s ⟨pc', R, Function.update p x v, M⟩ u := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have key : ∀ y, y ≠ x → Function.update p x v y = p y := fun y hy => Function.update_of_ne hy _ _
  refine ⟨h1, ?_, ?_, ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, h9, h10⟩ <;>
    simp only at * <;> rw [key _ (by rcases hx with rfl | ⟨e, rfl⟩ <;> omega)] <;> solve_by_elim

lemma Rep.setA (h : Rep ν s ⟨pc, R, p, M⟩ u) (pc' d) (i : Fin n) (v w : ℤ) (hv : v = (i:ℕ))
    (hw : w = (i:ℕ) * m) :
    Rep ν { s with a := Function.update s.a d i }
      ⟨pc', R, Function.update (Function.update p (10+4*d) v) (11+4*d) w, M⟩ u := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only at *
  refine ⟨h1, ?_, ?_, ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, h9, h10⟩ <;>
    simp only at *
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h2]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h3]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h4]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h5]
  · rw [Function.update_of_ne (by omega)]
    by_cases hk : k = d
    · subst hk; simp [hv]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hk, h6]
  · by_cases hk : k = d
    · subst hk; simp [hw]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne hk, h7]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h8]

lemma Rep.setJ (h : Rep ν s ⟨pc, R, p, M⟩ u) (pc' d) (i : Fin m) (v : ℤ) (hv : v = (i:ℕ)) :
    Rep ν { s with j := Function.update s.j d i }
      ⟨pc', R, Function.update p (12+4*d) v, M⟩ u := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only at *
  refine ⟨h1, ?_, ?_, ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, h9, h10⟩ <;>
    simp only at *
  · rw [Function.update_of_ne (by omega), h2]
  · rw [Function.update_of_ne (by omega), h3]
  · rw [Function.update_of_ne (by omega), h4]
  · rw [Function.update_of_ne (by omega), h5]
  · rw [Function.update_of_ne (by omega), h6]
  · rw [Function.update_of_ne (by omega), h7]
  · by_cases hk : k = d
    · subst hk; simp [hv]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hk, h8]

lemma Rep.setMem (h : Rep ν s ⟨pc, R, p, M⟩ u) (pc' k i j v) :
    Rep ν { s with M := Function.update s.M k (upd2 (s.M k) i j v) }
      ⟨pc', R, p, Function.update M (adr k i j) v⟩ u := by
  refine ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, fun k' i' j' => ?_, h.10⟩
  have h9 := h.9 k' i' j'
  simp only at *
  by_cases hk : k' = k ∧ i' = i ∧ j' = j
  · obtain ⟨rfl, rfl, rfl⟩ := hk; simp [upd2]
  · rw [Function.update_of_ne (fun e => hk (adr_inj e)), h9]
    by_cases hk' : k' = k
    · subst hk'
      have : ¬ (i' = i ∧ j' = j) := fun e => hk ⟨rfl, e⟩
      simp [upd2, this]
    · rw [Function.update_of_ne hk']

end rep

variable {P : Program} {g : Oracle n m} {ν : Tape}

lemma adr_ok {s : St n m} {c : RAMConfig} {u : ℕ} (R : Rep ν s c u) (k a j)
    (h : CodeAt P c.pc (addrC k a j)) :
    ∃ p, Rch P g ν 2 c u ⟨c.pc+2, c.regs, p, c.mem⟩ u ∧ p 8 = adr k (s.a a) (s.j j) ∧
      Rep ν s ⟨c.pc+2, c.regs, p, c.mem⟩ u ∧ ∀ e, p (13+4*e) = c.ptrs (13+4*e) := by
  obtain ⟨pc, r, p, M⟩ := c
  have hb := R.pb k
  have ha := R.pr a
  have hj := R.pj j
  simp only at *
  unfold addrC at h
  by_cases hk : k = 4
  · subst hk
    rw [if_pos rfl] at h
    have h0 := h.at 0 (by simp)
    have h1 := h.at 1 (by simp)
    refine ⟨_, (Rch.psub h0).trans (Rch.psub h1), ?_, (R.setPtr 0 _ _ (Or.inl rfl)).setPtr _ _ _ (Or.inl rfl), fun e => ?_⟩
    · have : p 7 = -1 := hb
      simp [adr, ha, hj, this, show 12+4*j ≠ 8 by omega]
    · rw [Function.update_of_ne (by omega)]
      simp only
      rw [Function.update_of_ne (by omega)]
  · rw [if_neg hk] at h
    have h0 := h.at 0 (by simp)
    have h1 := h.at 1 (by simp)
    refine ⟨_, (Rch.padd h0).trans (Rch.padd h1), ?_, (R.setPtr 0 _ _ (Or.inl rfl)).setPtr _ _ _ (Or.inl rfl), fun e => ?_⟩
    · simp [adr, ha, hj, hb, show 12+4*j ≠ 8 by omega, hk]
    · rw [Function.update_of_ne (by omega)]
      simp only
      rw [Function.update_of_ne (by omega)]

lemma addrC_len (k a j) : (addrC k a j).length = 2 := by
  unfold addrC; split <;> rfl

lemma op_ok (o : Op) {s : St n m} {c : RAMConfig} {u : ℕ} (R : Rep ν s c u)
    (h : CodeAt P c.pc o.comp) :
    ∃ c' u', Rch P g ν o.comp.length c u c' u' ∧ c'.pc = c.pc + o.comp.length ∧
      Rep ν (o.exec g s) c' u' ∧ ∀ e, c'.ptrs (13+4*e) = c.ptrs (13+4*e) := by
  cases o with
  | const d q =>
    refine ⟨_, u, Rch.core (h.at 0 (by simp [Op.comp])), by simp [Op.comp], ?_, ?_⟩
    · obtain ⟨pc, r, p, M⟩ := c; simpa [Op.comp, Op.exec] using R.setReg _ _ _
    · simp [Op.comp]
  | add d a b =>
    refine ⟨_, u, Rch.core (h.at 0 (by simp [Op.comp])), by simp [Op.comp], ?_, ?_⟩
    · obtain ⟨pc, r, p, M⟩ := c; have := R.regs; simp only at this; subst this
      simpa [Op.comp, Op.exec] using R.setReg _ _ _
    · simp [Op.comp]
  | sub d a b =>
    refine ⟨_, u, Rch.core (h.at 0 (by simp [Op.comp])), by simp [Op.comp], ?_, ?_⟩
    · obtain ⟨pc, r, p, M⟩ := c; have := R.regs; simp only at this; subst this
      simpa [Op.comp, Op.exec] using R.setReg _ _ _
    · simp [Op.comp]
  | mul d a b =>
    refine ⟨_, u, Rch.core (h.at 0 (by simp [Op.comp])), by simp [Op.comp], ?_, ?_⟩
    · obtain ⟨pc, r, p, M⟩ := c; have := R.regs; simp only at this; subst this
      simpa [Op.comp, Op.exec] using R.setReg _ _ _
    · simp [Op.comp]
  | div d a b =>
    refine ⟨_, u, Rch.core (h.at 0 (by simp [Op.comp])), by simp [Op.comp], ?_, ?_⟩
    · obtain ⟨pc, r, p, M⟩ := c; have := R.regs; simp only at this; subst this
      simpa [Op.comp, Op.exec] using R.setReg _ _ _
    · simp [Op.comp]
  | ld d k a j =>
    obtain ⟨p, h1, h2, h3, h4⟩ := adr_ok (g := g) R k a j h.left
    have hr := h.right
    rw [addrC_len] at hr
    have h5 := Rch.core (g := g) (ν := ν) (u := u) (c := ⟨c.pc+2, c.regs, p, c.mem⟩) (hr.at 0 (by simp))
    refine ⟨_, u, by simpa [Op.comp, addrC_len] using h1.trans h5, by simp [Op.comp, addrC_len], ?_, ?_⟩
    · have := h3.mem k (s.a a) (s.j j)
      simp only at this
      simpa [h2, this, Op.exec] using h3.setReg _ d _
    · simpa using h4
  | st k a j v =>
    obtain ⟨p, h1, h2, h3, h4⟩ := adr_ok (g := g) R k a j h.left
    have hr := h.right
    rw [addrC_len] at hr
    have h5 := Rch.core (g := g) (ν := ν) (u := u) (c := ⟨c.pc+2, c.regs, p, c.mem⟩) (hr.at 0 (by simp))
    refine ⟨_, u, by simpa [Op.comp, addrC_len] using h1.trans h5, by simp [Op.comp, addrC_len], ?_, ?_⟩
    · have := R.regs
      simpa [h2, this, Op.exec] using h3.setMem _ k _ _ _
    · simpa using h4
  | evalD d a j =>
    have h0 := h.at 0 (by simp [Op.comp])
    simp only [Op.comp, List.getElem_cons_zero, add_zero] at h0
    have ha := R.pa a
    have hj := R.pj j
    have hr := R.pr a
    refine ⟨⟨c.pc+1, Function.update c.regs d (partialDeriv (F (g (s.a a))) (s.j j) (s.M 0 (s.a a))), c.ptrs, c.mem⟩, u, Rch.one fun w => ?_, by simp [Op.comp], ?_, by simp⟩
    · have hv : readVec c.mem (c.ptrs (11+4*a)) m = s.M 0 (s.a a) := by
        funext x
        have := R.mem 0 (s.a a) x
        simpa [readVec, hr, adr, base] using this
      have hc : (0 ≤ c.ptrs (10+4*a) ∧ (c.ptrs (10+4*a)).toNat < n) ∧
          (0 ≤ c.ptrs (12+4*j) ∧ (c.ptrs (12+4*j)).toNat < m) := by
        rw [ha, hj]; simp
      simp only [step, h0, hc, hv]
      simp [ha, hj]
    · obtain ⟨pc, r, p, M⟩ := c
      exact R.setReg _ _ _
  | unif d =>
    have h0 := h.at 0 (by simp [Op.comp])
    simp only [Op.comp, List.getElem_cons_zero, add_zero] at h0
    refine ⟨⟨c.pc+1, Function.update c.regs d (ν u : ℝ), c.ptrs, c.mem⟩, u+1, Rch.one fun w => ?_, by simp [Op.comp], ?_, by simp⟩
    · simp [step, h0]
    · have h10 := R.tape
      obtain ⟨pc, r, p, M⟩ := c
      have := (R.setReg (pc+1) d (ν u : ℝ))
      refine ⟨?_, this.2, this.3, this.4, this.5, this.6, this.7, this.8, this.9, fun t => ?_⟩
      · simpa [Op.exec, h10 0] using this.1
      · simp [Op.exec, h10 (t+1), add_comm, add_left_comm]
  | movA d a =>
    have h0 := Rch.core (g := g) (ν := ν) (u := u) (h.at 0 (by simp [Op.comp]))
    have h1 := Rch.core (g := g) (ν := ν) (u := u) (c := ⟨c.pc+1, c.regs, Function.update c.ptrs (10+4*d) (c.ptrs (10+4*a)), c.mem⟩) (h.at 1 (by simp [Op.comp]))
    simp only [Op.comp, List.getElem_cons_zero, ceff_pcopy] at h0 h1
    refine ⟨_, u, h0.trans h1, by simp [Op.comp], ?_, ?_⟩
    · obtain ⟨pc, r, p, M⟩ := c
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, ceff_pcopy]
      refine R.setA _ d (s.a a) _ _ (R.pa a) ?_
      rw [Function.update_of_ne (by omega)]; exact R.pr a
    · intro e
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, ceff_pcopy]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  | movJ d a =>
    refine ⟨_, u, Rch.core (h.at 0 (by simp [Op.comp])), by simp [Op.comp], ?_, ?_⟩
    · obtain ⟨pc, r, p, M⟩ := c
      simpa [Op.comp, Op.exec] using R.setJ _ d (s.j a) _ (R.pj a)
    · intro e
      simp only [Op.comp, List.getElem_cons_zero, ceff_pcopy]
      rw [Function.update_of_ne (by omega)]

end FR
end -- FB

section -- FC
open MeasureTheory NonmonotoneSubmod.Shared ForestRoundingNSW.Rounding SmaleNinth

namespace FR
variable {n m : ℕ}

def T : Cmd → ℕ → ℕ
  | .op _, _ => 3
  | .seq a b, N => T a N + T b N
  | .ite _ t e, N => T t N + T e N + 2
  | .forA _ b, N => N * (T b N + 6) + 5
  | .forJ _ b, N => N * (T b N + 6) + 5

lemma Op.len_le (o : Op) : o.comp.length ≤ 3 := by
  cases o <;> simp [Op.comp, addrC_len]

variable {P : Program} {g : Oracle n m} {ν : Tape}

def Ok (P : Program) (g : Oracle n m) (ν : Tape) (d L Tm : ℕ) (f : St n m → St n m)
    (o : ℕ) : Prop :=
  ∀ (s : St n m) (c : RAMConfig) (u : ℕ), c.pc = o → Rep ν s c u →
    ∃ t c' u', t ≤ Tm ∧ Rch P g ν t c u c' u' ∧ c'.pc = o + L ∧ Rep ν (f s) c' u' ∧
      ∀ e < 2*d, c'.ptrs (13+4*e) = c.ptrs (13+4*e)

lemma cond_ok (x : Cond) {s : St n m} {c : RAMConfig} {u tg : ℕ} (R : Rep ν s c u)
    (h : P[c.pc]? = some (x.comp tg)) :
    ∃ c', Rch P g ν 1 c u c' u ∧ Rep ν s c' u ∧ c'.ptrs = c.ptrs ∧
      ((x.holds s ∧ c'.pc = tg) ∨ (¬ x.holds s ∧ c'.pc = c.pc + 1)) := by
  cases x with
  | le k =>
    refine ⟨_, Rch.core h, ?_, by simp [ceff_jle], ?_⟩
    · obtain ⟨pc, r, p, M⟩ := c; rw [ceff_jle]; exact R.pc' _
    · by_cases hx : s.r k ≤ 0 <;> simp [ceff_jle, Cond.holds, R.regs, hx]
  | leA a b =>
    refine ⟨_, Rch.core h, ?_, by simp [ceff_pjle], ?_⟩
    · obtain ⟨pc, r, p, M⟩ := c; rw [ceff_pjle]; exact R.pc' _
    · by_cases hx : s.a a ≤ s.a b
      · have : ((s.a a : ℕ) : ℤ) ≤ (s.a b : ℕ) := by exact_mod_cast hx
        left; simp only [ceff_pjle, Cond.holds, R.pa, this, hx]; simp
      · have : ¬ ((s.a a : ℕ) : ℤ) ≤ (s.a b : ℕ) := by
          intro h'; exact hx (by exact_mod_cast h')
        right; simp only [ceff_pjle, Cond.holds, R.pa, this, hx]; simp
  | leJ a b =>
    refine ⟨_, Rch.core h, ?_, by simp [ceff_pjle], ?_⟩
    · obtain ⟨pc, r, p, M⟩ := c; rw [ceff_pjle]; exact R.pc' _
    · by_cases hx : s.j a ≤ s.j b
      · have : ((s.j a : ℕ) : ℤ) ≤ (s.j b : ℕ) := by exact_mod_cast hx
        left; simp only [ceff_pjle, Cond.holds, R.pj, this, hx]; simp
      · have : ¬ ((s.j a : ℕ) : ℤ) ≤ (s.j b : ℕ) := by
          intro h'; exact hx (by exact_mod_cast h')
        right; simp only [ceff_pjle, Cond.holds, R.pj, this, hx]; simp

lemma loopA {d o L Tm k : ℕ} {f : St n m → St n m}
    (hb : Ok P g ν (d+1) L Tm f (o+5))
    (h2 : P[o+2]? = some (.core (.pjle 0 (13+4*(2*d)) (o + 5 + L + 3))))
    (h3 : P[o+3]? = some (.core (.pcopy (10+4*k) (13+4*(2*d)))))
    (h4 : P[o+4]? = some (.core (.pcopy (11+4*k) (13+4*(2*d+1)))))
    (h5 : P[o+5+L]? = some (.core (.pinc (13+4*(2*d)))))
    (h6 : P[o+5+L+1]? = some (.pointerAdd (13+4*(2*d+1)) (13+4*(2*d+1)) 1))
    (h7 : P[o+5+L+2]? = some (jmp (o+2))) :
    ∀ r i, i + r = n → ∀ (s : St n m) (c : RAMConfig) (u : ℕ), c.pc = o + 2 → Rep ν s c u →
      c.ptrs (13+4*(2*d)) = i → c.ptrs (13+4*(2*d+1)) = i * m →
      ∃ t c' u', t ≤ r * (Tm + 6) + 1 ∧ Rch P g ν t c u c' u' ∧ c'.pc = o + 5 + L + 3 ∧
        Rep ν (((List.finRange n).drop i).foldl
          (fun s i => f { s with a := Function.update s.a k i }) s) c' u' ∧
        ∀ e < 2*d, c'.ptrs (13+4*e) = c.ptrs (13+4*e) := by
  intro r
  induction r with
  | zero =>
    intro i hi s c u hpc R hh hm
    have hs := Rch.core (g := g) (ν := ν) (u := u) (c := c) (by rw [hpc]; exact h2)
    refine ⟨1, _, u, by omega, hs, ?_, ?_, ?_⟩
    · rw [ceff_pjle, R.p0, hh]; simp; omega
    · rw [List.drop_eq_nil_of_le (by simp; omega), List.foldl_nil, ceff_pjle]
      obtain ⟨pc, r, p, M⟩ := c; exact R.pc' _
    · simp [ceff_pjle]
  | succ r ih =>
    intro i hi s c u hpc R hh hm
    have s1 := Rch.core (g := g) (ν := ν) (u := u) (c := c) (by rw [hpc]; exact h2)
    have hlt : ¬ ((n:ℤ) ≤ i) := by omega
    rw [ceff_pjle, R.p0, hh, if_neg hlt] at s1
    have s2 := Rch.core (g := g) (ν := ν) (u := u)
      (c := ⟨c.pc+1, c.regs, c.ptrs, c.mem⟩) (by simp only [hpc]; exact h3)
    rw [ceff_pcopy] at s2
    have s3 := Rch.core (g := g) (ν := ν) (u := u)
      (c := ⟨c.pc+1+1, c.regs, Function.update c.ptrs (10+4*k) (c.ptrs (13+4*(2*d))), c.mem⟩)
      (by simp only [hpc]; exact h4)
    rw [ceff_pcopy] at s3
    simp only at s2 s3
    rw [Function.update_of_ne (by omega), hh, hm] at s3
    rw [hh] at s2
    have R3 : Rep ν { s with a := Function.update s.a k ⟨i, by omega⟩ }
      ⟨c.pc+1+1+1, c.regs, Function.update (Function.update c.ptrs (10+4*k) (i:ℤ)) (11+4*k) ((i:ℤ)*m), c.mem⟩ u := by
      obtain ⟨pc, r, p, M⟩ := c; exact R.setA _ k ⟨i, by omega⟩ _ _ rfl rfl
    obtain ⟨t4, c4, u4, ht4, s4, pc4, R4, hid4⟩ := hb _ _ u (by simp only [hpc]) R3
    have hh4 := hid4 (2*d) (by omega)
    have hm4 := hid4 (2*d+1) (by omega)
    simp only at hh4 hm4
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hh] at hh4
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm] at hm4
    have s5 := Rch.core (g := g) (ν := ν) (u := u4) (c := c4) (by rw [pc4]; exact h5)
    rw [ceff_pinc] at s5
    have s6 := Rch.padd (g := g) (ν := ν) (u := u4)
      (c := ⟨c4.pc+1, c4.regs, Function.update c4.ptrs (13+4*(2*d)) (c4.ptrs (13+4*(2*d)) + 1), c4.mem⟩)
      (by simp only [pc4]; exact h6)
    simp only at s6
    have hp1 := R4.p1
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hh4, hm4, hp1] at s6
    rw [hh4] at s5
    have s7 := Rch.core (g := g) (ν := ν) (u := u4)
      (c := ⟨c4.pc+1+1, c4.regs, Function.update (Function.update c4.ptrs (13+4*(2*d)) ((i:ℤ)+1)) (13+4*(2*d+1)) ((i:ℤ)*m+m), c4.mem⟩)
      (by simp only [pc4]; exact h7)
    rw [ceff_jmp] at s7
    have R7 : Rep ν (f { s with a := Function.update s.a k ⟨i, by omega⟩ })
        ⟨o+2, c4.regs, Function.update (Function.update c4.ptrs (13+4*(2*d)) ((i:ℤ)+1)) (13+4*(2*d+1)) ((i:ℤ)*m+m), c4.mem⟩ u4 := by
      obtain ⟨pc, r, p, M⟩ := c4
      exact (R4.setPtr 0 _ _ (Or.inr ⟨_, rfl⟩)).setPtr _ _ _ (Or.inr ⟨_, rfl⟩)
    obtain ⟨t8, c8, u8, ht8, s8, pc8, R8, hid8⟩ := ih (i+1) (by omega) _ _ u4 rfl R7
      (by simp only; rw [Function.update_of_ne (by omega), Function.update_self]; push_cast; rfl)
      (by simp only; rw [Function.update_self]; push_cast; ring)
    refine ⟨_, c8, u8, ?_, (((((s1.trans s2).trans s3).trans s4).trans s5).trans (s6.trans s7)).trans s8, pc8, ?_, ?_⟩
    · nlinarith
    · rw [List.drop_eq_getElem_cons (by simp; omega : i < (List.finRange n).length), List.foldl_cons]
      simpa using R8
    · intro e he
      rw [hid8 e he]
      simp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hid4 e (by omega)]
      simp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

lemma loopJ {d o L Tm k : ℕ} {f : St n m → St n m}
    (hb : Ok P g ν (d+1) L Tm f (o+3))
    (h2 : P[o+1]? = some (.core (.pjle 1 (13+4*(2*d)) (o + 3 + L + 2))))
    (h3 : P[o+2]? = some (.core (.pcopy (12+4*k) (13+4*(2*d)))))
    (h5 : P[o+3+L]? = some (.core (.pinc (13+4*(2*d)))))
    (h7 : P[o+3+L+1]? = some (jmp (o+1))) :
    ∀ r i, i + r = m → ∀ (s : St n m) (c : RAMConfig) (u : ℕ), c.pc = o + 1 → Rep ν s c u →
      c.ptrs (13+4*(2*d)) = i →
      ∃ t c' u', t ≤ r * (Tm + 6) + 1 ∧ Rch P g ν t c u c' u' ∧ c'.pc = o + 3 + L + 2 ∧
        Rep ν (((List.finRange m).drop i).foldl
          (fun s i => f { s with j := Function.update s.j k i }) s) c' u' ∧
        ∀ e < 2*d, c'.ptrs (13+4*e) = c.ptrs (13+4*e) := by
  intro r
  induction r with
  | zero =>
    intro i hi s c u hpc R hh
    have hs := Rch.core (g := g) (ν := ν) (u := u) (c := c) (by rw [hpc]; exact h2)
    refine ⟨1, _, u, by omega, hs, ?_, ?_, ?_⟩
    · rw [ceff_pjle, R.p1, hh]; simp; omega
    · rw [List.drop_eq_nil_of_le (by simp; omega), List.foldl_nil, ceff_pjle]
      obtain ⟨pc, r, p, M⟩ := c; exact R.pc' _
    · simp [ceff_pjle]
  | succ r ih =>
    intro i hi s c u hpc R hh
    have s1 := Rch.core (g := g) (ν := ν) (u := u) (c := c) (by rw [hpc]; exact h2)
    have hlt : ¬ ((m:ℤ) ≤ i) := by omega
    rw [ceff_pjle, R.p1, hh, if_neg hlt] at s1
    have s2 := Rch.core (g := g) (ν := ν) (u := u)
      (c := ⟨c.pc+1, c.regs, c.ptrs, c.mem⟩) (by simp only [hpc]; exact h3)
    rw [ceff_pcopy] at s2
    simp only at s2
    rw [hh] at s2
    have R3 : Rep ν { s with j := Function.update s.j k ⟨i, by omega⟩ }
      ⟨c.pc+1+1, c.regs, Function.update c.ptrs (12+4*k) (i:ℤ), c.mem⟩ u := by
      obtain ⟨pc, r, p, M⟩ := c; exact R.setJ _ k ⟨i, by omega⟩ _ rfl
    obtain ⟨t4, c4, u4, ht4, s4, pc4, R4, hid4⟩ := hb _ _ u (by simp only [hpc]) R3
    have hh4 := hid4 (2*d) (by omega)
    simp only at hh4
    rw [Function.update_of_ne (by omega), hh] at hh4
    have s5 := Rch.core (g := g) (ν := ν) (u := u4) (c := c4) (by rw [pc4]; exact h5)
    rw [ceff_pinc, hh4] at s5
    have s7 := Rch.core (g := g) (ν := ν) (u := u4)
      (c := ⟨c4.pc+1, c4.regs, Function.update c4.ptrs (13+4*(2*d)) ((i:ℤ)+1), c4.mem⟩)
      (by simp only [pc4]; exact h7)
    rw [ceff_jmp] at s7
    have R7 : Rep ν (f { s with j := Function.update s.j k ⟨i, by omega⟩ })
        ⟨o+1, c4.regs, Function.update c4.ptrs (13+4*(2*d)) ((i:ℤ)+1), c4.mem⟩ u4 := by
      obtain ⟨pc, r, p, M⟩ := c4
      exact R4.setPtr _ _ _ (Or.inr ⟨_, rfl⟩)
    obtain ⟨t8, c8, u8, ht8, s8, pc8, R8, hid8⟩ := ih (i+1) (by omega) _ _ u4 rfl R7
      (by simp only; rw [Function.update_self]; push_cast; rfl)
    refine ⟨_, c8, u8, ?_, ((((s1.trans s2).trans s4).trans s5).trans s7).trans s8, pc8, ?_, ?_⟩
    · nlinarith
    · rw [List.drop_eq_getElem_cons (by simp; omega : i < (List.finRange m).length), List.foldl_cons]
      simpa using R8
    · intro e he
      rw [hid8 e he]
      simp only
      rw [Function.update_of_ne (by omega), hid4 e (by omega)]
      simp only
      rw [Function.update_of_ne (by omega)]

theorem comp_ok [NeZero n] [NeZero m] (P : Program) (g : Oracle n m) (ν : Tape) :
    ∀ (x : Cmd) (d o : ℕ), CodeAt P o (comp x d o) →
      Ok P g ν d (len x) (T x (n+m)) (exec g x) o
  | .op x, d, o, h => by
    intro s c u hpc R
    subst hpc
    obtain ⟨c', u', h1, h2, h3, h4⟩ := op_ok (g := g) x R h
    exact ⟨_, c', u', x.len_le, h1, h2, h3, fun e _ => h4 e⟩
  | .seq a b, d, o, h => by
    intro s c u hpc R
    obtain ⟨t1, c1, u1, a1, a2, a3, a4, a5⟩ := comp_ok P g ν a d o h.left s c u hpc R
    have hr := h.right
    rw [len_comp] at hr
    obtain ⟨t2, c2, u2, b1, b2, b3, b4, b5⟩ := comp_ok P g ν b d _ hr _ c1 u1 a3 a4
    exact ⟨_, c2, u2, Nat.add_le_add a1 b1, a2.trans b2, by rw [b3, len]; omega, b4,
      fun e he => (b5 e he).trans (a5 e he)⟩
  | .ite x t e, d, o, h => by
    intro s c u hpc R
    have h0 : P[c.pc]? = some (x.comp (o + 1 + len e + 1)) := by
      have := h.left.at 0 (by simp); rw [hpc]; exact this
    have h1 := h.right.left
    have h2 := h.right.right.left
    have h3 := h.right.right.right
    simp only [len_comp, List.length_singleton] at h1 h2 h3
    obtain ⟨c1, a1, a2, a3, a4⟩ := cond_ok (g := g) x R h0
    rcases a4 with ⟨hx, hp⟩ | ⟨hx, hp⟩
    · obtain ⟨t2, c2, u2, b1, b2, b3, b4, b5⟩ := comp_ok P g ν t d _ h3 _ c1 u hp a2
      refine ⟨_, c2, u2, ?_, a1.trans b2, by rw [b3, len]; omega, ?_, fun e he => ?_⟩
      · simp only [T]; omega
      · simp only [exec, if_pos hx]; exact b4
      · rw [b5 e he, a3]
    · obtain ⟨t2, c2, u2, b1, b2, b3, b4, b5⟩ := comp_ok P g ν e d _ h1 _ c1 u (by rw [hp, hpc]) a2
      have s3 := Rch.core (g := g) (ν := ν) (u := u2) (c := c2) (by rw [b3]; exact h2.at 0 (by simp))
      simp only [List.getElem_cons_zero, ceff_jmp] at s3
      refine ⟨_, _, u2, ?_, (a1.trans b2).trans s3, by simp only [len]; omega, ?_, fun e he => ?_⟩
      · simp only [T]; omega
      · simp only [exec, if_neg hx]
        obtain ⟨pc, r, p, M⟩ := c2; exact b4.pc' _
      · simp only; rw [b5 e he, a3]
  | .forA k b, d, o, h => by
    intro s c u hpc R
    have hl := h.left
    have hc := h.right.left
    have hr := h.right.right
    simp only [len_comp, List.length_cons, List.length_nil] at hc hr
    have ih := comp_ok P g ν b (d+1) _ hc
    have a0 := hl.at 0 (by simp)
    have a1 := hl.at 1 (by simp)
    have a2 := hl.at 2 (by simp)
    have a3 := hl.at 3 (by simp)
    have a4 := hl.at 4 (by simp)
    have b0 := hr.at 0 (by simp)
    have b1 := hr.at 1 (by simp)
    have b2 := hr.at 2 (by simp)
    have b3 := hr.at 3 (by simp)
    have b4 := hr.at 4 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
    have s1 := Rch.core (g := g) (ν := ν) (u := u) (c := c) (by rw [hpc]; exact a0)
    rw [ceff_pset] at s1
    have s2 := Rch.core (g := g) (ν := ν) (u := u)
      (c := ⟨c.pc+1, c.regs, Function.update c.ptrs (13+4*(2*d)) 0, c.mem⟩) (by simp only [hpc]; exact a1)
    rw [ceff_pset] at s2
    simp only at s2
    have R2 : Rep ν s ⟨c.pc+1+1, c.regs, Function.update (Function.update c.ptrs (13+4*(2*d)) 0) (13+4*(2*d+1)) 0, c.mem⟩ u := by
      obtain ⟨pc, r, p, M⟩ := c
      exact (R.setPtr 0 _ _ (Or.inr ⟨_, rfl⟩)).setPtr _ _ _ (Or.inr ⟨_, rfl⟩)
    obtain ⟨t3, c3, u3, ht3, s3, pc3, R3, hid3⟩ := loopA (k := k) ih a2 a3 a4 b0 b1 b2 n 0 (by omega) s _ u
      (by simp only [hpc]) R2 (by simp only; rw [Function.update_of_ne (by omega)]; simp) (by simp)
    have s4 := Rch.core (g := g) (ν := ν) (u := u3) (c := c3) (by rw [pc3]; exact b3)
    rw [ceff_pset] at s4
    have s5 := Rch.core (g := g) (ν := ν) (u := u3)
      (c := ⟨c3.pc+1, c3.regs, Function.update c3.ptrs (10+4*k) 0, c3.mem⟩) (by simp only [pc3]; exact b4)
    rw [ceff_pset] at s5
    refine ⟨_, _, u3, ?_, (s1.trans s2).trans (s3.trans (s4.trans s5)), ?_, ?_, ?_⟩
    · have : n * (T b (n+m) + 6) ≤ (n+m) * (T b (n+m) + 6) := Nat.mul_le_mul_right _ (by omega)
      simp only [T]; omega
    · simp only [pc3, len]; omega
    · simp only [exec]
      obtain ⟨pc, r, p, M⟩ := c3
      simp only [List.drop_zero] at R3
      exact R3.setA _ k 0 _ _ (by simp) (by simp)
    · intro e he
      simp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hid3 e he]
      simp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  | .forJ k b, d, o, h => by
    intro s c u hpc R
    have hl := h.left
    have hc := h.right.left
    have hr := h.right.right
    simp only [len_comp, List.length_cons, List.length_nil] at hc hr
    have ih := comp_ok P g ν b (d+1) _ hc
    have a0 := hl.at 0 (by simp)
    have a1 := hl.at 1 (by simp)
    have a2 := hl.at 2 (by simp)
    have b0 := hr.at 0 (by simp)
    have b1 := hr.at 1 (by simp)
    have b2 := hr.at 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at a0 a1 a2 b0 b1 b2
    have s1 := Rch.core (g := g) (ν := ν) (u := u) (c := c) (by rw [hpc]; exact a0)
    rw [ceff_pset] at s1
    have R2 : Rep ν s ⟨c.pc+1, c.regs, Function.update c.ptrs (13+4*(2*d)) 0, c.mem⟩ u := by
      obtain ⟨pc, r, p, M⟩ := c
      exact R.setPtr _ _ _ (Or.inr ⟨_, rfl⟩)
    obtain ⟨t3, c3, u3, ht3, s3, pc3, R3, hid3⟩ := loopJ (k := k) ih a1 a2 b0 b1 m 0 (by omega) s _ u
      (by simp only [hpc]) R2 (by simp)
    have s4 := Rch.core (g := g) (ν := ν) (u := u3) (c := c3) (by rw [pc3]; exact b2)
    rw [ceff_pset] at s4
    refine ⟨_, _, u3, ?_, s1.trans (s3.trans s4), ?_, ?_, ?_⟩
    · have : m * (T b (n+m) + 6) ≤ (n+m) * (T b (n+m) + 6) := Nat.mul_le_mul_right _ (by omega)
      simp only [T]; omega
    · simp only [pc3, len]; omega
    · simp only [exec]
      obtain ⟨pc, r, p, M⟩ := c3
      simp only [List.drop_zero] at R3
      exact R3.setJ _ k 0 _ (by simp)
    · intro e he
      simp only
      rw [Function.update_of_ne (by omega), hid3 e he]
      simp only
      rw [Function.update_of_ne (by omega)]

/-! ### polynomial bound -/

def PolyB (f : ℕ → ℕ) : Prop := ∃ C, ∀ N, f N ≤ C * (N+1)^C

lemma PolyB.const (k : ℕ) : PolyB (fun _ => k) :=
  ⟨k, fun N => by
    have : 1 ≤ (N+1)^k := Nat.one_le_pow _ _ (by omega)
    nlinarith⟩

lemma PolyB.add {f f' : ℕ → ℕ} (h : PolyB f) (h' : PolyB f') : PolyB (fun N => f N + f' N) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', fun N => ?_⟩
  have h1 : (N+1)^C ≤ (N+1)^(C+C') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (N+1)^C' ≤ (N+1)^(C+C') := Nat.pow_le_pow_right (by omega) (by omega)
  have := hC N; have := hC' N
  nlinarith [Nat.mul_le_mul_left C h1, Nat.mul_le_mul_left C' h2]

lemma PolyB.nmul {f : ℕ → ℕ} (h : PolyB f) : PolyB (fun N => N * f N) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C + 1, fun N => ?_⟩
  calc N * f N ≤ (N+1) * (C * (N+1)^C) := Nat.mul_le_mul (by omega) (hC N)
    _ = C * (N+1)^(C+1) := by ring
    _ ≤ (C+1) * (N+1)^(C+1) := Nat.mul_le_mul_right _ (by omega)

lemma T_poly : ∀ x, PolyB (T x)
  | .op _ => PolyB.const 3
  | .seq a b => (T_poly a).add (T_poly b)
  | .ite _ a b => ((T_poly a).add (T_poly b)).add (PolyB.const 2)
  | .forA _ b => (((T_poly b).add (PolyB.const 6)).nmul).add (PolyB.const 5)
  | .forJ _ b => (((T_poly b).add (PolyB.const 6)).nmul).add (PolyB.const 5)

lemma PolyB.final {f : ℕ → ℕ} (h : PolyB f) : ∃ C, ∀ N, f N ≤ C * N^C + C := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C * 2^C + C, fun N => (hC N).trans ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; omega
  · have h1 : (N+1)^C ≤ (2*N)^C := Nat.pow_le_pow_left (by omega) _
    have h2 : N^C ≤ N^(C*2^C + C) := Nat.pow_le_pow_right hN (by omega)
    calc C * (N+1)^C ≤ C * (2*N)^C := Nat.mul_le_mul_left _ h1
      _ = (C * 2^C) * N^C := by rw [mul_pow]; ring
      _ ≤ (C * 2^C + C) * N^(C*2^C + C) := Nat.mul_le_mul (by omega) h2
      _ ≤ _ := by omega

end FR
end -- FC

section -- FD
open MeasureTheory NonmonotoneSubmod.Shared ForestRoundingNSW.Rounding SmaleNinth

namespace FR
variable {n m : ℕ}

/-! ### input memory -/

lemma blockAt_lt {base : ℤ} {r w : ℕ} {cell : Fin r → Fin w → ℝ} {a : ℤ} (h : a < base) :
    blockAt base r w cell a = none := by
  unfold blockAt; rw [if_neg (by omega)]

lemma blockAt_ge {base : ℤ} {r w : ℕ} {cell : Fin r → Fin w → ℝ} {a : ℤ} (hw : 0 < w)
    (h : base + r * w ≤ a) : blockAt base r w cell a = none := by
  unfold blockAt
  have h0 : (0:ℤ) ≤ r * w := by positivity
  rw [if_pos (by omega)]
  have : ¬ ((a - base).toNat / w < r) := by
    rw [not_lt, Nat.le_div_iff_mul_le hw]
    zify
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  rw [dif_neg this]

lemma blockAt_in {base : ℤ} {r w : ℕ} {cell : Fin r → Fin w → ℝ} (i : Fin r) (j : Fin w) :
    blockAt base r w cell (base + (i:ℕ) * w + (j:ℕ)) = some (cell i j) := by
  unfold blockAt
  have hw : 0 < w := j.pos
  have h0 : (0:ℤ) ≤ (i:ℕ) * w := by positivity
  rw [if_pos (by omega)]
  have e : (base + (i:ℕ) * w + (j:ℕ) - base).toNat = w * i + j := by
    have : (base + (i:ℕ) * w + (j:ℕ) - base) = ((w * i + j : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have h1 : (base + (i:ℕ) * w + (j:ℕ) - base).toNat / w = i := by
    rw [e, Nat.mul_add_div hw, Nat.div_eq_of_lt j.2, add_zero]
  have h2 : (base + (i:ℕ) * w + (j:ℕ) - base).toNat % w = j := by
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  rw [dif_pos (by rw [h1]; exact i.2), dif_pos (by rw [h2]; exact j.2)]
  simp only [h1, h2]

noncomputable def St.init [NeZero n] [NeZero m] (x : Fin n → Fin m → ℝ) (E : Fin n → Finset (Fin m))
    (ν : Tape) : St n m where
  r := fun _ => 0
  a := fun _ => 0
  j := fun _ => 0
  M := fun k => match k with
    | 0 => x
    | 1 => fun i j => ind (E i) j
    | _ => fun _ _ => 0
  tape := ν

lemma inputMem_adr [NeZero n] [NeZero m] (x : Fin n → Fin m → ℝ) (G : Finset (Fin m))
    (E : Fin n → Finset (Fin m)) (ν : Tape) (k : Fin 5) (i : Fin n) (j : Fin m) :
    inputMem n m x G E (adr k i j) = (St.init x E ν).M k i j := by
  have hm : 0 < m := j.pos
  have h1 := rc_lt i j
  have h3 := j.2
  have hj0 : (0:ℤ) ≤ (j:ℕ) := by positivity
  have hN : (0:ℤ) ≤ (n:ℤ) * m := by positivity
  unfold inputMem
  fin_cases k
  · have : adr (0 : Fin 5) i j = 0 + (i:ℕ) * m + (j:ℕ) := by simp [adr, base]
    simp only [Fin.zero_eta, this, blockAt_in, Option.getD_some, St.init]
  · have e : adr (1 : Fin 5) i j = ((n*m+m : ℕ):ℤ) + (i:ℕ) * m + (j:ℕ) := by
      simp [adr, base]
    simp only [Fin.mk_one, e]
    rw [blockAt_ge hm (by push_cast; omega), blockAt_ge hm (by push_cast; omega), blockAt_in]
    simp [St.init]
  · have e : adr (2 : Fin 5) i j = 2*(n*m)+m + (i:ℕ) * m + (j:ℕ) := by
      simp [adr, base]
    simp only [Fin.reduceFinMk, e]
    rw [blockAt_ge hm (by push_cast; omega), blockAt_ge hm (by push_cast; omega),
      blockAt_ge hm (by push_cast; omega)]
    simp [St.init]
  · have e : adr (3 : Fin 5) i j = 3*(n*m)+m + (i:ℕ) * m + (j:ℕ) := by
      simp [adr, base]
    simp only [Fin.reduceFinMk, e]
    rw [blockAt_ge hm (by push_cast; omega), blockAt_ge hm (by push_cast; omega),
      blockAt_ge hm (by push_cast; omega)]
    simp [St.init]
  · have e : adr (4 : Fin 5) i j = -1 - ((i:ℕ) * m) - (j:ℕ) := by
      simp [adr]
    simp only [Fin.reduceFinMk, e]
    rw [blockAt_lt (by omega), blockAt_lt (by push_cast; omega),
      blockAt_lt (by push_cast; omega)]
    simp [St.init]

/-! ### whole program -/

def prel (H : ℕ) : List Instr :=
  [.core (.pjle 0 2 H), .core (.pjle 1 2 H), .core (.pjle 0 13 6), .pointerAdd 8 8 1,
   .core (.pinc 13), jmp 2, .pointerAdd 4 8 1, .pointerAdd 5 4 8, .pointerAdd 6 5 8,
   .core (.pdec 7)]

def prog (x : Cmd) : Program := prel (10 + len x) ++ (comp x 0 10 ++ [.halt])

lemma prel_loop {P : Program} {g : Oracle n m} {ν : Tape} {H : ℕ} (hP : CodeAt P 0 (prel H)) :
    ∀ r i, i + r = n → ∀ (c : RAMConfig), c.pc = 2 → c.ptrs 0 = n → c.ptrs 1 = m → c.ptrs 2 = 0 →
      c.ptrs 13 = i → c.ptrs 8 = i * m →
      Rch P g ν (4*r+1) c 0
        ⟨6, c.regs, Function.update (Function.update c.ptrs 13 n) 8 (n*m), c.mem⟩ 0 := by
  intro r
  have a2 := hP.at 2 (by simp [prel])
  have a3 := hP.at 3 (by simp [prel])
  have a4 := hP.at 4 (by simp [prel])
  have a5 := hP.at 5 (by simp [prel])
  simp only [prel, List.getElem_cons_zero, List.getElem_cons_succ, zero_add] at a2 a3 a4 a5
  induction r with
  | zero =>
    intro i hi c hpc h0 h1 h2 h13 h8
    have s1 := Rch.core (g := g) (ν := ν) (u := 0) (c := c) (by rw [hpc]; exact a2)
    rw [ceff_pjle, h0, h13, if_pos (by omega)] at s1
    have hin : i = n := by omega
    subst hin
    rw [← h13, Function.update_eq_self, h13, ← h8, Function.update_eq_self]
    exact s1
  | succ r ih =>
    intro i hi c hpc h0 h1 h2 h13 h8
    have s1 := Rch.core (g := g) (ν := ν) (u := 0) (c := c) (by rw [hpc]; exact a2)
    rw [ceff_pjle, h0, h13, if_neg (by omega)] at s1
    have s2 := Rch.padd (g := g) (ν := ν) (u := 0) (c := ⟨c.pc+1, c.regs, c.ptrs, c.mem⟩)
      (by simp only [hpc]; exact a3)
    simp only at s2
    have s3 := Rch.core (g := g) (ν := ν) (u := 0)
      (c := ⟨c.pc+1+1, c.regs, Function.update c.ptrs 8 (c.ptrs 8 + c.ptrs 1), c.mem⟩)
      (by simp only [hpc]; exact a4)
    rw [ceff_pinc] at s3
    have s4 := Rch.core (g := g) (ν := ν) (u := 0)
      (c := ⟨c.pc+1+1+1, c.regs, Function.update (Function.update c.ptrs 8 (c.ptrs 8 + c.ptrs 1)) 13
        ((Function.update c.ptrs 8 (c.ptrs 8 + c.ptrs 1)) 13 + 1), c.mem⟩)
      (by simp only [hpc]; exact a5)
    rw [ceff_jmp] at s4
    have s5 := ih (i+1) (by omega) ⟨2, c.regs, Function.update (Function.update c.ptrs 8 (c.ptrs 8 + c.ptrs 1)) 13
        ((Function.update c.ptrs 8 (c.ptrs 8 + c.ptrs 1)) 13 + 1), c.mem⟩ rfl (by simp [h0]) (by simp [h1])
        (by simp [h2]) (by simp [h13]) (by simp [h8, h1]; ring)
    have s6 := ((s1.trans s2).trans (s3.trans s4)).trans s5
    have e : 1 + 1 + (1 + 1) + (4*r+1) = 4*(r+1)+1 := by ring
    rw [e] at s6
    convert s6 using 2
    funext y
    by_cases h8 : y = 8
    · subst h8; simp
    · by_cases h13 : y = 13
      · subst h13; simp
      · simp [h8, h13]

lemma prog_core (x : Cmd) [NeZero n] [NeZero m] (g : Oracle n m) (ν : Tape)
    (x0 : Fin n → Fin m → ℝ) (G : Finset (Fin m)) (E : Fin n → Finset (Fin m)) :
    ∃ t c u, t ≤ 4 * (n+m) + 7 + T x (n+m) ∧
      Rch (prog x) g ν t (initState n m x0 G E).cfg 0 c u ∧
      (prog x)[c.pc]? = some .halt ∧ Rep ν (exec g x (St.init x0 E ν)) c u := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hP : CodeAt (prog x) 0 (prog x) := fun i _ => by rw [zero_add]
  have hp := hP.left
  have hc := hP.right.left
  have hh := hP.right.right.at 0 (by simp)
  have hlen : 0 + (prel (10 + len x)).length = 10 := rfl
  rw [hlen] at hc
  rw [hlen, len_comp] at hh
  simp only [List.getElem_cons_zero, add_zero] at hh
  have a0 := hp.at 0 (by simp [prel])
  have a1 := hp.at 1 (by simp [prel])
  have a6 := hp.at 6 (by simp [prel])
  have a7 := hp.at 7 (by simp [prel])
  have a8 := hp.at 8 (by simp [prel])
  have a9 := hp.at 9 (by simp [prel])
  simp only [prel, List.getElem_cons_zero, List.getElem_cons_succ, zero_add] at a0 a1 a6 a7 a8 a9
  set c0 := (initState n m x0 G E).cfg with hc0
  have hpc0 : c0.pc = 0 := rfl
  have q0 : c0.ptrs 0 = n := rfl
  have q1 : c0.ptrs 1 = m := rfl
  have qk : ∀ k, 2 ≤ k → c0.ptrs k = 0 := fun k hk => by
    simp [hc0, initState, show k ≠ 0 by omega, show k ≠ 1 by omega]
  have s0 := Rch.core (g := g) (ν := ν) (u := 0) (c := c0) a0
  rw [ceff_pjle, q0, qk 2 (by omega), if_neg (by omega), hpc0] at s0
  have s1 := Rch.core (g := g) (ν := ν) (u := 0) (c := ⟨0+1, c0.regs, c0.ptrs, c0.mem⟩) a1
  rw [ceff_pjle] at s1
  simp only at s1
  rw [q1, qk 2 (by omega), if_neg (by omega)] at s1
  have s2 := prel_loop (g := g) (ν := ν) hp n 0 (by omega) ⟨0+1+1, c0.regs, c0.ptrs, c0.mem⟩ rfl q0 q1
    (qk 2 (by omega)) (by simp only; rw [qk 13 (by omega)]; rfl) (by simp only; rw [qk 8 (by omega)]; simp)
  simp only at s2
  set p1 := Function.update (Function.update c0.ptrs 13 (n:ℤ)) 8 ((n:ℤ)*m) with hp1
  have s3 := Rch.padd (g := g) (ν := ν) (u := 0) (c := ⟨6, c0.regs, p1, c0.mem⟩) a6
  simp only at s3
  set p2 := Function.update p1 4 (p1 8 + p1 1) with hp2
  have s4 := Rch.padd (g := g) (ν := ν) (u := 0) (c := ⟨6+1, c0.regs, p2, c0.mem⟩) a7
  simp only at s4
  set p3 := Function.update p2 5 (p2 4 + p2 8) with hp3
  have s5 := Rch.padd (g := g) (ν := ν) (u := 0) (c := ⟨6+1+1, c0.regs, p3, c0.mem⟩) a8
  simp only at s5
  set p4 := Function.update p3 6 (p3 5 + p3 8) with hp4
  have s6 := Rch.core (g := g) (ν := ν) (u := 0) (c := ⟨6+1+1+1, c0.regs, p4, c0.mem⟩) a9
  rw [ceff_pdec] at s6
  simp only at s6
  set p5 := Function.update p4 7 (p4 7 - 1) with hp5
  have R : Rep ν (St.init x0 E ν) ⟨6+1+1+1+1, c0.regs, p5, c0.mem⟩ 0 := by
    have key : ∀ y, y ≠ 4 → y ≠ 5 → y ≠ 6 → y ≠ 7 → y ≠ 8 → y ≠ 13 → p5 y = c0.ptrs y := by
      intro y h1 h2 h3 h4 h5 h6
      simp [hp5, hp4, hp3, hp2, hp1, h1, h2, h3, h4, h5, h6]
    refine ⟨rfl, ?_, ?_, ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k i j => ?_, fun t => ?_⟩ <;>
      try simp only
    · rw [key _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), q0]
    · rw [key _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), q1]
    · rw [key _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), qk 2 (by omega)]
    · fin_cases k
      · simp [hp5, hp4, hp3, hp2, hp1, base, qk]
      · simp [hp5, hp4, hp3, hp2, hp1, base, q1]
      · simp [hp5, hp4, hp3, hp2, hp1, base, q1]; ring
      · simp [hp5, hp4, hp3, hp2, hp1, base, q1]; ring
      · simp [hp5, hp4, hp3, hp2, hp1, base, qk]
    · rw [key _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), qk _ (by omega)]
      simp [St.init]
    · rw [key _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), qk _ (by omega)]
      simp [St.init]
    · rw [key _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), qk _ (by omega)]
      simp [St.init]
    · exact inputMem_adr x0 G E ν k i j
    · simp [St.init]
  obtain ⟨t, c, u, ht, h1, h2, h3, -⟩ := comp_ok (prog x) g ν x 0 10 hc _ _ 0 rfl R
  refine ⟨_, c, u, ?_, ((s0.trans s1).trans s2).trans ((s3.trans s4).trans ((s5.trans s6).trans h1)), ?_, h3⟩
  · omega
  · rw [h2]; exact hh

/-! ### halting -/

lemma run_halted_succ {P : Program} {g : Oracle n m} {ν : Tape} {S : State} {t : ℕ}
    (h : (run P g ν S t).halted = true) : ∀ k, run P g ν S (t + k) = run P g ν S t := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold run at *
    rw [← add_assoc, Function.iterate_succ_apply', ih]
    simp [step, h]

lemma final_of_halted {P : Program} {g : Oracle n m} {ν : Tape} {S : State} {t : ℕ}
    (h : (run P g ν S t).halted = true) : finalState P g ν S = some (run P g ν S t) := by
  classical
  have hex : ∃ t, (run P g ν S t).halted = true := ⟨t, h⟩
  unfold finalState
  rw [dif_pos hex]
  congr 1
  have h1 : Nat.find hex ≤ t := Nat.find_min' hex h
  have h2 := run_halted_succ (Nat.find_spec hex) (t - Nat.find hex)
  rw [Nat.add_sub_cancel' h1] at h2
  convert h2.symm

lemma halt_of_rch {P : Program} {g : Oracle n m} {ν : Tape} {c c' u' t}
    (h : Rch P g ν t c 0 c' u') (hh : P[c'.pc]? = some .halt) :
    run P g ν ⟨c, 0, 0, false, false⟩ (t+1) = ⟨c', u', t+1, true, false⟩ := by
  have := h 0
  unfold run at *
  rw [Function.iterate_succ_apply', this]
  simp [step, hh]

theorem prog_out (x : Cmd) [NeZero n] [NeZero m] (g : Oracle n m) (ν : Tape)
    (x0 : Fin n → Fin m → ℝ) (G : Finset (Fin m)) (E : Fin n → Finset (Fin m)) :
    HaltsWithin (prog x) g ν (initState n m x0 G E) (4 * (n+m) + 8 + T x (n+m)) ∧
    (∀ i, outBundles (prog x) g (initState n m x0 G E) ν i =
      Finset.univ.filter fun j => (exec g x (St.init x0 E ν)).M 4 i j = 1) ∧
    outMatrix (prog x) g (initState n m x0 G E) ν = (exec g x (St.init x0 E ν)).M 4 := by
  obtain ⟨t, c, u, ht, h1, h2, R⟩ := prog_core x g ν x0 G E
  have h3 : run (prog x) g ν (initState n m x0 G E) (t+1) = ⟨c, u, t+1, true, false⟩ :=
    halt_of_rch h1 h2
  have h4 := final_of_halted (P := prog x) (g := g) (ν := ν) (S := initState n m x0 G E) (t := t+1)
    (by rw [h3])
  rw [h3] at h4
  have h5 : ∀ (i : Fin n) (j : Fin m), outCell (⟨c, u, t+1, true, false⟩ : State) i j =
      (exec g x (St.init x0 E ν)).M 4 i j := by
    intro i j
    rw [← R.mem 4 i j]
    simp only [outCell, adr, if_true]
    congr 1; ring
  refine ⟨⟨t+1, by rw [h3], by rw [h3]; simp only; omega⟩, fun i => ?_, ?_⟩
  · unfold outBundles
    rw [h4]
    simp only [h5]
  · unfold outMatrix
    rw [h4]
    funext i j
    exact h5 i j

theorem prog_halt_triv (x : Cmd) (h : n = 0 ∨ m = 0) (g : Oracle n m) (ν : Tape)
    (x0 : Fin n → Fin m → ℝ) (G : Finset (Fin m)) (E : Fin n → Finset (Fin m)) :
    HaltsWithin (prog x) g ν (initState n m x0 G E) 3 := by
  have hP : CodeAt (prog x) 0 (prog x) := fun i _ => by rw [zero_add]
  have hp := hP.left
  have hh := hP.right.right.at 0 (by simp)
  have hlen : 0 + (prel (10 + len x)).length = 10 := rfl
  rw [hlen, len_comp] at hh
  simp only [List.getElem_cons_zero, add_zero] at hh
  have a0 := hp.at 0 (by simp [prel])
  have a1 := hp.at 1 (by simp [prel])
  simp only [prel, List.getElem_cons_zero, List.getElem_cons_succ, zero_add] at a0 a1
  set c0 := (initState n m x0 G E).cfg with hc0
  have hpc0 : c0.pc = 0 := rfl
  have q0 : c0.ptrs 0 = n := rfl
  have q1 : c0.ptrs 1 = m := rfl
  have q2 : c0.ptrs 2 = 0 := rfl
  have s0 := Rch.core (g := g) (ν := ν) (u := 0) (c := c0) a0
  rw [ceff_pjle, q0, q2] at s0
  by_cases hn : n = 0
  · rw [if_pos (by omega)] at s0
    have h3 : run (prog x) g ν (initState n m x0 G E) (1+1) = _ := halt_of_rch s0 hh
    exact ⟨2, by rw [h3], by rw [h3]; simp⟩
  · have hm : m = 0 := by tauto
    rw [if_neg (by omega), hpc0] at s0
    have s1 := Rch.core (g := g) (ν := ν) (u := 0) (c := ⟨0+1, c0.regs, c0.ptrs, c0.mem⟩) a1
    rw [ceff_pjle] at s1
    simp only at s1
    rw [q1, q2, if_pos (by omega)] at s1
    have h3 : run (prog x) g ν (initState n m x0 G E) (1+1+1) = _ := halt_of_rch (s0.trans s1) hh
    exact ⟨3, by rw [h3], by rw [h3]⟩

theorem prog_time (x : Cmd) : ∃ C0 : ℕ, ∀ N, 4 * N + 8 + T x N ≤ C0 * N ^ C0 + C0 ∧
    3 ≤ C0 * N ^ C0 + C0 := by
  have h : PolyB (fun N => (N * 4 + 8) + T x N) :=
    (((PolyB.const 4).nmul).add (PolyB.const 8)).add (T_poly x)
  obtain ⟨C, hC⟩ := h.final
  refine ⟨C, fun N => ⟨by have := hC N; omega, ?_⟩⟩
  have := hC N; omega

/-! ### admissibility -/

def AdmI (i : Instr) : Prop := (∀ dst c, i = .core (.const dst c) → ∃ q : ℚ, c = (q : ℝ)) ∧
    i ≠ .core .accept ∧ i ≠ .core .reject

lemma op_adm (o : Op) : ∀ i ∈ o.comp, AdmI i := by
  cases o with
  | ld d k a j => by_cases h : k = 4 <;> simp [Op.comp, addrC, h, AdmI]
  | st k a j v => by_cases h : k = 4 <;> simp [Op.comp, addrC, h, AdmI]
  | _ => simp [Op.comp, AdmI]

lemma comp_adm : ∀ x d o, ∀ i ∈ comp x d o, AdmI i
  | .op x, d, o => op_adm x
  | .seq a b, d, o => by
    intro i hi
    simp only [comp, List.mem_append] at hi
    rcases hi with hi | hi
    · exact comp_adm a _ _ i hi
    · exact comp_adm b _ _ i hi
  | .ite c t e, d, o => by
    intro i hi
    simp only [comp, List.mem_append, List.mem_singleton] at hi
    rcases hi with rfl | hi | rfl | hi
    · cases c <;> simp [Cond.comp, AdmI]
    · exact comp_adm e _ _ i hi
    · simp [AdmI]
    · exact comp_adm t _ _ i hi
  | .forA k b, d, o => by
    intro i hi
    simp only [comp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl | rfl | rfl | rfl) | hi | (rfl | rfl | rfl | rfl | rfl)
    any_goals simp [AdmI]
    exact comp_adm b _ _ i hi
  | .forJ k b, d, o => by
    intro i hi
    simp only [comp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl | rfl) | hi | (rfl | rfl | rfl)
    any_goals simp [AdmI]
    exact comp_adm b _ _ i hi

lemma prog_adm (x : Cmd) : Admissible (prog x) := by
  intro i hi
  simp only [prog, List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | hi | rfl
  · simp only [prel, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact comp_adm x _ _ i hi
  · simp

def noU : Cmd → Prop
  | .op (.unif _) => False
  | .op _ => True
  | .seq a b => noU a ∧ noU b
  | .ite _ t e => noU t ∧ noU e
  | .forA _ b => noU b
  | .forJ _ b => noU b

lemma op_noU (o : Op) (h : noU (.op o)) : ∀ i ∈ o.comp, ∀ dst, i ≠ .unif dst := by
  cases o with
  | ld d k a j => by_cases h : k = 4 <;> simp [Op.comp, addrC, h]
  | st k a j v => by_cases h : k = 4 <;> simp [Op.comp, addrC, h]
  | unif d => exact absurd h (by simp [noU])
  | _ => simp [Op.comp]

lemma comp_noU : ∀ x d o, noU x → ∀ i ∈ comp x d o, ∀ dst, i ≠ .unif dst
  | .op x, d, o => fun h => op_noU x h
  | .seq a b, d, o => by
    intro h i hi
    simp only [comp, List.mem_append] at hi
    rcases hi with hi | hi
    · exact comp_noU a _ _ h.1 i hi
    · exact comp_noU b _ _ h.2 i hi
  | .ite c t e, d, o => by
    intro h i hi
    simp only [comp, List.mem_append, List.mem_singleton] at hi
    rcases hi with rfl | hi | rfl | hi
    · cases c <;> simp [Cond.comp]
    · exact comp_noU e _ _ h.2 i hi
    · simp
    · exact comp_noU t _ _ h.1 i hi
  | .forA k b, d, o => by
    intro h i hi
    simp only [comp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl | rfl | rfl | rfl) | hi | (rfl | rfl | rfl | rfl | rfl)
    any_goals simp
    exact comp_noU b _ _ h i hi
  | .forJ k b, d, o => by
    intro h i hi
    simp only [comp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl | rfl) | hi | (rfl | rfl | rfl)
    any_goals simp
    exact comp_noU b _ _ h i hi

lemma prog_noU (x : Cmd) (h : noU x) : NoUnif (prog x) := by
  intro i hi
  simp only [prog, List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | hi | rfl
  · simp only [prel, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact comp_noU x _ _ h i hi
  · simp

end FR
end -- FD

section -- FE
open MeasureTheory NonmonotoneSubmod.Shared ForestRoundingNSW.Rounding SmaleNinth

namespace FR
variable {n m : ℕ}

infixr:60 " ;; " => Cmd.seq

section pick
open Classical in
noncomputable def pick {k : ℕ} (p : Fin k → Prop) : Option (Fin k) :=
  (List.finRange k).foldl (fun acc x => if p x then some x else acc) none

lemma pick_aux {k : ℕ} (p : Fin k → Prop) [DecidablePred p] : ∀ (l : List (Fin k)) (acc : Option (Fin k)),
    (∀ x, acc = some x → p x) →
    (∀ x, l.foldl (fun acc x => if p x then some x else acc) acc = some x → p x) ∧
    (l.foldl (fun acc x => if p x then some x else acc) acc = none → acc = none ∧ ∀ x ∈ l, ¬ p x)
  | [], acc, h => ⟨h, fun h' => ⟨h', by simp⟩⟩
  | a :: l, acc, h => by
    by_cases ha : p a
    · have := pick_aux p l (some a) (by rintro x ⟨⟩; exact ha)
      simp only [List.foldl_cons, if_pos ha]
      exact ⟨this.1, fun h' => absurd (this.2 h').1 (by simp)⟩
    · have := pick_aux p l acc h
      simp only [List.foldl_cons, if_neg ha]
      refine ⟨this.1, fun h' => ⟨(this.2 h').1, ?_⟩⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact (this.2 h').2 x hx

lemma pick_eq {k : ℕ} (p : Fin k → Prop) [DecidablePred p] :
    (List.finRange k).foldl (fun acc x => if p x then some x else acc) none = pick p := by
  unfold pick
  congr 1
  funext acc x
  split_ifs <;> rfl

lemma pick_some {k : ℕ} {p : Fin k → Prop} {x} (h : pick p = some x) : p x := by
  classical
  exact (pick_aux p _ none (by simp)).1 x h

lemma pick_none {k : ℕ} {p : Fin k → Prop} (h : pick p = none) (x) : ¬ p x := by
  classical
  exact ((pick_aux p _ none (by simp)).2 h).2 x (List.mem_finRange x)
end pick

lemma foldl_sim {α β γ : Type*} (R : β → γ → Prop) (f : β → α → β) (h : γ → α → γ)
    (hs : ∀ b s i, R b s → R (f b i) (h s i)) : ∀ (l : List α) b s, R b s →
      R (l.foldl f b) (l.foldl h s)
  | [], _, _, H => H
  | a :: l, b, s, H => by simpa using foldl_sim R f h hs l _ _ (hs b s a H)

lemma foldl_each {α γ : Type*} (B : γ → Prop) (Q : α → γ → Prop) (h : γ → α → γ)
    (hB : ∀ s i, B s → B (h s i) ∧ Q i (h s i) ∧ ∀ i', Q i' s → Q i' (h s i)) :
    ∀ (l : List α) s, B s → B (l.foldl h s) ∧ (∀ i, (i ∈ l ∨ Q i s) → Q i (l.foldl h s))
  | [], s, H => ⟨H, by simp⟩
  | a :: l, s, H => by
    obtain ⟨h1, h2, h3⟩ := hB s a H
    obtain ⟨h4, h5⟩ := foldl_each B Q h hB l (h s a) h1
    refine ⟨h4, fun i hi => h5 i ?_⟩
    rcases hi with hi | hi
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact Or.inr h2
      · exact Or.inl hi
    · exact Or.inr (h3 i hi)

variable [NeZero n] [NeZero m] {g : Oracle n m}

lemma forA_sim {β : Type*} (R : β → St n m → Prop) (f : β → Fin n → β) (k : ℕ) (b : Cmd)
    (hs : ∀ b0 s i, R b0 s → R (f b0 i) (exec g b { s with a := Function.update s.a k i }))
    (h0 : ∀ b0 s, R b0 s → R b0 { s with a := Function.update s.a k 0 }) {b0 s} (h : R b0 s) :
    R ((List.finRange n).foldl f b0) (exec g (.forA k b) s) := by
  simp only [exec]
  exact h0 _ _ (foldl_sim R f _ hs _ _ _ h)

lemma forJ_sim {β : Type*} (R : β → St n m → Prop) (f : β → Fin m → β) (k : ℕ) (b : Cmd)
    (hs : ∀ b0 s i, R b0 s → R (f b0 i) (exec g b { s with j := Function.update s.j k i }))
    (h0 : ∀ b0 s, R b0 s → R b0 { s with j := Function.update s.j k 0 }) {b0 s} (h : R b0 s) :
    R ((List.finRange m).foldl f b0) (exec g (.forJ k b) s) := by
  simp only [exec]
  exact h0 _ _ (foldl_sim R f _ hs _ _ _ h)

lemma forA_each (B : St n m → Prop) (Q : Fin n → St n m → Prop) (k : ℕ) (b : Cmd)
    (hs : ∀ s i, B s → B (exec g b { s with a := Function.update s.a k i }) ∧
      Q i (exec g b { s with a := Function.update s.a k i }) ∧
      ∀ i', Q i' s → Q i' (exec g b { s with a := Function.update s.a k i }))
    (h0 : ∀ s, B s → B { s with a := Function.update s.a k 0 })
    (h1 : ∀ s i, Q i s → Q i { s with a := Function.update s.a k 0 }) {s} (h : B s) :
    B (exec g (.forA k b) s) ∧ ∀ i, Q i (exec g (.forA k b) s) := by
  simp only [exec]
  have := foldl_each B Q _ hs (List.finRange n) s h
  exact ⟨h0 _ this.1, fun i => h1 _ _ (this.2 i (Or.inl (List.mem_finRange i)))⟩

lemma forJ_each (B : St n m → Prop) (Q : Fin m → St n m → Prop) (k : ℕ) (b : Cmd)
    (hs : ∀ s i, B s → B (exec g b { s with j := Function.update s.j k i }) ∧
      Q i (exec g b { s with j := Function.update s.j k i }) ∧
      ∀ i', Q i' s → Q i' (exec g b { s with j := Function.update s.j k i }))
    (h0 : ∀ s, B s → B { s with j := Function.update s.j k 0 })
    (h1 : ∀ s i, Q i s → Q i { s with j := Function.update s.j k 0 }) {s} (h : B s) :
    B (exec g (.forJ k b) s) ∧ ∀ i, Q i (exec g (.forJ k b) s) := by
  simp only [exec]
  have := foldl_each B Q _ hs (List.finRange m) s h
  exact ⟨h0 _ this.1, fun i => h1 _ _ (this.2 i (Or.inl (List.mem_finRange i)))⟩

/-- nested loop over all cells (loop variables 3) -/
lemma cells_each (B : St n m → Prop) (Q : Fin n → Fin m → St n m → Prop) (b : Cmd)
    (hs : ∀ s i j, B s → s.a 3 = i → s.j 3 = j → B (exec g b s) ∧ Q i j (exec g b s) ∧
      (exec g b s).a = s.a ∧ ∀ i' j', Q i' j' s → Q i' j' (exec g b s))
    (hA : ∀ s i, B s → B { s with a := Function.update s.a 3 i })
    (hJ : ∀ s i, B s → B { s with j := Function.update s.j 3 i })
    (hQA : ∀ s i i' j', Q i' j' s → Q i' j' { s with a := Function.update s.a 3 i })
    (hQJ : ∀ s i i' j', Q i' j' s → Q i' j' { s with j := Function.update s.j 3 i })
    {s} (h : B s) :
    B (exec g (.forA 3 (.forJ 3 b)) s) ∧ ∀ i j, Q i j (exec g (.forA 3 (.forJ 3 b)) s) := by
  refine forA_each B (fun i s => ∀ j, Q i j s) 3 _ ?_ (fun s => hA s 0) (fun s i h j => hQA s 0 i j (h j)) h
  intro s0 i hB0
  have key := forJ_each (g := g) (fun s => B s ∧ s.a 3 = i ∧ ∀ i' j', Q i' j' s0 → Q i' j' s) (fun j s => Q i j s) 3 b
    (by
      rintro s j ⟨h1, h2, h3⟩
      obtain ⟨q1, q2, q3, q4⟩ := hs { s with j := Function.update s.j 3 j } i j (hJ s j h1) h2 (by simp)
      exact ⟨⟨q1, by rw [q3]; exact h2, fun i' j' hq => q4 _ _ (hQJ _ _ _ _ (h3 i' j' hq))⟩, q2,
        fun j' hq => q4 _ _ (hQJ _ _ _ _ hq)⟩)
    (fun s h => ⟨hJ _ _ h.1, h.2.1, fun i' j' hq => hQJ _ _ _ _ (h.2.2 i' j' hq)⟩)
    (fun s j hq => hQJ _ _ _ _ hq)
    (s := { s0 with a := Function.update s0.a 3 i })
    ⟨hA _ _ hB0, by simp, fun i' j' hq => hQA _ _ _ _ hq⟩
  exact ⟨key.1.1, key.2, fun i' hq j' => key.1.2.2 i' j' (hq j')⟩

/-! ### search commands -/

def nop : Cmd := .op (.const 40 0)

def findA (jv av out fr : ℕ) : Cmd :=
  .op (.const fr 0) ;; .forA 3 (.op (.ld 40 2 3 jv) ;; .ite (.le 40) nop
    (.ite (.leA 3 av) (.ite (.leA av 3) nop (.op (.movA out 3) ;; .op (.const fr 1)))
      (.op (.movA out 3) ;; .op (.const fr 1))))

def findJ (av jv out fr : ℕ) : Cmd :=
  .op (.const fr 0) ;; .forJ 3 (.op (.ld 40 2 av 3) ;; .ite (.le 40) nop
    (.ite (.leJ 3 jv) (.ite (.leJ jv 3) nop (.op (.movJ out 3) ;; .op (.const fr 1)))
      (.op (.movJ out 3) ;; .op (.const fr 1))))

structure FrA (s s' : St n m) (out fr : ℕ) : Prop where
  M : s'.M = s.M
  tape : s'.tape = s.tape
  j : s'.j = s.j
  a : ∀ k, k ≠ 3 → k ≠ out → s'.a k = s.a k
  r : ∀ k, k ≠ 40 → k ≠ fr → s'.r k = s.r k

structure FrJ (s s' : St n m) (out fr : ℕ) : Prop where
  M : s'.M = s.M
  tape : s'.tape = s.tape
  a : s'.a = s.a
  j : ∀ k, k ≠ 3 → k ≠ out → s'.j k = s.j k
  r : ∀ k, k ≠ 40 → k ≠ fr → s'.r k = s.r k

lemma findA_ok (s : St n m) (jv av out fr : ℕ) (h1 : out ≠ 3) (h2 : av ≠ 3) (h3 : av ≠ out)
    (h4 : fr ≠ 40) :
    FrA s (exec g (findA jv av out fr) s) out fr ∧
    match pick (fun x => 0 < s.M 2 x (s.j jv) ∧ x ≠ s.a av) with
    | none => (exec g (findA jv av out fr) s).r fr = 0
    | some x => (exec g (findA jv av out fr) s).r fr = 1 ∧ (exec g (findA jv av out fr) s).a out = x := by
  classical
  have := forA_sim (g := g) (β := Option (Fin n))
    (fun acc s' => FrA s s' out fr ∧ match acc with
      | none => s'.r fr = 0
      | some x => s'.r fr = 1 ∧ s'.a out = x)
    (fun acc x => if 0 < s.M 2 x (s.j jv) ∧ x ≠ s.a av then some x else acc) 3
    (.op (.ld 40 2 3 jv) ;; .ite (.le 40) nop
    (.ite (.leA 3 av) (.ite (.leA av 3) nop (.op (.movA out 3) ;; .op (.const fr 1)))
      (.op (.movA out 3) ;; .op (.const fr 1)))) ?_ ?_ (b0 := none)
      (s := exec g (.op (.const fr 0)) s) ?_
  · rw [pick_eq (fun x => 0 < s.M 2 x (s.j jv) ∧ x ≠ s.a av)] at this; exact this
  · rintro acc s' i ⟨⟨a1, a2, a3, a4, a5⟩, H⟩
    have e1 : s'.a av = s.a av := a4 av h2 h3
    by_cases hx : 0 < s.M 2 i (s.j jv) ∧ i ≠ s.a av
    · have hc : (exec g (.op (.ld 40 2 3 jv) ;; .ite (.le 40) nop
          (.ite (.leA 3 av) (.ite (.leA av 3) nop (.op (.movA out 3) ;; .op (.const fr 1)))
          (.op (.movA out 3) ;; .op (.const fr 1)))) { s' with a := Function.update s'.a 3 i }) =
          exec g (.op (.ld 40 2 3 jv) ;; (.op (.movA out 3) ;; .op (.const fr 1))) { s' with a := Function.update s'.a 3 i } := by
        have hn : ¬ s.M 2 i (s.j jv) ≤ 0 := not_le.2 hx.1
        by_cases hl : i ≤ s.a av
        · have hl2 : ¬ s.a av ≤ i := fun h => hx.2 (le_antisymm hl h)
          simp [exec, Op.exec, Cond.holds, a1, a3, hn, h2, e1, hl, hl2]
        · simp [exec, Op.exec, Cond.holds, a1, a3, hn, h2, e1, hl]
      rw [hc, if_pos hx]
      refine ⟨⟨?_, ?_, ?_, fun k k1 k2 => ?_, fun k k1 k2 => ?_⟩, ?_, ?_⟩
      · simp [exec, Op.exec, a1]
      · simp [exec, Op.exec, a2]
      · simp [exec, Op.exec, a3]
      · simp [exec, Op.exec, k1, k2, a4 k k1 k2]
      · simp [exec, Op.exec, k1, k2, a5 k k1 k2]
      · simp [exec, Op.exec]
      · simp [exec, Op.exec]
    · have hc : (exec g (.op (.ld 40 2 3 jv) ;; .ite (.le 40) nop
          (.ite (.leA 3 av) (.ite (.leA av 3) nop (.op (.movA out 3) ;; .op (.const fr 1)))
          (.op (.movA out 3) ;; .op (.const fr 1)))) { s' with a := Function.update s'.a 3 i }) =
          exec g (.op (.ld 40 2 3 jv) ;; nop) { s' with a := Function.update s'.a 3 i } := by
        by_cases hn : s.M 2 i (s.j jv) ≤ 0
        · simp [exec, Op.exec, Cond.holds, a1, a3, hn, nop]
        · have hi : i = s.a av := by
            by_contra h'; exact hx ⟨not_le.1 hn, h'⟩
          simp [exec, Op.exec, Cond.holds, a1, a3, hn, h2, e1, hi, nop]
      rw [hc, if_neg hx]
      refine ⟨⟨?_, ?_, ?_, fun k k1 k2 => ?_, fun k k1 k2 => ?_⟩, ?_⟩
      · simp [exec, Op.exec, nop, a1]
      · simp [exec, Op.exec, nop, a2]
      · simp [exec, Op.exec, nop, a3]
      · simp [exec, Op.exec, nop, k1, a4 k k1 k2]
      · simp [exec, Op.exec, nop, k1, a5 k k1 k2]
      · cases acc with
        | none => simpa [exec, Op.exec, nop, h4] using H
        | some x => simpa [exec, Op.exec, nop, h4, h1] using H
  · rintro acc s' ⟨⟨a1, a2, a3, a4, a5⟩, H⟩
    refine ⟨⟨a1, a2, a3, fun k k1 k2 => by simp [k1, a4 k k1 k2], a5⟩, ?_⟩
    cases acc with
    | none => exact H
    | some x => simpa [h1] using H
  · refine ⟨⟨rfl, rfl, rfl, fun k _ _ => rfl, fun k k1 k2 => ?_⟩, ?_⟩
    · simp [exec, Op.exec, k2]
    · simp [exec, Op.exec]

lemma findJ_ok (s : St n m) (av jv out fr : ℕ) (h1 : out ≠ 3) (h2 : jv ≠ 3) (h3 : jv ≠ out)
    (h4 : fr ≠ 40) :
    FrJ s (exec g (findJ av jv out fr) s) out fr ∧
    match pick (fun x => 0 < s.M 2 (s.a av) x ∧ x ≠ s.j jv) with
    | none => (exec g (findJ av jv out fr) s).r fr = 0
    | some x => (exec g (findJ av jv out fr) s).r fr = 1 ∧ (exec g (findJ av jv out fr) s).j out = x := by
  classical
  have := forJ_sim (g := g) (β := Option (Fin m))
    (fun acc s' => FrJ s s' out fr ∧ match acc with
      | none => s'.r fr = 0
      | some x => s'.r fr = 1 ∧ s'.j out = x)
    (fun acc x => if 0 < s.M 2 (s.a av) x ∧ x ≠ s.j jv then some x else acc) 3
    (.op (.ld 40 2 av 3) ;; .ite (.le 40) nop
    (.ite (.leJ 3 jv) (.ite (.leJ jv 3) nop (.op (.movJ out 3) ;; .op (.const fr 1)))
      (.op (.movJ out 3) ;; .op (.const fr 1)))) ?_ ?_ (b0 := none)
      (s := exec g (.op (.const fr 0)) s) ?_
  · rw [pick_eq (fun x => 0 < s.M 2 (s.a av) x ∧ x ≠ s.j jv)] at this; exact this
  · rintro acc s' i ⟨⟨a1, a2, a3, a4, a5⟩, H⟩
    have e1 : s'.j jv = s.j jv := a4 jv h2 h3
    by_cases hx : 0 < s.M 2 (s.a av) i ∧ i ≠ s.j jv
    · have hc : (exec g (.op (.ld 40 2 av 3) ;; .ite (.le 40) nop
          (.ite (.leJ 3 jv) (.ite (.leJ jv 3) nop (.op (.movJ out 3) ;; .op (.const fr 1)))
          (.op (.movJ out 3) ;; .op (.const fr 1)))) { s' with j := Function.update s'.j 3 i }) =
          exec g (.op (.ld 40 2 av 3) ;; (.op (.movJ out 3) ;; .op (.const fr 1))) { s' with j := Function.update s'.j 3 i } := by
        have hn : ¬ s.M 2 (s.a av) i ≤ 0 := not_le.2 hx.1
        by_cases hl : i ≤ s.j jv
        · have hl2 : ¬ s.j jv ≤ i := fun h => hx.2 (le_antisymm hl h)
          simp [exec, Op.exec, Cond.holds, a1, a3, hn, h2, e1, hl, hl2]
        · simp [exec, Op.exec, Cond.holds, a1, a3, hn, h2, e1, hl]
      rw [hc, if_pos hx]
      refine ⟨⟨?_, ?_, ?_, fun k k1 k2 => ?_, fun k k1 k2 => ?_⟩, ?_, ?_⟩
      · simp [exec, Op.exec, a1]
      · simp [exec, Op.exec, a2]
      · simp [exec, Op.exec, a3]
      · simp [exec, Op.exec, k1, k2, a4 k k1 k2]
      · simp [exec, Op.exec, k1, k2, a5 k k1 k2]
      · simp [exec, Op.exec]
      · simp [exec, Op.exec]
    · have hc : (exec g (.op (.ld 40 2 av 3) ;; .ite (.le 40) nop
          (.ite (.leJ 3 jv) (.ite (.leJ jv 3) nop (.op (.movJ out 3) ;; .op (.const fr 1)))
          (.op (.movJ out 3) ;; .op (.const fr 1)))) { s' with j := Function.update s'.j 3 i }) =
          exec g (.op (.ld 40 2 av 3) ;; nop) { s' with j := Function.update s'.j 3 i } := by
        by_cases hn : s.M 2 (s.a av) i ≤ 0
        · simp [exec, Op.exec, Cond.holds, a1, a3, hn, nop]
        · have hi : i = s.j jv := by
            by_contra h'; exact hx ⟨not_le.1 hn, h'⟩
          simp only [hi] at hn
          simp [exec, Op.exec, Cond.holds, a1, a3, hn, h2, e1, hi, nop]
      rw [hc, if_neg hx]
      refine ⟨⟨?_, ?_, ?_, fun k k1 k2 => ?_, fun k k1 k2 => ?_⟩, ?_⟩
      · simp [exec, Op.exec, nop, a1]
      · simp [exec, Op.exec, nop, a2]
      · simp [exec, Op.exec, nop, a3]
      · simp [exec, Op.exec, nop, k1, a4 k k1 k2]
      · simp [exec, Op.exec, nop, k1, a5 k k1 k2]
      · cases acc with
        | none => simpa [exec, Op.exec, nop, h4] using H
        | some x => simpa [exec, Op.exec, nop, h4, h1] using H
  · rintro acc s' ⟨⟨a1, a2, a3, a4, a5⟩, H⟩
    refine ⟨⟨a1, a2, a3, fun k k1 k2 => by simp [k1, a4 k k1 k2], a5⟩, ?_⟩
    cases acc with
    | none => exact H
    | some x => simpa [h1] using H
  · refine ⟨⟨rfl, rfl, rfl, fun k _ _ => rfl, fun k k1 k2 => ?_⟩, ?_⟩
    · simp [exec, Op.exec, k2]
    · simp [exec, Op.exec]

/-- `r 26 := 1` iff row `a 4` of `Δ` is nonzero -/
def fresh : Cmd :=
  .op (.const 26 0) ;; .forJ 3 (.op (.ld 40 3 4 3) ;; .op (.mul 40 40 40) ;;
    .ite (.le 40) nop (.op (.const 26 1)))

lemma fresh_ok (s : St n m) :
    FrJ s (exec g fresh s) 3 26 ∧
    ((exec g fresh s).r 26 ≤ 0 ↔ ∀ k, s.M 3 (s.a 4) k = 0) := by
  have := forJ_each (g := g) (fun s' => FrJ s s' 3 26 ∧ (s'.r 26 = 0 ∨
      (s'.r 26 = 1 ∧ ∃ k, s.M 3 (s.a 4) k ≠ 0)))
    (fun k s' => s.M 3 (s.a 4) k ≠ 0 → s'.r 26 = 1) 3
    (.op (.ld 40 3 4 3) ;; .op (.mul 40 40 40) ;; .ite (.le 40) nop (.op (.const 26 1)))
    ?_ ?_ ?_ (s := exec g (.op (.const 26 0)) s) ?_
  · obtain ⟨⟨h1, h2⟩, h3⟩ := this
    refine ⟨h1, ?_, ?_⟩
    · intro h k
      by_contra hk
      have := h3 k hk
      change (exec g fresh s).r 26 = 1 at this
      rw [this] at h; norm_num at h
    · intro h
      rcases h2 with h2 | ⟨-, k, hk⟩
      · exact le_of_eq h2
      · exact absurd (h k) hk
  · rintro s' i ⟨⟨a1, a2, a3, a4, a5⟩, H⟩
    by_cases hk : s.M 3 (s.a 4) i = 0
    · have hc : exec g (.op (.ld 40 3 4 3) ;; .op (.mul 40 40 40) ;; .ite (.le 40) nop (.op (.const 26 1)))
        { s' with j := Function.update s'.j 3 i } = exec g nop
        { s' with j := Function.update s'.j 3 i } := by
        simp [exec, Op.exec, Cond.holds, a1, a3, hk, nop]
      rw [hc]
      refine ⟨⟨⟨?_, ?_, ?_, fun k k1 k2 => ?_, fun k k1 k2 => ?_⟩, ?_⟩, fun h => absurd hk h, fun i' h h' => ?_⟩
      · simp [exec, Op.exec, nop, a1]
      · simp [exec, Op.exec, nop, a2]
      · simp [exec, Op.exec, nop, a3]
      · simp [exec, Op.exec, nop, k1, a4 k k1 k2]
      · simp [exec, Op.exec, nop, k1, a5 k k1 k2]
      · simpa [exec, Op.exec, nop] using H
      · simpa [exec, Op.exec, nop] using h h'
    · have hpos : ¬ s.M 3 (s.a 4) i * s.M 3 (s.a 4) i ≤ 0 := not_le.2 (mul_self_pos.2 hk)
      have hc : exec g (.op (.ld 40 3 4 3) ;; .op (.mul 40 40 40) ;; .ite (.le 40) nop (.op (.const 26 1)))
        { s' with j := Function.update s'.j 3 i } = exec g (.op (.ld 40 3 4 3) ;; .op (.mul 40 40 40) ;; .op (.const 26 1))
        { s' with j := Function.update s'.j 3 i } := by
        simp [exec, Op.exec, Cond.holds, a1, a3, hpos]
      rw [hc]
      refine ⟨⟨⟨?_, ?_, ?_, fun k k1 k2 => ?_, fun k k1 k2 => ?_⟩, ?_⟩, fun h => ?_, fun i' h h' => ?_⟩
      · simp [exec, Op.exec, a1]
      · simp [exec, Op.exec, a2]
      · simp [exec, Op.exec, a3]
      · simp [exec, Op.exec, k1, a4 k k1 k2]
      · simp [exec, Op.exec, k1, k2, a5 k k1 k2]
      · right; exact ⟨by simp [exec, Op.exec], i, hk⟩
      · simp [exec, Op.exec]
      · simp [exec, Op.exec]
  · rintro s' ⟨⟨a1, a2, a3, a4, a5⟩, H⟩
    exact ⟨⟨a1, a2, a3, fun k k1 k2 => by simp [k1, a4 k k1 k2], a5⟩, H⟩
  · intro s' i h; exact h
  · refine ⟨⟨rfl, rfl, rfl, fun k _ _ => rfl, fun k k1 k2 => ?_⟩, Or.inl ?_⟩
    · simp [exec, Op.exec, k2]
    · simp [exec, Op.exec]

end FR
end -- FE

section -- FF
open MeasureTheory NonmonotoneSubmod.Shared ForestRoundingNSW.Rounding SmaleNinth

namespace FR
variable {n m : ℕ}

structure WS (n m : ℕ) where
  i : Fin n
  j : Fin m
  c : ℝ
  s : ℝ
  st : ℕ
  Δ : Fin n → Fin m → ℝ

open Classical in
noncomputable def wstep (L D : Fin n → Fin m → ℝ) (i0 : Fin n) (j0 : Fin m) (T0 : Prop)
    (w : WS n m) : WS n m :=
  if w.st ≠ 0 then w else
  if 0 < L i0 w.j ∧ w.j ≠ j0 then
    if D i0 w.j ≤ 0 then { w with st := 3 }
    else { w with
      st := 1
      s := w.c + (0 - D i0 j0 / D i0 w.j)
      Δ := upd2 w.Δ i0 w.j (0 - D i0 j0 / D i0 w.j) }
  else match pick (fun x => 0 < L x w.j ∧ x ≠ w.i) with
  | none => { w with st := 3 }
  | some i' =>
    if ∀ k, w.Δ i' k = 0 then
      match pick (fun x => 0 < L i' x ∧ x ≠ w.j) with
      | none => if T0 then { w with st := 2, Δ := upd2 w.Δ i' w.j (0 - w.c) } else { w with st := 3 }
      | some j' =>
        if D i' w.j ≤ 0 then { w with st := 3 } else if D i' j' ≤ 0 then { w with st := 3 } else
        { w with
          i := i'
          j := j'
          c := w.c * D i' w.j / D i' j'
          Δ := upd2 (upd2 w.Δ i' w.j (0 - w.c)) i' j' (w.c * D i' w.j / D i' j') }
    else { w with st := 3 }

noncomputable def DD (g : Oracle n m) (Y : Fin n → Fin m → ℝ) : Fin n → Fin m → ℝ :=
  fun i j => partialDeriv (F (g i)) j (Y i)

def fail : Cmd := .op (.const 10 0)

def closec : Cmd :=
  .op (.evalD 22 1 2) ;; .ite (.le 22) fail
    (.op (.div 23 14 22) ;; .op (.const 24 0) ;; .op (.sub 23 24 23) ;; .op (.st 3 1 2 23) ;;
      .op (.add 16 13 23) ;; .op (.const 10 0) ;; .op (.const 11 1))

def termc : Cmd :=
  .ite (.le 15) (.op (.const 24 0) ;; .op (.sub 24 24 13) ;; .op (.st 3 4 2 24) ;;
    .op (.const 10 0) ;; .op (.const 12 1)) fail

def goc : Cmd :=
  .op (.evalD 28 4 2) ;; .op (.evalD 29 4 4) ;; .ite (.le 28) fail (.ite (.le 29) fail
    (.op (.const 24 0) ;; .op (.sub 24 24 13) ;; .op (.st 3 4 2 24) ;; .op (.mul 13 13 28) ;;
      .op (.div 13 13 29) ;; .op (.st 3 4 4 13) ;; .op (.movA 2 4) ;; .op (.movJ 2 4)))

def stepc : Cmd :=
  findA 2 2 4 25 ;; .ite (.le 25) fail (fresh ;; .ite (.le 26)
    (findJ 4 2 4 27 ;; .ite (.le 27) termc goc) fail)

def prec : Cmd :=
  .op (.ld 20 2 1 2) ;; .op (.const 21 0) ;;
    .ite (.le 20) nop (.ite (.leJ 2 1) (.ite (.leJ 1 2) nop (.op (.const 21 1))) (.op (.const 21 1)))

def wbody : Cmd := .ite (.le 10) nop (prec ;; .ite (.le 21) stepc closec)

/-- agreement on everything but scratch -/
structure Scr (s s' : St n m) : Prop where
  M : s'.M = s.M
  tape : s'.tape = s.tape
  a1 : s'.a 1 = s.a 1
  a2 : s'.a 2 = s.a 2
  j1 : s'.j 1 = s.j 1
  j2 : s'.j 2 = s.j 2
  r : ∀ k, 10 ≤ k → k ≤ 16 → s'.r k = s.r k

structure Sim (Y E L : Fin n → Fin m → ℝ) (τ : ℕ → unitInterval) (D : Fin n → Fin m → ℝ)
    (i0 : Fin n) (j0 : Fin m) (T0 : Prop) (w : WS n m) (s : St n m) : Prop where
  M0 : s.M 0 = Y
  M1 : s.M 1 = E
  M2 : s.M 2 = L
  M3 : s.M 3 = w.Δ
  tape : s.tape = τ
  a1 : s.a 1 = i0
  j1 : s.j 1 = j0
  a2 : s.a 2 = w.i
  j2 : s.j 2 = w.j
  c : s.r 13 = w.c
  d : s.r 14 = D i0 j0
  t : s.r 15 ≤ 0 ↔ T0
  ss : s.r 16 = w.s
  r0 : s.r 10 = if w.st = 0 then 1 else 0
  r1 : s.r 11 = if w.st = 1 then 1 else 0
  r2 : s.r 12 = if w.st = 2 then 1 else 0

lemma Sim.scr {Y E L τ D i0 j0 T0} {w : WS n m} {s s' : St n m} (h : Sim Y E L τ D i0 j0 T0 w s)
    (h' : Scr s s') : Sim Y E L τ D i0 j0 T0 w s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h'
  constructor
  · rw [a1]; exact h.M0
  · rw [a1]; exact h.M1
  · rw [a1]; exact h.M2
  · rw [a1]; exact h.M3
  · rw [a2]; exact h.tape
  · rw [a3]; exact h.a1
  · rw [a5]; exact h.j1
  · rw [a4]; exact h.a2
  · rw [a6]; exact h.j2
  all_goals rw [a7 _ (by norm_num) (by norm_num)]
  · exact h.c
  · exact h.d
  · exact h.t
  · exact h.ss
  · exact h.r0
  · exact h.r1
  · exact h.r2

variable [NeZero n] [NeZero m] {g : Oracle n m}
  {Y E L : Fin n → Fin m → ℝ} {τ : ℕ → unitInterval} {i0 : Fin n} {j0 : Fin m} {T0 : Prop}
  {w : WS n m} {s : St n m}

lemma scr_nop : Scr s (exec g nop s) := by
  constructor
  all_goals try simp [exec, Op.exec, nop]
  intro k h1 h2; rw [Function.update_of_ne (by omega)]

lemma fail_ok (h : Sim Y E L τ (DD g Y) i0 j0 T0 w s) (h0 : w.st = 0) :
    Sim Y E L τ (DD g Y) i0 j0 T0 { w with st := 3 } (exec g fail s) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := h
  rw [h0] at b14 b15 b16
  constructor <;> simp_all [exec, Op.exec, fail]

lemma M3_ne : (0 : Fin 5) ≠ 3 ∧ (1 : Fin 5) ≠ 3 ∧ (2 : Fin 5) ≠ 3 := by decide

lemma closec_ok (h : Sim Y E L τ (DD g Y) i0 j0 T0 w s) (h0 : w.st = 0)
    (hc : 0 < L i0 w.j ∧ w.j ≠ j0) :
    Sim Y E L τ (DD g Y) i0 j0 T0 (wstep L (DD g Y) i0 j0 T0 w) (exec g closec s) := by
  have h' := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := h
  rw [h0] at b14 b15 b16
  have hD : partialDeriv (F (g (s.a 1))) (s.j 2) (s.M 0 (s.a 1)) = DD g Y i0 w.j := by
    rw [b6, b9, b1]; rfl
  unfold wstep
  rw [if_neg (by simp [h0]), if_pos hc]
  by_cases hd : DD g Y i0 w.j ≤ 0
  · rw [if_pos hd]
    have e : exec g closec s = exec g fail (exec g (.op (.evalD 22 1 2)) s) := by
      simp [closec, exec, Op.exec, Cond.holds, hD, hd]
    rw [e]
    refine fail_ok (h'.scr ?_) h0
    constructor
    all_goals try simp [exec, Op.exec]
    intro k h1 h2; rw [Function.update_of_ne (by omega)]
  · rw [if_neg hd]
    have e : exec g closec s = exec g (.op (.evalD 22 1 2) ;; .op (.div 23 14 22) ;; .op (.const 24 0) ;; .op (.sub 23 24 23) ;; .op (.st 3 1 2 23) ;;
      .op (.add 16 13 23) ;; .op (.const 10 0) ;; .op (.const 11 1)) s := by
      simp [closec, exec, Op.exec, Cond.holds, hD, hd]
    rw [e]
    constructor <;> simp [exec, Op.exec, hD] <;> simp_all

lemma termc_ok (h : Sim Y E L τ (DD g Y) i0 j0 T0 w s) (h0 : w.st = 0)
    (hc : ¬ (0 < L i0 w.j ∧ w.j ≠ j0)) {i'} (h1 : pick (fun x => 0 < L x w.j ∧ x ≠ w.i) = some i')
    (h2 : ∀ k, w.Δ i' k = 0) (h3 : pick (fun x => 0 < L i' x ∧ x ≠ w.j) = none) (h4 : s.a 4 = i') :
    Sim Y E L τ (DD g Y) i0 j0 T0 (wstep L (DD g Y) i0 j0 T0 w) (exec g termc s) := by
  have h' := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := h
  rw [h0] at b14 b15 b16
  unfold wstep
  rw [if_neg (by simp [h0]), if_neg hc, h1]
  simp only
  rw [if_pos h2, h3]
  simp only
  by_cases ht : T0
  · rw [if_pos ht]
    have ht' := b12.2 ht
    constructor <;> simp_all [exec, Op.exec, termc, Cond.holds]
  · rw [if_neg ht]
    have ht' : ¬ s.r 15 ≤ 0 := fun h => ht (b12.1 h)
    have e : exec g termc s = exec g fail s := by
      simp [termc, exec, Cond.holds, ht']
    rw [e]; exact fail_ok h' h0

lemma goc_ok (h : Sim Y E L τ (DD g Y) i0 j0 T0 w s) (h0 : w.st = 0)
    (hc : ¬ (0 < L i0 w.j ∧ w.j ≠ j0)) {i' j'} (h1 : pick (fun x => 0 < L x w.j ∧ x ≠ w.i) = some i')
    (h2 : ∀ k, w.Δ i' k = 0) (h3 : pick (fun x => 0 < L i' x ∧ x ≠ w.j) = some j')
    (h4 : s.a 4 = i') (h5 : s.j 4 = j') :
    Sim Y E L τ (DD g Y) i0 j0 T0 (wstep L (DD g Y) i0 j0 T0 w) (exec g goc s) := by
  have h' := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := h
  rw [h0] at b14 b15 b16
  have hD : partialDeriv (F (g (s.a 4))) (s.j 2) (s.M 0 (s.a 4)) = DD g Y i' w.j := by
    rw [h4, b9, b1]; rfl
  have hD' : partialDeriv (F (g (s.a 4))) (s.j 4) (s.M 0 (s.a 4)) = DD g Y i' j' := by
    rw [h4, h5, b1]; rfl
  have hS : Scr s (exec g (.op (.evalD 28 4 2) ;; .op (.evalD 29 4 4)) s) := by
    constructor
    all_goals try simp [exec, Op.exec]
    intro k h1 h2; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  unfold wstep
  rw [if_neg (by simp [h0]), if_neg hc, h1]
  simp only
  rw [if_pos h2, h3]
  simp only
  by_cases hd : DD g Y i' w.j ≤ 0
  · rw [if_pos hd]
    have e : exec g goc s = exec g fail (exec g (.op (.evalD 28 4 2) ;; .op (.evalD 29 4 4)) s) := by
      simp [goc, exec, Op.exec, Cond.holds, hD, hd]
    rw [e]; exact fail_ok (h'.scr hS) h0
  · rw [if_neg hd]
    by_cases hd' : DD g Y i' j' ≤ 0
    · rw [if_pos hd']
      have e : exec g goc s = exec g fail (exec g (.op (.evalD 28 4 2) ;; .op (.evalD 29 4 4)) s) := by
        simp [goc, exec, Op.exec, Cond.holds, hD, hd, hD', hd']
      rw [e]; exact fail_ok (h'.scr hS) h0
    · rw [if_neg hd']
      have e : exec g goc s = exec g (.op (.const 24 0) ;; .op (.sub 24 24 13) ;; .op (.st 3 4 2 24) ;; .op (.mul 13 13 28) ;;
      .op (.div 13 13 29) ;; .op (.st 3 4 4 13) ;; .op (.movA 2 4) ;; .op (.movJ 2 4)) (exec g (.op (.evalD 28 4 2) ;; .op (.evalD 29 4 4)) s) := by
        simp [goc, exec, Op.exec, Cond.holds, hD, hd, hD', hd']
      rw [e]
      constructor <;> simp [exec, Op.exec, hD, hD'] <;> simp_all

lemma FrA.scr {s s' : St n m} {out fr : ℕ} (h : FrA s s' out fr) (h1 : out = 4) (h2 : 16 < fr) :
    Scr s s' := by
  subst h1
  exact ⟨h.M, h.tape, h.a _ (by norm_num) (by norm_num), h.a _ (by norm_num) (by norm_num),
    by rw [h.j], by rw [h.j], fun k k1 k2 => h.r _ (by omega) (by omega)⟩

lemma FrJ.scr {s s' : St n m} {out fr : ℕ} (h : FrJ s s' out fr) (h1 : 2 < out) (h2 : 16 < fr) :
    Scr s s' :=
  ⟨h.M, h.tape, by rw [h.a], by rw [h.a], h.j _ (by norm_num) (by omega), h.j _ (by norm_num) (by omega),
    fun k k1 k2 => h.r _ (by omega) (by omega)⟩

lemma stepc_ok (h : Sim Y E L τ (DD g Y) i0 j0 T0 w s) (h0 : w.st = 0)
    (hc : ¬ (0 < L i0 w.j ∧ w.j ≠ j0)) :
    Sim Y E L τ (DD g Y) i0 j0 T0 (wstep L (DD g Y) i0 j0 T0 w) (exec g stepc s) := by
  obtain ⟨F1, H1⟩ := findA_ok (g := g) s 2 2 4 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have S1 := h.scr (F1.scr rfl (by norm_num))
  have e1 : exec g stepc s = exec g (.ite (.le 25) fail (fresh ;; .ite (.le 26)
    (findJ 4 2 4 27 ;; .ite (.le 27) termc goc) fail)) (exec g (findA 2 2 4 25) s) := rfl
  rw [e1]
  generalize exec g (findA 2 2 4 25) s = s1 at *
  rw [h.M2, h.j2, h.a2] at H1
  have hf : ∀ w', wstep L (DD g Y) i0 j0 T0 w = w' ↔ (match pick (fun x => 0 < L x w.j ∧ x ≠ w.i) with
  | none => { w with st := 3 }
  | some i' =>
    open Classical in if ∀ k, w.Δ i' k = 0 then
      match pick (fun x => 0 < L i' x ∧ x ≠ w.j) with
      | none => if T0 then { w with st := 2, Δ := upd2 w.Δ i' w.j (0 - w.c) } else { w with st := 3 }
      | some j' =>
        if DD g Y i' w.j ≤ 0 then { w with st := 3 } else if DD g Y i' j' ≤ 0 then { w with st := 3 } else
        { w with
          i := i'
          j := j'
          c := w.c * DD g Y i' w.j / DD g Y i' j'
          Δ := upd2 (upd2 w.Δ i' w.j (0 - w.c)) i' j' (w.c * DD g Y i' w.j / DD g Y i' j') }
    else { w with st := 3 }) = w' := by
    intro w'
    conv_lhs => unfold wstep
    rw [if_neg (by simp [h0]), if_neg hc]
  cases hp : pick (fun x => 0 < L x w.j ∧ x ≠ w.i) with
  | none =>
    rw [hp] at H1
    simp only at H1
    have e : wstep L (DD g Y) i0 j0 T0 w = { w with st := 3 } := by rw [hf, hp]
    have e2 : exec g (.ite (.le 25) fail (fresh ;; .ite (.le 26)
      (findJ 4 2 4 27 ;; .ite (.le 27) termc goc) fail)) s1 = exec g fail s1 := by
      simp [exec, Cond.holds, H1]
    rw [e, e2]; exact fail_ok S1 h0
  | some i' =>
    rw [hp] at H1
    simp only at H1
    obtain ⟨H1, A1⟩ := H1
    obtain ⟨F2, H2⟩ := fresh_ok (g := g) s1
    have S2 := S1.scr (F2.scr (by norm_num) (by norm_num))
    have e2 : exec g (.ite (.le 25) fail (fresh ;; .ite (.le 26)
      (findJ 4 2 4 27 ;; .ite (.le 27) termc goc) fail)) s1 = exec g (.ite (.le 26)
      (findJ 4 2 4 27 ;; .ite (.le 27) termc goc) fail) (exec g fresh s1) := by
      simp [exec, Cond.holds, H1]
    rw [e2]
    have A2 : (exec g fresh s1).a 4 = i' := by rw [F2.a]; exact A1
    generalize exec g fresh s1 = s2 at *
    rw [S1.M3, A1] at H2
    by_cases hz : ∀ k, w.Δ i' k = 0
    · have hz' := H2.2 hz
      obtain ⟨F3, H3⟩ := findJ_ok (g := g) s2 4 2 4 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have S3 := S2.scr (F3.scr (by norm_num) (by norm_num))
      have e3 : exec g (.ite (.le 26) (findJ 4 2 4 27 ;; .ite (.le 27) termc goc) fail) s2 =
          exec g (.ite (.le 27) termc goc) (exec g (findJ 4 2 4 27) s2) := by
        simp [exec, Cond.holds, hz']
      rw [e3]
      have A3 : (exec g (findJ 4 2 4 27) s2).a 4 = i' := by rw [F3.a]; exact A2
      generalize exec g (findJ 4 2 4 27) s2 = s3 at *
      rw [S2.M2, S2.j2, A2] at H3
      cases hq : pick (fun x => 0 < L i' x ∧ x ≠ w.j) with
      | none =>
        rw [hq] at H3
        simp only at H3
        have e4 : exec g (.ite (.le 27) termc goc) s3 = exec g termc s3 := by
          simp [exec, Cond.holds, H3]
        rw [e4]; exact termc_ok S3 h0 hc hp hz hq A3
      | some j' =>
        rw [hq] at H3
        simp only at H3
        have e4 : exec g (.ite (.le 27) termc goc) s3 = exec g goc s3 := by
          simp [exec, Cond.holds, H3.1]
        rw [e4]; exact goc_ok S3 h0 hc hp hz hq A3 H3.2
    · have hz' : ¬ s2.r 26 ≤ 0 := fun h => hz (H2.1 h)
      have e : wstep L (DD g Y) i0 j0 T0 w = { w with st := 3 } := by
        rw [hf, hp]; simp only; rw [if_neg hz]
      have e3 : exec g (.ite (.le 26) (findJ 4 2 4 27 ;; .ite (.le 27) termc goc) fail) s2 =
          exec g fail s2 := by
        simp [exec, Cond.holds, hz']
      rw [e, e3]; exact fail_ok S2 h0

lemma prec_ok (s : St n m) : Scr s (exec g prec s) ∧
    ((exec g prec s).r 21 ≤ 0 ↔ ¬ (0 < s.M 2 (s.a 1) (s.j 2) ∧ s.j 2 ≠ s.j 1)) := by
  have hs : ∀ s', s' = exec g prec s →
      (s' = exec g (.op (.ld 20 2 1 2) ;; .op (.const 21 0) ;; nop) s ∧ ¬ (0 < s.M 2 (s.a 1) (s.j 2) ∧ s.j 2 ≠ s.j 1)) ∨
      (s' = exec g (.op (.ld 20 2 1 2) ;; .op (.const 21 0) ;; .op (.const 21 1)) s ∧ (0 < s.M 2 (s.a 1) (s.j 2) ∧ s.j 2 ≠ s.j 1)) := by
    rintro s' rfl
    by_cases h1 : s.M 2 (s.a 1) (s.j 2) ≤ 0
    · left; exact ⟨by simp [prec, exec, Op.exec, Cond.holds, h1], fun h => absurd h.1 (not_lt.2 h1)⟩
    · by_cases h2 : s.j 2 ≤ s.j 1
      · by_cases h3 : s.j 1 ≤ s.j 2
        · left; exact ⟨by simp [prec, exec, Op.exec, Cond.holds, h1, h2, h3], fun h => h.2 (le_antisymm h2 h3)⟩
        · right; exact ⟨by simp [prec, exec, Op.exec, Cond.holds, h1, h2, h3], not_le.1 h1, fun h => h3 (h ▸ le_rfl)⟩
      · right; exact ⟨by simp [prec, exec, Op.exec, Cond.holds, h1, h2], not_le.1 h1, fun h => h2 (h ▸ le_rfl)⟩
  rcases hs _ rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1]
  · refine ⟨?_, by simp [exec, Op.exec, nop]; simpa using h2⟩
    constructor
    all_goals try simp [exec, Op.exec, nop]
    intro k h1 h2; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · refine ⟨?_, ?_⟩
    · constructor
      all_goals try simp [exec, Op.exec, nop]
      intro k h1 h2; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · simp only [exec, Op.exec, Function.update_self, not_not.2 h2, iff_false]; norm_num

lemma wbody_ok (h : Sim Y E L τ (DD g Y) i0 j0 T0 w s) :
    Sim Y E L τ (DD g Y) i0 j0 T0 (wstep L (DD g Y) i0 j0 T0 w) (exec g wbody s) := by
  by_cases h0 : w.st = 0
  · have hr : ¬ s.r 10 ≤ 0 := by rw [h.r0, if_pos h0]; norm_num
    have e : exec g wbody s = exec g (.ite (.le 21) stepc closec) (exec g prec s) := by
      simp [wbody, exec, Cond.holds, hr]
    rw [e]
    obtain ⟨S, H⟩ := prec_ok (g := g) s
    rw [h.M2, h.a1, h.j2, h.j1] at H
    have h1 := h.scr S
    generalize exec g prec s = s1 at *
    by_cases hc : 0 < L i0 w.j ∧ w.j ≠ j0
    · have : ¬ s1.r 21 ≤ 0 := fun h => (H.1 h) hc
      have e : exec g (.ite (.le 21) stepc closec) s1 = exec g closec s1 := by
        simp [exec, Cond.holds, this]
      rw [e]; exact closec_ok h1 h0 hc
    · have := H.2 hc
      have e : exec g (.ite (.le 21) stepc closec) s1 = exec g stepc s1 := by
        simp [exec, Cond.holds, this]
      rw [e]; exact stepc_ok h1 h0 hc
  · have hr : s.r 10 ≤ 0 := by rw [h.r0, if_neg h0]
    have e : exec g wbody s = exec g nop s := by simp [wbody, exec, Cond.holds, hr]
    rw [e]
    unfold wstep
    rw [if_pos h0]
    exact h.scr scr_nop

lemma foldl_const_iter {α β : Type*} (f : β → β) : ∀ (l : List α) (b : β),
    l.foldl (fun b _ => f b) b = f^[l.length] b
  | [], _ => rfl
  | _ :: l, b => by simp [foldl_const_iter f l]

lemma walk_ok (h : Sim Y E L τ (DD g Y) i0 j0 T0 w s) :
    Sim Y E L τ (DD g Y) i0 j0 T0 ((wstep L (DD g Y) i0 j0 T0)^[n] w) (exec g (.forA 5 wbody) s) := by
  have key := forA_sim (g := g) (Sim Y E L τ (DD g Y) i0 j0 T0) (fun w _ => wstep L (DD g Y) i0 j0 T0 w) 5 wbody
    (fun w s i h => wbody_ok (h.scr ⟨rfl, rfl, by simp, by simp, rfl, rfl, fun _ _ _ => rfl⟩))
    (fun w s h => h.scr ⟨rfl, rfl, by simp, by simp, rfl, rfl, fun _ _ _ => rfl⟩) h
  rw [foldl_const_iter, List.length_finRange] at key
  exact key

end FR
end -- FF

section -- FG
open MeasureTheory NonmonotoneSubmod.Shared ForestRoundingNSW.Rounding SmaleNinth

namespace FR
variable {n m : ℕ}

def Zr (δ : Fin m → ℝ) : Prop := ∀ k, δ k = 0

def BalL (l d δ : Fin m → ℝ) : Prop :=
  ∃ r s, r ≠ s ∧ (∀ k, k ≠ r → k ≠ s → δ k = 0) ∧ δ r * δ s ≤ 0 ∧ δ r * d r + δ s * d s = 0 ∧
    0 < l r ∧ 0 < l s

def OneL (l δ : Fin m → ℝ) : Prop :=
  ∃ j, 0 < l j ∧ (∀ x, 0 < l x → x = j) ∧ ∀ k, k ≠ j → δ k = 0

lemma sum_upd2 (Δ : Fin n → Fin m → ℝ) (a b v j) (h : Δ a b = 0) :
    ∑ i, upd2 Δ a b v i j = (∑ i, Δ i j) + if j = b then v else 0 := by
  have : ∀ i, upd2 Δ a b v i j = Δ i j + if i = a then (if j = b then v else 0) else 0 := by
    intro i
    unfold upd2
    by_cases h1 : i = a <;> by_cases h2 : j = b
    · subst h1; subst h2; simp [h]
    · simp [h2]
    · simp [h1]
    · simp [h1]
  simp_rw [this, Finset.sum_add_distrib]
  simp

lemma upd2_row_ne (Δ : Fin n → Fin m → ℝ) {a b v i} (h : i ≠ a) : upd2 Δ a b v i = Δ i := by
  funext k; simp [upd2, h]

lemma upd2_row (Δ : Fin n → Fin m → ℝ) (a b v k) : upd2 Δ a b v a k = if k = b then v else Δ a k := by
  simp [upd2]

section
variable (L D : Fin n → Fin m → ℝ) (i0 : Fin n) (j0 : Fin m)

def Term (L : Fin n → Fin m → ℝ) (i0 : Fin n) (j0 : Fin m) : Prop :=
  pick (fun x => 0 < L i0 x ∧ x ≠ j0) = none

structure Run (w : WS n m) : Prop where
  col : ∀ j', ∑ i, w.Δ i j' = if j' = w.j then w.c else 0
  c : 0 < w.c
  l : 0 < L w.i w.j
  r0 : ∀ k, w.Δ i0 k = if k = j0 then 1 else 0
  row : ∀ i, i ≠ i0 → Zr (w.Δ i) ∨ BalL (L i) (D i) (w.Δ i)

structure Out1 (w : WS n m) : Prop where
  col : ∃ j, (∀ j', j' ≠ j → ∑ i, w.Δ i j' = 0) ∧ ∑ i, w.Δ i j = w.s
  row : ∀ i, Zr (w.Δ i) ∨ BalL (L i) (D i) (w.Δ i)
  one : w.Δ i0 j0 = 1

structure Out2 (w : WS n m) : Prop where
  col : ∀ j', ∑ i, w.Δ i j' = 0
  row : ∀ i, Zr (w.Δ i) ∨ BalL (L i) (D i) (w.Δ i) ∨ OneL (L i) (w.Δ i)
  one : w.Δ i0 j0 = 1

structure WI (w : WS n m) : Prop where
  h0 : w.st = 0 → Run L D i0 j0 w
  h1 : w.st = 1 → Out1 L D i0 j0 w
  h2 : w.st = 2 → Out2 L D i0 j0 w ∧ Term L i0 j0

lemma WI.fail (w : WS n m) : WI L D i0 j0 { w with st := 3 } :=
  ⟨fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩

variable {L D i0 j0}

lemma wstep_WI (hl : 0 < L i0 j0) (hD0 : 0 < D i0 j0) {w : WS n m}
    (h : WI L D i0 j0 w) : WI L D i0 j0 (wstep L D i0 j0 (Term L i0 j0) w) := by
  unfold wstep
  by_cases h0 : w.st = 0
  swap
  · rw [if_pos h0]; exact h
  rw [if_neg (by simp [h0])]
  obtain ⟨col, hc, hL, r0, row⟩ := h.h0 h0
  by_cases hcl : 0 < L i0 w.j ∧ w.j ≠ j0
  · rw [if_pos hcl]
    by_cases hd : D i0 w.j ≤ 0
    · rw [if_pos hd]; exact WI.fail _ _ _ _ _
    rw [if_neg hd]
    push Not at hd
    have hz : w.Δ i0 w.j = 0 := by rw [r0, if_neg hcl.2]
    refine ⟨fun h => by simp at h, fun _ => ⟨⟨w.j, ?_, ?_⟩, ?_, ?_⟩, fun h => by simp at h⟩
    · intro j' hj'
      simp only
      rw [sum_upd2 _ _ _ _ _ hz, col, if_neg hj', if_neg hj', add_zero]
    · simp only
      rw [sum_upd2 _ _ _ _ _ hz, col, if_pos rfl, if_pos rfl]
    · intro i
      simp only
      by_cases hi : i = i0
      · subst hi
        right
        refine ⟨j0, w.j, hcl.2.symm, ?_, ?_, ?_, hl, hcl.1⟩
        · intro k k1 k2; rw [upd2_row, if_neg k2, r0, if_neg k1]
        · rw [upd2_row, upd2_row, if_neg hcl.2.symm, if_pos rfl, r0, if_pos rfl]
          have := div_pos hD0 hd
          linarith
        · rw [upd2_row, upd2_row, if_neg hcl.2.symm, if_pos rfl, r0, if_pos rfl]
          field_simp; ring
      · rw [upd2_row_ne _ hi]; exact row i hi
    · simp only; rw [upd2_row, if_neg hcl.2.symm, r0, if_pos rfl]
  · rw [if_neg hcl]
    cases hp : pick (fun x => 0 < L x w.j ∧ x ≠ w.i) with
    | none => exact WI.fail _ _ _ _ _
    | some i' =>
      simp only
      have p1 := pick_some hp
      by_cases hz : ∀ k, w.Δ i' k = 0
      swap
      · rw [if_neg hz]; exact WI.fail _ _ _ _ _
      rw [if_pos hz]
      have hi' : i' ≠ i0 := by
        rintro rfl
        have := hz j0
        rw [r0, if_pos rfl] at this; norm_num at this
      cases hq : pick (fun x => 0 < L i' x ∧ x ≠ w.j) with
      | none =>
        simp only
        by_cases ht : Term L i0 j0
        swap
        · rw [if_neg ht]; exact WI.fail _ _ _ _ _
        rw [if_pos ht]
        refine ⟨fun h => by simp at h, fun h => by simp at h, fun _ => ⟨⟨?_, ?_, ?_⟩, ht⟩⟩
        · intro j'
          simp only
          rw [sum_upd2 _ _ _ _ _ (hz _), col]
          split_ifs <;> ring
        · intro i
          simp only
          by_cases hi : i = i'
          · subst hi
            right; right
            refine ⟨w.j, p1.1, fun x hx => ?_, fun k hk => ?_⟩
            · by_contra hne; exact pick_none hq x ⟨hx, hne⟩
            · rw [upd2_row, if_neg hk]; exact hz k
          · rw [upd2_row_ne _ hi]
            by_cases hi0 : i = i0
            · subst hi0
              right; right
              refine ⟨j0, hl, fun x hx => ?_, fun k hk => by rw [r0, if_neg hk]⟩
              by_contra hne; exact pick_none ht x ⟨hx, hne⟩
            · rcases row i hi0 with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
        · simp only; rw [upd2_row_ne _ hi'.symm, r0, if_pos rfl]
      | some j' =>
        simp only
        have q1 := pick_some hq
        by_cases hd1 : D i' w.j ≤ 0
        · rw [if_pos hd1]; exact WI.fail _ _ _ _ _
        by_cases hd2 : D i' j' ≤ 0
        · rw [if_neg hd1, if_pos hd2]; exact WI.fail _ _ _ _ _
        rw [if_neg hd1, if_neg hd2]
        push Not at hd1 hd2
        have hc' : 0 < w.c * D i' w.j / D i' j' := by positivity
        have hz2 : upd2 w.Δ i' w.j (0 - w.c) i' j' = 0 := by
          rw [upd2_row, if_neg q1.2]; exact hz _
        refine ⟨fun _ => ⟨?_, hc', q1.1, ?_, ?_⟩, fun h => by simp [h0] at h, fun h => by simp [h0] at h⟩
        · intro j''
          simp only
          rw [sum_upd2 _ _ _ _ _ hz2, sum_upd2 _ _ _ _ _ (hz _), col]
          by_cases e1 : j'' = w.j
          · subst e1; simp [q1.2.symm]
          · simp [e1]
        · intro k
          simp only
          rw [upd2_row_ne _ hi'.symm, upd2_row_ne _ hi'.symm]; exact r0 k
        · intro i hi
          simp only
          by_cases hii : i = i'
          · subst hii
            right
            refine ⟨w.j, j', q1.2.symm, ?_, ?_, ?_, p1.1, q1.1⟩
            · intro k k1 k2
              rw [upd2_row, if_neg k2, upd2_row, if_neg k1]; exact hz k
            · rw [upd2_row, if_neg q1.2.symm, upd2_row, if_pos rfl, upd2_row, if_pos rfl]
              nlinarith
            · rw [upd2_row, if_neg q1.2.symm, upd2_row, if_pos rfl, upd2_row, if_pos rfl]
              field_simp; ring
          · rw [upd2_row_ne _ hii, upd2_row_ne _ hii]; exact row i hi

def ws0 (i0 : Fin n) (j0 : Fin m) : WS n m := ⟨i0, j0, 1, 0, 0, upd2 (fun _ _ => 0) i0 j0 1⟩

lemma ws0_WI (hl : 0 < L i0 j0) : WI L D i0 j0 (ws0 i0 j0) := by
  refine ⟨fun _ => ⟨?_, by simp [ws0], hl, ?_, ?_⟩, fun h => by simp [ws0] at h, fun h => by simp [ws0] at h⟩
  · intro j'
    simp only [ws0]
    rw [sum_upd2 _ _ _ _ _ rfl]
    by_cases h : j' = j0 <;> simp [h]
  · intro k; simp only [ws0]; rw [upd2_row]
  · intro i hi; left; intro k; simp [ws0, upd2, hi]

lemma walk_WI (hl : 0 < L i0 j0) (hD0 : 0 < D i0 j0) (t : ℕ) :
    WI L D i0 j0 ((wstep L D i0 j0 (Term L i0 j0))^[t] (ws0 i0 j0)) := by
  induction t with
  | zero => exact ws0_WI hl
  | succ t ih => rw [Function.iterate_succ_apply']; exact wstep_WI hl hD0 ih

lemma wstep_done {T0 : Prop} {w : WS n m} (h : w.st ≠ 0) : wstep L D i0 j0 T0 w = w := by
  unfold wstep; rw [if_pos h]

lemma wstep_done_iter {T0 : Prop} {w : WS n m} (h : w.st ≠ 0) (t : ℕ) :
    (wstep L D i0 j0 T0)^[t] w = w :=
  Function.iterate_fixed (wstep_done h) t

lemma wstep_mono {T0 : Prop} {w : WS n m} {t N : ℕ} (h : ((wstep L D i0 j0 T0)^[t] w).st ≠ 0) (hN : t ≤ N) :
    (wstep L D i0 j0 T0)^[N] w = (wstep L D i0 j0 T0)^[t] w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [add_comm, Function.iterate_add_apply, wstep_done_iter h]
end

/-! ### existence of a successful start -/
section ex
variable {L D : Fin n → Fin m → ℝ}

structure Adv (L : Fin n → Fin m → ℝ) (p q : Fin n × Fin m) : Prop where
  h1 : pick (fun x => 0 < L x p.2 ∧ x ≠ p.1) = some q.1
  h2 : pick (fun x => 0 < L q.1 x ∧ x ≠ p.2) = some q.2

def Wk (L : Fin n → Fin m → ℝ) (u : ℕ → Fin n × Fin m) (T : ℕ) : Prop :=
  0 < L (u 0).1 (u 0).2 ∧ ∀ t < T, Adv L (u t) (u (t+1))

lemma Wk.l {u T} (h : Wk L u T) {t} (ht : t ≤ T) : 0 < L (u t).1 (u t).2 := by
  cases t with
  | zero => exact h.1
  | succ t => exact (pick_some (h.2 t (by omega)).h2).1

lemma Wk.shift {u T} (h : Wk L u T) {c} (hc : c ≤ T) : Wk L (fun t => u (c + t)) (T - c) :=
  ⟨h.l hc, fun t ht => h.2 (c+t) (by omega)⟩

lemma Wk.mono {u T} (h : Wk L u T) {c} (hc : c ≤ T) : Wk L u c :=
  ⟨h.1, fun t ht => h.2 t (by omega)⟩

def Pair (L : Fin n → Fin m → ℝ) (b : ℕ) : Prop :=
  ∃ u, Wk L u b ∧ 1 ≤ b ∧ 0 < L (u 0).1 (u b).2 ∧ (u b).2 ≠ (u 0).2

lemma rep_pair {u e} (h : Wk L u e) {c} (hc : c ≤ e)
    (hp : pick (fun x => 0 < L x (u e).2 ∧ x ≠ (u e).1) = some (u c).1) : ∃ b, b ≤ e ∧ Pair L b := by
  have p := pick_some hp
  have hce : c < e := lt_of_le_of_ne hc (by rintro rfl; exact p.2 rfl)
  by_cases hj : (u e).2 = (u c).2
  · have a1 := h.2 c hce
    have b1 := pick_some a1.h1
    have b2 := pick_some a1.h2
    have hce2 : c + 1 < e := lt_of_le_of_ne hce (by rintro rfl; exact b2.2 hj)
    refine ⟨e - (c+1), by omega, _, h.shift (c := c+1) (by omega), by omega, ?_, ?_⟩
    · simp only [add_zero, show c + 1 + (e - (c+1)) = e by omega]
      rw [hj]; exact b1.1
    · simp only [add_zero, show c + 1 + (e - (c+1)) = e by omega]
      rw [hj]; exact b2.2.symm
  · refine ⟨e - c, by omega, _, h.shift hc, by omega, ?_, ?_⟩
    · simp only [add_zero, show c + (e - c) = e by omega]; exact p.1
    · simpa only [add_zero, show c + (e - c) = e by omega] using hj

lemma walk_sim {T0 : Prop} {u T} (h : Wk L u T) (hD : ∀ i j, 0 < L i j → 0 < D i j)
    (hcl : ∀ t, t < T → ¬ (0 < L (u 0).1 (u t).2 ∧ (u t).2 ≠ (u 0).2))
    (hinj : ∀ c t, c ≤ t → t < T → (u c).1 ≠ (u (t+1)).1) :
    ∀ t ≤ T, let w := (wstep L D (u 0).1 (u 0).2 T0)^[t] (ws0 (u 0).1 (u 0).2)
      w.st = 0 ∧ w.i = (u t).1 ∧ w.j = (u t).2 ∧ ∀ x, (¬ ∀ k, w.Δ x k = 0) → ∃ c ≤ t, x = (u c).1 := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨rfl, rfl, rfl, fun x hx => ⟨0, le_rfl, ?_⟩⟩
    by_contra hne
    exact hx fun k => by simp [ws0, upd2, hne]
  | succ t ih =>
    intro ht
    simp only at ih ⊢
    obtain ⟨a1, a2, a3, a4⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    generalize (wstep L D (u 0).1 (u 0).2 T0)^[t] (ws0 (u 0).1 (u 0).2) = w at *
    have ad := h.2 t (by omega)
    have hz : ∀ k, w.Δ (u (t+1)).1 k = 0 := by
      by_contra hz
      obtain ⟨c, hc, e⟩ := a4 _ hz
      exact hinj c t hc (by omega) e.symm
    have b1 := pick_some ad.h1
    have b2 := pick_some ad.h2
    have e : wstep L D (u 0).1 (u 0).2 T0 w = { w with
          i := (u (t+1)).1
          j := (u (t+1)).2
          c := w.c * D (u (t+1)).1 w.j / D (u (t+1)).1 (u (t+1)).2
          Δ := upd2 (upd2 w.Δ (u (t+1)).1 w.j (0 - w.c)) (u (t+1)).1 (u (t+1)).2 (w.c * D (u (t+1)).1 w.j / D (u (t+1)).1 (u (t+1)).2) } := by
      unfold wstep
      rw [if_neg (by simp [a1]), if_neg (by rw [a3]; exact hcl t (by omega)), a2, a3, ad.h1]
      simp only
      rw [if_pos hz, ad.h2]
      simp only
      rw [if_neg (not_le.2 (hD _ _ b1.1)), if_neg (not_le.2 (hD _ _ b2.1))]
    rw [e]
    refine ⟨a1, rfl, rfl, fun x hx => ?_⟩
    by_cases hxi : x = (u (t+1)).1
    · exact ⟨t+1, le_rfl, hxi⟩
    · simp only at hx
      rw [upd2_row_ne _ hxi, upd2_row_ne _ hxi] at hx
      obtain ⟨c, hc, e⟩ := a4 x hx
      exact ⟨c, by omega, e⟩

lemma inj_bound {u : ℕ → Fin n × Fin m} {T} (hinj : ∀ c t, c ≤ t → t < T → (u c).1 ≠ (u (t+1)).1) :
    T + 1 ≤ n := by
  have : Function.Injective (fun t : Fin (T+1) => (u t).1) := by
    intro a b hab
    simp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : (a:ℕ) ≠ b) with hl | hl
    · have := hinj a (b-1) (by omega) (by omega)
      rw [show (b:ℕ) - 1 + 1 = b by omega] at this; exact this hab
    · have := hinj b (a-1) (by omega) (by omega)
      rw [show (a:ℕ) - 1 + 1 = a by omega] at this; exact this hab.symm
  simpa using Fintype.card_le_of_injective _ this

lemma walk_exists (hD : ∀ i j, 0 < L i j → 0 < D i j)
    (hdeg : ∀ i j, 0 < L i j → ∃ x, x ≠ i ∧ 0 < L x j) (hne : ∃ i j, 0 < L i j) :
    ∃ i0 j0, 0 < L i0 j0 ∧
      (((wstep L D i0 j0 (Term L i0 j0))^[n] (ws0 i0 j0)).st = 1 ∨
       (((wstep L D i0 j0 (Term L i0 j0))^[n] (ws0 i0 j0)).st = 2 ∧ Term L i0 j0)) := by
  classical
  by_cases hP : ∃ b, Pair L b
  · obtain ⟨u, hu, hb1, hl, hj⟩ := Nat.find_spec hP
    have hmin : ∀ b, b < Nat.find hP → ¬ Pair L b := fun b hb => Nat.find_min hP hb
    set b := Nat.find hP with hbdef
    have hcl : ∀ t, t < b → ¬ (0 < L (u 0).1 (u t).2 ∧ (u t).2 ≠ (u 0).2) := by
      rintro t ht ⟨h1, h2⟩
      refine hmin t ht ⟨u, hu.mono ht.le, ?_, h1, h2⟩
      by_contra h0
      have : t = 0 := by omega
      subst this; exact h2 rfl
    have hinj : ∀ c t, c ≤ t → t < b → (u c).1 ≠ (u (t+1)).1 := by
      intro c t hct ht e
      have := (hu.2 t ht).h1
      rw [← e] at this
      obtain ⟨b', hb', hp⟩ := rep_pair (hu.mono ht.le) hct this
      exact hmin b' (by omega) hp
    have hn := inj_bound hinj
    refine ⟨(u 0).1, (u 0).2, hu.1, Or.inl ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := walk_sim (T0 := Term L (u 0).1 (u 0).2) hu hD hcl hinj b le_rfl
    have hs : ((wstep L D (u 0).1 (u 0).2 (Term L (u 0).1 (u 0).2))^[b+1] (ws0 (u 0).1 (u 0).2)).st = 1 := by
      rw [Function.iterate_succ_apply']
      generalize (wstep L D (u 0).1 (u 0).2 (Term L (u 0).1 (u 0).2))^[b] (ws0 (u 0).1 (u 0).2) = w at *
      unfold wstep
      rw [if_neg (by simp [a1]), a3, if_pos ⟨hl, hj⟩, if_neg (not_le.2 (hD _ _ hl))]
    rw [wstep_mono (t := b+1) (by rw [hs]; norm_num) hn, hs]
  · have hno : ∀ b, ¬ Pair L b := fun b hb => hP ⟨b, hb⟩
    -- every walk stops at a terminal agent
    have stop : ∀ e0 : Fin n × Fin m, 0 < L e0.1 e0.2 → ∃ u T i', u 0 = e0 ∧ Wk L u T ∧
        (∀ c t, c ≤ t → t < T → (u c).1 ≠ (u (t+1)).1) ∧
        pick (fun x => 0 < L x (u T).2 ∧ x ≠ (u T).1) = some i' ∧
        pick (fun x => 0 < L i' x ∧ x ≠ (u T).2) = none := by
      intro e0 he0
      let u : ℕ → Fin n × Fin m := fun t => Nat.rec e0
        (fun _ p => if h : ∃ q, Adv L p q then h.choose else p) t
      have us : ∀ t, u (t+1) = if h : ∃ q, Adv L (u t) q then h.choose else u t := fun t => rfl
      have injT : ∀ T, Wk L u T → ∀ c t, c ≤ t → t < T → (u c).1 ≠ (u (t+1)).1 := by
        intro T hT c t hct ht e
        have := (hT.2 t ht).h1
        rw [← e] at this
        obtain ⟨b', hb', hp⟩ := rep_pair (hT.mono ht.le) hct this
        exact hno b' hp
      have hex : ∃ T, ¬ ∃ q, Adv L (u T) q := by
        by_contra hcon
        push Not at hcon
        have hw : Wk L u n := ⟨he0, fun t _ => by
          rw [us, dif_pos (hcon t)]; exact (hcon t).choose_spec⟩
        have := inj_bound (injT n hw)
        omega
      have hT := Nat.find_spec hex
      have hlt : ∀ t < Nat.find hex, ∃ q, Adv L (u t) q := fun t ht => not_not.1 (Nat.find_min hex ht)
      set T := Nat.find hex
      have hw : Wk L u T := ⟨he0, fun t ht => by
        rw [us, dif_pos (hlt t ht)]; exact (hlt t ht).choose_spec⟩
      cases hp : pick (fun x => 0 < L x (u T).2 ∧ x ≠ (u T).1) with
      | none =>
        obtain ⟨x, h1, h2⟩ := hdeg _ _ (hw.l le_rfl)
        exact absurd ⟨h2, h1⟩ (pick_none hp x)
      | some i' =>
        refine ⟨u, T, i', rfl, hw, injT T hw, hp, ?_⟩
        cases hq : pick (fun x => 0 < L i' x ∧ x ≠ (u T).2) with
        | none => rfl
        | some j' => exact absurd ⟨(i', j'), hp, hq⟩ hT
    obtain ⟨i1, j1, h1⟩ := hne
    obtain ⟨u1, T1, i', -, -, -, hp1, hq1⟩ := stop (i1, j1) h1
    have p1 := pick_some hp1
    have hterm : Term L i' (u1 T1).2 := hq1
    obtain ⟨u, T, i'', hu0, hw, hinj, hp, hq⟩ := stop (i', (u1 T1).2) p1.1
    have e1 : (u 0).1 = i' := by rw [hu0]
    have e2 : (u 0).2 = (u1 T1).2 := by rw [hu0]
    rw [← e1, ← e2] at hterm
    have hcl : ∀ t, ¬ (0 < L (u 0).1 (u t).2 ∧ (u t).2 ≠ (u 0).2) := fun t => pick_none hterm _
    have hn := inj_bound hinj
    refine ⟨(u 0).1, (u 0).2, hw.1, Or.inr ⟨?_, hterm⟩⟩
    obtain ⟨a1, a2, a3, a4⟩ := walk_sim (T0 := Term L (u 0).1 (u 0).2) hw hD (fun t _ => hcl t) hinj T le_rfl
    have hs : ((wstep L D (u 0).1 (u 0).2 (Term L (u 0).1 (u 0).2))^[T+1] (ws0 (u 0).1 (u 0).2)).st = 2 := by
      rw [Function.iterate_succ_apply']
      generalize (wstep L D (u 0).1 (u 0).2 (Term L (u 0).1 (u 0).2))^[T] (ws0 (u 0).1 (u 0).2) = w at *
      have hz : ∀ k, w.Δ i'' k = 0 := by
        by_contra hz
        obtain ⟨c, hc, e⟩ := a4 _ hz
        rw [e] at hp
        obtain ⟨b', hb', hp'⟩ := rep_pair hw hc hp
        exact hno b' hp'
      unfold wstep
      rw [if_neg (by simp [a1]), a3, if_neg (hcl T), a2, hp]
      simp only
      rw [if_pos hz, hq]
      simp only
      rw [if_pos hterm]
    rw [wstep_mono (t := T+1) (by rw [hs]; norm_num) hn, hs]

end ex
end FR
end -- FG

section -- FH
open MeasureTheory NonmonotoneSubmod.Shared ForestRoundingNSW.Rounding SmaleNinth

namespace FR
variable {n m : ℕ}

def tcons (p : unitInterval × Tape) : Tape := fun k => match k with
  | 0 => p.1
  | k+1 => p.2 k

lemma measurable_tcons : Measurable tcons := by
  refine measurable_pi_iff.2 fun k => ?_
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

instance : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

lemma map_tcons : ((volume : Measure unitInterval).prod tapeLaw).map tcons = tapeLaw := by
  classical
  unfold tapeLaw
  apply Measure.eq_infinitePi
  intro s t ht
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ Finset.range (N+1) :=
    ⟨s.sup id, fun x hx => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))⟩
  let t' : ℕ → Set unitInterval := fun i => if i ∈ s then t i else Set.univ
  have ht' : ∀ i, MeasurableSet (t' i) := by
    intro i; simp only [t']; split_ifs
    · exact ht i
    · exact MeasurableSet.univ
  have e1 : Set.pi (s : Set ℕ) t = Set.pi (Finset.range (N+1) : Set ℕ) t' := by
    ext x
    simp only [Set.mem_pi, Finset.mem_coe, t']
    constructor
    · intro h i _
      split_ifs with hi
      · exact h i hi
      · trivial
    · intro h i hi
      have := h i (hN hi)
      rwa [if_pos hi] at this
  have e2 : ∏ i ∈ s, (volume : Measure unitInterval) (t i) =
      ∏ i ∈ Finset.range (N+1), (volume : Measure unitInterval) (t' i) := by
    rw [← Finset.prod_subset hN]
    · exact Finset.prod_congr rfl fun i hi => by simp [t', hi]
    · intro i _ hi; simp [t', hi]
  rw [e1, e2, Measure.map_apply measurable_tcons
    (MeasurableSet.pi (Finset.countable_toSet _) fun i _ => ht' i)]
  have e3 : tcons ⁻¹' (Set.pi (Finset.range (N+1) : Set ℕ) t') =
      (t' 0) ×ˢ (Set.pi (Finset.range N : Set ℕ) (fun k => t' (k+1))) := by
    ext ⟨u, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_prod]
    constructor
    · intro h
      exact ⟨h 0 (by omega), fun i hi => h (i+1) (by omega)⟩
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero => exact h1
      | succ i => exact h2 i (by omega)
  rw [e3, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht' (i+1)), Finset.prod_range_succ']
  ring

def tail (τ : Tape) : Tape := fun k => τ (k+1)

lemma mp_tcons : MeasurePreserving tcons ((volume : Measure unitInterval).prod tapeLaw) tapeLaw :=
  ⟨measurable_tcons, map_tcons⟩

noncomputable def splitEquiv : (unitInterval × Tape) ≃ᵐ Tape where
  toFun := tcons
  invFun := fun τ => (τ 0, tail τ)
  left_inv := fun p => rfl
  right_inv := fun τ => by funext k; cases k <;> rfl
  measurable_toFun := measurable_tcons
  measurable_invFun := (measurable_pi_apply 0).prodMk
    (measurable_pi_iff.2 fun k => measurable_pi_apply (k+1))

lemma tape_split {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {a b : Tape → ℝ}
    (ha : Integrable a tapeLaw) (hb : Integrable b tapeLaw) :
    Integrable (fun τ : Tape => if ((τ 0 : unitInterval) : ℝ) ≤ q then a (tail τ) else b (tail τ)) tapeLaw ∧
    ∫ τ : Tape, (if ((τ 0 : unitInterval) : ℝ) ≤ q then a (tail τ) else b (tail τ)) ∂tapeLaw =
      q * (∫ τ, a τ ∂tapeLaw) + (1-q) * ∫ τ, b τ ∂tapeLaw := by
  classical
  let Q : unitInterval := ⟨q, h0, h1⟩
  let S : Set unitInterval := Set.Iic Q
  let f1 : unitInterval → ℝ := S.indicator 1
  let f2 : unitInterval → ℝ := Sᶜ.indicator 1
  have hS : MeasurableSet S := measurableSet_Iic
  have i1 : Integrable f1 (volume : Measure unitInterval) := (integrable_const (1:ℝ)).indicator hS
  have i2 : Integrable f2 (volume : Measure unitInterval) := (integrable_const (1:ℝ)).indicator hS.compl
  have v1 : ∫ u, f1 u = q := by
    simp only [f1]
    rw [integral_indicator_one hS]
    simp [S, measureReal_def, Q, h0]
  have v2 : ∫ u, f2 u = 1 - q := by
    simp only [f2]
    rw [integral_indicator_one hS.compl, probReal_compl_eq_one_sub hS]
    simp [S, measureReal_def, Q, h0]
  have e : (fun τ : Tape => if ((τ 0 : unitInterval) : ℝ) ≤ q then a (tail τ) else b (tail τ)) ∘ tcons =
      fun p : unitInterval × Tape => f1 p.1 * a p.2 + f2 p.1 * b p.2 := by
    funext ⟨u, τ⟩
    have : (u ∈ S) ↔ ((u:ℝ) ≤ q) := Iff.rfl
    by_cases hu : (u:ℝ) ≤ q
    · have hu' : u ∈ S := hu
      simp only [Function.comp, f1, f2, Set.indicator, Set.mem_compl_iff, hu', if_true, not_true, if_false, Pi.one_apply, one_mul, zero_mul, add_zero]
      exact if_pos hu
    · have hu' : u ∉ S := hu
      simp only [Function.comp, f1, f2, Set.indicator, Set.mem_compl_iff, hu', if_false, not_false_iff, if_true, Pi.one_apply, one_mul, zero_mul, zero_add]
      exact if_neg hu
  have he : MeasurableEmbedding tcons := splitEquiv.measurableEmbedding
  have I1 := i1.mul_prod ha
  have I2 := i2.mul_prod hb
  constructor
  · rw [← mp_tcons.integrable_comp_emb he, e]
    exact I1.add I2
  · rw [← mp_tcons.integral_comp he]
    have : ∀ p, (if ((tcons p 0 : unitInterval) : ℝ) ≤ q then a (tail (tcons p)) else b (tail (tcons p))) =
        f1 p.1 * a p.2 + f2 p.1 * b p.2 := fun p => congrFun e p
    simp_rw [this]
    rw [integral_add I1 I2, integral_prod_mul, integral_prod_mul, v1, v2]

/-! ### fairness -/

def withT (s : St n m) (τ : Tape) : St n m := { s with tape := τ }

abbrev Mat (n m : ℕ) := Fin n → Fin m → ℝ

/-- the expected value of `h` from any admissible state dominates the potential -/
def Fair (I : Mat n m → Prop) (φ : Mat n m → ℝ) (h : St n m → ℝ) : Prop :=
  ∀ s : St n m, I (s.M 0) → Integrable (fun τ => h (withT s τ)) tapeLaw ∧
    φ (s.M 0) ≤ ∫ τ, h (withT s τ) ∂tapeLaw

/-- one (deterministic or two-point random) step -/
def Stp (I : Mat n m → Prop) (φ : Mat n m → ℝ) (H : St n m → St n m) : Prop :=
  ∀ s : St n m, I (s.M 0) →
    (∃ s', I (s'.M 0) ∧ φ (s.M 0) ≤ φ (s'.M 0) ∧ ∀ τ, H (withT s τ) = withT s' τ) ∨
    (∃ q A B', 0 ≤ q ∧ q ≤ 1 ∧ I (A.M 0) ∧ I (B'.M 0) ∧
      φ (s.M 0) ≤ q * φ (A.M 0) + (1-q) * φ (B'.M 0) ∧
      ∀ τ : Tape, H (withT s τ) = if ((τ 0 : unitInterval) : ℝ) ≤ q then withT A (tail τ) else withT B' (tail τ))

lemma Stp.fair {I : Mat n m → Prop} {φ : Mat n m → ℝ} {H : St n m → St n m} (hH : Stp I φ H)
    {h : St n m → ℝ} (hh : Fair I φ h) : Fair I φ (fun s => h (H s)) := by
  intro s hs
  rcases hH s hs with ⟨s', h1, h2, h3⟩ | ⟨q, A, B', h0, h1, hA, hB, hφ, hd⟩
  · simp only [h3]
    exact ⟨(hh s' h1).1, h2.trans (hh s' h1).2⟩
  · obtain ⟨a1, a2⟩ := hh A hA
    obtain ⟨b1, b2⟩ := hh B' hB
    have e : (fun τ : Tape => h (H (withT s τ))) = fun τ => if ((τ 0 : unitInterval) : ℝ) ≤ q then
        (fun τ => h (withT A τ)) (tail τ) else (fun τ => h (withT B' τ)) (tail τ) := by
      funext τ; rw [hd]; split_ifs <;> rfl
    obtain ⟨c1, c2⟩ := tape_split h0 h1 a1 b1
    refine ⟨by rw [e]; exact c1, ?_⟩
    simp only [e]
    rw [c2]
    have := mul_le_mul_of_nonneg_left a2 h0
    have := mul_le_mul_of_nonneg_left b2 (by linarith : (0:ℝ) ≤ 1 - q)
    linarith

lemma foldl_fair {α : Type*} {I : Mat n m → Prop} {φ : Mat n m → ℝ} (H : St n m → α → St n m)
    (hH : ∀ a, ∀ h, Fair I φ h → Fair I φ (fun s => h (H s a))) :
    ∀ (l : List α) (h), Fair I φ h → Fair I φ (fun s => h (l.foldl H s))
  | [], h, hh => hh
  | a :: l, h, hh => hH a _ (foldl_fair H hH l h hh)

end FR
end -- FH

section -- FM
open NonmonotoneSubmod.Shared ForestRoundingNSW.Rounding

namespace FR
section ml
variable {X : Type} [Fintype X] [DecidableEq X]

theorem dg_wsum (x : X → ℝ) :
    ∑ S : Finset X, ∏ i : X, (if i ∈ S then x i else 1 - x i) = 1 := by
  have h := Fintype.prod_add x (fun i => 1 - x i)
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun S _ => ?_
  have := Finset.prod_piecewise (Finset.univ : Finset X) S x (fun i => 1 - x i)
  simp only [Finset.univ_inter, ← Finset.compl_eq_univ_sdiff] at this
  rw [← this]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Finset.piecewise]

theorem dg_wnn (x : X → ℝ)
    (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) (S : Finset X) :
    0 ≤ ∏ i : X, (if i ∈ S then x i else 1 - x i) := by
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs
  · exact h0 i
  · linarith [h1 i]

theorem dg_mono (q : X → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1)
    (g h : Finset X → ℝ) (hgh : ∀ S, g S ≤ h S) : F g q ≤ F h q := by
  unfold F
  exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hgh S) (dg_wnn q h0 h1 S)

theorem dg_nonpos (q : X → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1)
    (g : Finset X → ℝ) (hg : ∀ S, g S ≤ 0) : F g q ≤ 0 := by
  have hc : F (fun _ => (0:ℝ)) q = 0 := by unfold F; simp
  calc F g q ≤ F (fun _ => (0:ℝ)) q := dg_mono q h0 h1 _ _ hg
    _ = 0 := hc

theorem dg_sub (g h : Finset X → ℝ) (q : X → ℝ) :
    F (fun S => g S - h S) q = F g q - F h q := by
  unfold F
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

noncomputable def dgR (q : X → ℝ) (x : X) (T : Finset X) : ℝ :=
  ∏ i ∈ (Finset.univ.erase x), (if i ∈ T then q i else 1 - q i)

theorem dg_decomp (g : Finset X → ℝ) (q : X → ℝ) (x : X) :
    F g q =
      ∑ T ∈ (Finset.univ.erase x).powerset,
        ((1 - q x) * g T + q x * g (insert x T)) * dgR q x T := by
  unfold F
  have hU : (Finset.univ : Finset (Finset X)) = (insert x (Finset.univ.erase x)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ x), Finset.powerset_univ]
  have hxn : x ∉ Finset.univ.erase x := Finset.notMem_erase x _
  rw [hU, Finset.sum_powerset_insert hxn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro T hT
  have hxT : x ∉ T := fun h => hxn (Finset.mem_powerset.mp hT h)
  have h1 : ∏ i : X, (if i ∈ T then q i else 1 - q i) = (1 - q x) * dgR q x T := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
    simp [hxT, dgR]
  have h2 : ∏ i : X, (if i ∈ insert x T then q i else 1 - q i) = q x * dgR q x T := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
    simp only [Finset.mem_insert, true_or, if_true, dgR]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hix : i ≠ x := Finset.ne_of_mem_erase hi
    simp [hix]
  rw [h1, h2]
  ring

theorem dg_ins (g : Finset X → ℝ) (q : X → ℝ) (x : X) :
    F (fun S => g (insert x S)) q =
      ∑ T ∈ (Finset.univ.erase x).powerset, g (insert x T) * dgR q x T := by
  rw [dg_decomp]
  refine Finset.sum_congr rfl ?_
  intro T _
  rw [Finset.insert_idem]
  ring

theorem dg_erase (g : Finset X → ℝ) (q : X → ℝ) (x : X) :
    F (fun S => g (S.erase x)) q =
      ∑ T ∈ (Finset.univ.erase x).powerset, g T * dgR q x T := by
  rw [dg_decomp]
  have hxn : x ∉ Finset.univ.erase x := Finset.notMem_erase x _
  refine Finset.sum_congr rfl ?_
  intro T hT
  have hxT : x ∉ T := fun h => hxn (Finset.mem_powerset.mp hT h)
  rw [Finset.erase_insert hxT, Finset.erase_eq_of_notMem hxT]
  ring

theorem dg_split (g : Finset X → ℝ) (q : X → ℝ) (x : X) :
    F g q = (1 - q x) * F (fun S => g (S.erase x)) q + q x * F (fun S => g (insert x S)) q := by
  rw [dg_decomp g q x, dg_ins g q x, dg_erase g q x, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun T _ => by ring

theorem dgR_update (q : X → ℝ) (v : X) (c : ℝ) (T : Finset X) :
    dgR (Function.update q v c) v T = dgR q v T := by
  unfold dgR
  refine Finset.prod_congr rfl fun i hi => ?_
  have hix : i ≠ v := Finset.ne_of_mem_erase hi
  simp [Function.update_of_ne hix]

theorem dg_update (g : Finset X → ℝ) (q : X → ℝ) (v : X) (c : ℝ) :
    F g (Function.update q v c) = (1 - c) * F (fun S => g (S.erase v)) q
      + c * F (fun S => g (insert v S)) q := by
  rw [dg_split g _ v, Function.update_self, dg_ins, dg_erase, dg_ins, dg_erase]
  simp only [dgR_update]

/-- marginal function -/
def dgD (g : Finset X → ℝ) (v : X) : Finset X → ℝ := fun S => g (insert v S) - g (S.erase v)

theorem dg_lin (g : Finset X → ℝ) (q : X → ℝ) (v : X) (c : ℝ) :
    F g (Function.update q v c) = F g (Function.update q v 0) + c * F (dgD g v) q := by
  rw [dg_update, dg_update]
  have := dg_sub (fun S => g (insert v S)) (fun S => g (S.erase v)) q
  unfold dgD; rw [this]; ring

theorem dg_lin' (g : Finset X → ℝ) (q : X → ℝ) (v : X) :
    F g q = F g (Function.update q v 0) + q v * F (dgD g v) q := by
  have := dg_lin g q v (q v)
  rwa [Function.update_eq_self] at this

theorem dg_anti_step (h : Finset X → ℝ) (hh : ∀ S T, S ⊆ T → h T ≤ h S)
    (q : X → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) (v : X) (c d : ℝ) (hcd : c ≤ d) :
    F h (Function.update q v d) ≤ F h (Function.update q v c) := by
  rw [dg_lin h q v d, dg_lin h q v c]
  have : F (dgD h v) q ≤ 0 := by
    apply dg_nonpos q h0 h1
    intro S
    unfold dgD
    linarith [hh (S.erase v) (insert v S) (fun y hy => Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hy))]
  nlinarith

theorem dg_anti (h : Finset X → ℝ) (hh : ∀ S T, S ⊆ T → h T ≤ h S)
    (x y : X → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) (hy1 : ∀ i, y i ≤ 1) :
    F h y ≤ F h x := by
  have key : ∀ s : Finset X, F h (fun v => if v ∈ s then y v else x v) ≤ F h x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      set z : X → ℝ := fun w => if w ∈ s then y w else x w with hz
      have hz0 : ∀ i, 0 ≤ z i := fun i => by
        simp only [hz]; split_ifs <;> linarith [hx0 i, hxy i]
      have hz1 : ∀ i, z i ≤ 1 := fun i => by
        simp only [hz]; split_ifs <;> linarith [hy1 i, hxy i]
      have e1 : (fun w => if w ∈ insert v s then y w else x w) = Function.update z v (y v) := by
        funext w
        by_cases hw : w = v
        · subst hw; simp
        · simp [hz, hw]
      have e2 : z = Function.update z v (x v) := by
        funext w
        by_cases hw : w = v
        · subst hw; simp [hz, hv]
        · simp [Function.update_of_ne hw]
      rw [e1]
      calc F h (Function.update z v (y v)) ≤ F h (Function.update z v (x v)) :=
            dg_anti_step h hh z hz0 hz1 v _ _ (hxy v)
        _ = F h z := by rw [← e2]
        _ ≤ F h x := ih
  have := key Finset.univ
  simpa using this

theorem dgD_anti (f : Finset X → ℝ) (hf : Submodular f) (u : X) :
    ∀ S T, S ⊆ T → dgD f u T ≤ dgD f u S := by
  intro S T hST
  unfold dgD
  have h := hf (insert u S) (T.erase u)
  have e1 : insert u S ∪ T.erase u = insert u T := by
    ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (h | h)
      · rcases h with h | h
        · left; exact h
        · right; exact hST h
      · right; exact h.2
    · rintro (h | h)
      · left; left; exact h
      · by_cases hy : y = u
        · left; left; exact hy
        · right; exact ⟨hy, h⟩
  have e2 : insert u S ∩ T.erase u = S.erase u := by
    ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hh
      obtain ⟨h1, h2, h3⟩ := hh
      rcases h1 with h1 | h1
      · exact absurd h1 h2
      · exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨Or.inr h2, h1, hST h2⟩
  rw [e1, e2] at h
  linarith


noncomputable def dgT (a b : ℝ) : ℝ :=
  if max a 0 + max b 0 = 0 then 1 else max a 0 / (max a 0 + max b 0)

lemma upd_line (y δ : X → ℝ) (r s : X) (hrs : r ≠ s) (hδ : ∀ k, k ≠ r → k ≠ s → δ k = 0) (t : ℝ) :
    (y + t • δ) = Function.update (Function.update y r (y r + t * δ r)) s (y s + t * δ s) := by
  funext k
  by_cases h1 : k = s
  · subst h1; simp
  · by_cases h2 : k = r
    · subst h2; simp [h1]
    · simp [h1, h2, hδ k h2 h1]

lemma pd_eq (f : Finset X → ℝ) (v : X) (y : X → ℝ) :
    partialDeriv (F f) v y = F (dgD f v) y := by
  unfold partialDeriv
  have : (fun t : ℝ => F f (y + t • Pi.single v (1:ℝ))) =
      fun t => F f (Function.update y v 0) + (y v + t) * F (dgD f v) y := by
    funext t
    have e : y + t • Pi.single v (1:ℝ) = Function.update y v (y v + t) := by
      funext k
      by_cases h : k = v
      · subst h; simp
      · simp [h]
    rw [e, dg_lin]
  rw [this]
  have h : HasDerivAt (fun t : ℝ => F f (Function.update y v 0) + (y v + t) * F (dgD f v) y)
      (1 * F (dgD f v) y) 0 :=
    (((hasDerivAt_id (0:ℝ)).const_add (y v)).mul_const _).const_add _
  rw [h.deriv, one_mul]

lemma dg_upd (f : Finset X → ℝ) (y : X → ℝ) (v : X) (a : ℝ) :
    F f (Function.update y v a) = F f y + (a - y v) * F (dgD f v) y := by
  rw [dg_lin, dg_lin' f y v]; ring

lemma dgD_nonneg (f : Finset X → ℝ) (hf : SetMonotone f) (v : X) (S) : 0 ≤ dgD f v S := by
  unfold dgD
  have := hf (S.erase v) (insert v S) ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))
  linarith

lemma F_nonneg (f : Finset X → ℝ) (hf : ∀ S, 0 ≤ f S) (y : X → ℝ) (hy : InUnitCube y) :
    0 ≤ F f y := by
  unfold F
  exact Finset.sum_nonneg fun S _ => mul_nonneg (hf S)
    (dg_wnn y (fun i => (hy i).1) (fun i => (hy i).2) S)

lemma pd_nonneg (f : Finset X → ℝ) (hf : SetMonotone f) (v : X) (y : X → ℝ) (hy : InUnitCube y) :
    0 ≤ partialDeriv (F f) v y := by
  rw [pd_eq]; exact F_nonneg _ (dgD_nonneg f hf v) y hy

/-- balanced two-coordinate direction -/
def Bal (f : Finset X → ℝ) (y δ : X → ℝ) : Prop :=
  ∃ r s, r ≠ s ∧ (∀ k, k ≠ r → k ≠ s → δ k = 0) ∧ δ r * δ s ≤ 0 ∧
    δ r * partialDeriv (F f) r y + δ s * partialDeriv (F f) s y = 0 ∧
    r ∈ fracSet y ∧ s ∈ fracSet y

lemma Bal.F_ge {f : Finset X → ℝ} (hf : IsNMS f) {y δ : X → ℝ} (hy : InUnitCube y)
    (h : Bal f y δ) (t : ℝ) : F f y ≤ F f (y + t • δ) := by
  obtain ⟨r, s, hrs, h0, h1, h2, -, -⟩ := h
  rw [upd_line y δ r s hrs h0 t, dg_upd, Function.update_of_ne hrs.symm, dg_upd, dg_upd (dgD f s)]
  rw [pd_eq, pd_eq] at h2
  have hH : F (dgD (dgD f s) r) y ≤ 0 := by
    apply dg_nonpos y (fun i => (hy i).1) (fun i => (hy i).2)
    intro S
    have := dgD_anti f hf.2.2 s (S.erase r) (insert r S)
      ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))
    change dgD f s (insert r S) - dgD f s (S.erase r) ≤ 0
    linarith
  have e : F f y + (y r + t * δ r - y r) * F (dgD f r) y +
      (y s + t * δ s - y s) * (F (dgD f s) y + (y r + t * δ r - y r) * F (dgD (dgD f s) r) y) =
      F f y + t * (δ r * F (dgD f r) y + δ s * F (dgD f s) y) +
        (t^2 * (δ r * δ s)) * F (dgD (dgD f s) r) y := by ring
  rw [e, h2]
  have : 0 ≤ (t^2 * (δ r * δ s)) * F (dgD (dgD f s) r) y :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h1) hH
  linarith

lemma F_int (h : Finset X → ℝ) (z : X → ℝ) (hz : ∀ i, z i = 0 ∨ z i = 1) :
    F h z = h (Finset.univ.filter fun i => z i = 1) := by
  classical
  unfold F
  rw [Finset.sum_eq_single (Finset.univ.filter fun i => z i = 1)]
  · rw [Finset.prod_eq_one, mul_one]
    intro i _
    rcases hz i with h0 | h0 <;> simp [h0]
  · intro S _ hS
    have : ∃ i, ¬ (i ∈ S ↔ z i = 1) := by
      by_contra hc
      push Not at hc
      exact hS (by ext i; simp [hc i])
    obtain ⟨i, hi⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    rcases hz i with h0 | h0
    · have : i ∈ S := by by_contra h'; exact hi (by simp [h', h0])
      simp [this, h0]
    · have : i ∉ S := by intro h'; exact hi (by simp [h', h0])
      simp [this, h0]
  · simp

/-- the key two point inequality -/
lemma C_pos : 0 < C := by
  unfold C; have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity

lemma key1 (q : ℝ) (h0 : 0 ≤ q) : Real.log (1 + q) - q * Real.log 2 ≤ Real.log C := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h1 : Real.log ((1+q) * Real.log 2) ≤ (1+q) * Real.log 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_mul (by positivity) hl.ne'] at h1
  have h2 : Real.log C = Real.log 2 - (1 + Real.log (Real.log 2)) := by
    unfold C
    rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by positivity) hl.ne', Real.log_exp]
  rw [h2]; linarith

lemma key2 (q r : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    Real.log ((1 + q * (r - 1)) / C) ≤ q * Real.log r := by
  have hr0 : 0 < r := by linarith
  have hA : 0 < 1 + q * (r-1) := by nlinarith
  have hb : (2/r)^q ≤ 1 + q * (2/r - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := 2/r - 1) (p := q)
      (by have : 0 < 2/r := by positivity
          linarith) h0 h1
    simpa using this
  have h3 : 1 + q * (2/r - 1) ≤ (1+q)/(1 + q*(r-1)) := by
    rw [le_div_iff₀ hA]
    have : (1 + q * (2/r - 1)) = (r + q * (2 - r))/r := by field_simp
    rw [this, div_mul_eq_mul_div, div_le_iff₀ hr0]
    have : 0 ≤ q * ((r-1) * (2-r) * (1-q)) :=
      mul_nonneg h0 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    nlinarith
  have h4 := Real.log_le_log (by positivity) (hb.trans h3)
  rw [Real.log_rpow (by positivity), Real.log_div (by norm_num) hr0.ne',
    Real.log_div (by positivity) hA.ne'] at h4
  have h5 := key1 q h0
  rw [Real.log_div hA.ne' C_pos.ne']
  linarith

lemma C_ge_one : 1 ≤ C := by
  have h := key1 0 le_rfl
  simp at h
  by_contra hc
  push Not at hc
  exact absurd h (not_le.2 (Real.log_neg C_pos hc))

lemma twopoint (α β b q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (hb : 0 < b) (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ α + b) :
    Real.log (max b (((1-q) * α + q * β)/C)) ≤
      (1-q) * Real.log (max α b) + q * Real.log (max β b) := by
  have hC := C_pos
  have hC1 := C_ge_one
  set a := max α b with ha
  set r := max β b / a with hr
  have ha0 : 0 < a := lt_max_of_lt_right hb
  have hab : b ≤ a := le_max_right _ _
  have hle : a ≤ max β b := max_le_max hαβ le_rfl
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ ha0]; linarith
  have hr2 : r ≤ 2 := by
    rw [hr, div_le_iff₀ ha0]
    apply max_le
    · have : α ≤ a := le_max_left _ _
      linarith
    · linarith
  have hβ' : max β b = a * r := by rw [hr]; field_simp
  have hk := key2 q r h0 h1 hr1 hr2
  have hA : 0 < 1 + q * (r-1) := by nlinarith
  rw [hβ', Real.log_mul ha0.ne' (by linarith)]
  have hR : (1-q) * Real.log a + q * (Real.log a + Real.log r) = Real.log a + q * Real.log r := by ring
  rw [hR]
  have hlr : 0 ≤ q * Real.log r := mul_nonneg h0 (Real.log_nonneg hr1)
  rcases le_total b (((1-q) * α + q * β)/C) with h | h
  · rw [max_eq_right h]
    calc Real.log (((1-q) * α + q * β)/C) ≤ Real.log (a * ((1 + q*(r-1))/C)) := by
          apply Real.log_le_log (by linarith)
          rw [← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ hC.le
          have h1' : (1-q) * α ≤ (1-q) * a := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
          have h2' : q * β ≤ q * (a * r) := mul_le_mul_of_nonneg_left (hβ' ▸ le_max_left _ _) h0
          nlinarith
      _ = Real.log a + Real.log ((1 + q*(r-1))/C) := Real.log_mul ha0.ne' (by positivity)
      _ ≤ _ := by linarith
  · rw [max_eq_left h]
    have := Real.log_le_log hb hab
    linarith

/-! ### potential -/

noncomputable def lg (f : Finset X → ℝ) (b : ℝ) : Finset X → ℝ := fun S => Real.log (max (f S) b)

noncomputable def Phi (f : Finset X → ℝ) (b : ℝ) (y : X → ℝ) : ℝ :=
  if (fracSet y).card ≤ 1 then F (lg f b) y else Real.log (max b (F f y / C))

lemma mem_frac (y : X → ℝ) (j : X) : j ∈ fracSet y ↔ 0 < y j ∧ y j < 1 := by simp [fracSet]

lemma int_of_not_frac {y : X → ℝ} (hy : InUnitCube y) {j} (h : j ∉ fracSet y) : y j = 0 ∨ y j = 1 := by
  rw [mem_frac] at h
  have := hy j
  by_cases h0 : y j = 0
  · exact Or.inl h0
  · right
    have h1 : 0 < y j := lt_of_le_of_ne this.1 (Ne.symm h0)
    by_contra h2
    exact h ⟨h1, lt_of_le_of_ne this.2 h2⟩

lemma lg_mono {f : Finset X → ℝ} (hf : SetMonotone f) {b : ℝ} (hb : 0 < b) : SetMonotone (lg f b) := by
  intro S T h
  exact Real.log_le_log (lt_max_of_lt_right hb) (max_le_max (hf S T h) le_rfl)

/-- all coordinates except `j` integral: explicit two-point formula -/
lemma F_two (h : Finset X → ℝ) (y : X → ℝ) (j : X) (hj : ∀ i, i ≠ j → y i = 0 ∨ y i = 1) :
    ∃ A : Finset X, j ∉ A ∧ ∀ (h : Finset X → ℝ) (t : ℝ), F h (Function.update y j t) = (1-t) * h A + t * h (insert j A) := by
  classical
  refine ⟨Finset.univ.filter fun i => Function.update y j 0 i = 1, by simp, fun h t => ?_⟩
  have e0 := F_int h (Function.update y j 0) (fun i => by
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact hj i hi)
  have e1 := F_int h (Function.update y j 1) (fun i => by
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact hj i hi)
  have e2 : (Finset.univ.filter fun i => Function.update y j 1 i = 1) =
      insert j (Finset.univ.filter fun i => Function.update y j 0 i = 1) := by
    ext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  rw [e2] at e1
  rw [← e0, ← e1, dg_lin h y j t, dg_lin h y j 1]; ring

variable {f : Finset X → ℝ} {b : ℝ}

lemma Phi_lower [Nonempty X] (hf : IsNMS f) (hb : 0 < b) (hs : ∀ j, f {j} ≤ b) {y : X → ℝ}
    (hy : InUnitCube y) : Real.log (max b (F f y / C)) ≤ Phi f b y := by
  unfold Phi
  split_ifs with hc
  · have : ∃ j, ∀ i, i ≠ j → y i = 0 ∨ y i = 1 := by
      rcases (fracSet y).eq_empty_or_nonempty with h | ⟨j, hj⟩
      · exact ⟨Classical.arbitrary X, fun i _ => int_of_not_frac hy (by simp [h])⟩
      · refine ⟨j, fun i hi => int_of_not_frac hy fun hi' => hi ?_⟩
        exact Finset.card_le_one.1 hc i hi' j hj
    obtain ⟨j, hj⟩ := this
    obtain ⟨A, hA, h⟩ := F_two f y j hj
    have h1 := h f (y j)
    have h2 := h (lg f b) (y j)
    rw [Function.update_eq_self] at h1 h2
    rw [h1, h2]
    refine twopoint _ _ _ _ (hy j).1 (hy j).2 hb ?_ (hf.2.1 _ _ (Finset.subset_insert _ _)) ?_
    · have := hf.2.1 ∅ A (Finset.empty_subset _)
      rw [hf.1] at this; exact this
    · have := hf.2.2 A {j}
      rw [Finset.inter_singleton_of_notMem hA, hf.1, add_zero, Finset.union_comm] at this
      have h3 := hs j
      have h4 : insert j A = {j} ∪ A := rfl
      rw [h4]; linarith
  · exact le_rfl

lemma Phi_sure [Nonempty X] (hf : IsNMS f) (hb : 0 < b) (hs : ∀ j, f {j} ≤ b) {y y' : X → ℝ}
    (hy' : InUnitCube y') (h2 : 2 ≤ (fracSet y).card) (hF : F f y ≤ F f y') :
    Phi f b y ≤ Phi f b y' := by
  refine le_trans ?_ (Phi_lower hf hb hs hy')
  unfold Phi
  rw [if_neg (by omega)]
  exact Real.log_le_log (lt_max_of_lt_left hb)
    (max_le_max le_rfl (div_le_div_of_nonneg_right hF C_pos.le))

lemma Bal.two {y δ : X → ℝ} (h : Bal f y δ) : 2 ≤ (fracSet y).card := by
  obtain ⟨r, s, hrs, -, -, -, hr, hs⟩ := h
  have : ({r, s} : Finset X) ⊆ fracSet y := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.card_le_card this
  rwa [Finset.card_pair hrs] at this

lemma Bal.Phi_ge [Nonempty X] (hf : IsNMS f) (hb : 0 < b) (hs : ∀ j, f {j} ≤ b) {y δ : X → ℝ}
    (hy : InUnitCube y) (h : Bal f y δ) (t : ℝ) (hy' : InUnitCube (y + t • δ)) :
    Phi f b y ≤ Phi f b (y + t • δ) :=
  Phi_sure hf hb hs hy' h.two (h.F_ge hf hy t)

lemma frac_upd_sub (y : X → ℝ) (j : X) (t : ℝ) : fracSet (Function.update y j t) ⊆ insert j (fracSet y) := by
  intro i hi
  rw [Finset.mem_insert]
  by_cases h : i = j
  · exact Or.inl h
  · right; rw [mem_frac] at hi ⊢; rwa [Function.update_of_ne h] at hi

lemma Phi_one {y : X → ℝ} {j : X} (h : fracSet y = {j}) (t : ℝ) :
    Phi f b (Function.update y j t) = F (lg f b) (Function.update y j t) := by
  unfold Phi
  rw [if_pos]
  have := Finset.card_le_card (frac_upd_sub y j t)
  rw [h] at this; simpa using this

lemma one_update {y δ : X → ℝ} {j : X} (hδ : ∀ k, k ≠ j → δ k = 0) (t : ℝ) :
    y + t • δ = Function.update y j (y j + t * δ j) := by
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [h, hδ k h]

lemma frac_card_cases {y : X → ℝ} {j : X} (hj : j ∈ fracSet y) :
    2 ≤ (fracSet y).card ∨ fracSet y = {j} := by
  by_cases h : 2 ≤ (fracSet y).card
  · exact Or.inl h
  · right
    have h1 : (fracSet y).card = 1 := by
      have := Finset.card_pos.2 ⟨j, hj⟩; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    rw [ha] at hj ⊢
    rw [Finset.mem_singleton.1 hj]

lemma cube_upd {y : X → ℝ} (hy : InUnitCube y) (j : X) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    InUnitCube (Function.update y j t) := by
  intro i
  by_cases h : i = j
  · subst h; simp [h0, h1]
  · rw [Function.update_of_ne h]; exact hy i

lemma Phi_one_mean {y δ : X → ℝ} {j : X} (h : fracSet y = {j}) (hδ : ∀ k, k ≠ j → δ k = 0)
    (q t t' : ℝ) (hq : q * t + (1-q) * t' = 0) :
    Phi f b y = q * Phi f b (y + t • δ) + (1-q) * Phi f b (y + t' • δ) := by
  rw [one_update hδ, one_update hδ, Phi_one h, Phi_one h]
  have : Phi f b y = F (lg f b) y := by
    have := Phi_one (f := f) (b := b) h (y j); rwa [Function.update_eq_self] at this
  rw [this, dg_upd, dg_upd (lg f b) y j (y j + t' * δ j)]
  linear_combination (-(δ j * F (dgD (lg f b) j) y)) * hq

lemma Phi_up1 [Nonempty X] (hf : IsNMS f) (hb : 0 < b) (hs : ∀ j, f {j} ≤ b) {y : X → ℝ}
    (hy : InUnitCube y) {j} (hj : j ∈ fracSet y) :
    Phi f b y ≤ Phi f b (Function.update y j 1) := by
  rcases frac_card_cases hj with h | h
  · refine Phi_sure hf hb hs (cube_upd hy j zero_le_one le_rfl) h ?_
    rw [dg_upd]
    have := F_nonneg _ (dgD_nonneg f hf.2.1 j) y hy
    nlinarith [(hy j).2]
  · have e : Phi f b y = F (lg f b) y := by
      have := Phi_one (f := f) (b := b) h (y j); rwa [Function.update_eq_self] at this
    rw [e, Phi_one h, dg_upd]
    have := F_nonneg _ (dgD_nonneg (lg f b) (lg_mono hf.2.1 hb) j) y hy
    nlinarith [(hy j).2]

lemma Phi_dn0 [Nonempty X] (hf : IsNMS f) (hb : 0 < b) (hs : ∀ j, f {j} ≤ b) {y : X → ℝ}
    (hy : InUnitCube y) {j} (hj : j ∈ fracSet y) (hD : partialDeriv (F f) j y ≤ 0) :
    Phi f b y ≤ Phi f b (Function.update y j 0) := by
  have hD0 : F (dgD f j) y = 0 := by
    rw [pd_eq] at hD
    exact le_antisymm hD (F_nonneg _ (dgD_nonneg f hf.2.1 j) y hy)
  rcases frac_card_cases hj with h | h
  · refine Phi_sure hf hb hs (cube_upd hy j le_rfl zero_le_one) h ?_
    rw [dg_upd, hD0]; simp
  · have e : Phi f b y = F (lg f b) y := by
      have := Phi_one (f := f) (b := b) h (y j); rwa [Function.update_eq_self] at this
    rw [e, Phi_one h]
    obtain ⟨A, hA, hh⟩ := F_two f y j (fun i hi => int_of_not_frac hy (by rw [h]; simpa using hi))
    have h1 := hh f 0
    have h2 := hh f 1
    rw [dg_upd, hD0] at h1 h2
    have hAA : f A = f (insert j A) := by linarith
    have h3 := hh (lg f b) (y j)
    rw [Function.update_eq_self] at h3
    rw [h3, hh]
    unfold lg; rw [← hAA]; linarith

lemma Phi_int {y : X → ℝ} (hy : ∀ j, y j = 0 ∨ y j = 1) : Phi f b y = lg f b (Finset.univ.filter fun i => y i = 1) := by
  unfold Phi
  rw [if_pos, F_int _ _ hy]
  rw [Finset.card_eq_zero.2, ]
  · omega
  · ext j
    rw [mem_frac]
    rcases hy j with h | h <;> simp [h]

end ml
end FR
end -- FM

section -- FI
open MeasureTheory NonmonotoneSubmod.Shared ForestRoundingNSW.Rounding SmaleNinth

namespace FR
variable {n m : ℕ}

lemma exec_ite_pos [NeZero n] [NeZero m] {g : Oracle n m} {c : Cond} {a b : Cmd} {s : St n m} (h : c.holds s) :
    exec g (.ite c a b) s = exec g a s := by simp only [exec]; rw [if_pos h]
lemma exec_ite_neg [NeZero n] [NeZero m] {g : Oracle n m} {c : Cond} {a b : Cmd} {s : St n m} (h : ¬ c.holds s) :
    exec g (.ite c a b) s = exec g b s := by simp only [exec]; rw [if_neg h]
lemma ite_le_pos [NeZero n] [NeZero m] {g : Oracle n m} {k : ℕ} {a b : Cmd} {s : St n m} (h : s.r k ≤ 0) :
    exec g (.ite (.le k) a b) s = exec g a s := exec_ite_pos (c := .le k) h
lemma ite_le_neg [NeZero n] [NeZero m] {g : Oracle n m} {k : ℕ} {a b : Cmd} {s : St n m} (h : ¬ s.r k ≤ 0) :
    exec g (.ite (.le k) a b) s = exec g b s := exec_ite_neg (c := .le k) h
lemma exec_seq [NeZero n] [NeZero m] {g : Oracle n m} {a b : Cmd} {s : St n m} :
    exec g (a ;; b) s = exec g b (exec g a s) := rfl

def minr (a x : ℕ) : Cmd :=
  .op (.sub 46 x a) ;; .ite (.le 46) (.op (.const 47 0) ;; .op (.add a x 47)) nop

/-- agreement except on registers `≥ 17` outside a kept set, with values of 17, 18 separate -/
structure Kp (s s' : St n m) : Prop where
  M : s'.M = s.M
  tape : s'.tape = s.tape
  a : s'.a = s.a
  j : s'.j = s.j
  r : ∀ k, k ≤ 16 → s'.r k = s.r k

lemma Kp.trans {s s' s'' : St n m} (h : Kp s s') (h' : Kp s' s'') : Kp s s'' :=
  ⟨h'.M.trans h.M, h'.tape.trans h.tape, h'.a.trans h.a, h'.j.trans h.j,
    fun k hk => (h'.r k hk).trans (h.r k hk)⟩

noncomputable def cnd (d y : ℝ) : ℝ := if 0 < d then (1 - y) / d else y / (-d)

def minBody : Cmd :=
  .op (.ld 41 3 3 3) ;; .op (.ld 42 0 3 3) ;; .op (.const 40 1) ;;
  .ite (.le 41)
    (.op (.const 43 0) ;; .op (.sub 43 43 41) ;; .ite (.le 43) nop
      (.op (.div 44 42 43) ;; .op (.sub 45 40 42) ;; .op (.div 45 45 43) ;; minr 18 44 ;; minr 17 45))
    (.op (.sub 44 40 42) ;; .op (.div 44 44 41) ;; .op (.div 45 42 41) ;; minr 18 44 ;; minr 17 45)

def minc : Cmd :=
  .op (.ld 17 0 1 1) ;; .op (.const 24 1) ;; .op (.sub 18 24 17) ;; .forA 3 (.forJ 3 minBody)

structure MinC (Y Δ : Fin n → Fin m → ℝ) (lp lm : ℝ) : Prop where
  p1 : ∃ i j, Δ i j ≠ 0 ∧ lp = cnd (Δ i j) (Y i j)
  p2 : ∀ i j, Δ i j ≠ 0 → lp ≤ cnd (Δ i j) (Y i j)
  m1 : ∃ i j, Δ i j ≠ 0 ∧ lm = cnd (-Δ i j) (Y i j)
  m2 : ∀ i j, Δ i j ≠ 0 → lm ≤ cnd (-Δ i j) (Y i j)

variable [NeZero n] [NeZero m] {g : Oracle n m}

lemma minr_ok (s : St n m) (a x : ℕ) (h1 : a = 17 ∨ a = 18) (h2 : x = 44 ∨ x = 45) :
    Kp s (exec g (minr a x) s) ∧ (exec g (minr a x) s).r a = min (s.r a) (s.r x) ∧
      ∀ k, k ≠ a → k < 46 → k ≠ 40 → (exec g (minr a x) s).r k = s.r k := by
  have h3 : a ≠ x ∧ a ≠ 40 ∧ a ≠ 46 ∧ a ≠ 47 ∧ x ≠ 40 ∧ x ≠ 46 ∧ x ≠ 47 ∧ 16 < a := by omega
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h3
  by_cases h : s.r x ≤ s.r a
  · have e : exec g (minr a x) s = exec g (.op (.sub 46 x a) ;; .op (.const 47 0) ;; .op (.add a x 47)) s := by
      simp [exec, Op.exec, minr, Cond.holds, h]
    rw [e]
    refine ⟨⟨rfl, rfl, rfl, rfl, fun k hk => ?_⟩, ?_, fun k k1 k2 k3 => ?_⟩
    · simp only [exec, Op.exec]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · simp [exec, Op.exec, c6, c7, min_eq_right h]
    · simp only [exec, Op.exec]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · have h' : ¬ s.r x - s.r a ≤ 0 := by linarith
    have e : exec g (minr a x) s = exec g (.op (.sub 46 x a) ;; nop) s := by
      simp only [exec, Op.exec, minr, Cond.holds, Function.update_self, if_neg h']
    rw [e]
    refine ⟨⟨rfl, rfl, rfl, rfl, fun k hk => ?_⟩, ?_, fun k k1 k2 k3 => ?_⟩
    · simp only [exec, Op.exec, nop]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · simp [exec, Op.exec, nop, c2, c3, min_eq_left (not_le.1 h).le]
    · simp only [exec, Op.exec, nop]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

lemma min2_ok (s : St n m) :
    Kp s (exec g (minr 18 44 ;; minr 17 45) s) ∧
      (exec g (minr 18 44 ;; minr 17 45) s).r 18 = min (s.r 18) (s.r 44) ∧
      (exec g (minr 18 44 ;; minr 17 45) s).r 17 = min (s.r 17) (s.r 45) := by
  obtain ⟨a1, a2, a3⟩ := minr_ok (g := g) s 18 44 (by simp) (by simp)
  obtain ⟨b1, b2, b3⟩ := minr_ok (g := g) (exec g (minr 18 44) s) 17 45 (by simp) (by simp)
  have e : exec g (minr 18 44 ;; minr 17 45) s = exec g (minr 17 45) (exec g (minr 18 44) s) := rfl
  rw [e]
  refine ⟨a1.trans b1, ?_, ?_⟩
  · rw [b3 _ (by norm_num) (by norm_num) (by norm_num), a2]
  · rw [b2, a3 _ (by norm_num) (by norm_num) (by norm_num), a3 _ (by norm_num) (by norm_num) (by norm_num)]

lemma minBody_ok (s : St n m) :
    Kp s (exec g minBody s) ∧
    ((s.M 3 (s.a 3) (s.j 3) = 0 ∧ (exec g minBody s).r 18 = s.r 18 ∧ (exec g minBody s).r 17 = s.r 17) ∨
     (s.M 3 (s.a 3) (s.j 3) ≠ 0 ∧
      (exec g minBody s).r 18 = min (s.r 18) (cnd (s.M 3 (s.a 3) (s.j 3)) (s.M 0 (s.a 3) (s.j 3))) ∧
      (exec g minBody s).r 17 = min (s.r 17) (cnd (-s.M 3 (s.a 3) (s.j 3)) (s.M 0 (s.a 3) (s.j 3))))) := by
  set d := s.M 3 (s.a 3) (s.j 3) with hd
  set y := s.M 0 (s.a 3) (s.j 3) with hy
  have kk : ∀ s' : St n m, s'.M = s.M → s'.tape = s.tape → s'.a = s.a → s'.j = s.j →
      (∀ k, k ≤ 16 → s'.r k = s.r k) → Kp s s' := fun s' h1 h2 h3 h4 h5 => ⟨h1, h2, h3, h4, h5⟩
  rcases lt_trichotomy d 0 with h | h | h
  · have c1 : d ≤ 0 := h.le
    have c2 : ¬ 0 - d ≤ 0 := by linarith
    have e : exec g minBody s = exec g (minr 18 44 ;; minr 17 45)
        (exec g (.op (.ld 41 3 3 3) ;; .op (.ld 42 0 3 3) ;; .op (.const 40 1) ;; .op (.const 43 0) ;; .op (.sub 43 43 41) ;;
          .op (.div 44 42 43) ;; .op (.sub 45 40 42) ;; .op (.div 45 45 43)) s) := by
      simp only [exec, Op.exec, minBody, Cond.holds, Function.update_self]
      rw [if_pos (by simpa [← hd] using c1), if_neg (by simpa [← hd] using h)]
    rw [e]
    obtain ⟨a1, a2, a3⟩ := min2_ok (g := g) (exec g (.op (.ld 41 3 3 3) ;; .op (.ld 42 0 3 3) ;; .op (.const 40 1) ;; .op (.const 43 0) ;; .op (.sub 43 43 41) ;;
          .op (.div 44 42 43) ;; .op (.sub 45 40 42) ;; .op (.div 45 45 43)) s)
    have b1 : Kp s (exec g (.op (.ld 41 3 3 3) ;; .op (.ld 42 0 3 3) ;; .op (.const 40 1) ;; .op (.const 43 0) ;; .op (.sub 43 43 41) ;;
          .op (.div 44 42 43) ;; .op (.sub 45 40 42) ;; .op (.div 45 45 43)) s) := kk _ rfl rfl rfl rfl fun k hk => by
      simp only [exec, Op.exec]
      iterate 8 rw [Function.update_of_ne (by omega)]
    refine ⟨b1.trans a1, Or.inr ⟨h.ne, ?_, ?_⟩⟩
    · rw [a2]; simp [exec, Op.exec, cnd, not_lt.2 h.le, ← hd, ← hy]
    · rw [a3]; simp [exec, Op.exec, cnd, h, ← hd, ← hy]
  · have e : exec g minBody s = exec g nop (exec g (.op (.ld 41 3 3 3) ;; .op (.ld 42 0 3 3) ;; .op (.const 40 1) ;; .op (.const 43 0) ;; .op (.sub 43 43 41)) s) := by
      simp only [exec, Op.exec, minBody, Cond.holds, Function.update_self]
      rw [if_pos (by simp [← hd, h]), if_pos (by simp [← hd, h])]
    rw [e]
    refine ⟨kk _ rfl rfl rfl rfl fun k hk => ?_, Or.inl ⟨h, ?_, ?_⟩⟩
    · simp only [exec, Op.exec, nop]
      iterate 6 rw [Function.update_of_ne (by omega)]
    · simp [exec, Op.exec, nop]
    · simp [exec, Op.exec, nop]
  · have c1 : ¬ d ≤ 0 := not_le.2 h
    have e : exec g minBody s = exec g (minr 18 44 ;; minr 17 45)
        (exec g (.op (.ld 41 3 3 3) ;; .op (.ld 42 0 3 3) ;; .op (.const 40 1) ;; 
          .op (.sub 44 40 42) ;; .op (.div 44 44 41) ;; .op (.div 45 42 41)) s) := by
      simp only [exec, Op.exec, minBody, Cond.holds, Function.update_self]
      rw [if_neg (by simpa [← hd] using h)]
    rw [e]
    obtain ⟨a1, a2, a3⟩ := min2_ok (g := g) (exec g (.op (.ld 41 3 3 3) ;; .op (.ld 42 0 3 3) ;; .op (.const 40 1) ;; 
          .op (.sub 44 40 42) ;; .op (.div 44 44 41) ;; .op (.div 45 42 41)) s)
    have b1 : Kp s (exec g (.op (.ld 41 3 3 3) ;; .op (.ld 42 0 3 3) ;; .op (.const 40 1) ;; 
          .op (.sub 44 40 42) ;; .op (.div 44 44 41) ;; .op (.div 45 42 41)) s) := kk _ rfl rfl rfl rfl fun k hk => by
      simp only [exec, Op.exec]
      iterate 6 rw [Function.update_of_ne (by omega)]
    refine ⟨b1.trans a1, Or.inr ⟨h.ne', ?_, ?_⟩⟩
    · rw [a2]; simp [exec, Op.exec, cnd, h, ← hd, ← hy]
    · rw [a3]; simp [exec, Op.exec, cnd, not_lt.2 h.le, ← hd, ← hy]

/-- frames of the `minc` loop -/
structure Kq (s s' : St n m) : Prop where
  M : s'.M = s.M
  tape : s'.tape = s.tape
  r : ∀ k, k ≤ 16 → s'.r k = s.r k

lemma minc_ok (s : St n m) (h1 : s.M 3 (s.a 1) (s.j 1) = 1) :
    Kq s (exec g minc s) ∧ MinC (s.M 0) (s.M 3) ((exec g minc s).r 18) ((exec g minc s).r 17) := by
  have key := cells_each (g := g)
    (fun s' => Kq s s' ∧ (∃ i j, s.M 3 i j ≠ 0 ∧ s'.r 18 = cnd (s.M 3 i j) (s.M 0 i j)) ∧
      (∃ i j, s.M 3 i j ≠ 0 ∧ s'.r 17 = cnd (-s.M 3 i j) (s.M 0 i j)))
    (fun i j s' => s.M 3 i j ≠ 0 → s'.r 18 ≤ cnd (s.M 3 i j) (s.M 0 i j) ∧
      s'.r 17 ≤ cnd (-s.M 3 i j) (s.M 0 i j)) minBody ?_ ?_ ?_ ?_ ?_
      (s := exec g (.op (.ld 17 0 1 1) ;; .op (.const 24 1) ;; .op (.sub 18 24 17)) s) ?_
  · obtain ⟨⟨k1, k2, k3⟩, k4⟩ := key
    exact ⟨k1, k2, fun i j h => (k4 i j h).1, k3, fun i j h => (k4 i j h).2⟩
  · rintro s' i j ⟨a1, a2, a3⟩ hi hj
    obtain ⟨b1, b2⟩ := minBody_ok (g := g) s'
    rw [hi, hj, a1.M] at b2
    have hK : Kq s (exec g minBody s') :=
      ⟨b1.M.trans a1.M, b1.tape.trans a1.tape, fun k hk => (b1.r k hk).trans (a1.r k hk)⟩
    rcases b2 with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
    · rw [c1, c2]
      exact ⟨⟨hK, a2, a3⟩, fun h => absurd c0 h, b1.a, fun i' j' h => h⟩
    · rw [c1, c2]
      refine ⟨⟨hK, ?_, ?_⟩, fun _ => ⟨min_le_right _ _, min_le_right _ _⟩, b1.a, fun i' j' h h' =>
        ⟨(min_le_left _ _).trans (h h').1, (min_le_left _ _).trans (h h').2⟩⟩
      · rcases min_choice (s'.r 18) (cnd (s.M 3 i j) (s.M 0 i j)) with h | h <;> rw [h]
        · exact a2
        · exact ⟨i, j, c0, rfl⟩
      · rcases min_choice (s'.r 17) (cnd (-s.M 3 i j) (s.M 0 i j)) with h | h <;> rw [h]
        · exact a3
        · exact ⟨i, j, c0, rfl⟩
  · rintro s' i ⟨⟨a1, a2, a3⟩, h⟩; exact ⟨⟨a1, a2, a3⟩, h⟩
  · rintro s' i ⟨⟨a1, a2, a3⟩, h⟩; exact ⟨⟨a1, a2, a3⟩, h⟩
  · intro s' i i' j' h; exact h
  · intro s' i i' j' h; exact h
  · refine ⟨⟨rfl, rfl, fun k hk => ?_⟩, ⟨s.a 1, s.j 1, by rw [h1]; norm_num, ?_⟩, ⟨s.a 1, s.j 1, by rw [h1]; norm_num, ?_⟩⟩
    · simp only [exec, Op.exec]
      iterate 3 rw [Function.update_of_ne (by omega)]
    · simp [exec, Op.exec, h1, cnd]
    · rw [h1]
      have : ¬ (0:ℝ) < -1 := by norm_num
      simp [exec, Op.exec, cnd, this]

/-! ### the planning stage -/

def clearD : Cmd := .forA 3 (.forJ 3 (.op (.const 40 0) ;; .op (.st 3 3 3 40)))
def fillL : Cmd := .forA 3 (.forJ 3 (.op (.ld 40 0 3 3) ;; .op (.const 41 1) ;; .op (.sub 41 41 40) ;;
  .op (.mul 40 40 41) ;; .op (.st 2 3 3 40)))
def zeroT : Cmd := .op (.const 33 0) ;; .op (.const 30 0) ;; .op (.const 31 0) ;; .op (.const 32 0)
def initW : Cmd := .op (.const 10 1) ;; .op (.const 11 0) ;; .op (.const 12 0) ;; .op (.const 13 1) ;;
  .op (.const 16 0) ;; .op (.movA 2 1) ;; .op (.movJ 2 1)
def cycc : Cmd := minc ;; .op (.const 33 0) ;; .ite (.le 16) (.op (.const 47 0) ;; .op (.add 30 18 47))
  (.op (.const 47 0) ;; .op (.sub 30 47 17))
def pathc : Cmd := minc ;; .op (.const 33 1) ;; .op (.const 47 0) ;; .op (.add 30 18 47) ;;
  .op (.sub 31 47 17) ;; .op (.add 47 18 17) ;; .op (.div 32 17 47)
def lowc (v : ℚ) : Cmd := .op (.ld 30 0 1 1) ;; .op (.const 24 v) ;; .op (.sub 30 24 30)
def walkc (md : Bool) : Cmd := initW ;; findJ 1 1 4 15 ;; .forA 5 wbody ;;
  .op (.const 33 0) ;; .op (.const 30 0) ;; .ite (.le 11) (.ite (.le 12) nop (if md then pathc else nop)) cycc
def corec (md : Bool) : Cmd := .op (.ld 20 2 1 1) ;; .ite (.le 20) nop
  (.op (.evalD 14 1 1) ;; .op (.const 24 1) ;; .op (.st 3 1 1 24) ;;
    .ite (.le 14) (lowc 0) (findA 1 1 4 25 ;; .ite (.le 25) (if md then lowc 1 else nop) (walkc md)))

/-- the walk from the start edge `(i0, j0)` -/
noncomputable def WW (L D : Fin n → Fin m → ℝ) (i0 : Fin n) (j0 : Fin m) : WS n m :=
  (wstep L D i0 j0 (Term L i0 j0))^[n] (ws0 i0 j0)

def Alone (L : Fin n → Fin m → ℝ) (i0 : Fin n) (j0 : Fin m) : Prop :=
  pick (fun x => 0 < L x j0 ∧ x ≠ i0) = none

inductive Plan (md : Bool) (Y L D : Fin n → Fin m → ℝ) (i0 : Fin n) (j0 : Fin m) :
    (Fin n → Fin m → ℝ) → ℝ → ℝ → ℝ → ℝ → Prop
  | noedge (Δ t2 q) (h : ¬ 0 < L i0 j0) : Plan md Y L D i0 j0 Δ 0 0 t2 q
  | low (t2 q) (h : 0 < L i0 j0) (hD : D i0 j0 ≤ 0) :
      Plan md Y L D i0 j0 (upd2 (fun _ _ => 0) i0 j0 1) 0 (0 - Y i0 j0) t2 q
  | raise (t2 q) (h : 0 < L i0 j0) (hD : 0 < D i0 j0) (ha : Alone L i0 j0) (hm : md = true) :
      Plan md Y L D i0 j0 (upd2 (fun _ _ => 0) i0 j0 1) 0 (1 - Y i0 j0) t2 q
  | skip (Δ t2 q) (h : 0 < L i0 j0) (hD : 0 < D i0 j0) (ha : Alone L i0 j0) (hm : md = false) :
      Plan md Y L D i0 j0 Δ 0 0 t2 q
  | fail (Δ t2 q) (h : 0 < L i0 j0) (hD : 0 < D i0 j0) (ha : ¬ Alone L i0 j0)
      (hw : (WW L D i0 j0).st ≠ 1) (hw2 : (WW L D i0 j0).st = 2 → md = false) :
      Plan md Y L D i0 j0 Δ 0 0 t2 q
  | cyc (t2 q lp lm) (h : 0 < L i0 j0) (hD : 0 < D i0 j0) (ha : ¬ Alone L i0 j0)
      (hw : (WW L D i0 j0).st = 1) (hc : MinC Y (WW L D i0 j0).Δ lp lm) :
      Plan md Y L D i0 j0 (WW L D i0 j0).Δ 0 (if (WW L D i0 j0).s ≤ 0 then lp else 0 - lm) t2 q
  | path (lp lm) (h : 0 < L i0 j0) (hD : 0 < D i0 j0) (ha : ¬ Alone L i0 j0)
      (hw : (WW L D i0 j0).st = 2) (hm : md = true) (hc : MinC Y (WW L D i0 j0).Δ lp lm) :
      Plan md Y L D i0 j0 (WW L D i0 j0).Δ 1 lp (0 - lm) (lm / (lp + lm))

structure Kc (s s' : St n m) : Prop where
  M0 : s'.M 0 = s.M 0
  M1 : s'.M 1 = s.M 1
  M2 : s'.M 2 = s.M 2
  tape : s'.tape = s.tape

lemma walkc_ok (md : Bool) (s : St n m)
    (h14 : s.r 14 = DD g (s.M 0) (s.a 1) (s.j 1))
    (h3 : s.M 3 = upd2 (fun _ _ => 0) (s.a 1) (s.j 1) 1)
    (h : 0 < s.M 2 (s.a 1) (s.j 1)) (hD : 0 < DD g (s.M 0) (s.a 1) (s.j 1))
    (ha : ¬ Alone (s.M 2) (s.a 1) (s.j 1)) :
    Kc s (exec g (walkc md) s) ∧
    Plan md (s.M 0) (s.M 2) (DD g (s.M 0)) (s.a 1) (s.j 1) ((exec g (walkc md) s).M 3)
      ((exec g (walkc md) s).r 33) ((exec g (walkc md) s).r 30) ((exec g (walkc md) s).r 31)
      ((exec g (walkc md) s).r 32) := by
  set Y := s.M 0 with hY
  set L := s.M 2 with hL
  set i0 := s.a 1 with hi0
  set j0 := s.j 1 with hj0
  set s1 := exec g initW s with hs1
  have f1 : s1.M = s.M ∧ s1.tape = s.tape ∧ s1.a 1 = i0 ∧ s1.j 1 = j0 ∧ s1.a 2 = i0 ∧ s1.j 2 = j0 ∧
      s1.r 10 = 1 ∧ s1.r 11 = 0 ∧ s1.r 12 = 0 ∧ s1.r 13 = 1 ∧ s1.r 14 = s.r 14 ∧ s1.r 16 = 0 := by
    simp [hs1, initW, exec, Op.exec, hi0, hj0]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := f1
  obtain ⟨F2, H2⟩ := findJ_ok (g := g) s1 1 1 4 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [g1, g3, g4, ← hL] at H2
  set s2 := exec g (findJ 1 1 4 15) s1 with hs2
  have S2 : Sim Y (s.M 1) L s.tape (DD g Y) i0 j0 (Term L i0 j0) (ws0 i0 j0) s2 := by
    constructor
    · rw [F2.M, g1]
    · rw [F2.M, g1]
    · rw [F2.M, g1]
    · rw [F2.M, g1, h3]; rfl
    · rw [F2.tape, g2]
    · rw [F2.a, g3]
    · rw [F2.j _ (by norm_num) (by norm_num), g4]
    · rw [F2.a, g5]; rfl
    · rw [F2.j _ (by norm_num) (by norm_num), g6]; rfl
    · rw [F2.r _ (by norm_num) (by norm_num), g10]; rfl
    · rw [F2.r _ (by norm_num) (by norm_num), g11, h14]
    · unfold Term
      cases hp : pick (fun x => 0 < L i0 x ∧ x ≠ j0) with
      | none => rw [hp] at H2; simp only at H2; simp [H2]
      | some x =>
        rw [hp] at H2; simp only at H2
        constructor
        · intro hh; rw [H2.1] at hh; norm_num at hh
        · intro hh; first | (cases hh; done) | (rw [hp] at hh; cases hh)
    · rw [F2.r _ (by norm_num) (by norm_num), g12]; rfl
    · rw [F2.r _ (by norm_num) (by norm_num), g7]; rfl
    · rw [F2.r _ (by norm_num) (by norm_num), g8]; rfl
    · rw [F2.r _ (by norm_num) (by norm_num), g9]; rfl
  have S3 := walk_ok S2
  set s3 := exec g (.forA 5 wbody) s2 with hs3
  set s4 := exec g (.op (.const 33 0) ;; .op (.const 30 0)) s3 with hs4
  have S4 : Sim Y (s.M 1) L s.tape (DD g Y) i0 j0 (Term L i0 j0) (WW L (DD g Y) i0 j0) s4 := by
    refine S3.scr ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun k h1 h2 => ?_⟩
    simp only [hs4, exec, Op.exec]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have q33 : s4.r 33 = 0 := by simp [hs4, exec, Op.exec]
  have q30 : s4.r 30 = 0 := by simp [hs4, exec, Op.exec]
  have hW := walk_WI (L := L) (D := DD g Y) h hD n
  change WI L (DD g Y) i0 j0 (WW L (DD g Y) i0 j0) at hW
  have e : exec g (walkc md) s = exec g (.ite (.le 11) (.ite (.le 12) nop (if md then pathc else nop)) cycc) s4 := rfl
  rw [e]
  clear_value s4
  clear hs4 e S3
  have M3 := S4.M3
  have KC : Kc s s4 := ⟨S4.M0, S4.M1, S4.M2, S4.tape⟩
  have nopcase : ∀ s5, s5 = exec g nop s4 → (WW L (DD g Y) i0 j0).st ≠ 1 →
      ((WW L (DD g Y) i0 j0).st = 2 → md = false) → Kc s s5 ∧
      Plan md Y L (DD g Y) i0 j0 (s5.M 3) (s5.r 33) (s5.r 30) (s5.r 31) (s5.r 32) := by
    rintro s5 rfl h1 h2
    refine ⟨⟨KC.M0, KC.M1, KC.M2, KC.tape⟩, ?_⟩
    have a1 : (exec g nop s4).r 33 = 0 := by simpa [exec, Op.exec, nop] using q33
    have a2 : (exec g nop s4).r 30 = 0 := by simpa [exec, Op.exec, nop] using q30
    rw [a1, a2]
    exact Plan.fail _ _ _ h hD ha h1 h2
  by_cases h1 : (WW L (DD g Y) i0 j0).st = 1
  · have r11 : ¬ s4.r 11 ≤ 0 := by rw [S4.r1, if_pos h1]; norm_num
    have one : s4.M 3 (s4.a 1) (s4.j 1) = 1 := by
      rw [M3, S4.a1, S4.j1]; exact (hW.h1 h1).one
    obtain ⟨⟨c1, c2, c3⟩, c4⟩ := minc_ok (g := g) s4 one
    have hs := c3 16 le_rfl
    rw [S4.ss] at hs
    rw [S4.M0, M3] at c4
    set s5 := exec g minc s4 with hs5
    have e : exec g (.ite (.le 11) (.ite (.le 12) nop (if md then pathc else nop)) cycc) s4 =
        exec g (.op (.const 33 0) ;; .ite (.le 16) (.op (.const 47 0) ;; .op (.add 30 18 47))
          (.op (.const 47 0) ;; .op (.sub 30 47 17))) s5 := by
      rw [ite_le_neg r11, hs5]; rfl
    rw [e]
    have hs' : (exec g (.op (.const 33 0)) s5).r 16 = (WW L (DD g Y) i0 j0).s := by
      simp [exec, Op.exec, hs]
    by_cases hneg : (WW L (DD g Y) i0 j0).s ≤ 0
    · have e2 : exec g (.op (.const 33 0) ;; .ite (.le 16) (.op (.const 47 0) ;; .op (.add 30 18 47))
          (.op (.const 47 0) ;; .op (.sub 30 47 17))) s5 =
          exec g (.op (.const 33 0) ;; .op (.const 47 0) ;; .op (.add 30 18 47)) s5 := by
        rw [exec_seq, exec_ite_pos (by change (exec g (.op (.const 33 0)) s5).r 16 ≤ 0; rw [hs']; exact hneg)]; rfl
      rw [e2]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · exact (congrFun c1 0).trans S4.M0
      · exact (congrFun c1 1).trans S4.M1
      · exact (congrFun c1 2).trans S4.M2
      · exact c2.trans S4.tape
      · have P := Plan.cyc (md := md) (s5.r 31) (s5.r 32) _ _ h hD ha h1 c4
        rw [if_pos hneg] at P
        convert P using 1
        · exact (congrFun c1 3).trans M3
        all_goals simp [exec, Op.exec]
    · have e2 : exec g (.op (.const 33 0) ;; .ite (.le 16) (.op (.const 47 0) ;; .op (.add 30 18 47))
          (.op (.const 47 0) ;; .op (.sub 30 47 17))) s5 =
          exec g (.op (.const 33 0) ;; .op (.const 47 0) ;; .op (.sub 30 47 17)) s5 := by
        rw [exec_seq, exec_ite_neg (by change ¬ (exec g (.op (.const 33 0)) s5).r 16 ≤ 0; rw [hs']; exact hneg)]; rfl
      rw [e2]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · exact (congrFun c1 0).trans S4.M0
      · exact (congrFun c1 1).trans S4.M1
      · exact (congrFun c1 2).trans S4.M2
      · exact c2.trans S4.tape
      · have P := Plan.cyc (md := md) (s5.r 31) (s5.r 32) _ _ h hD ha h1 c4
        rw [if_neg hneg] at P
        convert P using 1
        · exact (congrFun c1 3).trans M3
        all_goals simp [exec, Op.exec]
  · have r11 : s4.r 11 ≤ 0 := by rw [S4.r1, if_neg h1]
    by_cases h2 : (WW L (DD g Y) i0 j0).st = 2
    · have r12 : ¬ s4.r 12 ≤ 0 := by rw [S4.r2, if_pos h2]; norm_num
      cases md with
      | false =>
        have e : exec g (.ite (.le 11) (.ite (.le 12) nop (if false = true then pathc else nop)) cycc) s4 =
            exec g nop s4 := by
          rw [ite_le_pos r11, ite_le_neg r12]; rfl
        exact nopcase _ e h1 (fun _ => rfl)
      | true =>
        have one : s4.M 3 (s4.a 1) (s4.j 1) = 1 := by
          rw [M3, S4.a1, S4.j1]; exact (hW.h2 h2).1.one
        obtain ⟨⟨c1, c2, c3⟩, c4⟩ := minc_ok (g := g) s4 one
        rw [S4.M0, M3] at c4
        set s5 := exec g minc s4 with hs5
        have e : exec g (.ite (.le 11) (.ite (.le 12) nop (if true = true then pathc else nop)) cycc) s4 =
            exec g (.op (.const 33 1) ;; .op (.const 47 0) ;; .op (.add 30 18 47) ;;
              .op (.sub 31 47 17) ;; .op (.add 47 18 17) ;; .op (.div 32 17 47)) s5 := by
          rw [ite_le_pos r11, ite_le_neg r12, hs5]; rfl
        rw [e]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · exact (congrFun c1 0).trans S4.M0
        · exact (congrFun c1 1).trans S4.M1
        · exact (congrFun c1 2).trans S4.M2
        · exact c2.trans S4.tape
        · have P := Plan.path (md := true) _ _ h hD ha h2 rfl c4
          convert P using 1
          · exact (congrFun c1 3).trans M3
          all_goals simp [exec, Op.exec]
    · have r12 : s4.r 12 ≤ 0 := by rw [S4.r2, if_neg h2]
      have e : exec g (.ite (.le 11) (.ite (.le 12) nop (if md then pathc else nop)) cycc) s4 =
          exec g nop s4 := by
        rw [ite_le_pos r11, ite_le_pos r12]
      exact nopcase _ e h1 (fun h => absurd h h2)

lemma corec_ok (md : Bool) (s : St n m) (h3 : s.M 3 = fun _ _ => 0)
    (h33 : s.r 33 = 0) (h30 : s.r 30 = 0) :
    Kc s (exec g (corec md) s) ∧
    Plan md (s.M 0) (s.M 2) (DD g (s.M 0)) (s.a 1) (s.j 1) ((exec g (corec md) s).M 3)
      ((exec g (corec md) s).r 33) ((exec g (corec md) s).r 30) ((exec g (corec md) s).r 31)
      ((exec g (corec md) s).r 32) := by
  by_cases h : 0 < s.M 2 (s.a 1) (s.j 1)
  swap
  · have e : exec g (corec md) s = exec g (.op (.ld 20 2 1 1) ;; nop) s := by
      simp only [exec, Op.exec, corec, Cond.holds, Function.update_self]
      rw [if_pos (not_lt.1 h)]
    rw [e]
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    have P := Plan.noedge (md := md) (Y := s.M 0) (D := DD g (s.M 0)) (s.M 3) (s.r 31) (s.r 32) h
    convert P using 1 <;> simp [exec, Op.exec, nop, h33, h30]
  set s1 := exec g (.op (.ld 20 2 1 1) ;; .op (.evalD 14 1 1) ;; .op (.const 24 1) ;; .op (.st 3 1 1 24)) s with hs1
  have e : exec g (corec md) s = exec g (.ite (.le 14) (lowc 0) (findA 1 1 4 25 ;; .ite (.le 25) (if md then lowc 1 else nop) (walkc md))) s1 := by
    simp only [exec, Op.exec, corec, Cond.holds, Function.update_self, hs1]
    rw [if_neg (not_le.2 h)]
  rw [e]
  have M0 : s1.M 0 = s.M 0 := by simp [hs1, exec, Op.exec]
  have M1 : s1.M 1 = s.M 1 := by simp [hs1, exec, Op.exec]
  have M2 : s1.M 2 = s.M 2 := by simp [hs1, exec, Op.exec]
  have M3 : s1.M 3 = upd2 (fun _ _ => 0) (s.a 1) (s.j 1) 1 := by simp [hs1, exec, Op.exec, h3]
  have tp : s1.tape = s.tape := rfl
  have a1 : s1.a = s.a := rfl
  have j1 : s1.j = s.j := rfl
  have r14 : s1.r 14 = DD g (s.M 0) (s.a 1) (s.j 1) := by simp [hs1, exec, Op.exec, DD]
  have r33 : s1.r 33 = 0 := by simp [hs1, exec, Op.exec, h33]
  have r30 : s1.r 30 = 0 := by simp [hs1, exec, Op.exec, h30]
  clear_value s1
  by_cases hD : DD g (s.M 0) (s.a 1) (s.j 1) ≤ 0
  · have e2 : exec g (.ite (.le 14) (lowc 0) (findA 1 1 4 25 ;; .ite (.le 25) (if md then lowc 1 else nop) (walkc md))) s1 =
        exec g (lowc 0) s1 := by
      exact exec_ite_pos (by change s1.r 14 ≤ 0; rw [r14]; exact hD)
    rw [e2]
    refine ⟨⟨M0, M1, M2, tp⟩, ?_⟩
    have P := Plan.low (md := md) (Y := s.M 0) (s1.r 31) (s1.r 32) h hD
    convert P using 1
    · exact M3
    all_goals simp [exec, Op.exec, lowc, r33, M0, a1, j1]
  · have e2 : exec g (.ite (.le 14) (lowc 0) (findA 1 1 4 25 ;; .ite (.le 25) (if md then lowc 1 else nop) (walkc md))) s1 =
        exec g (.ite (.le 25) (if md then lowc 1 else nop) (walkc md)) (exec g (findA 1 1 4 25) s1) := by
      rw [exec_ite_neg (by change ¬ s1.r 14 ≤ 0; rw [r14]; exact hD)]; rfl
    rw [e2]
    push Not at hD
    obtain ⟨F, H⟩ := findA_ok (g := g) s1 1 1 4 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [M2, a1, j1] at H
    set s2 := exec g (findA 1 1 4 25) s1
    have a2 : s2.a 1 = s.a 1 := by rw [F.a _ (by norm_num) (by norm_num), a1]
    have j2 : s2.j 1 = s.j 1 := by rw [F.j, j1]
    have N0 : s2.M 0 = s.M 0 := by rw [F.M, M0]
    have N1 : s2.M 1 = s.M 1 := by rw [F.M, M1]
    have N2 : s2.M 2 = s.M 2 := by rw [F.M, M2]
    have N3 : s2.M 3 = upd2 (fun _ _ => 0) (s.a 1) (s.j 1) 1 := by rw [F.M, M3]
    have t2 : s2.tape = s.tape := by rw [F.tape, tp]
    have q33 : s2.r 33 = 0 := by rw [F.r _ (by norm_num) (by norm_num), r33]
    have q30 : s2.r 30 = 0 := by rw [F.r _ (by norm_num) (by norm_num), r30]
    have q14 : s2.r 14 = DD g (s.M 0) (s.a 1) (s.j 1) := by rw [F.r _ (by norm_num) (by norm_num), r14]
    clear_value s2
    cases hp : pick (fun x => 0 < s.M 2 x (s.j 1) ∧ x ≠ s.a 1) with
    | none =>
      rw [hp] at H
      simp only at H
      have e3 : exec g (.ite (.le 25) (if md then lowc 1 else nop) (walkc md)) s2 = exec g (if md then lowc 1 else nop) s2 := by
        exact exec_ite_pos (le_of_eq H)
      rw [e3]
      cases md with
      | true =>
        refine ⟨⟨N0, N1, N2, t2⟩, ?_⟩
        have P := Plan.raise (md := true) (Y := s.M 0) (s2.r 31) (s2.r 32) h hD hp rfl
        convert P using 1
        · exact N3
        all_goals simp [exec, Op.exec, lowc, q33, N0, a2, j2]
      | false =>
        refine ⟨⟨N0, N1, N2, t2⟩, ?_⟩
        have P := Plan.skip (md := false) (Y := s.M 0) (s2.M 3) (s2.r 31) (s2.r 32) h hD hp rfl
        convert P using 1 <;> simp [exec, Op.exec, nop, q33, q30]
    | some x =>
      rw [hp] at H
      simp only at H
      have e3 : exec g (.ite (.le 25) (if md then lowc 1 else nop) (walkc md)) s2 = exec g (walkc md) s2 := by
        exact exec_ite_neg (by change ¬ s2.r 25 ≤ 0; rw [H.1]; norm_num)
      rw [e3]
      have ha : ¬ Alone (s.M 2) (s.a 1) (s.j 1) := by unfold Alone; rw [hp]; simp
      obtain ⟨k1, k2⟩ := walkc_ok (g := g) md s2 (by rw [q14, N0, a2, j2]) (by rw [N3, a2, j2])
        (by rw [N2, a2, j2]; exact h) (by rw [N0, a2, j2]; exact hD) (by rw [N2, a2, j2]; exact ha)
      rw [N0, N2, a2, j2] at k2
      exact ⟨⟨k1.M0.trans N0, k1.M1.trans N1, k1.M2.trans N2, k1.tape.trans t2⟩, k2⟩

/-! ### executing the move -/

def rndc : Cmd := .ite (.le 33) (.op (.const 47 0) ;; .op (.add 34 30 47))
  (.op (.unif 35) ;; .op (.sub 36 35 32) ;; .ite (.le 36) (.op (.const 47 0) ;; .op (.add 34 30 47))
    (.op (.const 47 0) ;; .op (.add 34 31 47)) ;; .op (.const 35 0) ;; .op (.const 36 0))

def applyc : Cmd :=
  .forA 3 (.forJ 3 (.op (.ld 41 3 3 3) ;; .op (.ld 42 0 3 3) ;; .op (.mul 41 41 34) ;; .op (.add 41 42 41) ;;
    .op (.st 2 3 3 41))) ;; .forA 3 (.forJ 3 (.op (.ld 41 2 3 3) ;; .op (.st 0 3 3 41)))

lemma cp_ok (s : St n m) :
    let s' := exec g (.forA 3 (.forJ 3 (.op (.ld 41 2 3 3) ;; .op (.st 0 3 3 41)))) s
    s'.M 0 = s.M 2 ∧ s'.M 1 = s.M 1 ∧ s'.tape = s.tape := by
  intro s'
  have key := cells_each (g := g) (fun s' => s'.M 2 = s.M 2 ∧ s'.M 1 = s.M 1 ∧ s'.tape = s.tape)
    (fun i j s' => s'.M 0 i j = s.M 2 i j) (.op (.ld 41 2 3 3) ;; .op (.st 0 3 3 41)) ?_ ?_ ?_ ?_ ?_ (s := s)
    ⟨rfl, rfl, rfl⟩
  · exact ⟨by funext i j; exact key.2 i j, key.1.2⟩
  · rintro s0 i j ⟨h1, h2, h3⟩ rfl rfl
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [exec, Op.exec, h1]
    · simp [exec, Op.exec, h2]
    · simp [exec, Op.exec, h3]
    · simp [exec, Op.exec, upd2, h1]
    · simp [exec, Op.exec]
    · intro i' j' h
      simp only [exec, Op.exec, Function.update_self, upd2]
      split_ifs with hc
      · rw [hc.1, hc.2, h1]
      · exact h
  · intro s0 i h; exact h
  · intro s0 i h; exact h
  · intro s0 i i' j' h; exact h
  · intro s0 i i' j' h; exact h

lemma applyc_ok (s : St n m) :
    (exec g applyc s).M 0 = (fun i j => s.M 0 i j + s.M 3 i j * s.r 34) ∧
    (exec g applyc s).M 1 = s.M 1 ∧ (exec g applyc s).tape = s.tape := by
  have key := cells_each (g := g) (fun s' => s'.M 0 = s.M 0 ∧ s'.M 3 = s.M 3 ∧ s'.r 34 = s.r 34 ∧
      s'.M 1 = s.M 1 ∧ s'.tape = s.tape)
    (fun i j s' => s'.M 2 i j = s.M 0 i j + s.M 3 i j * s.r 34)
    (.op (.ld 41 3 3 3) ;; .op (.ld 42 0 3 3) ;; .op (.mul 41 41 34) ;; .op (.add 41 42 41) ;;
    .op (.st 2 3 3 41)) ?_ ?_ ?_ ?_ ?_ (s := s) ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have := cp_ok (g := g) (exec g (.forA 3 (.forJ 3 (.op (.ld 41 3 3 3) ;; .op (.ld 42 0 3 3) ;; .op (.mul 41 41 34) ;; .op (.add 41 42 41) ;;
      .op (.st 2 3 3 41)))) s)
    obtain ⟨b1, b2, b3⟩ := this
    refine ⟨?_, b2.trans key.1.2.2.2.1, b3.trans key.1.2.2.2.2⟩
    refine Eq.trans b1 ?_
    funext i j; exact key.2 i j
  · rintro s0 i j ⟨h1, h2, h3, h4, h5⟩ rfl rfl
    have hv : (exec g (.op (.ld 41 3 3 3) ;; .op (.ld 42 0 3 3) ;; .op (.mul 41 41 34) ;; .op (.add 41 42 41) ;;
      .op (.st 2 3 3 41)) s0).M 2 = upd2 (s0.M 2) (s0.a 3) (s0.j 3) (s.M 0 (s0.a 3) (s0.j 3) + s.M 3 (s0.a 3) (s0.j 3) * s.r 34) := by
      simp [exec, Op.exec, h1, h2, h3]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [exec, Op.exec, h1]
    · simp [exec, Op.exec, h2]
    · simp [exec, Op.exec, h3]
    · simp [exec, Op.exec, h4]
    · simp [exec, Op.exec, h5]
    · rw [hv]; simp [upd2]
    · simp [exec, Op.exec]
    · intro i' j' h
      rw [hv]; unfold upd2
      split_ifs with hc
      · rw [hc.1, hc.2]
      · exact h
  · intro s0 i h; exact h
  · intro s0 i h; exact h
  · intro s0 i i' j' h; exact h
  · intro s0 i i' j' h; exact h

lemma clearD_ok (s : St n m) :
    let s' := exec g clearD s
    s'.M 0 = s.M 0 ∧ s'.M 1 = s.M 1 ∧ s'.M 2 = s.M 2 ∧ s'.M 3 = (fun _ _ => 0) ∧ s'.tape = s.tape ∧
      s'.a 1 = s.a 1 ∧ s'.j 1 = s.j 1 := by
  intro s'
  have key := cells_each (g := g) (fun s' => s'.M 0 = s.M 0 ∧ s'.M 1 = s.M 1 ∧ s'.M 2 = s.M 2 ∧ s'.tape = s.tape ∧
      s'.a 1 = s.a 1 ∧ s'.j 1 = s.j 1)
    (fun i j s' => s'.M 3 i j = 0) (.op (.const 40 0) ;; .op (.st 3 3 3 40)) ?_ ?_ ?_ ?_ ?_ (s := s)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨⟨a, b, c, d, e, f⟩, h⟩ := key
    exact ⟨a, b, c, by funext i j; exact h i j, d, e, f⟩
  · rintro s0 i j ⟨h1, h2, h3, h4, h5, h6⟩ rfl rfl
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [exec, Op.exec, h1]
    · simp [exec, Op.exec, h2]
    · simp [exec, Op.exec, h3]
    · simp [exec, Op.exec, h4]
    · simp [exec, Op.exec, h5]
    · simp [exec, Op.exec, h6]
    · simp [exec, Op.exec, upd2]
    · simp [exec, Op.exec]
    · intro i' j' h
      simp only [exec, Op.exec, Function.update_self, upd2]
      split_ifs with hc
      · simp
      · exact h
  · rintro s0 i ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, h4, by simpa using h5, h6⟩
  · rintro s0 i ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, h4, h5, by simpa using h6⟩
  · intro s0 i i' j' h; exact h
  · intro s0 i i' j' h; exact h

lemma fillL_ok (s : St n m) :
    let s' := exec g fillL s
    s'.M 0 = s.M 0 ∧ s'.M 1 = s.M 1 ∧ s'.M 2 = (fun i j => s.M 0 i j * (1 - s.M 0 i j)) ∧ s'.tape = s.tape ∧
      s'.a 1 = s.a 1 ∧ s'.j 1 = s.j 1 := by
  intro s'
  have key := cells_each (g := g) (fun s' => s'.M 0 = s.M 0 ∧ s'.M 1 = s.M 1 ∧ s'.tape = s.tape ∧
      s'.a 1 = s.a 1 ∧ s'.j 1 = s.j 1)
    (fun i j s' => s'.M 2 i j = s.M 0 i j * (1 - s.M 0 i j)) (.op (.ld 40 0 3 3) ;; .op (.const 41 1) ;; .op (.sub 41 41 40) ;;
  .op (.mul 40 40 41) ;; .op (.st 2 3 3 40)) ?_ ?_ ?_ ?_ ?_ (s := s)
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨⟨a, b, c, d, e⟩, h⟩ := key
    exact ⟨a, b, by funext i j; exact h i j, c, d, e⟩
  · rintro s0 i j ⟨h1, h2, h4, h5, h6⟩ rfl rfl
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [exec, Op.exec, h1]
    · simp [exec, Op.exec, h2]
    · simp [exec, Op.exec, h4]
    · simp [exec, Op.exec, h5]
    · simp [exec, Op.exec, h6]
    · simp [exec, Op.exec, upd2, h1]
    · simp [exec, Op.exec]
    · intro i' j' h
      simp only [exec, Op.exec, Function.update_self, upd2]
      split_ifs with hc
      · simp [h1, hc.1, hc.2]
      · exact h
  · rintro s0 i ⟨h1, h2, h4, h5, h6⟩; exact ⟨h1, h2, h4, by simpa using h5, h6⟩
  · rintro s0 i ⟨h1, h2, h4, h5, h6⟩; exact ⟨h1, h2, h4, h5, by simpa using h6⟩
  · intro s0 i i' j' h; exact h
  · intro s0 i i' j' h; exact h

end FR
end -- FI

section -- FJ
open MeasureTheory NonmonotoneSubmod.Shared ForestRoundingNSW.Rounding SmaleNinth

namespace FR
variable {n m : ℕ}

def Frac (Y : Mat n m) (i : Fin n) (j : Fin m) : Prop := 0 < Y i j ∧ Y i j < 1

structure Nice (Y Y' : Mat n m) : Prop where
  inP : InP Y'
  sup : ∀ i j, 0 < Y' i j → 0 < Y i j
  sub : ∀ i j, Frac Y' i j → Frac Y i j

def Strict (Y Y' : Mat n m) : Prop := ∃ i j, Frac Y i j ∧ ¬ Frac Y' i j

lemma InP.le_one {Y : Mat n m} (h : InP Y) (i j) : Y i j ≤ 1 :=
  (Finset.single_le_sum (f := fun i => Y i j) (fun i _ => h.1 i j) (Finset.mem_univ i)).trans (h.2 j)

lemma InP.cube {Y : Mat n m} (h : InP Y) (i) : InUnitCube (Y i) := fun j => ⟨h.1 i j, InP.le_one h i j⟩

structure MinL (Y Δ : Mat n m) (lp : ℝ) : Prop where
  p1 : ∃ i j, Δ i j ≠ 0 ∧ lp = cnd (Δ i j) (Y i j)
  p2 : ∀ i j, Δ i j ≠ 0 → lp ≤ cnd (Δ i j) (Y i j)

lemma cnd_pos {d y : ℝ} (hd : d ≠ 0) (h0 : 0 < y) (h1 : y < 1) : 0 < cnd d y := by
  unfold cnd
  split_ifs with h
  · exact div_pos (by linarith) h
  · exact div_pos h0 (by
      have : d < 0 := lt_of_le_of_ne (not_lt.1 h) hd
      linarith)

lemma MinL.pos {Y Δ : Mat n m} {lp : ℝ} (h : MinL Y Δ lp) (hΔ : ∀ i j, Δ i j ≠ 0 → Frac Y i j) : 0 < lp := by
  obtain ⟨i, j, h1, h2⟩ := h.p1
  rw [h2]; exact cnd_pos h1 (hΔ i j h1).1 (hΔ i j h1).2

lemma MinL.cube {Y Δ : Mat n m} {lp : ℝ} (hY : InP Y) (h : MinL Y Δ lp)
    (hΔ : ∀ i j, Δ i j ≠ 0 → Frac Y i j) (i j) :
    0 ≤ Y i j + Δ i j * lp ∧ Y i j + Δ i j * lp ≤ 1 := by
  by_cases h0 : Δ i j = 0
  · rw [h0]; simp only [zero_mul, add_zero]; exact ⟨hY.1 i j, InP.le_one hY i j⟩
  · have hp := h.pos hΔ
    have h1 := h.p2 i j h0
    have h2 := hΔ i j h0
    unfold cnd at h1
    split_ifs at h1 with hd
    · rw [le_div_iff₀ hd] at h1
      constructor
      · have := mul_pos hd hp; linarith [h2.1]
      · linarith
    · have hd' : 0 < -Δ i j := by
        have := lt_of_le_of_ne (not_lt.1 hd) h0
        linarith
      rw [le_div_iff₀ hd'] at h1
      constructor
      · linarith
      · have := mul_pos hd' hp; linarith [h2.2]

lemma MinL.strict {Y Δ : Mat n m} {lp : ℝ} (h : MinL Y Δ lp)
    (hΔ : ∀ i j, Δ i j ≠ 0 → Frac Y i j) : Strict Y (fun i j => Y i j + Δ i j * lp) := by
  obtain ⟨i, j, h1, h2⟩ := h.p1
  refine ⟨i, j, hΔ i j h1, fun hf => ?_⟩
  unfold Frac at hf
  simp only at hf
  unfold cnd at h2
  split_ifs at h2 with hd
  · have : Δ i j * lp = 1 - Y i j := by rw [h2]; field_simp
    rw [this] at hf; linarith [hf.2]
  · have : Δ i j * lp = - Y i j := by rw [h2]; field_simp
    rw [this] at hf; linarith [hf.1]

lemma nice_move {Y Δ : Mat n m} (hY : InP Y) (hΔ : ∀ i j, Δ i j ≠ 0 → Frac Y i j) (t : ℝ)
    (hc : ∀ i j, 0 ≤ Y i j + Δ i j * t ∧ Y i j + Δ i j * t ≤ 1)
    (hcol : ∀ j, ∑ i, (Y i j + Δ i j * t) ≤ 1) : Nice Y (fun i j => Y i j + Δ i j * t) := by
  refine ⟨⟨fun i j => (hc i j).1, hcol⟩, fun i j h => ?_, fun i j h => ?_⟩
  · by_cases h0 : Δ i j = 0
    · simpa [h0] using h
    · exact (hΔ i j h0).1
  · by_cases h0 : Δ i j = 0
    · simpa [Frac, h0] using h
    · exact hΔ i j h0

lemma col_move {Y Δ : Mat n m} (hY : InP Y) (t : ℝ) (j) (h : (∑ i, Δ i j) * t ≤ 0) :
    ∑ i, (Y i j + Δ i j * t) ≤ 1 := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith [hY.2 j]

def Gd (md : Bool) (L D : Mat n m) (i0 : Fin n) (j0 : Fin m) : Prop :=
  0 < L i0 j0 ∧ (D i0 j0 ≤ 0 ∨ (0 < D i0 j0 ∧ ((md = true ∧ Alone L i0 j0) ∨
    (¬ Alone L i0 j0 ∧ ((WW L D i0 j0).st = 1 ∨ ((WW L D i0 j0).st = 2 ∧ md = true))))))

def PhiOK (g : Oracle n m) (Y Y' : Mat n m) : Prop :=
  ∀ i b, IsNMS (g i) → 0 < b → (∀ j, g i {j} ≤ b) →
    Phi (g i) b (Y i) ≤ Phi (g i) b (Y' i) ∧ F (g i) (Y i) ≤ F (g i) (Y' i)

lemma row_eq (Y Δ : Mat n m) (t : ℝ) (i) : (fun j => Y i j + Δ i j * t) = Y i + t • Δ i := by
  funext j; simp [mul_comm]

lemma zr_row {δ : Fin m → ℝ} (h : Zr δ) (y : Fin m → ℝ) (t : ℝ) : y + t • δ = y := by
  funext j; simp [h j]

variable {g : Oracle n m} {Y L : Mat n m} {i0 : Fin n} {j0 : Fin m}

lemma balL_bal (hL : ∀ i j, 0 < L i j → Frac Y i j) {i} {δ : Fin m → ℝ} (h : BalL (L i) (DD g Y i) δ) :
    Bal (g i) (Y i) δ := by
  obtain ⟨r, s, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨r, s, h1, h2, h3, h4, (mem_frac _ _).2 (hL _ _ h5), (mem_frac _ _).2 (hL _ _ h6)⟩

lemma BalL.supp {l d δ : Fin m → ℝ} (h : BalL l d δ) {k} (hk : δ k ≠ 0) : 0 < l k := by
  obtain ⟨r, s, h1, h2, h3, h4, h5, h6⟩ := h
  by_cases h7 : k = r
  · rw [h7]; exact h5
  · by_cases h8 : k = s
    · rw [h8]; exact h6
    · exact absurd (h2 k h7 h8) hk

lemma single_upd (Y : Mat n m) (i0 j0) (t : ℝ) (i) :
    (fun j => Y i j + upd2 (fun _ _ => (0:ℝ)) i0 j0 1 i j * t) =
      if i = i0 then Function.update (Y i) j0 (Y i j0 + t) else Y i := by
  funext j
  split_ifs with h
  · subst h
    by_cases hj : j = j0
    · subst hj; simp [upd2]
    · simp [upd2, hj]
  · simp [upd2, h]

lemma single_strict (hY : InP Y) (hf : Frac Y i0 j0) (v : ℝ) (hv : v = 0 ∨ v = 1)
    (hcol : ∑ i, (Y i j0 + upd2 (fun _ _ => (0:ℝ)) i0 j0 1 i j0 * (v - Y i0 j0)) ≤ 1) :
    Nice Y (fun i j => Y i j + upd2 (fun _ _ => (0:ℝ)) i0 j0 1 i j * (v - Y i0 j0)) ∧
    Strict Y (fun i j => Y i j + upd2 (fun _ _ => (0:ℝ)) i0 j0 1 i j * (v - Y i0 j0)) := by
  have hΔ : ∀ i j, upd2 (fun _ _ => (0:ℝ)) i0 j0 1 i j ≠ 0 → i = i0 ∧ j = j0 := by
    intro i j h
    by_contra hc
    exact h (by simp only [upd2, if_neg hc])
  constructor
  · refine nice_move hY (fun i j h => by obtain ⟨rfl, rfl⟩ := hΔ i j h; exact hf) _ (fun i j => ?_) (fun j => ?_)
    · by_cases h : i = i0 ∧ j = j0
      · obtain ⟨rfl, rfl⟩ := h
        simp only [upd2, and_self, if_true, one_mul, add_sub_cancel]
        rcases hv with rfl | rfl <;> norm_num
      · simp only [upd2, if_neg h, zero_mul, add_zero]; exact ⟨hY.1 i j, InP.le_one hY i j⟩
    · by_cases h : j = j0
      · subst h; exact hcol
      · simp only [upd2, h, and_false, if_false, zero_mul, add_zero]; exact hY.2 j
  · refine ⟨i0, j0, hf, fun h => ?_⟩
    unfold Frac at h
    simp only [upd2, and_self, if_true, one_mul, add_sub_cancel] at h
    rcases hv with rfl | rfl
    · linarith [h.1]
    · linarith [h.2]

lemma plan_det [NeZero m] {md : Bool} (hY : InP Y) (hL : ∀ i j, 0 < L i j → Frac Y i j)
    (hLt : md = true → ∀ i j, Frac Y i j → 0 < L i j) {Δ : Mat n m} {fl t1 t2 q : ℝ}
    (P : Plan md Y L (DD g Y) i0 j0 Δ fl t1 t2 q) (hfl : fl ≤ 0) :
    ((fun i j => Y i j + Δ i j * t1) = Y ∧ ¬ Gd md L (DD g Y) i0 j0) ∨
    (Nice Y (fun i j => Y i j + Δ i j * t1) ∧ Strict Y (fun i j => Y i j + Δ i j * t1) ∧
      PhiOK g Y (fun i j => Y i j + Δ i j * t1) ∧ Gd md L (DD g Y) i0 j0) := by
  haveI : Nonempty (Fin m) := ⟨0⟩
  cases P with
  | noedge _ _ _ h => left; exact ⟨by simp, fun h' => h h'.1⟩
  | skip _ _ _ h hD ha hm =>
    left; refine ⟨by simp, fun h' => ?_⟩
    rcases h'.2 with h1 | ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩
    · linarith
    · rw [hm] at h1; exact absurd h1 (by simp)
    · exact h1 ha
  | fail _ _ _ h hD ha hw hw2 =>
    left; refine ⟨by simp, fun h' => ?_⟩
    rcases h'.2 with h1 | ⟨-, ⟨-, h1⟩ | ⟨-, h1 | ⟨h1, h2⟩⟩⟩
    · linarith
    · exact ha h1
    · exact hw h1
    · rw [hw2 h1] at h2; exact absurd h2 (by simp)
  | low _ _ h hD =>
    right
    have hf := hL _ _ h
    obtain ⟨h1, h2⟩ := single_strict hY hf 0 (Or.inl rfl) (by
      refine (Finset.sum_le_sum fun i _ => ?_).trans (hY.2 j0)
      by_cases hi : i = i0
      · subst hi; simp only [upd2, and_self, if_true]; linarith [hf.1]
      · simp [upd2, hi])
    refine ⟨h1, h2, fun i b hnms hb hs => ?_, ⟨h, Or.inl hD⟩⟩
    have e := single_upd Y i0 j0 (0 - Y i0 j0) i
    rw [show (fun i j => Y i j + upd2 (fun _ _ => (0:ℝ)) i0 j0 1 i j * (0 - Y i0 j0)) i =
      (fun j => Y i j + upd2 (fun _ _ => (0:ℝ)) i0 j0 1 i j * (0 - Y i0 j0)) from rfl, e]
    split_ifs with hi
    · subst hi
      rw [show Y i j0 + (0 - Y i j0) = 0 by ring]
      refine ⟨Phi_dn0 hnms hb hs (InP.cube hY i) ((mem_frac _ _).2 hf) hD, ?_⟩
      rw [dg_upd]
      have h3 : F (dgD (g i) j0) (Y i) ≤ 0 := by rw [← pd_eq]; exact hD
      nlinarith [hf.1]
    · exact ⟨le_rfl, le_rfl⟩
  | raise _ _ h hD ha hm =>
    right
    have hf := hL _ _ h
    have hz : ∀ i, i ≠ i0 → Y i j0 = 0 := by
      intro i hi
      by_contra h0
      have h1 : 0 < Y i j0 := lt_of_le_of_ne (hY.1 i j0) (Ne.symm h0)
      have h2 : ¬ Frac Y i j0 := fun hf' => pick_none ha i ⟨hLt hm _ _ hf', hi⟩
      have h3 : 1 ≤ Y i j0 := by by_contra h3; exact h2 ⟨h1, not_le.1 h3⟩
      have h4 : Y i j0 + Y i0 j0 ≤ ∑ k, Y k j0 := by
        rw [← Finset.sum_pair (f := fun k => Y k j0) hi]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hY.1 k j0)
      linarith [hY.2 j0, hf.1]
    obtain ⟨h1, h2⟩ := single_strict hY hf 1 (Or.inr rfl) (by
      rw [Finset.sum_eq_single i0]
      · simp [upd2]
      · intro i _ hi; simp [upd2, hi, hz i hi]
      · simp)
    refine ⟨h1, h2, fun i b hnms hb hs => ?_, ⟨h, Or.inr ⟨hD, Or.inl ⟨hm, ha⟩⟩⟩⟩
    have e := single_upd Y i0 j0 (1 - Y i0 j0) i
    rw [show (fun i j => Y i j + upd2 (fun _ _ => (0:ℝ)) i0 j0 1 i j * (1 - Y i0 j0)) i =
      (fun j => Y i j + upd2 (fun _ _ => (0:ℝ)) i0 j0 1 i j * (1 - Y i0 j0)) from rfl, e]
    split_ifs with hi
    · subst hi
      rw [show Y i j0 + (1 - Y i j0) = 1 by ring]
      refine ⟨Phi_up1 hnms hb hs (InP.cube hY i) ((mem_frac _ _).2 hf), ?_⟩
      rw [dg_upd]
      have h3 := pd_nonneg (g i) hnms.2.1 j0 (Y i) (InP.cube hY i)
      rw [pd_eq] at h3
      nlinarith [hf.2]
    · exact ⟨le_rfl, le_rfl⟩
  | path lp lm => norm_num at hfl
  | cyc _ _ lp lm h hD ha hw hc =>
    right
    have hW := (walk_WI (L := L) (D := DD g Y) h hD n).h1 hw
    change Out1 L (DD g Y) i0 j0 (WW L (DD g Y) i0 j0) at hW
    set W := WW L (DD g Y) i0 j0
    have hΔ : ∀ i j, W.Δ i j ≠ 0 → Frac Y i j := by
      intro i j h0
      rcases hW.row i with h1 | h1
      · exact absurd (h1 j) h0
      · exact hL _ _ (h1.supp h0)
    have hΔ' : ∀ i j, -W.Δ i j ≠ 0 → Frac Y i j := fun i j h0 => hΔ i j (fun h => h0 (by simp [h]))
    have M1 : MinL Y W.Δ lp := ⟨hc.p1, hc.p2⟩
    have M2 : MinL Y (fun i j => -W.Δ i j) lm := by
      refine ⟨?_, fun i j h => hc.m2 i j (fun h' => h (by simp [h']))⟩
      obtain ⟨i, j, a, b⟩ := hc.m1
      exact ⟨i, j, by simpa using a, b⟩
    have eq2 : (fun i j => Y i j + W.Δ i j * (0 - lm)) = fun i j => Y i j + (-W.Δ i j) * lm := by
      funext i j; ring
    obtain ⟨jj, c1, c2⟩ := hW.col
    have main : ∀ t : ℝ, (∀ i j, 0 ≤ Y i j + W.Δ i j * t ∧ Y i j + W.Δ i j * t ≤ 1) → W.s * t ≤ 0 →
        Nice Y (fun i j => Y i j + W.Δ i j * t) ∧ PhiOK g Y (fun i j => Y i j + W.Δ i j * t) := by
      intro t ht hst
      have N := nice_move hY hΔ t ht (fun j => col_move hY t j (by
        by_cases hj : j = jj
        · rw [hj, c2]; exact hst
        · rw [c1 j hj]; simp))
      refine ⟨N, fun i b hnms hb hs => ?_⟩
      have hcu := InP.cube N.inP i
      change InUnitCube (fun j => Y i j + W.Δ i j * t) at hcu
      change Phi (g i) b (Y i) ≤ Phi (g i) b (fun j => Y i j + W.Δ i j * t) ∧ F (g i) (Y i) ≤ F (g i) (fun j => Y i j + W.Δ i j * t)
      rw [row_eq] at hcu ⊢
      rcases hW.row i with h1 | h1
      · rw [zr_row h1]; exact ⟨le_rfl, le_rfl⟩
      · have hb' := balL_bal hL h1
        exact ⟨hb'.Phi_ge hnms hb hs (InP.cube hY i) t hcu, hb'.F_ge hnms (InP.cube hY i) t⟩
    split_ifs with hs
    · obtain ⟨N, Ph⟩ := main lp (M1.cube hY hΔ) (mul_nonpos_of_nonpos_of_nonneg hs (M1.pos hΔ).le)
      exact ⟨N, M1.strict hΔ, Ph, ⟨h, Or.inr ⟨hD, Or.inr ⟨ha, Or.inl hw⟩⟩⟩⟩
    · push Not at hs
      have hp := M2.pos hΔ'
      obtain ⟨N, Ph⟩ := main (0 - lm) (fun i j => by
        have := M2.cube hY hΔ' i j
        rwa [show Y i j + -W.Δ i j * lm = Y i j + W.Δ i j * (0 - lm) by ring] at this) (by nlinarith)
      refine ⟨N, ?_, Ph, ⟨h, Or.inr ⟨hD, Or.inr ⟨ha, Or.inl hw⟩⟩⟩⟩
      rw [eq2]; exact M2.strict hΔ'

lemma plan_rnd [NeZero m] {md : Bool} (hY : InP Y) (hL : ∀ i j, 0 < L i j → Frac Y i j)
    (hLt : md = true → ∀ i j, Frac Y i j → 0 < L i j) {Δ : Mat n m} {fl t1 t2 q : ℝ}
    (P : Plan md Y L (DD g Y) i0 j0 Δ fl t1 t2 q) (hfl : ¬ fl ≤ 0) :
    0 ≤ q ∧ q ≤ 1 ∧ md = true ∧ Gd md L (DD g Y) i0 j0 ∧
    (Nice Y (fun i j => Y i j + Δ i j * t1) ∧ Strict Y (fun i j => Y i j + Δ i j * t1)) ∧
    (Nice Y (fun i j => Y i j + Δ i j * t2) ∧ Strict Y (fun i j => Y i j + Δ i j * t2)) ∧
    ∀ i b, IsNMS (g i) → 0 < b → (∀ j, g i {j} ≤ b) →
      Phi (g i) b (Y i) ≤ q * Phi (g i) b (fun j => Y i j + Δ i j * t1) +
        (1-q) * Phi (g i) b (fun j => Y i j + Δ i j * t2) := by
  haveI : Nonempty (Fin m) := ⟨0⟩
  cases P with
  | noedge _ _ _ h => exact absurd le_rfl hfl
  | skip _ _ _ h hD ha hm => exact absurd le_rfl hfl
  | fail _ _ _ h hD ha hw hw2 => exact absurd le_rfl hfl
  | low _ _ h hD => exact absurd le_rfl hfl
  | raise _ _ h hD ha hm => exact absurd le_rfl hfl
  | cyc _ _ lp lm h hD ha hw hc => exact absurd le_rfl hfl
  | path _ lm h hD ha hw hm hc =>
    have hW := ((walk_WI (L := L) (D := DD g Y) h hD n).h2 hw).1
    change Out2 L (DD g Y) i0 j0 (WW L (DD g Y) i0 j0) at hW
    set W := WW L (DD g Y) i0 j0
    have hΔ : ∀ i j, W.Δ i j ≠ 0 → Frac Y i j := by
      intro i j h0
      rcases hW.row i with h1 | h1 | ⟨k, h1, h2, h3⟩
      · exact absurd (h1 j) h0
      · exact hL _ _ (h1.supp h0)
      · by_cases hk : j = k
        · rw [hk]; exact hL _ _ h1
        · exact absurd (h3 j hk) h0
    have hΔ' : ∀ i j, -W.Δ i j ≠ 0 → Frac Y i j := fun i j h0 => hΔ i j (fun h => h0 (by simp [h]))
    have M1 : MinL Y W.Δ t1 := ⟨hc.p1, hc.p2⟩
    have M2 : MinL Y (fun i j => -W.Δ i j) lm := by
      refine ⟨?_, fun i j h => hc.m2 i j (fun h' => h (by simp [h']))⟩
      obtain ⟨i, j, a, b⟩ := hc.m1
      exact ⟨i, j, by simpa using a, b⟩
    have eq2 : (fun i j => Y i j + W.Δ i j * (0 - lm)) = fun i j => Y i j + (-W.Δ i j) * lm := by
      funext i j; ring
    have hp := M1.pos hΔ
    have hm' := M2.pos hΔ'
    have hsum : 0 < t1 + lm := by linarith
    have cu2 : ∀ i j, 0 ≤ Y i j + W.Δ i j * (0 - lm) ∧ Y i j + W.Δ i j * (0 - lm) ≤ 1 := fun i j => by
        have := M2.cube hY hΔ' i j
        rwa [show Y i j + -W.Δ i j * lm = Y i j + W.Δ i j * (0 - lm) by ring] at this
    have hq0 : 0 ≤ lm / (t1 + lm) := by positivity
    have hq1 : lm / (t1 + lm) ≤ 1 := by rw [div_le_one hsum]; linarith
    have N1 := nice_move hY hΔ t1 (M1.cube hY hΔ) (fun j => col_move hY _ j (by rw [hW.col]; simp))
    have N2 := nice_move hY hΔ (0 - lm) cu2 (fun j => col_move hY _ j (by rw [hW.col]; simp))
    refine ⟨hq0, hq1, hm, ⟨h, Or.inr ⟨hD, Or.inr ⟨ha, Or.inr ⟨hw, hm⟩⟩⟩⟩, ⟨N1, M1.strict hΔ⟩, ⟨N2, by rw [eq2]; exact M2.strict hΔ'⟩, fun i b hnms hb hs => ?_⟩
    have hc1 := InP.cube N1.inP i
    have hc2 := InP.cube N2.inP i
    change InUnitCube (fun j => Y i j + W.Δ i j * t1) at hc1
    change InUnitCube (fun j => Y i j + W.Δ i j * (0 - lm)) at hc2
    rw [row_eq] at hc1 hc2 ⊢
    rw [row_eq]
    rcases hW.row i with h1 | h1 | ⟨k, h1, h2, h3⟩
    · rw [zr_row h1, zr_row h1]; linarith
    · have hb' := balL_bal hL h1
      have a1 := mul_le_mul_of_nonneg_left (hb'.Phi_ge hnms hb hs (InP.cube hY i) t1 hc1) hq0
      have a2 := mul_le_mul_of_nonneg_left (hb'.Phi_ge hnms hb hs (InP.cube hY i) (0 - lm) hc2) (by linarith : 0 ≤ 1 - lm / (t1 + lm))
      linarith
    · refine le_of_eq (Phi_one_mean ?_ h3 _ _ _ ?_)
      · ext x
        rw [mem_frac, Finset.mem_singleton]
        exact ⟨fun hx => h2 x (hLt hm _ _ hx), fun hx => by rw [hx]; exact hL _ _ h1⟩
      · field_simp; ring

end FR
end -- FJ

section -- FK
open MeasureTheory NonmonotoneSubmod.Shared ForestRoundingNSW.Rounding SmaleNinth

namespace FR
variable {n m : ℕ}

/-! ### tape independence, untouched loop variables -/

def keep1 : Cmd → Prop
  | .op (.movA d _) => d ≠ 1
  | .op (.movJ d _) => d ≠ 1
  | .op _ => True
  | .seq a b => keep1 a ∧ keep1 b
  | .ite _ t e => keep1 t ∧ keep1 e
  | .forA k b => k ≠ 1 ∧ keep1 b
  | .forJ k b => k ≠ 1 ∧ keep1 b

variable [NeZero n] [NeZero m] {g : Oracle n m}

lemma foldl_pres {α γ : Type*} (R : γ → Prop) (h : γ → α → γ) (hs : ∀ s i, R s → R (h s i)) :
    ∀ (l : List α) s, R s → R (l.foldl h s)
  | [], _, H => H
  | a :: l, s, H => foldl_pres R h hs l _ (hs s a H)

lemma exec_keep1 : ∀ c, keep1 c → ∀ s : St n m, (exec g c s).a 1 = s.a 1 ∧ (exec g c s).j 1 = s.j 1
  | .op o, h, s => by
    cases o <;> simp only [keep1] at h <;> simp [exec, Op.exec, Ne.symm] <;>
      rw [Function.update_of_ne (Ne.symm h)]
  | .seq a b, h, s => by
    have h1 := exec_keep1 a h.1 s
    have h2 := exec_keep1 b h.2 (exec g a s)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  | .ite c t e, h, s => by
    simp only [exec]
    split_ifs
    · exact exec_keep1 t h.1 s
    · exact exec_keep1 e h.2 s
  | .forA k b, h, s => by
    simp only [exec]
    have := foldl_pres (fun s' : St n m => s'.a 1 = s.a 1 ∧ s'.j 1 = s.j 1)
      (fun s i => exec g b { s with a := Function.update s.a k i }) (by
        rintro s' i ⟨h1, h2⟩
        have := exec_keep1 b h.2 { s' with a := Function.update s'.a k i }
        exact ⟨this.1.trans (by simp only; rw [Function.update_of_ne (Ne.symm h.1)]; exact h1), this.2.trans h2⟩)
      (List.finRange n) s ⟨rfl, rfl⟩
    exact ⟨by rw [Function.update_of_ne (Ne.symm h.1)]; exact this.1, this.2⟩
  | .forJ k b, h, s => by
    simp only [exec]
    have := foldl_pres (fun s' : St n m => s'.a 1 = s.a 1 ∧ s'.j 1 = s.j 1)
      (fun s i => exec g b { s with j := Function.update s.j k i }) (by
        rintro s' i ⟨h1, h2⟩
        have := exec_keep1 b h.2 { s' with j := Function.update s'.j k i }
        exact ⟨this.1.trans h1, this.2.trans (by simp only; rw [Function.update_of_ne (Ne.symm h.1)]; exact h2)⟩)
      (List.finRange m) s ⟨rfl, rfl⟩
    exact ⟨this.1, by rw [Function.update_of_ne (Ne.symm h.1)]; exact this.2⟩

lemma exec_withT : ∀ c, noU c → ∀ (s : St n m) (τ : Tape), exec g c (withT s τ) = withT (exec g c s) τ
  | .op o, h, s, τ => by
    cases o <;> first | rfl | exact absurd h (by simp [noU])
  | .seq a b, h, s, τ => by
    simp only [exec]
    rw [exec_withT a h.1, exec_withT b h.2]
  | .ite c t e, h, s, τ => by
    have hc : c.holds (withT s τ) ↔ c.holds s := by cases c <;> rfl
    simp only [exec]
    by_cases hh : c.holds s
    · rw [if_pos hh, if_pos (hc.2 hh)]; exact exec_withT t h.1 s τ
    · rw [if_neg hh, if_neg (fun h => hh (hc.1 h))]; exact exec_withT e h.2 s τ
  | .forA k b, h, s, τ => by
    simp only [exec]
    have := foldl_sim (fun s s' : St n m => s' = withT s τ)
      (fun s i => exec g b { s with a := Function.update s.a k i })
      (fun s i => exec g b { s with a := Function.update s.a k i }) (by
        rintro s s' i rfl
        exact exec_withT b h { s with a := Function.update s.a k i } τ) (List.finRange n) s _ rfl
    rw [this]; rfl
  | .forJ k b, h, s, τ => by
    simp only [exec]
    have := foldl_sim (fun s s' : St n m => s' = withT s τ)
      (fun s i => exec g b { s with j := Function.update s.j k i })
      (fun s i => exec g b { s with j := Function.update s.j k i }) (by
        rintro s s' i rfl
        exact exec_withT b h { s with j := Function.update s.j k i } τ) (List.finRange m) s _ rfl
    rw [this]; rfl

/-! ### one attempt -/

def planc (md : Bool) (fill : Cmd) : Cmd := fill ;; clearD ;; zeroT ;; corec md
def rdet : Cmd := .op (.const 47 0) ;; .op (.add 34 30 47)
def rndm (md : Bool) : Cmd := if md then rndc else rdet
def att (md : Bool) (fill : Cmd) : Cmd := planc md fill ;; rndm md ;; applyc

structure FillOK (g : Oracle n m) (md : Bool) (fill : Cmd) (LL : Mat n m → Mat n m) : Prop where
  nu : noU fill
  kp : keep1 fill
  ok : ∀ s : St n m, (exec g fill s).M 0 = s.M 0 ∧ (exec g fill s).M 1 = s.M 1 ∧
    (exec g fill s).M 2 = LL (s.M 0)
  l1 : ∀ Y i j, 0 < LL Y i j → Frac Y i j
  l2 : md = true → ∀ Y i j, Frac Y i j → 0 < LL Y i j

lemma planc_noU {md fill} (h : noU fill) : noU (planc md fill) := by
  refine ⟨h, ?_, ?_, ?_⟩
  · simp [clearD, noU]
  · simp [zeroT, noU]
  · cases md <;> simp [corec, walkc, lowc, findA, findJ, nop, noU, initW, wbody, prec, stepc, closec, fresh, fail,
      termc, goc, pathc, cycc, minc, minBody, minr]

lemma planc_keep1 {md fill} (h : keep1 fill) : keep1 (planc md fill) := by
  refine ⟨h, ?_, ?_, ?_⟩
  · simp [clearD, keep1]
  · simp [zeroT, keep1]
  · cases md <;> simp [corec, walkc, lowc, findA, findJ, nop, keep1, initW, wbody, prec, stepc, closec, fresh, fail,
      termc, goc, pathc, cycc, minc, minBody, minr]

lemma att_keep1 {md fill} (h : keep1 fill) : keep1 (att md fill) :=
  ⟨planc_keep1 h, by cases md <;> simp [rndm, rndc, rdet, keep1], by simp [applyc, keep1]⟩

lemma planc_ok {md fill} {LL : Mat n m → Mat n m} (H : FillOK g md fill LL) (s : St n m) :
    let p := exec g (planc md fill) s
    p.M 0 = s.M 0 ∧ p.M 1 = s.M 1 ∧
    Plan md (s.M 0) (LL (s.M 0)) (DD g (s.M 0)) (s.a 1) (s.j 1) (p.M 3) (p.r 33) (p.r 30) (p.r 31) (p.r 32) := by
  intro p
  obtain ⟨a1, a2, a3⟩ := H.ok s
  obtain ⟨a4, a5⟩ := exec_keep1 (g := g) fill H.kp s
  set s1 := exec g fill s with hs1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := clearD_ok (g := g) s1
  set s2 := exec g clearD s1 with hs2
  set s3 := exec g zeroT s2 with hs3
  have c1 : s3.M = s2.M := rfl
  have c2 : s3.a = s2.a := rfl
  have c3 : s3.j = s2.j := rfl
  have c4 : s3.r 33 = 0 := by simp [hs3, exec, Op.exec, zeroT]
  have c5 : s3.r 30 = 0 := by simp [hs3, exec, Op.exec, zeroT]
  obtain ⟨d1, d2⟩ := corec_ok (g := g) md s3 (by rw [c1, b4]) c4 c5
  rw [c1, c2, c3, b1, b3, b6, b7, a1, a3, a4, a5] at d2
  refine ⟨?_, ?_, d2⟩
  · exact d1.M0.trans (by rw [c1, b1, a1])
  · exact d1.M1.trans (by rw [c1, b2, a2])

def mvd (s : St n m) (k : ℕ) : St n m :=
  { s with r := Function.update (Function.update s.r 47 0) 34 (s.r k) }

def mvr (s : St n m) (k : ℕ) : St n m :=
  { s with r := Function.update (Function.update (Function.update (Function.update s.r 47 0) 34 (s.r k)) 35 0) 36 0 }

lemma rndc_det (p : St n m) (h : p.r 33 ≤ 0) (τ : Tape) :
    exec g rndc (withT p τ) = withT (mvd p 30) τ := by
  unfold rndc
  rw [ite_le_pos (by exact h)]
  simp [exec, Op.exec, withT, mvd]

lemma rndm_det (md : Bool) (p : St n m) (h : p.r 33 ≤ 0) (τ : Tape) :
    exec g (rndm md) (withT p τ) = withT (mvd p 30) τ := by
  cases md with
  | true => exact rndc_det p h τ
  | false => simp [rndm, rdet, exec, Op.exec, withT, mvd]

lemma rndc_rnd (p : St n m) (h : ¬ p.r 33 ≤ 0) (τ : Tape) :
    exec g rndc (withT p τ) = if ((τ 0 : unitInterval) : ℝ) ≤ p.r 32 then withT (mvr p 30) (tail τ)
      else withT (mvr p 31) (tail τ) := by
  unfold rndc
  rw [ite_le_neg (by exact h)]
  set s1 := exec g (.op (.unif 35) ;; .op (.sub 36 35 32)) (withT p τ) with hs1
  have e : s1.r 36 = (τ 0 : ℝ) - p.r 32 := by simp [hs1, exec, Op.exec, withT]
  have e1 : exec g (.op (.unif 35) ;; .op (.sub 36 35 32) ;; .ite (.le 36) (.op (.const 47 0) ;; .op (.add 34 30 47))
    (.op (.const 47 0) ;; .op (.add 34 31 47)) ;; .op (.const 35 0) ;; .op (.const 36 0)) (withT p τ) =
    exec g (.op (.const 35 0) ;; .op (.const 36 0)) (exec g (.ite (.le 36) (.op (.const 47 0) ;; .op (.add 34 30 47))
    (.op (.const 47 0) ;; .op (.add 34 31 47))) s1) := rfl
  rw [e1]
  by_cases hq : ((τ 0 : unitInterval) : ℝ) ≤ p.r 32
  · rw [if_pos hq, ite_le_pos (by rw [e]; linarith), hs1]
    simp only [exec, Op.exec, withT, mvr, St.mk.injEq]
    refine ⟨?_, trivial, trivial, trivial, rfl⟩
    funext k
    by_cases h1 : k = 36
    · subst h1; simp
    by_cases h2 : k = 35
    · subst h2; simp
    by_cases h3 : k = 34
    · subst h3; simp
    by_cases h4 : k = 47
    · subst h4; simp
    simp [h1, h2, h3, h4]
  · rw [if_neg hq, ite_le_neg (by rw [e]; linarith), hs1]
    simp only [exec, Op.exec, withT, mvr, St.mk.injEq]
    refine ⟨?_, trivial, trivial, trivial, rfl⟩
    funext k
    by_cases h1 : k = 36
    · subst h1; simp
    by_cases h2 : k = 35
    · subst h2; simp
    by_cases h3 : k = 34
    · subst h3; simp
    by_cases h4 : k = 47
    · subst h4; simp
    simp [h1, h2, h3, h4]

lemma applyc_noU : noU applyc := by simp [applyc, noU]

def mvM (s : St n m) (t : ℝ) (Δ : Mat n m) : Mat n m := fun i j => s.M 0 i j + Δ i j * t

/-- complete description of an attempt -/
lemma att_main {md fill} {LL : Mat n m → Mat n m} (H : FillOK g md fill LL) (s : St n m)
    (hY : InP (s.M 0)) :
    (∃ s' : St n m, s'.M 1 = s.M 1 ∧ (∀ τ, exec g (att md fill) (withT s τ) = withT s' τ) ∧
      ((s'.M 0 = s.M 0 ∧ ¬ Gd md (LL (s.M 0)) (DD g (s.M 0)) (s.a 1) (s.j 1)) ∨
       (Nice (s.M 0) (s'.M 0) ∧ Strict (s.M 0) (s'.M 0) ∧ PhiOK g (s.M 0) (s'.M 0) ∧
        Gd md (LL (s.M 0)) (DD g (s.M 0)) (s.a 1) (s.j 1)))) ∨
    (∃ (q : ℝ) (A B' : St n m), 0 ≤ q ∧ q ≤ 1 ∧ md = true ∧ A.M 1 = s.M 1 ∧ B'.M 1 = s.M 1 ∧
      Gd md (LL (s.M 0)) (DD g (s.M 0)) (s.a 1) (s.j 1) ∧
      (Nice (s.M 0) (A.M 0) ∧ Strict (s.M 0) (A.M 0)) ∧ (Nice (s.M 0) (B'.M 0) ∧ Strict (s.M 0) (B'.M 0)) ∧
      (∀ i b, IsNMS (g i) → 0 < b → (∀ j, g i {j} ≤ b) →
        Phi (g i) b (s.M 0 i) ≤ q * Phi (g i) b (A.M 0 i) + (1-q) * Phi (g i) b (B'.M 0 i)) ∧
      ∀ τ : Tape, exec g (att md fill) (withT s τ) =
        if ((τ 0 : unitInterval) : ℝ) ≤ q then withT A (tail τ) else withT B' (tail τ)) := by
  obtain ⟨p1, p2, P⟩ := planc_ok H s
  have e : ∀ τ, exec g (att md fill) (withT s τ) =
      exec g applyc (exec g (rndm md) (withT (exec g (planc md fill) s) τ)) := by
    intro τ
    rw [← exec_withT _ (planc_noU H.nu)]; rfl
  set p := exec g (planc md fill) s
  by_cases h : p.r 33 ≤ 0
  · left
    obtain ⟨c1, c2, c3⟩ := applyc_ok (g := g) (mvd p 30)
    have c1' : (exec g applyc (mvd p 30)).M 0 = fun i j => s.M 0 i j + p.M 3 i j * p.r 30 := by
      rw [c1]; simp [mvd, p1]
    refine ⟨exec g applyc (mvd p 30), ?_, fun τ => ?_, ?_⟩
    · rw [c2]; exact p2
    · rw [e, rndm_det md p h, exec_withT _ applyc_noU]
    · rw [c1']
      exact plan_det hY (H.l1 _) (fun h => H.l2 h _) P h
  · right
    obtain ⟨c1, c2, c3⟩ := applyc_ok (g := g) (mvr p 30)
    have c1' : (exec g applyc (mvr p 30)).M 0 = fun i j => s.M 0 i j + p.M 3 i j * p.r 30 := by
      rw [c1]; simp [mvr, p1]
    obtain ⟨d1, d2, d3⟩ := applyc_ok (g := g) (mvr p 31)
    have d1' : (exec g applyc (mvr p 31)).M 0 = fun i j => s.M 0 i j + p.M 3 i j * p.r 31 := by
      rw [d1]; simp [mvr, p1]
    obtain ⟨q0, q1, hmd, hG, hA, hB, hav⟩ := plan_rnd hY (H.l1 _) (fun h => H.l2 h _) P h
    refine ⟨p.r 32, exec g applyc (mvr p 30), exec g applyc (mvr p 31), q0, q1, hmd, ?_, ?_, hG, ?_, ?_, ?_, fun τ => ?_⟩
    · rw [c2]; exact p2
    · rw [d2]; exact p2
    · rw [c1']; exact hA
    · rw [d1']; exact hB
    · rw [c1', d1']; exact hav
    · rw [e, show rndm md = rndc by rw [hmd]; rfl, rndc_rnd p h]
      split_ifs
      · rw [exec_withT _ applyc_noU]
      · rw [exec_withT _ applyc_noU]

/-! ### sure statements -/

def Stable (g : Oracle n m) (md : Bool) (LL : Mat n m → Mat n m) (Y : Mat n m) : Prop :=
  ∀ i j, ¬ Gd md (LL Y) (DD g Y) i j

lemma Nice.refl {Y : Mat n m} (h : InP Y) : Nice Y Y := ⟨h, fun _ _ h => h, fun _ _ h => h⟩
lemma Nice.trans {Y Y' Y'' : Mat n m} (h : Nice Y Y') (h' : Nice Y' Y'') : Nice Y Y'' :=
  ⟨h'.inP, fun i j hh => h.sup i j (h'.sup i j hh), fun i j hh => h.sub i j (h'.sub i j hh)⟩
lemma Strict.trans_nice {Y Y' Y'' : Mat n m} (h : Strict Y Y') (h' : Nice Y' Y'') : Strict Y Y'' := by
  obtain ⟨i, j, h1, h2⟩ := h
  exact ⟨i, j, h1, fun hh => h2 (h'.sub i j hh)⟩
lemma Strict.nice_trans {Y Y' Y'' : Mat n m} (h : Nice Y Y') (h' : Strict Y' Y'') : Strict Y Y'' := by
  obtain ⟨i, j, h1, h2⟩ := h'
  exact ⟨i, j, h.sub i j h1, h2⟩

lemma att_sure {md fill} {LL : Mat n m → Mat n m} (H : FillOK g md fill LL) (s : St n m)
    (hY : InP (s.M 0)) :
    let s' := exec g (att md fill) s
    s'.M 1 = s.M 1 ∧ Nice (s.M 0) (s'.M 0) ∧
      ((s'.M 0 = s.M 0 ∧ ¬ Gd md (LL (s.M 0)) (DD g (s.M 0)) (s.a 1) (s.j 1)) ∨
       (Strict (s.M 0) (s'.M 0) ∧ Gd md (LL (s.M 0)) (DD g (s.M 0)) (s.a 1) (s.j 1))) := by
  intro s'
  have hs : s' = exec g (att md fill) (withT s s.tape) := rfl
  rcases att_main H s hY with ⟨s1, h1, h2, h3⟩ | ⟨q, A, B', -, -, -, hA1, hB1, hG, hA, hB, -, h2⟩
  · rw [hs, h2]
    refine ⟨h1, ?_, ?_⟩
    · rcases h3 with h3 | h3
      · change Nice (s.M 0) (s1.M 0); rw [h3.1]; exact Nice.refl hY
      · exact h3.1
    · rcases h3 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨h3.2.1, h3.2.2.2⟩
  · rw [hs, h2]
    split_ifs
    · exact ⟨hA1, hA.1, Or.inr ⟨hA.2, hG⟩⟩
    · exact ⟨hB1, hB.1, Or.inr ⟨hB.2, hG⟩⟩

def round (md : Bool) (fill : Cmd) : Cmd := .forA 1 (.forJ 1 (att md fill))
def mainc (md : Bool) (fill : Cmd) : Cmd := .forA 0 (.forJ 0 (round md fill))

lemma round_sure {md fill} {LL : Mat n m → Mat n m} (H : FillOK g md fill LL) (s : St n m)
    (hY : InP (s.M 0)) :
    let s' := exec g (round md fill) s
    s'.M 1 = s.M 1 ∧ Nice (s.M 0) (s'.M 0) ∧
      ((s'.M 0 = s.M 0 ∧ Stable g md LL (s.M 0)) ∨
       (Strict (s.M 0) (s'.M 0) ∧ ¬ Stable g md LL (s.M 0))) := by
  intro s'
  let Bs : St n m → Prop := fun s' => s'.M 1 = s.M 1 ∧ Nice (s.M 0) (s'.M 0) ∧
    (s'.M 0 = s.M 0 ∨ (Strict (s.M 0) (s'.M 0) ∧ ¬ Stable g md LL (s.M 0)))
  let Q : Fin n → Fin m → St n m → Prop := fun i j s' => Strict (s.M 0) (s'.M 0) ∨ ¬ Gd md (LL (s.M 0)) (DD g (s.M 0)) i j
  have body : ∀ s0 : St n m, Bs s0 → Bs (exec g (att md fill) s0) ∧ Q (s0.a 1) (s0.j 1) (exec g (att md fill) s0) ∧
      ∀ i j, Q i j s0 → Q i j (exec g (att md fill) s0) := by
    rintro s0 ⟨h1, h2, h3⟩
    obtain ⟨a1, a2, a3⟩ := att_sure H s0 h2.inP
    have hst : ∀ i j, Q i j s0 → Q i j (exec g (att md fill) s0) := by
      intro i j hq
      rcases hq with hq | hq
      · exact Or.inl (hq.trans_nice a2)
      · exact Or.inr hq
    rcases h3 with h3 | h3
    · rw [h3] at a2 a3
      rcases a3 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact ⟨⟨a1.trans h1, a2, Or.inl b1⟩, Or.inr b2, hst⟩
      · exact ⟨⟨a1.trans h1, a2, Or.inr ⟨b1, fun hs => hs _ _ b2⟩⟩, Or.inl b1, hst⟩
    · have := h3.1.trans_nice a2
      exact ⟨⟨a1.trans h1, h2.trans a2, Or.inr ⟨this, h3.2⟩⟩, Or.inl this, hst⟩
  have key := forA_each (g := g) Bs (fun i s => ∀ j, Q i j s) 1 (.forJ 1 (att md fill)) (by
    intro s0 i h0
    have inner := forJ_each (g := g) (fun s' => Bs s' ∧ s'.a 1 = i ∧ ∀ i' j', Q i' j' s0 → Q i' j' s')
      (fun j s' => Q i j s') 1 (att md fill) (by
        rintro s1 j ⟨h1, h2, h3⟩
        obtain ⟨b1, b2, b3⟩ := body { s1 with j := Function.update s1.j 1 j } h1
        have b4 := (exec_keep1 (g := g) (att md fill) (att_keep1 H.kp) { s1 with j := Function.update s1.j 1 j }).1
        refine ⟨⟨b1, b4.trans h2, fun i' j' hq => b3 _ _ (h3 i' j' hq)⟩, ?_, fun j' hq => b3 _ _ hq⟩
        have : Q (s1.a 1) (Function.update s1.j 1 j 1) (exec g (att md fill) { s1 with j := Function.update s1.j 1 j }) := b2
        rw [h2, Function.update_self] at this
        exact this)
      (fun s h => h) (fun s i h => h) (s := { s0 with a := Function.update s0.a 1 i })
      ⟨h0, by simp, fun _ _ h => h⟩
    exact ⟨inner.1.1, inner.2, fun i' hq j' => inner.1.2.2 i' j' (hq j')⟩)
    (fun s h => h) (fun s i h => h) (s := s) ⟨rfl, Nice.refl hY, Or.inl rfl⟩
  obtain ⟨⟨k1, k2, k3⟩, k4⟩ := key
  refine ⟨k1, k2, ?_⟩
  rcases k3 with k3 | k3
  · by_cases hs : Strict (s.M 0) (s.M 0)
    · obtain ⟨i, j, h1, h2⟩ := hs; exact absurd h1 h2
    · left
      refine ⟨k3, fun i j => ?_⟩
      rcases k4 i j with h | h
      · change Strict (s.M 0) ((exec g (round md fill) s).M 0) at h
        rw [show (exec g (round md fill) s).M 0 = s.M 0 from k3] at h
        exact absurd h hs
      · exact h
  · exact Or.inr k3

open Classical in
noncomputable def frc (Y : Mat n m) : Finset (Fin n × Fin m) := Finset.univ.filter fun p => Frac Y p.1 p.2

lemma Strict.card {Y Y' : Mat n m} (h : Nice Y Y') (h' : Strict Y Y') : (frc Y').card < (frc Y).card := by
  classical
  apply Finset.card_lt_card
  obtain ⟨i, j, h1, h2⟩ := h'
  refine ⟨fun p hp => ?_, fun hh => h2 ?_⟩
  · simp only [frc, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact h.sub _ _ hp
  · have := hh (show (i, j) ∈ frc Y by simp only [frc, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1)
    simpa [frc] using this

open Classical in
noncomputable def meas (g : Oracle n m) (md : Bool) (LL : Mat n m → Mat n m) (Y : Mat n m) : ℕ :=
  if Stable g md LL Y then 0 else (frc Y).card

lemma round_meas {md fill} {LL : Mat n m → Mat n m} (H : FillOK g md fill LL) (s : St n m)
    (hY : InP (s.M 0)) :
    meas g md LL ((exec g (round md fill) s).M 0) ≤ meas g md LL (s.M 0) - 1 := by
  obtain ⟨-, h1, h2⟩ := round_sure H s hY
  rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2]; unfold meas; simp [h3]
  · have := h2.card h1
    unfold meas
    rw [if_neg h3]
    split_ifs <;> omega

lemma foldl_meas {α : Type*} (B : St n m → Prop) (μ : St n m → ℕ) (h : St n m → α → St n m) (c : ℕ)
    (hs : ∀ s i, B s → B (h s i) ∧ μ (h s i) ≤ μ s - c) :
    ∀ (l : List α) s, B s → B (l.foldl h s) ∧ μ (l.foldl h s) ≤ μ s - l.length * c
  | [], s, H => ⟨H, by simp⟩
  | a :: l, s, H => by
    obtain ⟨h1, h2⟩ := hs s a H
    obtain ⟨h3, h4⟩ := foldl_meas B μ h c hs l _ h1
    refine ⟨h3, h4.trans ?_⟩
    simp only [List.length_cons, add_mul, one_mul]
    omega

lemma main_sure {md fill} {LL : Mat n m → Mat n m} (H : FillOK g md fill LL) (s : St n m)
    (hY : InP (s.M 0)) :
    let s' := exec g (mainc md fill) s
    s'.M 1 = s.M 1 ∧ Nice (s.M 0) (s'.M 0) ∧ Stable g md LL (s'.M 0) := by
  intro s'
  let Bs : St n m → Prop := fun s' => s'.M 1 = s.M 1 ∧ Nice (s.M 0) (s'.M 0)
  let μ : St n m → ℕ := fun s' => meas g md LL (s'.M 0)
  have inner : ∀ s0, Bs s0 → Bs (exec g (.forJ 0 (round md fill)) s0) ∧ μ (exec g (.forJ 0 (round md fill)) s0) ≤ μ s0 - m := by
    intro s0 h0
    have := foldl_meas Bs μ (fun s i => exec g (round md fill) { s with j := Function.update s.j 0 i }) 1 (by
      rintro s1 i ⟨h1, h2⟩
      obtain ⟨a1, a2, -⟩ := round_sure H { s1 with j := Function.update s1.j 0 i } h2.inP
      exact ⟨⟨a1.trans h1, h2.trans a2⟩, round_meas H { s1 with j := Function.update s1.j 0 i } h2.inP⟩)
      (List.finRange m) s0 h0
    rw [List.length_finRange, mul_one] at this
    exact this
  have outer := foldl_meas Bs μ (fun s i => exec g (.forJ 0 (round md fill)) { s with a := Function.update s.a 0 i }) m
    (fun s1 i h => inner { s1 with a := Function.update s1.a 0 i } h) (List.finRange n) s ⟨rfl, Nice.refl hY⟩
  rw [List.length_finRange] at outer
  obtain ⟨⟨h1, h2⟩, h3⟩ := outer
  refine ⟨h1, h2, ?_⟩
  have h4 : μ s ≤ n * m := by
    have h5 : (frc (s.M 0)).card ≤ n * m := by
      refine (Finset.card_le_univ _).trans ?_
      simp
    simp only [μ, meas]; split_ifs <;> omega
  have h5 : meas g md LL (s'.M 0) = 0 := by
    have : μ s' ≤ μ s - n * m := h3
    have h6 : μ s' = meas g md LL (s'.M 0) := rfl
    omega
  unfold meas at h5
  split_ifs at h5 with h6
  · exact h6
  · intro i j hG
    have h7 := H.l1 _ _ _ hG.1
    rw [Finset.card_eq_zero] at h5
    have : (i, j) ∈ frc (s'.M 0) := by simp only [frc, Finset.mem_filter, Finset.mem_univ, true_and]; exact h7
    rw [h5] at this; simp at this

/-! ### fairness of the main loop -/

lemma att_stp {md fill} {LL : Mat n m → Mat n m} (H : FillOK g md fill LL) (φ : Mat n m → ℝ)
    (h1 : ∀ Y Y', PhiOK g Y Y' → φ Y ≤ φ Y')
    (h2 : ∀ (Y A B' : Mat n m) (q : ℝ), (∀ i b, IsNMS (g i) → 0 < b → (∀ j, g i {j} ≤ b) →
        Phi (g i) b (Y i) ≤ q * Phi (g i) b (A i) + (1-q) * Phi (g i) b (B' i)) → φ Y ≤ q * φ A + (1-q) * φ B') :
    Stp InP φ (exec g (att md fill)) := by
  intro s hY
  rcases att_main H s hY with ⟨s1, -, h3, h4⟩ | ⟨q, A, B', q0, q1, -, -, -, -, hA, hB, h3, h4⟩
  · left
    refine ⟨s1, ?_, ?_, h3⟩
    · rcases h4 with h4 | h4
      · rw [h4.1]; exact hY
      · exact h4.1.inP
    · rcases h4 with h4 | h4
      · rw [h4.1]
      · exact h1 _ _ h4.2.2.1
  · right
    exact ⟨q, A, B', q0, q1, hA.1.inP, hB.1.inP, h2 _ _ _ _ h3, h4⟩

lemma forA_fair {I : Mat n m → Prop} {φ : Mat n m → ℝ} {b : Cmd} (k : ℕ)
    (hb : ∀ h, Fair I φ h → Fair I φ (fun s => h (exec g b s))) (h) (hh : Fair I φ h) :
    Fair I φ (fun s => h (exec g (.forA k b) s)) := by
  have h' : Fair I φ (fun s : St n m => h { s with a := Function.update s.a k 0 }) := by
    intro s hs; exact hh { s with a := Function.update s.a k 0 } hs
  have := foldl_fair (fun s i => exec g b { s with a := Function.update s.a k i }) (by
    intro i h hh s hs
    exact hb h hh { s with a := Function.update s.a k i } hs) (List.finRange n) _ h'
  exact this

lemma forJ_fair {I : Mat n m → Prop} {φ : Mat n m → ℝ} {b : Cmd} (k : ℕ)
    (hb : ∀ h, Fair I φ h → Fair I φ (fun s => h (exec g b s))) (h) (hh : Fair I φ h) :
    Fair I φ (fun s => h (exec g (.forJ k b) s)) := by
  have h' : Fair I φ (fun s : St n m => h { s with j := Function.update s.j k 0 }) := by
    intro s hs; exact hh { s with j := Function.update s.j k 0 } hs
  have := foldl_fair (fun s i => exec g b { s with j := Function.update s.j k i }) (by
    intro i h hh s hs
    exact hb h hh { s with j := Function.update s.j k i } hs) (List.finRange m) _ h'
  exact this

lemma main_fair {md fill} {φ : Mat n m → ℝ} (H : Stp InP φ (exec g (att md fill))) (h) (hh : Fair InP φ h) :
    Fair InP φ (fun s => h (exec g (mainc md fill) s)) := by
  refine forA_fair 0 ?_ h hh
  refine forJ_fair 0 ?_
  refine forA_fair 1 ?_
  refine forJ_fair 1 ?_
  exact fun h hh => H.fair hh

lemma forA_pres (R : Mat n m → Prop) {b : Cmd} (h : ∀ s : St n m, R (s.M 0) → R ((exec g b s).M 0)) (k : ℕ)
    (s : St n m) (hs : R (s.M 0)) : R ((exec g (.forA k b) s).M 0) := by
  simp only [exec]
  exact foldl_pres (fun s : St n m => R (s.M 0)) (fun s i => exec g b { s with a := Function.update s.a k i })
    (fun s i hs => h { s with a := Function.update s.a k i } hs) _ s hs

lemma forJ_pres (R : Mat n m → Prop) {b : Cmd} (h : ∀ s : St n m, R (s.M 0) → R ((exec g b s).M 0)) (k : ℕ)
    (s : St n m) (hs : R (s.M 0)) : R ((exec g (.forJ k b) s).M 0) := by
  simp only [exec]
  exact foldl_pres (fun s : St n m => R (s.M 0)) (fun s i => exec g b { s with j := Function.update s.j k i })
    (fun s i hs => h { s with j := Function.update s.j k i } hs) _ s hs

/-! ### output -/

def finc : Cmd := .forA 3 (.forJ 3 (.op (.ld 40 0 3 3) ;; .op (.ld 41 1 3 3) ;; .op (.add 40 40 41) ;; .op (.st 4 3 3 40)))
def finY : Cmd := .forA 3 (.forJ 3 (.op (.ld 40 0 3 3) ;; .op (.st 4 3 3 40)))

lemma finc_ok (s : St n m) : (exec g finc s).M 4 = fun i j => s.M 0 i j + s.M 1 i j := by
  have key := cells_each (g := g) (fun s' => s'.M 0 = s.M 0 ∧ s'.M 1 = s.M 1)
    (fun i j s' => s'.M 4 i j = s.M 0 i j + s.M 1 i j)
    (.op (.ld 40 0 3 3) ;; .op (.ld 41 1 3 3) ;; .op (.add 40 40 41) ;; .op (.st 4 3 3 40)) ?_ ?_ ?_ ?_ ?_ (s := s) ⟨rfl, rfl⟩
  · funext i j; exact key.2 i j
  · rintro s0 i j ⟨h1, h2⟩ rfl rfl
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [exec, Op.exec, h1]
    · simp [exec, Op.exec, h2]
    · simp [exec, Op.exec, upd2, h1, h2]
    · simp [exec, Op.exec]
    · intro i' j' h
      simp only [exec, Op.exec, Function.update_self, upd2]
      split_ifs with hc
      · simp [h1, h2, hc.1, hc.2]
      · exact h
  · intro s0 i h; exact h
  · intro s0 i h; exact h
  · intro s0 i i' j' h; exact h
  · intro s0 i i' j' h; exact h

lemma finY_ok (s : St n m) : (exec g finY s).M 4 = s.M 0 := by
  have key := cells_each (g := g) (fun s' => s'.M 0 = s.M 0)
    (fun i j s' => s'.M 4 i j = s.M 0 i j)
    (.op (.ld 40 0 3 3) ;; .op (.st 4 3 3 40)) ?_ ?_ ?_ ?_ ?_ (s := s) rfl
  · funext i j; exact key.2 i j
  · rintro s0 i j h1 rfl rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [exec, Op.exec, h1]
    · simp [exec, Op.exec, upd2, h1]
    · simp [exec, Op.exec]
    · intro i' j' h
      simp only [exec, Op.exec, Function.update_self, upd2]
      split_ifs with hc
      · simp [h1, hc.1, hc.2]
      · exact h
  · intro s0 i h; exact h
  · intro s0 i h; exact h
  · intro s0 i i' j' h; exact h
  · intro s0 i i' j' h; exact h

lemma fillL_FillOK (md : Bool) : FillOK g md fillL (fun Y i j => Y i j * (1 - Y i j)) := by
  refine ⟨by simp [fillL, noU], by simp [fillL, keep1], fun s => ?_, fun Y i j h => ?_, fun _ Y i j h => ?_⟩
  · obtain ⟨a, b, c, -⟩ := fillL_ok (g := g) s; exact ⟨a, b, c⟩
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h | h
    · exact ⟨h.1, by linarith [h.2]⟩
    · linarith [h.1, h.2]
  · exact mul_pos h.1 (by linarith [h.2])

/-- in random mode a stable matrix is integral -/
lemma stable_int {LL : Mat n m → Mat n m} {Y : Mat n m} (hl : ∀ i j, Frac Y i j → 0 < LL Y i j)
    (h : Stable g true LL Y) (i j) : ¬ Frac Y i j := by
  intro hf
  have hD : ∀ i j, 0 < LL Y i j → 0 < DD g Y i j := by
    intro i j hl'
    by_contra hc
    exact h i j ⟨hl', Or.inl (not_lt.1 hc)⟩
  have hA : ∀ i j, 0 < LL Y i j → ¬ Alone (LL Y) i j := fun i j hl' ha =>
    h i j ⟨hl', Or.inr ⟨hD i j hl', Or.inl ⟨rfl, ha⟩⟩⟩
  obtain ⟨i0, j0, h1, h2⟩ := walk_exists hD (fun i j hl' => by
    have := hA i j hl'
    unfold Alone at this
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 this
    have := pick_some hx
    exact ⟨x, this.2, this.1⟩) ⟨i, j, hl i j hf⟩
  refine h i0 j0 ⟨h1, Or.inr ⟨hD _ _ h1, Or.inr ⟨hA _ _ h1, ?_⟩⟩⟩
  rcases h2 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2.1, rfl⟩

end FR
end -- FK

section -- FN
open MeasureTheory NonmonotoneSubmod.Shared ForestRoundingNSW.Rounding SmaleNinth

namespace FR
variable {n m : ℕ}

/-! ### acyclicity from leaf stripping -/

def Core (K : Fin n → Fin m → Prop) : Prop :=
  ∀ i j, K i j → (∃ j', j' ≠ j ∧ K i j') ∧ ∃ i', i' ≠ i ∧ K i' j

lemma forest_of {Y : Mat n m}
    (h : ∀ K : Fin n → Fin m → Prop, (∀ i j, K i j → 0 < Y i j) → Core K → ∀ i j, ¬ K i j) :
    IsForest Y := by
  classical
  intro u c hc
  have adj : ∀ a b, (supportGraph Y).Adj a b →
      (∃ i j, a = Sum.inl i ∧ b = Sum.inr j ∧ 0 < Y i j) ∨ (∃ i j, a = Sum.inr j ∧ b = Sum.inl i ∧ 0 < Y i j) := by
    intro a b hab
    unfold supportGraph at hab
    rw [SimpleGraph.fromRel_adj] at hab
    rcases a with i | j <;> rcases b with i' | j'
    · simp at hab
    · left; exact ⟨i, j', rfl, rfl, by simpa using hab⟩
    · right; exact ⟨i', j, rfl, rfl, by simpa using hab⟩
    · simp at hab
  let K : Fin n → Fin m → Prop := fun i j => c.toSubgraph.Adj (Sum.inl i) (Sum.inr j)
  have hK : ∀ i j, K i j → 0 < Y i j := by
    intro i j hij
    rcases adj _ _ hij.adj_sub with ⟨i', j', h1, h2, h3⟩ | ⟨i', j', h1, h2, h3⟩
    · cases h1; cases h2; exact h3
    · cases h1
  have two : ∀ a b, c.toSubgraph.Adj a b → ∃ b', b' ≠ b ∧ c.toSubgraph.Adj a b' := by
    intro a b hab
    have ha : a ∈ c.support := by
      have := hab.fst_mem
      simpa using this
    have h2 := hc.ncard_neighborSet_toSubgraph_eq_two ha
    obtain ⟨x, y, hxy, hs⟩ := Set.ncard_eq_two.1 h2
    have hx : c.toSubgraph.Adj a x := by
      have : x ∈ c.toSubgraph.neighborSet a := by rw [hs]; simp
      exact this
    have hy : c.toSubgraph.Adj a y := by
      have : y ∈ c.toSubgraph.neighborSet a := by rw [hs]; simp
      exact this
    by_cases hxb : x = b
    · exact ⟨y, fun h => hxy (hxb.trans h.symm), hy⟩
    · exact ⟨x, hxb, hx⟩
  have hcore : Core K := by
    intro i j hij
    constructor
    · obtain ⟨b, hb, hab⟩ := two _ _ hij
      rcases adj _ _ hab.adj_sub with ⟨i', j', h1, h2, h3⟩ | ⟨i', j', h1, h2, h3⟩
      · subst h2; exact ⟨j', fun h => hb (by rw [h]), hab⟩
      · cases h1
    · obtain ⟨b, hb, hab⟩ := two _ _ hij.symm
      rcases adj _ _ hab.adj_sub with ⟨i', j', h1, h2, h3⟩ | ⟨i', j', h1, h2, h3⟩
      · cases h1
      · subst h2; exact ⟨i', fun h => hb (by rw [h]), hab.symm⟩
  obtain ⟨x, y, hxy⟩ : ∃ x y, c.toSubgraph.Adj x y := by
    have h2 := hc.ncard_neighborSet_toSubgraph_eq_two c.start_mem_support
    obtain ⟨x, y, hxy, hs⟩ := Set.ncard_eq_two.1 h2
    refine ⟨u, x, ?_⟩
    have : x ∈ c.toSubgraph.neighborSet u := by rw [hs]; simp
    exact this
  rcases adj _ _ hxy.adj_sub with ⟨i', j', h1, h2, h3⟩ | ⟨i', j', h1, h2, h3⟩
  · subst h1; subst h2; exact h K hK hcore i' j' hxy
  · subst h1; subst h2; exact h K hK hcore i' j' hxy.symm

/-! ### the peeling map -/

def Leaf (L : Mat n m) (i : Fin n) (j : Fin m) : Prop :=
  pick (fun x => 0 < L i x ∧ x ≠ j) = none ∨ pick (fun x => 0 < L x j ∧ x ≠ i) = none

open Classical in
noncomputable def pcell (L : Mat n m) (i : Fin n) (j : Fin m) : Mat n m :=
  if 0 < L i j ∧ Leaf L i j then upd2 L i j 0 else L

noncomputable def sweep (L : Mat n m) : Mat n m :=
  (List.finRange n).foldl (fun L i => (List.finRange m).foldl (fun L j => pcell L i j) L) L

noncomputable def sweeps (L : Mat n m) : Mat n m :=
  (List.finRange n).foldl (fun L _ => (List.finRange m).foldl (fun L _ => sweep L) L) L

noncomputable def LLp (Y : Mat n m) : Mat n m := sweeps (fun i j => Y i j * (1 - Y i j))

lemma foldl_pres' {α γ : Type*} (R : γ → Prop) (h : γ → α → γ) (hs : ∀ s i, R s → R (h s i)) :
    ∀ (l : List α) s, R s → R (l.foldl h s)
  | [], _, H => H
  | a :: l, s, H => foldl_pres' R h hs l _ (hs s a H)

lemma sweep_pres (R : Mat n m → Prop) (h : ∀ L i j, R L → R (pcell L i j)) {L} (hL : R L) : R (sweep L) :=
  foldl_pres' R _ (fun L i hL => foldl_pres' R _ (fun L j hL => h L i j hL) _ L hL) _ L hL

lemma sweeps_pres (R : Mat n m → Prop) (h : ∀ L i j, R L → R (pcell L i j)) {L} (hL : R L) : R (sweeps L) :=
  foldl_pres' R _ (fun L _ hL => foldl_pres' R _ (fun L _ hL => sweep_pres R h hL) _ L hL) _ L hL

lemma LLp_sub (Y : Mat n m) (i j) (h : 0 < LLp Y i j) : Frac Y i j := by
  have := sweeps_pres (fun L => ∀ i j, 0 < L i j → Frac Y i j) (fun L a b hL i j h => by
    unfold pcell at h
    split_ifs at h with hc
    · unfold upd2 at h
      split_ifs at h with h1
      · exact absurd h (lt_irrefl _)
      · exact hL i j h
    · exact hL i j h) (L := fun i j => Y i j * (1 - Y i j)) (fun i j h => by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h | h
      · exact ⟨h.1, by linarith [h.2]⟩
      · linarith [h.1, h.2])
  exact this i j h

lemma LLp_core {Y : Mat n m} {K : Fin n → Fin m → Prop} (hK : ∀ i j, K i j → Frac Y i j) (hc : Core K) :
    ∀ i j, K i j → 0 < LLp Y i j := by
  refine sweeps_pres (fun L => ∀ i j, K i j → 0 < L i j) (fun L a b hL i j h => ?_)
    (fun i j h => mul_pos (hK i j h).1 (by linarith [(hK i j h).2]))
  unfold pcell
  split_ifs with hcc
  · unfold upd2
    split_ifs with h1
    · exfalso
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨⟨j', h2, h3⟩, ⟨i', h4, h5⟩⟩ := hc _ _ h
      rcases hcc.2 with h6 | h6
      · exact pick_none h6 j' ⟨hL _ _ h3, h2⟩
      · exact pick_none h6 i' ⟨hL _ _ h5, h4⟩
    · exact hL i j h
  · exact hL i j h

def Peeled (L : Mat n m) : Prop := ∀ i j, ¬ (0 < L i j ∧ Leaf L i j)

open Classical in
noncomputable def psc (L : Mat n m) : ℕ := (Finset.univ.filter fun p : Fin n × Fin m => 0 < L p.1 p.2).card

lemma pcell_card {L : Mat n m} {i j} (h : 0 < L i j) : psc (upd2 L i j 0) < psc L := by
  classical
  unfold psc
  apply Finset.card_lt_card
  refine ⟨fun p hp => ?_, fun hh => ?_⟩
  · have h1 := (Finset.mem_filter.1 hp).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    unfold upd2 at h1
    split_ifs at h1 with h2
    · exact absurd h1 (lt_irrefl _)
    · exact h1
  · have h1 := (Finset.mem_filter.1 (hh (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), h⟩))).2
    simp [upd2] at h1

lemma pcell_card_le (L : Mat n m) (i j) : psc (pcell L i j) ≤ psc L := by
  unfold pcell
  split_ifs with h
  · exact (pcell_card h.1).le
  · exact le_rfl

lemma sweep_spec (L : Mat n m) : (sweep L = L ∧ Peeled L) ∨ psc (sweep L) < psc L := by
  let Bs : Mat n m → Prop := fun L' => L' = L ∨ psc L' < psc L
  let Q : Fin n → Fin m → Mat n m → Prop := fun i j L' => psc L' < psc L ∨ ¬ (0 < L i j ∧ Leaf L i j)
  have body : ∀ L' i j, Bs L' → Bs (pcell L' i j) ∧ Q i j (pcell L' i j) ∧ ∀ i' j', Q i' j' L' → Q i' j' (pcell L' i j) := by
    intro L' i j hB
    have hst : ∀ i' j', Q i' j' L' → Q i' j' (pcell L' i j) := by
      intro i' j' h
      rcases h with h | h
      · exact Or.inl ((pcell_card_le _ _ _).trans_lt h)
      · exact Or.inr h
    rcases hB with h | h
    · subst h
      by_cases hc : 0 < L' i j ∧ Leaf L' i j
      · have : psc (pcell L' i j) < psc L' := by
          unfold pcell; rw [if_pos hc]; exact pcell_card hc.1
        exact ⟨Or.inr this, Or.inl this, hst⟩
      · refine ⟨Or.inl ?_, Or.inr hc, hst⟩
        unfold pcell; rw [if_neg hc]
    · have := (pcell_card_le L' i j).trans_lt h
      exact ⟨Or.inr this, Or.inl this, hst⟩
  have key := foldl_each Bs (fun i L' => ∀ j, Q i j L') (fun L i => (List.finRange m).foldl (fun L j => pcell L i j) L) (by
    intro L0 i h0
    have inner := foldl_each (fun L' => Bs L' ∧ ∀ i' j', Q i' j' L0 → Q i' j' L') (fun j L' => Q i j L')
      (fun L j => pcell L i j) (by
        rintro L1 j ⟨h1, h2⟩
        obtain ⟨b1, b2, b3⟩ := body L1 i j h1
        exact ⟨⟨b1, fun i' j' h => b3 _ _ (h2 _ _ h)⟩, b2, fun j' h => b3 _ _ h⟩) (List.finRange m) L0
      ⟨h0, fun _ _ h => h⟩
    exact ⟨inner.1.1, fun j => inner.2 j (Or.inl (List.mem_finRange j)), fun i' h j => inner.1.2 _ _ (h j)⟩)
    (List.finRange n) L (Or.inl rfl)
  obtain ⟨k1, k2⟩ := key
  rcases k1 with h | h
  · left
    refine ⟨h, fun i j => ?_⟩
    rcases k2 i (Or.inl (List.mem_finRange i)) j with h' | h'
    · rw [h] at h'; exact absurd h' (lt_irrefl _)
    · exact h'
  · exact Or.inr h

open Classical in
noncomputable def pms (L : Mat n m) : ℕ := if Peeled L then 0 else psc L

lemma sweep_meas (L : Mat n m) : pms (sweep L) ≤ pms L - 1 := by
  rcases sweep_spec L with ⟨h1, h2⟩ | h
  · rw [h1]; unfold pms; simp [h2]
  · by_cases hp : Peeled L
    · -- a peeled matrix is fixed
      exfalso
      have : sweep L = L := sweep_pres (fun L' => L' = L) (fun L' i j h => by
        rw [h]; unfold pcell; rw [if_neg (hp i j)]) rfl
      rw [this] at h; exact lt_irrefl _ h
    · unfold pms
      rw [if_neg hp]
      split_ifs <;> omega

lemma foldl_meas' {α γ : Type*} (μ : γ → ℕ) (h : γ → α → γ) (c : ℕ)
    (hs : ∀ s i, μ (h s i) ≤ μ s - c) :
    ∀ (l : List α) s, μ (l.foldl h s) ≤ μ s - l.length * c
  | [], s => by simp
  | a :: l, s => by
    have h1 := hs s a
    have h2 := foldl_meas' μ h c hs l (h s a)
    refine h2.trans ?_
    simp only [List.length_cons, add_mul, one_mul]
    omega

lemma LLp_peeled (Y : Mat n m) : Peeled (LLp Y) := by
  have h1 : ∀ L : Mat n m, pms ((List.finRange m).foldl (fun L _ => sweep L) L) ≤ pms L - m := by
    intro L
    have := foldl_meas' pms (fun (L : Mat n m) (_ : Fin m) => sweep L) 1 (fun L _ => sweep_meas L) (List.finRange m) L
    rwa [List.length_finRange, mul_one] at this
  have h2 := foldl_meas' pms (fun (L : Mat n m) (_ : Fin n) => (List.finRange m).foldl (fun L _ => sweep L) L) m
    (fun L _ => h1 L) (List.finRange n) (fun i j => Y i j * (1 - Y i j))
  rw [List.length_finRange] at h2
  change pms (LLp Y) ≤ _ at h2
  have h3 : ∀ L : Mat n m, pms L ≤ n * m := by
    intro L
    have : psc L ≤ n * m := by
      refine (Finset.card_le_univ _).trans ?_
      simp
    unfold pms; split_ifs <;> omega
  have h4 : pms (LLp Y) = 0 := by have := h3 (fun i j => Y i j * (1 - Y i j)); omega
  unfold pms at h4
  split_ifs at h4 with h5
  · exact h5
  · intro i j ⟨h6, _⟩
    unfold psc at h4
    rw [Finset.card_eq_zero] at h4
    have : (i, j) ∈ (Finset.univ.filter fun p : Fin n × Fin m => 0 < LLp Y p.1 p.2) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h6
    rw [h4] at this; simp at this

/-! ### the peeling program -/

def z0 : Cmd := .op (.const 24 0) ;; .op (.st 2 7 7 24)
def peelc : Cmd := .op (.ld 20 2 7 7) ;; .ite (.le 20) nop
  (findJ 7 7 4 15 ;; .ite (.le 15) z0 (findA 7 7 4 25 ;; .ite (.le 25) z0 nop))
def fillP : Cmd := fillL ;; .forA 6 (.forJ 6 (.forA 7 (.forJ 7 peelc)))

variable [NeZero n] [NeZero m] {g : Oracle n m}

structure Kl (s s' : St n m) : Prop where
  M0 : s'.M 0 = s.M 0
  M1 : s'.M 1 = s.M 1
  a7 : s'.a 7 = s.a 7
  j7 : s'.j 7 = s.j 7

lemma peelc_ok (s : St n m) :
    Kl s (exec g peelc s) ∧ (exec g peelc s).M 2 = pcell (s.M 2) (s.a 7) (s.j 7) := by
  set s1 := exec g (.op (.ld 20 2 7 7)) s with hs1
  have e0 : exec g peelc s = exec g (.ite (.le 20) nop
      (findJ 7 7 4 15 ;; .ite (.le 15) z0 (findA 7 7 4 25 ;; .ite (.le 25) z0 nop))) s1 := rfl
  have r20 : s1.r 20 = s.M 2 (s.a 7) (s.j 7) := by simp [hs1, exec, Op.exec]
  have p1 : s1.M = s.M := rfl
  have p2 : s1.a = s.a := rfl
  have p3 : s1.j = s.j := rfl
  rw [e0]
  by_cases h : s.M 2 (s.a 7) (s.j 7) ≤ 0
  · rw [exec_ite_pos (by change s1.r 20 ≤ 0; rw [r20]; exact h)]
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    unfold pcell; rw [if_neg (fun hc => absurd hc.1 (not_lt.2 h))]; rfl
  rw [exec_ite_neg (by change ¬ s1.r 20 ≤ 0; rw [r20]; exact h), exec_seq]
  push Not at h
  obtain ⟨F, H⟩ := findJ_ok (g := g) s1 7 7 4 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [p1, p2, p3] at H
  set s2 := exec g (findJ 7 7 4 15) s1
  have q1 : s2.M = s.M := by rw [F.M, p1]
  have q2 : s2.a 7 = s.a 7 := by rw [F.a, p2]
  have q3 : s2.j 7 = s.j 7 := by rw [F.j _ (by norm_num) (by norm_num), p3]
  have z0ok : ∀ t : St n m, t.M = s.M → t.a 7 = s.a 7 → t.j 7 = s.j 7 → Leaf (s.M 2) (s.a 7) (s.j 7) →
      Kl s (exec g z0 t) ∧ (exec g z0 t).M 2 = pcell (s.M 2) (s.a 7) (s.j 7) := by
    intro t h1 h2 h3 h4
    refine ⟨⟨?_, ?_, h2, h3⟩, ?_⟩
    · simp [z0, exec, Op.exec, h1]
    · simp [z0, exec, Op.exec, h1]
    · unfold pcell; rw [if_pos ⟨h, h4⟩]
      simp [z0, exec, Op.exec, h1, h2, h3]
  clear_value s2 s1
  cases hp : pick (fun x => 0 < s.M 2 (s.a 7) x ∧ x ≠ s.j 7) with
  | none =>
    rw [hp] at H; simp only at H
    rw [exec_ite_pos (by change s2.r 15 ≤ 0; rw [H])]
    exact z0ok s2 q1 q2 q3 (Or.inl hp)
  | some y =>
    rw [hp] at H; simp only at H
    rw [exec_ite_neg (by change ¬ s2.r 15 ≤ 0; rw [H.1]; norm_num), exec_seq]
    obtain ⟨F', H'⟩ := findA_ok (g := g) s2 7 7 4 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [q1, q2, q3] at H'
    set s3 := exec g (findA 7 7 4 25) s2
    have t1 : s3.M = s.M := by rw [F'.M, q1]
    have t2 : s3.a 7 = s.a 7 := by rw [F'.a _ (by norm_num) (by norm_num), q2]
    have t3 : s3.j 7 = s.j 7 := by rw [F'.j, q3]
    clear_value s3
    cases hq : pick (fun x => 0 < s.M 2 x (s.j 7) ∧ x ≠ s.a 7) with
    | none =>
      rw [hq] at H'; simp only at H'
      rw [exec_ite_pos (by change s3.r 25 ≤ 0; rw [H'])]
      exact z0ok s3 t1 t2 t3 (Or.inr hq)
    | some x =>
      rw [hq] at H'; simp only at H'
      rw [exec_ite_neg (by change ¬ s3.r 25 ≤ 0; rw [H'.1]; norm_num)]
      refine ⟨⟨by rw [← t1]; rfl, by rw [← t1]; rfl, t2, t3⟩, ?_⟩
      unfold pcell
      rw [if_neg (by
        rintro ⟨-, h4 | h4⟩
        · rw [hp] at h4; cases h4
        · rw [hq] at h4; cases h4)]
      rw [← t1]; rfl

lemma fillP_FillOK : FillOK g false fillP (LLp (n := n) (m := m)) := by
  refine ⟨by simp [fillP, fillL, peelc, findA, findJ, nop, z0, noU],
    by simp [fillP, fillL, peelc, findA, findJ, nop, z0, keep1], fun s => ?_, LLp_sub, fun h => absurd h (by simp)⟩
  obtain ⟨a1, a2, a3, -⟩ := fillL_ok (g := g) s
  set s1 := exec g fillL s with hs1
  have e : exec g fillP s = exec g (.forA 6 (.forJ 6 (.forA 7 (.forJ 7 peelc)))) s1 := rfl
  rw [e]
  let R : Mat n m → St n m → Prop := fun L s' => s'.M 0 = s.M 0 ∧ s'.M 1 = s.M 1 ∧ s'.M 2 = L
  have hsw : ∀ L s0, R L s0 → R (sweep L) (exec g (.forA 7 (.forJ 7 peelc)) s0) := by
    intro L s0 h0
    refine forA_sim R _ 7 _ (fun L1 s1 i h1 => ?_) (fun _ _ h => h) h0
    have := forJ_sim (g := g) (fun L s' => R L s' ∧ s'.a 7 = i) (fun L j => pcell L i j) 7 peelc
      (fun L2 s2 j h2 => by
        obtain ⟨⟨h3, h4, h5⟩, h6⟩ := h2
        obtain ⟨k1, k2⟩ := peelc_ok (g := g) { s2 with j := Function.update s2.j 7 j }
        refine ⟨⟨k1.M0.trans h3, k1.M1.trans h4, k2.trans ?_⟩, k1.a7.trans h6⟩
        simp only [Function.update_self]
        rw [h5, h6]) (fun _ _ h => h) (b0 := L1) (s := { s1 with a := Function.update s1.a 7 i }) ⟨h1, by simp⟩
    exact this.1
  have hsw2 : R (LLp (s.M 0)) (exec g (.forA 6 (.forJ 6 (.forA 7 (.forJ 7 peelc)))) s1) := by
    refine forA_sim R (fun L _ => (List.finRange m).foldl (fun L _ => sweep L) L) 6 _ (fun L1 s1 i h1 => ?_) (fun _ _ h => h) ⟨a1, a2, a3⟩
    exact forJ_sim R (fun L _ => sweep L) 6 _ (fun L2 s2 j h2 => hsw L2 _ h2) (fun _ _ h => h) h1
  exact hsw2

lemma stable_empty {Y : Mat n m} (h : Stable g false LLp Y) (i j) : ¬ 0 < LLp Y i j := by
  intro hf
  have hD : ∀ i j, 0 < LLp Y i j → 0 < DD g Y i j := by
    intro i j hl'
    by_contra hc
    exact h i j ⟨hl', Or.inl (not_lt.1 hc)⟩
  have hdeg : ∀ i j, 0 < LLp Y i j → ¬ Alone (LLp Y) i j := fun i j hl ha =>
    LLp_peeled Y i j ⟨hl, Or.inr ha⟩
  obtain ⟨i0, j0, h1, h2⟩ := walk_exists hD (fun i j hl' => by
    have := hdeg i j hl'
    unfold Alone at this
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 this
    have := pick_some hx
    exact ⟨x, this.2, this.1⟩) ⟨i, j, hf⟩
  rcases h2 with h2 | h2
  · exact h i0 j0 ⟨h1, Or.inr ⟨hD _ _ h1, Or.inr ⟨hdeg _ _ h1, Or.inl h2⟩⟩⟩
  · exact LLp_peeled Y i0 j0 ⟨h1, Or.inl h2.2⟩

lemma stable_forest {Y : Mat n m} (hY : InP Y) (h : Stable g false LLp Y) : IsForest Y := by
  refine forest_of fun K hK hc i j hij => ?_
  refine stable_empty h i j (LLp_core (K := K) (fun i j hh => ⟨hK i j hh, ?_⟩) hc i j hij)
  obtain ⟨-, i', h1, h2⟩ := hc i j hh
  have h4 : Y i j + Y i' j ≤ ∑ k, Y k j := by
    rw [← Finset.sum_pair (f := fun k => Y k j) h1.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hY.1 k j)
  linarith [hY.2 j, hK _ _ h2]

lemma att_F {fill} {LL : Mat n m → Mat n m} (H : FillOK g false fill LL) (hg : ∀ i, IsNMS (g i)) (s : St n m)
    (hY : InP (s.M 0)) (i) : F (g i) (s.M 0 i) ≤ F (g i) ((exec g (att false fill) s).M 0 i) := by
  have hs : exec g (att false fill) s = exec g (att false fill) (withT s s.tape) := rfl
  rcases att_main H s hY with ⟨s1, h1, h2, h3⟩ | ⟨q, A, B', -, -, h0, -⟩
  · rw [hs, h2]
    change _ ≤ F (g i) (s1.M 0 i)
    rcases h3 with h3 | h3
    · rw [h3.1]
    · have hb : ∀ j, g i {j} ≤ (∑ j, |g i {j}|) + 1 := fun j => by
        have := Finset.single_le_sum (f := fun j => |g i {j}|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
        have h5 := le_abs_self (g i {j})
        linarith
      have hb0 : 0 < (∑ j, |g i {j}|) + 1 := by
        have : 0 ≤ ∑ j, |g i {j}| := Finset.sum_nonneg fun j _ => abs_nonneg _
        linarith
      exact (h3.2.2.1 i _ (hg i) hb0 hb).2
  · exact absurd h0 (by simp)

lemma main_F {fill} {LL : Mat n m → Mat n m} (H : FillOK g false fill LL) (hg : ∀ i, IsNMS (g i)) (s : St n m)
    (hY : InP (s.M 0)) (i) : F (g i) (s.M 0 i) ≤ F (g i) ((exec g (mainc false fill) s).M 0 i) := by
  let R : Mat n m → Prop := fun Y => InP Y ∧ F (g i) (s.M 0 i) ≤ F (g i) (Y i)
  have a : ∀ s0 : St n m, R (s0.M 0) → R ((exec g (att false fill) s0).M 0) := fun s0 h =>
    ⟨(att_sure H s0 h.1).2.1.inP, h.2.trans (att_F H hg s0 h.1 i)⟩
  exact (forA_pres R (forJ_pres R (forA_pres R (forJ_pres R a 1) 1) 0) 0 s ⟨hY, le_rfl⟩).2

omit [NeZero n] [NeZero m] in
theorem lem31 :
    ∃ C0 : ℕ, ∃ P : Program, Admissible P ∧ NoUnif P ∧
      ∀ (n m : ℕ) (x : Fin n → Fin m → ℝ) (f : Fin n → Finset (Fin m) → ℝ),
        InP x → (∀ i, IsNMS (f i)) → ∀ ν : Tape,
          HaltsWithin P f ν (initState n m x Finset.univ (fun _ => ∅)) (C0 * (n + m) ^ C0 + C0) ∧
          InP (outMatrix P f (initState n m x Finset.univ (fun _ => ∅)) ν) ∧
          IsForest (outMatrix P f (initState n m x Finset.univ (fun _ => ∅)) ν) ∧
          (∀ i : Fin n, F (f i) (x i) ≤
            F (f i) (outMatrix P f (initState n m x Finset.univ (fun _ => ∅)) ν i)) ∧
          ∀ (i : Fin n) (j : Fin m),
            0 < outMatrix P f (initState n m x Finset.univ (fun _ => ∅)) ν i j → 0 < x i j := by
  let X : Cmd := mainc false fillP ;; finY
  obtain ⟨C0, hC0⟩ := prog_time X
  have hX : noU X := by
    refine ⟨?_, by simp [finY, noU]⟩
    change noU (att false fillP)
    refine ⟨planc_noU ?_, by simp [rndm, rdet, noU], by simp [applyc, noU]⟩
    simp [fillP, fillL, peelc, findA, findJ, nop, z0, noU]
  refine ⟨C0, prog X, prog_adm X, prog_noU X hX, ?_⟩
  intro n m x f hP hf ν
  by_cases h0 : n = 0 ∨ m = 0
  · refine ⟨?_, ?_⟩
    · obtain ⟨t, ht, hw⟩ := prog_halt_triv X h0 f ν x Finset.univ (fun _ => ∅)
      exact ⟨t, ht, hw.trans (hC0 _).2⟩
    · rcases h0 with rfl | rfl
      · exact ⟨⟨fun i => i.elim0, fun j => by simp⟩, forest_of fun K _ _ i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      · exact ⟨⟨fun i j => j.elim0, fun j => j.elim0⟩, forest_of fun K _ _ i j => j.elim0,
          fun i => le_of_eq (congrArg _ (funext fun j => j.elim0)), fun i j => j.elim0⟩
  push Not at h0
  haveI : NeZero n := ⟨h0.1⟩
  haveI : NeZero m := ⟨h0.2⟩
  obtain ⟨⟨t, ht, hw⟩, -, h3⟩ := prog_out X f ν x Finset.univ (fun _ => ∅)
  let s0 : St n m := St.init x (fun _ => ∅) ν
  have e : outMatrix (prog X) f (initState n m x Finset.univ (fun _ => ∅)) ν = (exec f (mainc false fillP) s0).M 0 :=
    h3.trans (finY_ok (g := f) (exec f (mainc false fillP) s0))
  have hs0 : InP (s0.M 0) := hP
  obtain ⟨-, N, S⟩ := main_sure (fillP_FillOK (g := f)) s0 hs0
  rw [e]
  exact ⟨⟨t, ht, hw.trans (hC0 _).1⟩, N.inP, stable_forest N.inP S, fun i => main_F (fillP_FillOK (g := f)) hf s0 hs0 i,
    fun i j h => N.sup i j h⟩

end FR
end -- FN

open MeasureTheory NonmonotoneSubmod.Shared ForestRoundingNSW.Rounding

theorem solution :
    ∃ C0 : ℕ, ∃ P : Program, Admissible P ∧ NoUnif P ∧
      ∀ (n m : ℕ) (x : Fin n → Fin m → ℝ) (f : Fin n → Finset (Fin m) → ℝ),
        InP x → (∀ i, IsNMS (f i)) → ∀ ν : Tape,
          HaltsWithin P f ν (initState n m x Finset.univ (fun _ => ∅)) (C0 * (n + m) ^ C0 + C0) ∧
          InP (outMatrix P f (initState n m x Finset.univ (fun _ => ∅)) ν) ∧
          IsForest (outMatrix P f (initState n m x Finset.univ (fun _ => ∅)) ν) ∧
          (∀ i : Fin n, F (f i) (x i) ≤
            F (f i) (outMatrix P f (initState n m x Finset.univ (fun _ => ∅)) ν i)) ∧
          ∀ (i : Fin n) (j : Fin m),
            0 < outMatrix P f (initState n m x Finset.univ (fun _ => ∅)) ν i j → 0 < x i j :=
  FR.lem31
