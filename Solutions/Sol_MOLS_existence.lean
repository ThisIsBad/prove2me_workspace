import Mathlib
import Definitions.Def_MOLS

set_option linter.unusedVariables false

-- ===== A.lean =====
namespace S6

def idx (a b x y : Nat) : Nat := 64 * (4 * a + b) + 6 * x + y

def rowm (D a b x : Nat) : Nat := (D >>> (64 * (4 * a + b) + 6 * x)) &&& 63

structure R where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat

def R.get (r : R) : Nat → Nat
  | 0 => r.v0
  | 1 => r.v1
  | 2 => r.v2
  | _ => r.v3

def rowbits (r : R) : Nat :=
  2^(idx 0 1 r.v0 r.v1) ||| 2^(idx 1 0 r.v1 r.v0) ||| 2^(idx 0 2 r.v0 r.v2) ||| 2^(idx 2 0 r.v2 r.v0) |||
  2^(idx 0 3 r.v0 r.v3) ||| 2^(idx 3 0 r.v3 r.v0) ||| 2^(idx 1 2 r.v1 r.v2) ||| 2^(idx 2 1 r.v2 r.v1) |||
  2^(idx 1 3 r.v1 r.v3) ||| 2^(idx 3 1 r.v3 r.v1) ||| 2^(idx 2 3 r.v2 r.v3) ||| 2^(idx 3 2 r.v3 r.v2)

def enc : List R → Nat
  | [] => 0
  | r :: S => enc S ||| rowbits r

def pt : Nat → Nat × Nat × Nat × Nat
  | 0 => (0, 1, 2, 3)
  | 1 => (0, 2, 1, 3)
  | 2 => (0, 3, 1, 2)
  | 3 => (1, 2, 0, 3)
  | 4 => (1, 3, 0, 2)
  | _ => (2, 3, 0, 1)

def place (i j i' j' p q u w : Nat) : R :=
  ⟨if 0 = i then p else if 0 = j then q else if 0 = i' then u else w,
   if 1 = i then p else if 1 = j then q else if 1 = i' then u else w,
   if 2 = i then p else if 2 = j then q else if 2 = i' then u else w,
   if 3 = i then p else if 3 = j then q else if 3 = i' then u else w⟩

def L6 : List Nat := [0, 1, 2, 3, 4, 5]

def body (ih : Nat → Nat → Option Nat) (s D i j i' j' p q : Nat) : Option Nat :=
  if D.testBit (idx i j p q) then none else
  L6.foldl (fun acc u => acc.bind fun s1 =>
    if ((rowm D i i' p ||| rowm D j i' q) ^^^ 63).testBit u then
      L6.foldl (fun acc2 w => acc2.bind fun s2 =>
        if ((rowm D i j' p ||| rowm D j j' q ||| rowm D i' j' u) ^^^ 63).testBit w then
          ih s2 (D ||| rowbits (place i j i' j' p q u w)) else some s2) (some s1)
    else some s1) (some s)

def step (ih : Nat → Nat → Option Nat) (s D : Nat) : Option Nat :=
  match pt (s % 216 / 36) with
  | (i, j, i', j') => body ih (s / 216) D i j i' j' (s % 216 / 6 % 6) (s % 216 % 6)

def refute (fuel : Nat) : Nat → Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none) (fun _ ih => step ih) fuel

/-! ## Proofs -/

theorem idx_inj {a b x y a' b' x' y' : Nat} (ha : a < 4) (hb : b < 4) (hx : x < 6) (hy : y < 6)
    (ha' : a' < 4) (hb' : b' < 4) (hx' : x' < 6) (hy' : y' < 6) :
    idx a b x y = idx a' b' x' y' ↔ a = a' ∧ b = b' ∧ x = x' ∧ y = y' := by
  unfold idx; constructor
  · intro h
    have e1 : (64 * (4 * a + b) + 6 * x + y) / 64 = 4 * a + b := by omega
    have e2 : (64 * (4 * a' + b') + 6 * x' + y') / 64 = 4 * a' + b' := by omega
    have e3 : (64 * (4 * a + b) + 6 * x + y) % 64 = 6 * x + y := by omega
    have e4 : (64 * (4 * a' + b') + 6 * x' + y') % 64 = 6 * x' + y' := by omega
    rw [h] at e1 e3
    have f1 : 4 * a + b = 4 * a' + b' := e1.symm.trans e2
    have f2 : 6 * x + y = 6 * x' + y' := e3.symm.trans e4
    omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem testBit63 {u : Nat} (hu : u < 6) : (63 : Nat).testBit u = true := by
  interval_cases u <;> rfl

theorem testBit_rowm (D a b x : Nat) {u : Nat} (hu : u < 6) :
    (rowm D a b x).testBit u = D.testBit (idx a b x u) := by
  unfold rowm idx
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit63 hu, Bool.and_true]

theorem testBit_xor63 (X : Nat) {u : Nat} (hu : u < 6) :
    (X ^^^ 63).testBit u = !X.testBit u := by
  rw [Nat.testBit_xor, testBit63 hu]; cases X.testBit u <;> rfl

def R.ok (r : R) : Prop := r.v0 < 6 ∧ r.v1 < 6 ∧ r.v2 < 6 ∧ r.v3 < 6

theorem R.get_lt {r : R} (h : r.ok) (a : Nat) : r.get a < 6 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  match a with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | n+3 => exact h3

theorem testBit_rowbits {r : R} (hr : r.ok) {a b x y : Nat} (ha : a < 4) (hb : b < 4) (hab : a ≠ b)
    (hx : x < 6) (hy : y < 6) :
    (rowbits r).testBit (idx a b x y) = true ↔ r.get a = x ∧ r.get b = y := by
  obtain ⟨h0, h1, h2, h3⟩ := hr
  simp only [rowbits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  simp only [idx_inj (by norm_num : (0:Nat) < 4) (by norm_num : (1:Nat) < 4) h0 h1 ha hb hx hy,
    idx_inj (by norm_num : (1:Nat) < 4) (by norm_num : (0:Nat) < 4) h1 h0 ha hb hx hy,
    idx_inj (by norm_num : (0:Nat) < 4) (by norm_num : (2:Nat) < 4) h0 h2 ha hb hx hy,
    idx_inj (by norm_num : (2:Nat) < 4) (by norm_num : (0:Nat) < 4) h2 h0 ha hb hx hy,
    idx_inj (by norm_num : (0:Nat) < 4) (by norm_num : (3:Nat) < 4) h0 h3 ha hb hx hy,
    idx_inj (by norm_num : (3:Nat) < 4) (by norm_num : (0:Nat) < 4) h3 h0 ha hb hx hy,
    idx_inj (by norm_num : (1:Nat) < 4) (by norm_num : (2:Nat) < 4) h1 h2 ha hb hx hy,
    idx_inj (by norm_num : (2:Nat) < 4) (by norm_num : (1:Nat) < 4) h2 h1 ha hb hx hy,
    idx_inj (by norm_num : (1:Nat) < 4) (by norm_num : (3:Nat) < 4) h1 h3 ha hb hx hy,
    idx_inj (by norm_num : (3:Nat) < 4) (by norm_num : (1:Nat) < 4) h3 h1 ha hb hx hy,
    idx_inj (by norm_num : (2:Nat) < 4) (by norm_num : (3:Nat) < 4) h2 h3 ha hb hx hy,
    idx_inj (by norm_num : (3:Nat) < 4) (by norm_num : (2:Nat) < 4) h3 h2 ha hb hx hy]
  interval_cases a <;> interval_cases b <;> simp_all [R.get]

theorem testBit_enc (S : List R) (hS : ∀ r ∈ S, r.ok) {a b x y : Nat} (ha : a < 4) (hb : b < 4)
    (hab : a ≠ b) (hx : x < 6) (hy : y < 6) :
    (enc S).testBit (idx a b x y) = true ↔ ∃ r ∈ S, r.get a = x ∧ r.get b = y := by
  induction S with
  | nil => simp [enc]
  | cons r S ih =>
    simp only [enc, Nat.testBit_or, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
    rw [ih (fun r' h => hS r' (List.mem_cons_of_mem _ h)),
      testBit_rowbits (hS r List.mem_cons_self) ha hb hab hx hy]
    exact or_comm

theorem foldl_none {α β : Type} (F : α → β → Option β) (L : List α) :
    L.foldl (fun acc x => acc.bind (F x)) none = none := by
  induction L with
  | nil => rfl
  | cons x L ih => simpa using ih

theorem foldl_bind_none {α β : Type} (F : α → β → Option β) (L : List α) (a : α) (ha : a ∈ L)
    (hF : ∀ s, F a s = none) : ∀ acc, L.foldl (fun acc x => acc.bind (F x)) acc = none := by
  induction L with
  | nil => simp at ha
  | cons x L ih =>
    intro acc
    rw [List.foldl_cons]
    rcases List.mem_cons.1 ha with h | h
    · subst h
      have : acc.bind (F a) = none := by cases acc <;> simp [hF]
      rw [this]; exact foldl_none F L
    · exact ih h _

theorem pt_cases (t : Nat) : pt t = (0,1,2,3) ∨ pt t = (0,2,1,3) ∨ pt t = (0,3,1,2) ∨
    pt t = (1,2,0,3) ∨ pt t = (1,3,0,2) ∨ pt t = (2,3,0,1) := by
  unfold pt; split <;> simp

structure IsOA (G : R → Prop) : Prop where
  val : ∀ r, G r → r.ok
  ex : ∀ a b x y, a < 4 → b < 4 → a ≠ b → x < 6 → y < 6 → ∃ r, G r ∧ r.get a = x ∧ r.get b = y
  uniq : ∀ r r', G r → G r' → ∀ a b, a < 4 → b < 4 → a ≠ b → r.get a = r'.get a →
    r.get b = r'.get b → r = r'

theorem mem_L6 {u : Nat} (h : u < 6) : u ∈ L6 := by
  simp only [L6, List.mem_cons, List.not_mem_nil, or_false]; omega

theorem body_none {G : R → Prop} (hG : IsOA G) (ih : Nat → Nat → Option Nat)
    (hih : ∀ s (S : List R), (∀ r ∈ S, G r) → ih s (enc S) = none)
    (S : List R) (hS : ∀ r ∈ S, G r) (s i j i' j' p q : Nat)
    (hi : i < 4) (hj : j < 4) (hi' : i' < 4) (hj' : j' < 4)
    (h1 : i ≠ j) (h2 : i ≠ i') (h3 : i ≠ j') (h4 : j ≠ i') (h5 : j ≠ j') (h6 : i' ≠ j')
    (hplace : ∀ r : R, place i j i' j' (r.get i) (r.get j) (r.get i') (r.get j') = r)
    (hp : p < 6) (hq : q < 6) :
    body ih s (enc S) i j i' j' p q = none := by
  have hSok : ∀ r ∈ S, r.ok := fun r h => hG.val r (hS r h)
  unfold body
  split_ifs with hbit
  · rfl
  obtain ⟨r, hr, hri, hrj⟩ := hG.ex i j p q hi hj h1 hp hq
  have hrok := hG.val r hr
  have hrS : r ∉ S := by
    intro h
    exact hbit ((testBit_enc S hSok hi hj h1 hp hq).2 ⟨r, h, hri, hrj⟩)
  have hu : r.get i' < 6 := R.get_lt hrok i'
  have hw : r.get j' < 6 := R.get_lt hrok j'
  -- any bit of r in enc S gives contradiction
  have key : ∀ a b, a < 4 → b < 4 → a ≠ b →
      (enc S).testBit (idx a b (r.get a) (r.get b)) = false := by
    intro a b ha hb hab
    cases hh : (enc S).testBit (idx a b (r.get a) (r.get b))
    · rfl
    · exfalso
      obtain ⟨r', hr'S, e1, e2⟩ :=
        (testBit_enc S hSok ha hb hab (R.get_lt hrok a) (R.get_lt hrok b)).1 hh
      have := hG.uniq r' r (hS r' hr'S) hr a b ha hb hab e1 e2
      exact hrS (this ▸ hr'S)
  apply foldl_bind_none _ L6 (r.get i') (mem_L6 hu)
  intro s1
  have hA : ((rowm (enc S) i i' p ||| rowm (enc S) j i' q) ^^^ 63).testBit (r.get i') = true := by
    rw [testBit_xor63 _ hu, Nat.testBit_or, testBit_rowm _ _ _ _ hu, testBit_rowm _ _ _ _ hu,
      ← hri, ← hrj, key i i' hi hi' h2, key j i' hj hi' h4]
    rfl
  simp only [hA, if_true]
  apply foldl_bind_none _ L6 (r.get j') (mem_L6 hw)
  intro s2
  have hW : ((rowm (enc S) i j' p ||| rowm (enc S) j j' q ||| rowm (enc S) i' j' (r.get i')) ^^^ 63).testBit
      (r.get j') = true := by
    rw [testBit_xor63 _ hw, Nat.testBit_or, Nat.testBit_or, testBit_rowm _ _ _ _ hw,
      testBit_rowm _ _ _ _ hw, testBit_rowm _ _ _ _ hw,
      ← hri, ← hrj, key i j' hi hj' h3, key j j' hj hj' h5, key i' j' hi' hj' h6]
    rfl
  simp only [hW, if_true]
  have : enc S ||| rowbits (place i j i' j' p q (r.get i') (r.get j')) = enc (r :: S) := by
    rw [← hri, ← hrj, hplace r]; rfl
  rw [this]
  apply hih
  intro r' h'
  rcases List.mem_cons.1 h' with h'' | h''
  · exact h'' ▸ hr
  · exact hS r' h''

theorem complete {G : R → Prop} (hG : IsOA G) :
    ∀ fuel s (S : List R), (∀ r ∈ S, G r) → refute fuel s (enc S) = none := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ n ih =>
    intro s S hS
    show step (refute n) s (enc S) = none
    have hp : s % 216 / 6 % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hq : s % 216 % 6 < 6 := Nat.mod_lt _ (by norm_num)
    unfold step
    generalize s % 216 / 6 % 6 = p at hp ⊢
    generalize s % 216 % 6 = q at hq ⊢
    generalize s % 216 / 36 = t
    have hpl : ∀ (i j i' j' : Nat), i < 4 → j < 4 → i' < 4 → j' < 4 → i ≠ j → i ≠ i' → i ≠ j' →
        j ≠ i' → j ≠ j' → i' ≠ j' → (∀ r : R, place i j i' j' (r.get i) (r.get j) (r.get i') (r.get j') = r) →
        body (refute n) (s / 216) (enc S) i j i' j' p q = none :=
      fun i j i' j' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
        body_none hG _ ih S hS _ i j i' j' p q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hp hq
    rcases pt_cases t with h | h | h | h | h | h <;> rw [h]
    · exact hpl 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (fun r => by cases r; rfl)
    · exact hpl 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (fun r => by cases r; rfl)
    · exact hpl 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (fun r => by cases r; rfl)
    · exact hpl 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (fun r => by cases r; rfl)
    · exact hpl 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (fun r => by cases r; rfl)
    · exact hpl 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (fun r => by cases r; rfl)

end S6

-- ===== B6.lean =====
namespace S6

def molsPerm {n : ℕ} (M : MOLS n) (α β γ δ : Equiv.Perm (Fin n)) : MOLS n where
  f p := (γ (M.f (α p.1, β p.2)).1, δ (M.f (α p.1, β p.2)).2)
  f_inj := by
    rintro ⟨r, c⟩ ⟨r', c'⟩ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    have := M.f_inj (Prod.ext h.1 h.2)
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    rw [this.1, this.2]
  r₁_inj r := by
    intro c c' h
    simp only [EmbeddingLike.apply_eq_iff_eq] at h
    exact β.injective (M.r₁_inj (α r) h)
  r₂_inj r := by
    intro c c' h
    simp only [EmbeddingLike.apply_eq_iff_eq] at h
    exact β.injective (M.r₂_inj (α r) h)
  c₁_inj c := by
    intro r r' h
    simp only [EmbeddingLike.apply_eq_iff_eq] at h
    exact α.injective (M.c₁_inj (β c) h)
  c₂_inj c := by
    intro r r' h
    simp only [EmbeddingLike.apply_eq_iff_eq] at h
    exact α.injective (M.c₂_inj (β c) h)

theorem molsPerm_f {n : ℕ} (M : MOLS n) (α β γ δ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    (molsPerm M α β γ δ).f p = (γ (M.f (α p.1, β p.2)).1, δ (M.f (α p.1, β p.2)).2) := rfl

def Norm (M : MOLS 6) : Prop := (∀ c, M.f (0, c) = (c, c)) ∧ ∀ r, (M.f (r, 0)).1 = r

def pi (M : MOLS 6) (r : Fin 6) : Fin 6 := (M.f (r, 0)).2

theorem norm_exists (M : MOLS 6) : ∃ M' : MOLS 6, Norm M' := by
  let β := Equiv.ofBijective (fun c => (M.f (0, c)).1) (Finite.injective_iff_bijective.mp (M.r₁_inj 0))
  let M1 := molsPerm M 1 β.symm 1 1
  have h1 : ∀ c, (M1.f (0, c)).1 = c := by
    intro c
    show (M.f (0, β.symm c)).1 = c
    exact β.apply_symm_apply c
  let δ := Equiv.ofBijective (fun c => (M1.f (0, c)).2) (Finite.injective_iff_bijective.mp (M1.r₂_inj 0))
  let M2 := molsPerm M1 1 1 1 δ.symm
  have h2 : ∀ c, M2.f (0, c) = (c, c) := by
    intro c
    rw [molsPerm_f]
    simp only [Equiv.Perm.coe_one, id_eq]
    refine Prod.ext (h1 c) ?_
    exact δ.symm_apply_apply c
  let α := Equiv.ofBijective (fun r => (M2.f (r, 0)).1) (Finite.injective_iff_bijective.mp (M2.c₁_inj 0))
  have hα0 : α.symm 0 = 0 := by
    rw [Equiv.symm_apply_eq]
    show (0 : Fin 6) = (M2.f (0, 0)).1
    rw [h2]
  refine ⟨molsPerm M2 α.symm 1 1 1, ?_, ?_⟩
  · intro c
    rw [molsPerm_f]
    simp only [Equiv.Perm.coe_one, id_eq, hα0, h2]
  · intro r
    rw [molsPerm_f]
    simp only [Equiv.Perm.coe_one, id_eq]
    exact α.apply_symm_apply r

def conj (M : MOLS 6) (σ : Equiv.Perm (Fin 6)) : MOLS 6 := molsPerm M σ.symm σ.symm σ σ

theorem conj_norm (M : MOLS 6) (hM : Norm M) (σ : Equiv.Perm (Fin 6)) (h0 : σ 0 = 0) :
    Norm (conj M σ) ∧ ∀ r, pi (conj M σ) r = σ (pi M (σ.symm r)) := by
  have h0' : σ.symm 0 = 0 := by rw [Equiv.symm_apply_eq]; exact h0.symm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c
    simp only [conj, molsPerm_f, h0', hM.1, Equiv.apply_symm_apply]
  · intro r
    simp only [conj, molsPerm_f, h0', hM.2, Equiv.apply_symm_apply]
  · intro r
    simp only [pi, conj, molsPerm_f, h0']

theorem pi_inj (M : MOLS 6) : Function.Injective (pi M) := M.c₂_inj 0

theorem pi_zero (M : MOLS 6) (hM : Norm M) : pi M 0 = 0 := by
  simp only [pi, hM.1]

theorem pi_fix (M : MOLS 6) (hM : Norm M) (r : Fin 6) (hr : r ≠ 0) : pi M r ≠ r := by
  intro h
  have e : M.f (r, 0) = M.f (0, r) := by
    rw [hM.1 r]; exact Prod.ext (hM.2 r) h
  have := M.f_inj e
  simp only [Prod.mk.injEq] at this
  exact hr this.1

theorem pi_ne0 (M : MOLS 6) (hM : Norm M) (r : Fin 6) (hr : r ≠ 0) : pi M r ≠ 0 := by
  intro h
  rw [← pi_zero M hM] at h
  exact hr (pi_inj M h)

theorem swap_fix {a b x : Fin 6} (ha : x ≠ a) (hb : x ≠ b) : Equiv.swap a b x = x :=
  Equiv.swap_apply_of_ne_of_ne ha hb

theorem round1 (M : MOLS 6) (hM : Norm M) : ∃ M' : MOLS 6, Norm M' ∧ pi M' 1 = 2 := by
  set b := pi M 1 with hb
  have hb0 : b ≠ 0 := pi_ne0 M hM 1 (by decide)
  have hb1 : b ≠ 1 := pi_fix M hM 1 (by decide)
  obtain ⟨hN, hπ⟩ := conj_norm M hM (Equiv.swap 2 b) (swap_fix (by decide) (Ne.symm hb0))
  refine ⟨_, hN, ?_⟩
  rw [hπ, Equiv.symm_swap, swap_fix (by decide) (Ne.symm hb1), ← hb, Equiv.swap_apply_right]

theorem round2 (M : MOLS 6) (hM : Norm M) (h1 : pi M 1 = 2) :
    ∃ M' : MOLS 6, Norm M' ∧ pi M' 1 = 2 ∧ (pi M' 2 = 1 ∨ pi M' 2 = 3) := by
  set b := pi M 2 with hb
  by_cases hb1 : b = 1
  · exact ⟨M, hM, h1, Or.inl hb1⟩
  have hb0 : b ≠ 0 := pi_ne0 M hM 2 (by decide)
  have hb2 : b ≠ 2 := pi_fix M hM 2 (by decide)
  obtain ⟨hN, hπ⟩ := conj_norm M hM (Equiv.swap 3 b) (swap_fix (by decide) (Ne.symm hb0))
  refine ⟨_, hN, ?_, Or.inr ?_⟩
  · rw [hπ, Equiv.symm_swap, swap_fix (by decide) (Ne.symm hb1), h1,
      swap_fix (by decide) (Ne.symm hb2)]
  · rw [hπ, Equiv.symm_swap, swap_fix (by decide) (Ne.symm hb2), ← hb, Equiv.swap_apply_right]

theorem round3 (M : MOLS 6) (hM : Norm M) (h1 : pi M 1 = 2) (h2 : pi M 2 = 1 ∨ pi M 2 = 3) :
    ∃ M' : MOLS 6, Norm M' ∧ pi M' 1 = 2 ∧
      ((pi M' 2 = 1 ∧ pi M' 3 = 4) ∨ (pi M' 2 = 3 ∧ pi M' 3 = 1) ∨ (pi M' 2 = 3 ∧ pi M' 3 = 4)) := by
  set c := pi M 3 with hc
  have hc0 : c ≠ 0 := pi_ne0 M hM 3 (by decide)
  have hc3 : c ≠ 3 := pi_fix M hM 3 (by decide)
  have hc2 : c ≠ 2 := by rw [← h1]; exact fun h => absurd (pi_inj M h) (by decide)
  rcases h2 with h2 | h2
  · have hc1 : c ≠ 1 := by rw [← h2]; exact fun h => absurd (pi_inj M h) (by decide)
    obtain ⟨hN, hπ⟩ := conj_norm M hM (Equiv.swap 4 c) (swap_fix (by decide) (Ne.symm hc0))
    refine ⟨_, hN, ?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [hπ, Equiv.symm_swap, swap_fix (by decide) (Ne.symm hc1), h1,
        swap_fix (by decide) (Ne.symm hc2)]
    · rw [hπ, Equiv.symm_swap, swap_fix (by decide) (Ne.symm hc2), h2,
        swap_fix (by decide) (Ne.symm hc1)]
    · rw [hπ, Equiv.symm_swap, swap_fix (by decide) (Ne.symm hc3), ← hc, Equiv.swap_apply_right]
  · by_cases hc1 : c = 1
    · exact ⟨M, hM, h1, Or.inr (Or.inl ⟨h2, hc1⟩)⟩
    obtain ⟨hN, hπ⟩ := conj_norm M hM (Equiv.swap 4 c) (swap_fix (by decide) (Ne.symm hc0))
    refine ⟨_, hN, ?_, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
    · rw [hπ, Equiv.symm_swap, swap_fix (by decide) (Ne.symm hc1), h1,
        swap_fix (by decide) (Ne.symm hc2)]
    · rw [hπ, Equiv.symm_swap, swap_fix (by decide) (Ne.symm hc2), h2,
        swap_fix (by decide) (Ne.symm hc3)]
    · rw [hπ, Equiv.symm_swap, swap_fix (by decide) (Ne.symm hc3), ← hc, Equiv.swap_apply_right]

theorem last2 (a b : Fin 6) (v1 v2 v3 : Fin 6) (h : (v1 = 2 ∧ v2 = 1 ∧ v3 = 4) ∨ (v1 = 2 ∧ v2 = 3 ∧ v3 = 1) ∨
    (v1 = 2 ∧ v2 = 3 ∧ v3 = 4))
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha1 : a ≠ v1) (hb1 : b ≠ v1) (ha2 : a ≠ v2) (hb2 : b ≠ v2)
    (ha3 : a ≠ v3) (hb3 : b ≠ v3) (ha4 : a ≠ 4) (hb5 : b ≠ 5) (hab : a ≠ b) :
    (v1 = 2 ∧ v2 = 1 ∧ v3 = 4 ∧ a = 5 ∧ b = 3) ∨ (v1 = 2 ∧ v2 = 3 ∧ v3 = 1 ∧ a = 5 ∧ b = 4) ∨
    (v1 = 2 ∧ v2 = 3 ∧ v3 = 4 ∧ a = 5 ∧ b = 1) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> revert a b <;> decide

theorem norm_canon (M : MOLS 6) : ∃ M' : MOLS 6, Norm M' ∧
    ((pi M' 1 = 2 ∧ pi M' 2 = 1 ∧ pi M' 3 = 4 ∧ pi M' 4 = 5 ∧ pi M' 5 = 3) ∨
     (pi M' 1 = 2 ∧ pi M' 2 = 3 ∧ pi M' 3 = 1 ∧ pi M' 4 = 5 ∧ pi M' 5 = 4) ∨
     (pi M' 1 = 2 ∧ pi M' 2 = 3 ∧ pi M' 3 = 4 ∧ pi M' 4 = 5 ∧ pi M' 5 = 1)) := by
  obtain ⟨M0, h0⟩ := norm_exists M
  obtain ⟨M1, hN1, h11⟩ := round1 M0 h0
  obtain ⟨M2, hN2, h21, h22⟩ := round2 M1 hN1 h11
  obtain ⟨M3, hN3, h31, h3⟩ := round3 M2 hN2 h21 h22
  refine ⟨M3, hN3, ?_⟩
  have i := pi_inj M3
  have key := last2 (pi M3 4) (pi M3 5) (pi M3 1) (pi M3 2) (pi M3 3)
    (by rcases h3 with h | h | h <;> simp_all)
    (pi_ne0 M3 hN3 4 (by decide)) (pi_ne0 M3 hN3 5 (by decide))
    (fun h => absurd (i h) (by decide)) (fun h => absurd (i h) (by decide))
    (fun h => absurd (i h) (by decide)) (fun h => absurd (i h) (by decide))
    (fun h => absurd (i h) (by decide)) (fun h => absurd (i h) (by decide))
    (pi_fix M3 hN3 4 (by decide)) (pi_fix M3 hN3 5 (by decide))
    (fun h => absurd (i h) (by decide))
  rcases key with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩
  · exact Or.inl ⟨a1, a2, a3, a4, a5⟩
  · exact Or.inr (Or.inl ⟨a1, a2, a3, a4, a5⟩)
  · exact Or.inr (Or.inr ⟨a1, a2, a3, a4, a5⟩)

/-! ## The OA from a MOLS 6 -/

def GM (M : MOLS 6) (r : R) : Prop :=
  ∃ x y : Fin 6, r = ⟨x, y, (M.f (x, y)).1, (M.f (x, y)).2⟩

theorem isOA (M : MOLS 6) : IsOA (GM M) := by
  have s1 : ∀ r y, ∃ c, (M.f (r, c)).1 = y := fun r => Finite.injective_iff_surjective.mp (M.r₁_inj r)
  have s2 : ∀ r y, ∃ c, (M.f (r, c)).2 = y := fun r => Finite.injective_iff_surjective.mp (M.r₂_inj r)
  have s3 : ∀ c y, ∃ r, (M.f (r, c)).1 = y := fun c => Finite.injective_iff_surjective.mp (M.c₁_inj c)
  have s4 : ∀ c y, ∃ r, (M.f (r, c)).2 = y := fun c => Finite.injective_iff_surjective.mp (M.c₂_inj c)
  have s5 : ∀ p, ∃ q, M.f q = p := Finite.injective_iff_surjective.mp M.f_inj
  refine ⟨?_, ?_, ?_⟩
  · rintro r ⟨x, y, rfl⟩
    exact ⟨x.isLt, y.isLt, (M.f (x, y)).1.isLt, (M.f (x, y)).2.isLt⟩
  · intro a b x y ha hb hab hx hy
    let X : Fin 6 := ⟨x, hx⟩
    let Y : Fin 6 := ⟨y, hy⟩
    have hX : (X : ℕ) = x := rfl
    have hY : (Y : ℕ) = y := rfl
    interval_cases a <;> interval_cases b <;> simp only [ne_eq, not_true_eq_false] at hab
    · exact ⟨_, ⟨X, Y, rfl⟩, rfl, rfl⟩
    · obtain ⟨c, hc⟩ := s1 X Y; exact ⟨_, ⟨X, c, rfl⟩, rfl, by simp only [R.get, hc] <;> rfl⟩
    · obtain ⟨c, hc⟩ := s2 X Y; exact ⟨_, ⟨X, c, rfl⟩, rfl, by simp only [R.get, hc] <;> rfl⟩
    · exact ⟨_, ⟨Y, X, rfl⟩, rfl, rfl⟩
    · obtain ⟨r, hr⟩ := s3 X Y; exact ⟨_, ⟨r, X, rfl⟩, rfl, by simp only [R.get, hr] <;> rfl⟩
    · obtain ⟨r, hr⟩ := s4 X Y; exact ⟨_, ⟨r, X, rfl⟩, rfl, by simp only [R.get, hr] <;> rfl⟩
    · obtain ⟨c, hc⟩ := s1 Y X; exact ⟨_, ⟨Y, c, rfl⟩, by simp only [R.get, hc] <;> rfl, rfl⟩
    · obtain ⟨r, hr⟩ := s3 Y X; exact ⟨_, ⟨r, Y, rfl⟩, by simp only [R.get, hr] <;> rfl, rfl⟩
    · obtain ⟨⟨r, c⟩, h⟩ := s5 (X, Y); exact ⟨_, ⟨r, c, rfl⟩, by simp only [R.get, h] <;> rfl, by simp only [R.get, h] <;> rfl⟩
    · obtain ⟨c, hc⟩ := s2 Y X; exact ⟨_, ⟨Y, c, rfl⟩, by simp only [R.get, hc] <;> rfl, rfl⟩
    · obtain ⟨r, hr⟩ := s4 Y X; exact ⟨_, ⟨r, Y, rfl⟩, by simp only [R.get, hr] <;> rfl, rfl⟩
    · obtain ⟨⟨r, c⟩, h⟩ := s5 (Y, X); exact ⟨_, ⟨r, c, rfl⟩, by simp only [R.get, h] <;> rfl, by simp only [R.get, h] <;> rfl⟩
  · rintro r r' ⟨x, y, rfl⟩ ⟨x', y', rfl⟩ a b ha hb hab e1 e2
    suffices h : x = x' ∧ y = y' by obtain ⟨rfl, rfl⟩ := h; rfl
    interval_cases a <;> interval_cases b <;> simp only [ne_eq, not_true_eq_false] at hab <;>
      simp only [R.get] at e1 e2 <;>
      first
      | exact ⟨Fin.ext e1, Fin.ext e2⟩
      | exact ⟨Fin.ext e2, Fin.ext e1⟩
      | (have ex := Fin.ext e1; subst ex; exact ⟨rfl, M.r₁_inj x (Fin.ext e2)⟩)
      | (have ex := Fin.ext e1; subst ex; exact ⟨rfl, M.r₂_inj x (Fin.ext e2)⟩)
      | (have ex := Fin.ext e2; subst ex; exact ⟨rfl, M.r₁_inj x (Fin.ext e1)⟩)
      | (have ex := Fin.ext e2; subst ex; exact ⟨rfl, M.r₂_inj x (Fin.ext e1)⟩)
      | (have ey := Fin.ext e1; subst ey; exact ⟨M.c₁_inj y (Fin.ext e2), rfl⟩)
      | (have ey := Fin.ext e1; subst ey; exact ⟨M.c₂_inj y (Fin.ext e2), rfl⟩)
      | (have ey := Fin.ext e2; subst ey; exact ⟨M.c₁_inj y (Fin.ext e1), rfl⟩)
      | (have ey := Fin.ext e2; subst ey; exact ⟨M.c₂_inj y (Fin.ext e1), rfl⟩)
      | (have := M.f_inj (Prod.ext (Fin.ext e1) (Fin.ext e2)); simp only [Prod.mk.injEq] at this; exact this)
      | (have := M.f_inj (Prod.ext (Fin.ext e2) (Fin.ext e1)); simp only [Prod.mk.injEq] at this; exact this)

end S6

-- ===== C6.lean =====
namespace S6

def S0 (a b c d e : Nat) : List R :=
  [⟨0, 0, 0, 0⟩, ⟨0, 1, 1, 1⟩, ⟨0, 2, 2, 2⟩, ⟨0, 3, 3, 3⟩, ⟨0, 4, 4, 4⟩, ⟨0, 5, 5, 5⟩,
   ⟨1, 0, 1, a⟩, ⟨2, 0, 2, b⟩, ⟨3, 0, 3, c⟩, ⟨4, 0, 4, d⟩, ⟨5, 0, 5, e⟩]

theorem g_row0 (M : MOLS 6) (hN : Norm M) (c : Fin 6) : GM M ⟨0, c, c, c⟩ :=
  ⟨0, c, by rw [hN.1 c]; rfl⟩

theorem g_col0 (M : MOLS 6) (hN : Norm M) (r : Fin 6) : GM M ⟨r, 0, r, pi M r⟩ :=
  ⟨r, 0, by rw [pi, hN.2 r]; rfl⟩

theorem sub_ok (M : MOLS 6) (hN : Norm M) (v1 v2 v3 v4 v5 : Fin 6) (h1 : pi M 1 = v1)
    (h2 : pi M 2 = v2) (h3 : pi M 3 = v3) (h4 : pi M 4 = v4) (h5 : pi M 5 = v5) :
    ∀ r ∈ S0 v1 v2 v3 v4 v5, GM M r := by
  intro r hr
  simp only [S0, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_row0 M hN 0
  · exact g_row0 M hN 1
  · exact g_row0 M hN 2
  · exact g_row0 M hN 3
  · exact g_row0 M hN 4
  · exact g_row0 M hN 5
  · have := g_col0 M hN 1; rw [h1] at this; exact this
  · have := g_col0 M hN 2; rw [h2] at this; exact this
  · have := g_col0 M hN 3; rw [h3] at this; exact this
  · have := g_col0 M hN 4; rw [h4] at this; exact this
  · have := g_col0 M hN 5; rw [h5] at this; exact this

def certA : Nat := 187820620667199519343014029419788316891782025506882430767576080851171369770264043265041604028939096167900364775653108785257976389791227437420652693515770740429072878783304492579452942876288276143194963258717618530049375613619401731471195006399243414229935384695699804588057001540714459579029799491478408770786277181412100575722805669284758418360657903790765376354693509003762341795510265975293608500607800403192501988621678785682948708272000759603813501247371356991029401295411442948640178821925685596276884946042980243102961837194628803416052331081166822935268060708830972256486515849468737470596084337620586618041581026043567864836807210582066124774811173962907651627345316989611106956681271265028100768760996456677460678719017798503257115994212030362459430015006491888879290485770647012613490985299298247703844726307676611762133184520147882012387853318753524021310976860340611276352467919666830447805123690795093515935500249765453315060760162882866108550034620964282283385223031333285699537929588578904251880419002802203394093319175320381986889047652302986582028416812996553273438673525559487844295341832606393843074573526184455225400975379676530583356268503017923754513264467450832144474856366864956104865255798362176338510802730671648507832314190371910414599115644466567971580737894552902750230014749648852189362523754559289588463706072311620199509878704323753313692537215334016350109715543269498313143388840178066904629327801960063939690300876266637549822600959562851980718003010653693905712113817677797276585883158098996591520569576062433330979521067296112379940505468092367814196103374538313126018085861960292929745586952654798074549554960949416487389610499402945795336002385733832564535296311195128971242033358262598437340968557038767686872794959422571348844764687640326992330376547506396666446786516427906586886368495346773694912958603050336759756938726706340646112149747316528133376360894945081535088917792530157610006896178594083371982954106748909923865061763656488105601838020722170219818471464587565950654175177754183619942015893217969866645856001939375504919747733942382584048153106291963007310522989231866227927821208071498909600562434594357479012424836643647046197921375543905916279950143158076624455389571182313527085481798298794395281074076360884889474334870667033290910020187213410048745505693782226337050733907908178915682052909611968117277985326191124392592554140252085293695213422328403977427528034468419823427572445357636384956924804215249460787422521886008918503006256749589818139265074171909109679613998424416007200565277074687313688792096528603054640315285288284639171704265821166521539616963407133736104902738393594829509748460859714606682668970252108635756761568194353000098729014576773558435488575331824115783778633123869722656322457010443684347534365065899313983355808548517640654990497038058582813685044849630371881985351742406166844463951093419779775012283163073514247471320398850303177784287562000766625558735121549113337582850685746357611352974489338449173894911524015426658120168520624697483799770373465263264206739896334592114169045949311906807790114005423069321435498346107702302611593358821719253627105695217722327115794629829255919550106795522278047824242491826106205933877919360149912527050293219238930986434402732455120472451949109247890809458343460515992127562989777569730090643868151186150267627617343566578622038157351219517614109428546740670367333420129053847739614135433326457622338054963181763919474444591757307757249829549517048217969472096736607768413431654261701783370456441611556696840230086962377825322193532479537236882107062700549664570267487252055318296457446749977206913906834706871440089284586119751345110912868525611609185860245959751103467656169499507342585878333979142006291649260972526486669333232813692939918794599504821038555073322155752044249560731135026791058255479892922773085980644257420052909930145285773819224541570380939053387062406745606983844229070680380913425093867124110269356424708299002562240244647850075255725910460142717038349982059971801888409994467484072523443363660451540135924381408069470407498401422425167325727418336315628828752824298586088102926067495449447086480881761618699675636275047065055262786862571378412220340091005284057617025097949216901737711798911458244686894547856593708932397510488436931915093014453522457253705840528807675227144100639802759082805479120153186656568979811395222517697057928219643616609187502203016550377382093970471171824344680200271909293716095698149601073783174565148248147088778193697271525431947579979467018548353503891512844551137957776879705406846551580137065573410261936440135287720799714823688129390367442116005440627048243030440966446829998737142123604635339210404773537328246140777107387778522881542318583290925945114351884314677615016185595567758823370121928313118137209373735092400435468115695086063279920727450030387994761307833552791744642870308794433234356322818068736512516102001058591977176411531754868703900425029358045935238539025883785653155921189563957845757822921637877305950040703165078225556263524175017706220153845102512665211616917147804578071577758977060813936644409200142049748699866083959918067637180195806192767415451907728593035930078680001925878771207929261819268483610890838283516604338751172168419168259883954771411564452417066963779335307469012004751755692074528939322501225439453712466212216921510706241584508696070978138664970628839506853079748587855766468693030554130886886716225960469973543408705522230293610162507540126802926529835063281552144949401146897456068497956087393287600448702775380256228400399933805441008197773886949720088561144031711904177994249037567584850150489661146403208782226885019570344868142383169156508863033293743581052306467653598763732453575207550678933841011100817227823118509976322123377971653209086675706693998838824014505196320936406967587463239236170075090220878455879736265983672636128807642932420807172658181494478521914081868240048688730585667673550914346145349056716557790268527942055019727559325262785122216109059268581600167136106941013620887765709998410799394939071804713044556522518779001790081812953270386149634588510170586586588770737258634698060330706274121092805342673494588267854276754432619838793547040107179077349824977680355091034858270284990577508976526256803725962195106670125425863374310179386512112474265990199436276277872020129029399255503602441874976409395112451581899144498961541887429374195880932527261014303622419975730590206376207171616599375032488611489277727018078995930706491066478170643513549957750271336954528473189018799370970920211600469297758673662912474775885066542660721621365817590599024122163573640518825809126995244618594128926355605357402494908997688054647255019663661665617901383667604330966996924552068445483618511152689509729203405816665352591074688055837651410942628605337514565093547328392100921638578193036549622052859985220997494590072321661659990345632685872360655905240104352045476632819066423935567012316603272370214299743297284519770220324903076561393659544742316404666090389813661928007080270425771014181459332005987809362767421995181483882960822085092897554750046854456691473034251910592907591393019755761475971596749368302877148380883152199508126786108673682400692815059423059155865841870936571896578493639264874424056572624259377582184600347308683597463749028285339281704051562987169442072658807558547801231894880680111552770391714320368998206367626566478445211193749678571629145841680974522722261599180291099659930450131088850461539465456881158087039586900610360169390165250016074772834577227212299223057516983069680875259178728178366831709925070999710419681228446061145521661425707491039104695443092640323573607177522496979892360155830756571271036123733121368090584171317260512389643514273471368068316450342235680084087747590326084434037481748149167292156738133426358806059994201337661703568897602275402517319000063386424061923865424673058435865405588618778032440556607672715529318890400689566575086392026380073045167389496535488510292813586849295680977446215551744450583059996799369471487353766147715392108232245415468880773179740203284939493704020977463307579875943044082360504240080190108216045970005907542868831214012844950868767900079393735867109813568668473751141915954290544473354311118185069086212477087152011308463722736188978651498810334621522307095345896621940971217675895994812333612791326857605624392435584351623330410948624695284958349420120062081262771263297273144508913630662241589476693483227052051845699597375981259137807251644475512264791300344618768936323079828578939266819533289811230081277806860187393888548127764140512437368880057468918048477475516567376420282514299646218227174254253795941389055224352828363820520958858457875997548688227984683782556462644286461076556906591847369985080061521187907202740571618635885320364867345257008113622995567136669211737887286367180554747188255829413356952278714799517993261631060503081672661653681073397827912564601621914231407420280163842272319758729354465625693030413196168017545210691451350097569554802311771647315138443158768649615293429051962476288797108711750106800087665369674594310097886746997341701616510183271627331816931976107896872688116455247249301910889050818458450497953750763315038926243191484159156864694786024108057217251888771148505098376759846219555418303079192910931159857043352490857181208596148457834271439597244213418032471249253045664753469584689521319582622493412107713536908403274238598233027846909136426182098642987253864447747189252596885949670710590464528480754374679284209994912841190682741234255242364423960017862097008315250272810971391272884224378535262619344251053691555037894737746251715565455365071127163277463799440559329488620188861487283597241941168036783944149900101317744436070737339341235823587479007842774625420392672436294124405222944659204816316229349260436465666639300356698888157731107781950803888587015282867654095227274915290904597665596548244314397422295936455884244542167322690718495015279749176676097797208130973383980537990003177273917701098836729058181917673451437663352450850475467398926711752147639447226341191638467593879302530427682977535630746034982327862082552162151061021339284982391873921864181809337912974772991777897844409375639819083516402931641794113606006811396703998988358675945977194390679449650317832632710439362867616340317164408697935284591025190866963588960237265326717265593937609309519453635882175439113668669191298527420185731736563999532368626751630158610885246863399508336612935553443142266527124920334672135954657133130086410866928103982799190808847264252600855014662967908639938067757225393393245823159423943379049103174355126070805550623132055468689168321371672996331980801459937323453279127761220819179069655561548135424790545008294732814197601787380434497164668636048488666241015426155331137440515873203490685770970376270745146019766895810606222013167148469371549943654367097266581259597836885750647904398054725113493536905816430544207817222117086153551915953297897237112083201548189933378466081712009566936282910307849919509255104300067611084692177519488932615541722317080735587685005955050186617965265274748908835700768353384273217742670749160242775810760030758639380294429319640628269658760488730675600403836407530774296101600868768457226205789735292388613322522623003580999600125035182444564942944888316973341971994377148389776991389961962535691918544182696939684526275977005378535356922293936997694992541174029194311841993117477360583098519051674656925522328201901311163095213124837445677338603434060188529241868934079768130390351969342966014353206386883799790993817822158106762642853555090093832197886148865493809118119076711160989366068616815826586466592298661370574302399450852862198788096141712814367140829436487884680181495302872377994315112534540533266097732221345585597609608693646696736325876527703997183151815940350981668463003623860659954677249508122488625924400769814581399048876468209598494171726743714178242961958535614886132484149192832082263829235528412324106668127754004748297122872975936589409142221806196286231392683316477762942353489865962211532317651767224269

def certB : Nat := 2920694085421676371466115865223671094256285097294959024379618636738361185893207769810116503165892435541984998141915469624743012082266452363835743437510705249393419194953628090508617265707973978366363369468998835095450753292468576412034789975064750153281624416368100701846081107144374856163011355712310072073405811180223464203097299383837031713712206868162798936371016151680086836029381173600371011379054806211480214617140036643286580476594371047516623092369598542823689203095602623699627271489020672379273955396857203333246616666272205345027832337206649591616104269607734728899992282150427522273094495206969052237156609984282320988711754563377479316658200944379029929982772418652931164597263656665429053787924984260637940596067854575554979349985810550695603108901674925936626650925664743585945331581169104485135046414345963991288105854646169404176778880016744596701068584926286222982090847882752269850042048338989578305642867684705243383818872589640810806389680783518437797696062141636860151597687021861237838268814310181828260840405909445024549628736342457787593860419029019428813715653072919727620826732787469924058900754543872421709692072496524817852520956565130920401056986125027550781971102248378779408900071577078389576340969260635576864915613423401483795338218719651253656516444201692003302473618369380470944556820712950088503570719958451090446839416847402616929522212370200830676981865649725468752666071553617810064546398303764797824669594745290308435675929556197492951598973555592969948719498185489360102383843400251841434318618145832370038715883148070917571098405479672511787513533904240360680517928687520291240767074645289631371874142545608449328446101574364916789616501878165041364362125736922203782274268526514883985040100412802427977561645690607687223536162748255167853127136352404433100369763794612237654129339457366700244512121719185462351654778155917160039743554774038348962470612004985285268466532795069339565016359165658361297114454955400982477798835223873423231905100069771604475629869524002082844131372858766130575253869513176985631415064826584662804119089798684698175059227630606342703246184818869466041672803797735360086669615437315030023546860004000867468991689328094986880908540364292507008654370044608730493900755859785361215013799450292367985658971572128493528668802732103995201207783969732294030690853158841076344626466699281666122160299389879321314351732616235891343857123554887806895357718818703298114881068696519570135809091632475053632649195779595912526728336670201509821815942496436895458266554289751855253739990442932862076714707277529839134712982766675268565905295950896104016599587656640704871292300000427916513717855785422510986789441927006624540034107084038630876837241655367108120457655936139100729103983887934045093498785595910210659124150608477330626226537183021465526384411551941947713466379464634580872495343596414365286923007732079149322793208824925461403637331764549840309158800909512968142652855930577810476423540992307217098108715104429625730699162673095679051574052487909712663112555772455838712444993820784911803403868888616791693894715655059590941895524492228867050066084135407826656874582571866431861449319873808106634686857049259036155417191328573268679871580580719782115276814832511946257592640743199240239874054395199559689375898812953942856382259292076312169708773751954903993972329552392063906094811640766923160272512967174875177152580516341660338560699802707628089530795916183912430402234669740727620650669111133786634528289665546759859081726426771459737344833327008600092864090662643939634859229727957869096657943913991723474602438983156380812493049229392722038078533642223441966426745730823417704639069205802309810185131996702742561798025712938088436932593316380105535160256324772017411585267201587975883375430077045879812871778347918894773355180147984164009369421672268352475227528942023659519128988742398866369443901703431049920901640727019690825408210670203617613762761200264735698229249024259450816087719364559442911135036975310903510471351766110450219177559674170525277607765234242501141929673833859319206418780146777149824140885159407572130292814246438768489997191101252809755238569420017312965713240749716461363952979949872818443688002284945092577990569249289774999852705346875628661224602234840255938123804277649890056777334907341781485426852693484192774019253242879538800989202289253202810009363152205428970290275661527748331819258686073340674739227364904342704291956979671718266149827663808573557862443716420484348101138712176321502913047689015472161359989538720430917662240965615610488145005522137485320667104096532470360960246974087695645818568905581782108060236010529922232765018692301285613899937902355874147932434464852156983529856535018973919074118820198644789204709190172799494254079226831876727024844538909440927804665644915137238254695726529902665052464130093566405252970186654184352783800949249148221279509009625336170550184017790197764303249522927604114458950969973480580854205444057029119247814209387186614354278414820653522536841702731804702320172274337743217121209221293413184717382642890076922421347205211131046488878241500243253508738307702105546671785845213041945729902886341751575830022816812492984590612566464110823705988498260394901923535840867764559609364541508844172041913556359079485420863768714862785244127210012510036408796567763155411493022740335445872276910161978047292885038265139305201943926112662583783797706317877257072262302017419516092599501886140274698947932197490041649799684058461413413208974354199872649078926309603701742072132946425331682646347355131983962606251653192881172277121355083028942315462345765342451484959007057473837592309141593188593032242453869596227366044078843933216641260326313123464321760619810024368301018490767479563745183768909651876561763389578152537922502252404703741584099480584524698262693262547004124933477674665794695578985063211663150676062215188899492146980708086751336948035116031824057746180456182777939736976082419869451144452439759624557776903036445251714345954304893409644806755065551571207176581747712597004515929164923941534692391907121835722021815106023544423546898481468953893474830777447074436479841734724981055521881542803132131514582827772334236956367483396601616749015091289810426599407269102018673757146646164934015902718328342044073911693116123598458326379142780715187332787929184905308215467286813228434219292433356628889523290151436667571655799594868421126144602750016503087648552875139388514004850405517727163017284890156341022112012126558888335314510226701748968076337358198347520704887566303381652136674119699700447744996434457625070803608065348362112118640727314276881665081087631534140280930306858348430999118979575672922333341062362616431034217732392432478041981576886715174011680218611889646994152639633030873787693611133488929985093563445393417269629175026013525432141142857274165991041054512746003859875750349140938891470085950102323050621461269492634477498017267418435526673482095944151507424954498638721789441002607078709209546406628076829988864086280352773619773160953800877100365627054228346329196218543523362143973885758584381572372707885512281500683793933457032204052117470109399301337618439972061013179615599532721220903647143728574736321330485157648744849841719173688551169455635898493046087862768653817964481698466905381818385203194901898902979446691579377689310537663521070230067874977416121564203933461477562768684049309442602846603224989716145194787971845010230845797917760614386857000827073197844865940649263855585235128533360234704537055068306580619904594129768945412494951232466579120700663599513025009808429536042925612368322951756781976426960910600095738931999801926852327655179177145333210648344194932099425297592574365081982803077256989857128035414448085313890333094173063722907404789206005057187435998081932719966423330817763040731559367069654683587177905839114765461466934935747212528350582067447365228722951562212029414130235073735281914853672181395020561739437211231555586045109542494876717213843832668600695893905500521933239125218510685375315779986351704645834611723511359694423939426832011620222346244545146418676588499873226884101234908633939095160039286622858471426405965698142703866116193337606004221618378039810833485775089357018567871527067606966249742062296339028695991856124450827879800684535675942296705189668765412352227085250053665430504183783092333236334448575348072511473619379955094887552057730172242742984976543922892270198576006299675188116431194860884650153573495636351323623492598780031668813211483988237614425918708504811045189188375313966083153517769773842266399884945821491687488929995659556635598262177503196137787220319425615575085380846022697477302110237960484830223977951557012864815662129936267760915195481300400235477774276206135218837929334021886781714728712931577306464254165752321319026226075955952189645099159423997228578366874871814191017126747463241020989561618749719291988071692786108829491906364103897906095005638101731721782613042471038304947673850024679414167309900378832447475397135568499500775691380722457056236563438432099117458468834772560860921148499206194581728234247703519187805906275402227403050884123746380517823558698479593485672132541567567788298808273010525556989589563852703083147596981617492729314551877116589718079188706944082900050556704795933564540052100422286578556681546799926751870544410143950534568654768405479853188538597709907084897075434969794335360399471302594662276636090893170102950866593460013012361394177867200190445231522429272297903673762771892565280986179404210371879695660369944196276904090675360002314865367347515361667085629611822226848195177875091732513295850625602246598376326235684805585578266078135813392871599338648128986984831001517424934786402189306748587887568402611891277366445500694749182632108709587310558896386511281105582182884075258566570887167752655186859848587725820826277096766676481548611800985593212291796980231261147471248391999534886284973622357214817587314622039737415763594197575004638156205783517107325635483175221965428845001119014784546557627017918951255526960637913112015764816623881883307364964395626998270452581763512333749723109959486468107530625562653599995957047276572947506941214621855724232856595357798716590699963520635880209604883911297746018287817883539658010079936306025678337379294045114595150525362685796026306355623715896904078468600626056122084863888214413335770933997959263931114891062576989114852512497183849047095404061931195210306527771513871024446881249814563150648338947273876048622150759670305894478487470643973752746034159965301016083956942503146301407085251924738953451093990665796844569377926819659320680292621281643942513392831487570283791169890829434043958052160483461744766001719975343279835498271477007794742772836872713474150755522265201209907237357991886962962869449164803576800698635709753503738581699065673452247605403404674524974626470042191306869013210748258619179041385899167793327425817718168525000347364374029269104476059853372817936953138971431608820248691848738791569012199581553540512580207643099705708614197655425501571183908698023150727499452587596817537367014897968416615404556599010961375999549929754815688899141130193326401315426831726913020822897889301249858066493096728258151980130405442459107337510554617520697756750750750994844165705922828284006440405461499537676342336088167096647717532391903813372909087722397383569689599488518327753149138445618499201916222847414980851565107927530157478197061867513072334700321825086569155539741322457556483981120015294370547929306727642980010752862431556836145152072577235696922857802094767284199993624608283894100324307618370016082111236365206841266057568402706157596149291865717301715328213900112007192975277581847023950553901660766313246579918580750997862130650954012774187910509899601366417844600461871620840189290928411869123229174158357687212654927956241876083062917487693871594929211145196052642896311631727129877366520274312867358304485490180072475263164610403974894320904018580774583597314523610453146773720143670152622348664019747089648116060382500763750748548300843463415315399463644288348222213159274814094578886115284579353652108201444583368985907400145142774863797863107566924302271954452310003156536807976210010517443900588637607308805036062545910950256631853864583872528536154999754620302467711510802321105082874736704106457204506825415825404698815394824497335654964132508503952373414328133234212504862185480646804150780273593759674009969958926700704678569815143507574151920864140147446091594965962407555306901590659153734100068031691264102475072252408421793955610175845928390087629566918245186139167384215339256155536473233510046642395350922413548479713332964240645158581197537362063877006381717455580567700615180054305755349412602257961880818252203092459143818454036051690352901445015900058793448137644741103762779327986564499511004701227089779851945297658530796973256120669902293740819231191584568484916558867643647230220521750876974909209501304008690715148331999682262329282483700074930231531588594126443568760303743396933972870944605132201035589448251338832149250018721729477565965132920812460386509

def certC : Nat := 40172359202969093787226032894956467004728718138854654714669980746168468949312954315187635804831837483617757996436419669050103789838561971910853680832286771625661042981873314536899640679346540856063087781823972547899556056457528758506337365540268257899472254298260578547912390724055729420329440952446277957084005147750751005227471410449934565722711347173260273454483645846691648333997654070985497913946621522192801677361715457721170256508601001623606963886984412048554588932042170655870776563666212229531097764682156758981014760408772233851181237029821767729365499505133466298343909598217632205465680029339098682976946562449997270369309408318350284821204282234723919989508744046486204403245719868723670150917681825254684720485957101287116480062712821462960029811077446443068318714098793935533168065117913009660675788069429314527281153848343295604910824554726604968637903090361009305147056506710762374846703109857437163211599474352897358921862348948708693869421560498732913627356234045321518620930314416928436588642051217160232500349626817395408089169926893361448597363575547528034369176960064481463115475537007421189910266945179745435670804242178266940681594515178484652493849663962519212609234086058100488396317973541925237632490111279570343595002348997323661072439443792561461345791760875360170250214510311148082036489792967888463978550532090108097768476906831024254589636888341044994673005659534215978113593716804636864904918206690910180340127208395235220621767540841209964706239295021781988384427789335802250648263346561881013373866988581502300038820934755200335081671274784500153448055600094516812706190366106180643734638828618630850223164955167263814913436100262837116920442471065804687124346999933581487660889865050819943475101113500603826195457111036246993479158589595171333989166838630109146269403073619319873828117048511459570359376882157497164499814604172082318891764373490549127663813403077488139784664824123463827753373644001380179380831074443980342806239394206555884450023538870252746759988527712282656356253354008034094552163239966179814011004988971938222599089274685428151068576724275040454939700206852134063609965967340811086947458362840307380796206455212285957287852912079123259992791609638552322106877522021298367063229615732581760760052771484223471493593460322239552924391938530631229918486201741103609927084745558573382242642910488262156355901141067074239643826956308435260068306126930677466253065341869339684898797844437536537632670694253089127263744014972800090920473672018927383732941626008647680146074057004228191737435979332612771407293156928822443087653613773129069091435363378769133811404873976163387306489747283342830205351085821283033334062836196253374710777909826191228017157023001869367589263909323404804790128680473199120354970003462497530426064284585587401893907111626974318393685020139311395470645544332809525766284145691670830838064786464142427136364589576052753740658356287160454817047122404978127533535863185391726847401765274198587946122520313923724265167902355990625480782084927322030735121211088512383426481735692687117116881172671169237287017422992736722560970855477429422899406296210911945682138778354007104062839250074018131567193428135629212315374297572912162136477248060647326325738847018609499980420401098483790347282271159276419945079928734573756921392527723115008966132658109568467380064125306968872393100386569124756568167150492657005159558483674021583254572019579236250454475502228869920345370492441259223365006264879714582178520580693803341234660059152013255871073076101580419146309233409974755444701984266591031886544564447847287627856032624617706922576302611970978554511811203925432760646661019892309381563190889296013215992413537962438820772512979973682449561993371147540359348805321724730311493570955700652439064206188825425689243462366735315105576090323384462675474877080739745775678445330824141753542047011155772684303598813194696163294621949833771112303563257213402335030244759287407877648687217629306298351619011171746600724019628849821309930435642386355746699529857313656866794539850634848026775295374904278165063064792323909074518521870947040645917907217698931976197083244187813041630982821557586920791253065290226011375516913697553143403802903704205179829799580462949863702100860232255351639590473832221298170733278223507529118443641250623013891004939768030345958328719048443420421171512291923876235436361101309727196428324168474021139275933490787898406281807691267439983432553574199780922831846359910621706434568559539053798564831122964589274902712236705390480282484497820462451410896416907594121638775559346150015235425155381701722708259482856428623480646944040283667532455971476881781811789570603996457029029718557180133828433526281962110965822226151888610446493348397022742703345050663614091057507993861883533025945459730076744250958897235601107869170130498510888494030104751573838322321618824700695079112167241899714291939494660527479062915199376913842178002357618744379421003976586422019627683459729101314541669969829750917929971949595313035956113020138055114465651304125843041562964045640677482379315044053048399433250296497441600408821958333444734359729574239634225081970933953281150924114675922774737136475003880483603780414516575791588178045019326133267473686008382298140081372313847971480144665076299308575849895647340581233305678809802293544371696849180681967470808113086762305466131123424525662838357550339928885916477718675704569501603389895679992212223729106518803573720274007587672404591130799667765358224276096715785841263330555314421113234342379012264385644792450945971210742240876617230449054081789788595239736704240619388654492963085336166016987664995393006089888617020576957641154868900514706050801399521066028874523392551275876087271019602532760625976308090329834048523044483881830500309554756883775568669907295668280651550493751246439972868724967486195078752570110997890545880378405019041812146403063409723998798432212106513622109323453951417283740461819737150309642457754075508603180319646056097284642244162948028903977934359502529517500452050538234071686682233542160424269565107762804972421492607570743497752058897741545888161266389704669235816486287465093894944742638944411799709773064903488249490047835937337627377067064504201957239803926844351381683167135039574142421825429682804369248706708397773688353289312172832019732564102052516405152210035328475953906783833147473403698172846618177077774043094370157284697328974854364758179033532215244661913306613032971606859781183737126358803338839565893705261233121586894084311096593609404455186188208814001643112580461345764792842660953306128588881464828807664401194927771669871024150781172334218885575262104060794886539614833227732084805834365013316938376974615495427036066300888935482539791932001640712593928603075888546292933044784223233894118461572141643484927916396280383174779717568581038671895585978410394942101264198397713195832569809402605325951896588499192787854707445696982344123371398977942485535178222757946782885235630403044392816057198108602309597170535290457228741671129250779091617169995589257057874700825413498651266054192238420449551371965551883239182430718970399335787767730542465088826672353321845303484896334384632628897072414316754622635600922293150010928934069474569804057159313935688269314683931667830713662796453341485634076376870371983922656863407953541511355954817447001225437049542014452624071189587087578719069072843135116798187963023104905813915882267037355459339484557477141074330743330335939417509815030276191895059230560953016833822881854680293723720815397819677620249380248299483568038392172126038256598345530135480453988964189962168431733401686917221938949635994006169389785234793906611683363430980867775049374195426984711897880313787260348452928343395713616835360190857903916776614125311105100710295656658110229833557817465716479365463424419830842568646643249831060666766196236758836708228353619913698593282862869920823238910559209456381535667459866817732616356406399130973231175090453287416422028841060948910482777697010302507101351118763927973670978900139777626041483585473758544924391989017584005582655560646007162600666499014330844660137263117624178399614753399958897757619098558688463439636414247547503593330410988801194254929546821707398677960274056270570065109046056125984207247125608879447414449900701407510561122308261480016063534995438739554370712727131339878973362667758522739534940652796214295168930331703093315673002389866567143315634084185260425738952027713113317227351468761958013993740128201221631993838490392889087050250808542781311998384373000736659907090334580265616801675739980003611655266646698762768519294885915506382763932281999371081387480944220552225700729660723729025987529499922179068961111409651980966200196425534531707659523961965486382108395364127844281352430989790073725462173941770357174798039300613385141008317933928062718857199704704917226014866009577160814387486036819194947515265294754430652440223229053668888013990951363637063441305556458108009792666215182053120789192398598038317303272187320330964972921724882598999031947954224498796110246292612090662178816963550903305109055691560218856776639850792902485911701437312231774526111725390725779284467785504763882948380880968892775541474488345035149507211324629626177594444231548239654938448140970631602193168402026547851805370147963444017779156817465972809779089657326816801931678307044454050426317826247366598229521705568766812623549873909609685937874016247872031900939358252145110123658068350066570750161034964538572921175629742035101376495230011468590445592855956091088406277501503685703923022815417398371450856207752321070387692470398360436953968298979172509062465631248606447248856974460365049007535304050209538997734796060393706555587800984987816972007652327264688072832057836969494059491330229871885201776938933303261773060306456176950356286073642326544617950042836891521104799503917394830231050742000587574516389166705044032796567677958516515638046699828490876256511175648886999938090442290074920596723687925532464778859577093171241980716481589134391308212516210445382307303505011740410690149587477527655195664690753609324668952186927233472046339954919936639618684327628083618682892293670920351191634049654388649611061886019304598839278334283692724512830635818696504294381184325782935826325715388296823182836642724903353408823352220965603442688224201695265532047098015053512556111132085470026122092541497696627833382034644176797516394359133364789474836564528678267085780198189814533489346131273991374560341632680549646506682080038769734726146752334862142298925376300341024888735717708144404325127936524600716635805871004196846710891758623907794829043568010688315191022947132582489265730532157730374392706284137856306971872228661003302454700522750076447200924652050253482200103841589323210892049471723940720701039977887246533116765245388479448219757363060898456492409005983420601824349483294268403494751206557359191766887030418227381157956447162873349675952778019679298516681746066007106065297928675638646509406722221338522997924214577896274836830131086699555564085471394635850419519559242689150032934521657577731733299078964610977719739312918947577732567298029938112944113617825404752554912594430137863840217127181649987065254105815613755119188962107745356553399179232892308535722629935155434912027354447707742195938616993524487858497871055912353726777489127200029516820463508700611779920833109075172368243642632507820396127707511771223934360765142971729658140960441630885019188198486436451538432349503839486879799441115947117807468681517050373535472599229376773656903259966439778124662932590146120089375338528898721808599138357551517443906912810114057039650205907697851078764476502120734046565420839219023302634691258601297670593759928883195667395382620603007803112635586971871216434567735836576749459149094182116452855726763234779417715741705059522448047436093254270422544498510901477630898219302338179434698186155340125525590243976227060162325254524946574429124780623520240886820349154529839085611084091922582222595826476164914043208496485845902188141064761200640091454843026512896760105259581549855300556889861435487799968224863234630412702193303103788312270058795002092671162187235964880922918607969568583264257474199125091188949072524258294243947649879121515047699682398060274422872077699936815897050616160066764049007875325214585366488348179786139920984297237596377794455008951299150406920334213014423551061060187813814518225761782691020680446744510747799066881513498774615129163153312430145610878821286141504123015630462594219352801152162648342282354094619399241617595533493832248556866047972645834101993314319484196588369033442602331781036906440031099608760318554059921792709893884416231708909718009450821917888371243588776922487595800472502425233886372363057021410739398424180630575031065317387671512111356246059128245365755854730844080744141435619758690908709847098853280696036897659615939722575049243221960962308102185611956283462965425413668058950681778221376230359330224391653830574182552689055904011521135468022722522339929115085811914885044975386360224198342419702275543805949403541252177892799525848468727079887805119549555771641021994034734972170965447320322199760573962587956704851417922099185023218418287972040947399462868357500986555927993159198567769040111617198648193153075681374829924986917664515654489110631980650785190397444114480635512703457116719764192188843723418998423795260405923859951500412012206556758814902514365051563399889778369432003297527951792542562235127731951783364684880567550681301178168409129760416269898207638779612730539971861970698020684524567030094557376126208059872178396090300853306952054895207295509835090617850587097115535145974287747569564257474445454146242158316386739936794553949080299423820528235267730117799425125378186301430270534231469934780061638462169365565391979828009839336513635674488655656159728136361649277397085205157022581928078339465827891889796538673688401431241085635604503834008753426870293265778033582674801186656861368633309710986216748682622560065470230016097243165557665070286824551757990095197405218866885840690752924944362770958603017103076483777865698839000211698007093410922941072114967461694344786078882062519849329376048013675497089234534034729995897097904575246756459140612315002884901

theorem chkA : (refute 30 certA (enc (S0 2 1 4 5 3))).isSome = true := by decide +kernel

theorem chkB : (refute 30 certB (enc (S0 2 3 1 5 4))).isSome = true := by decide +kernel

theorem chkC : (refute 30 certC (enc (S0 2 3 4 5 1))).isSome = true := by decide +kernel

theorem no6 : ¬ Nonempty (MOLS 6) := by
  rintro ⟨M⟩
  obtain ⟨M', hN, h⟩ := norm_canon M
  rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
  · have hc := complete (isOA M') 30 certA (S0 2 1 4 5 3) (sub_ok M' hN _ _ _ _ _ h1 h2 h3 h4 h5)
    have hk := chkA
    rw [hc] at hk; exact absurd hk (by decide)
  · have hc := complete (isOA M') 30 certB (S0 2 3 1 5 4) (sub_ok M' hN _ _ _ _ _ h1 h2 h3 h4 h5)
    have hk := chkB
    rw [hc] at hk; exact absurd hk (by decide)
  · have hc := complete (isOA M') 30 certC (S0 2 3 4 5 1) (sub_ok M' hN _ _ _ _ _ h1 h2 h3 h4 h5)
    have hk := chkC
    rw [hc] at hk; exact absurd hk (by decide)

end S6

-- ===== E1.lean =====
namespace MX

structure OA (S : Type) where
  R : Type
  c : Fin 4 → R → S
  det : ∀ i j : Fin 4, i ≠ j → ∀ x y : R, c i x = c i y → c j x = c j y → x = y
  surj : ∀ a b : S, ∃ x : R, c 0 x = a ∧ c 1 x = b

theorem OA.key {S : Type} {n : ℕ} (O : OA S) (e : S ≃ Fin n) (ρ : Fin n × Fin n → O.R)
    (hρ : ∀ p, O.c 0 (ρ p) = e.symm p.1 ∧ O.c 1 (ρ p) = e.symm p.2)
    (i j : Fin 4) (hij : i ≠ j) (p q : Fin n × Fin n)
    (h1 : O.c i (ρ p) = O.c i (ρ q)) (h2 : O.c j (ρ p) = O.c j (ρ q)) : p = q := by
  have := O.det i j hij _ _ h1 h2
  have a := hρ p
  have b := hρ q
  rw [this] at a
  exact Prod.ext (e.symm.injective (a.1.symm.trans b.1)) (e.symm.injective (a.2.symm.trans b.2))

noncomputable def OA.toMOLS {S : Type} {n : ℕ} (O : OA S) (e : S ≃ Fin n) : MOLS n where
  f p := (e (O.c 2 (Classical.choose (O.surj (e.symm p.1) (e.symm p.2)))),
          e (O.c 3 (Classical.choose (O.surj (e.symm p.1) (e.symm p.2)))))
  f_inj p q h := by
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact O.key e _ (fun p => Classical.choose_spec (O.surj (e.symm p.1) (e.symm p.2))) 2 3
      (by decide) p q h.1 h.2
  r₁_inj r c c' h := by
    simp only [EmbeddingLike.apply_eq_iff_eq] at h
    have hs := fun p : Fin n × Fin n => Classical.choose_spec (O.surj (e.symm p.1) (e.symm p.2))
    have := O.key e _ hs 0 2 (by decide) (r, c) (r, c') (by rw [(hs _).1, (hs _).1]) h
    exact (Prod.mk.inj this).2
  r₂_inj r c c' h := by
    simp only [EmbeddingLike.apply_eq_iff_eq] at h
    have hs := fun p : Fin n × Fin n => Classical.choose_spec (O.surj (e.symm p.1) (e.symm p.2))
    have := O.key e _ hs 0 3 (by decide) (r, c) (r, c') (by rw [(hs _).1, (hs _).1]) h
    exact (Prod.mk.inj this).2
  c₁_inj c r r' h := by
    simp only [EmbeddingLike.apply_eq_iff_eq] at h
    have hs := fun p : Fin n × Fin n => Classical.choose_spec (O.surj (e.symm p.1) (e.symm p.2))
    have := O.key e _ hs 1 2 (by decide) (r, c) (r', c) (by rw [(hs _).2, (hs _).2]) h
    exact (Prod.mk.inj this).1
  c₂_inj c r r' h := by
    simp only [EmbeddingLike.apply_eq_iff_eq] at h
    have hs := fun p : Fin n × Fin n => Classical.choose_spec (O.surj (e.symm p.1) (e.symm p.2))
    have := O.key e _ hs 1 3 (by decide) (r, c) (r', c) (by rw [(hs _).2, (hs _).2]) h
    exact (Prod.mk.inj this).1

def ofMOLS {n : ℕ} (M : MOLS n) : OA (Fin n) where
  R := Fin n × Fin n
  c i p := ![p.1, p.2, (M.f p).1, (M.f p).2] i
  det i j hij := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ e1 e2
    suffices h : x = x' ∧ y = y' by obtain ⟨rfl, rfl⟩ := h; rfl
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Fin.reduceFinMk, Matrix.cons_val] at e1 e2 <;>
      first
      | exact ⟨e1, e2⟩
      | exact ⟨e2, e1⟩
      | (subst e1; exact ⟨rfl, M.r₁_inj x e2⟩)
      | (subst e1; exact ⟨rfl, M.r₂_inj x e2⟩)
      | (subst e2; exact ⟨rfl, M.r₁_inj x e1⟩)
      | (subst e2; exact ⟨rfl, M.r₂_inj x e1⟩)
      | (subst e1; exact ⟨M.c₁_inj y e2, rfl⟩)
      | (subst e1; exact ⟨M.c₂_inj y e2, rfl⟩)
      | (subst e2; exact ⟨M.c₁_inj y e1, rfl⟩)
      | (subst e2; exact ⟨M.c₂_inj y e1, rfl⟩)
      | (have := M.f_inj (Prod.ext e1 e2); simp only [Prod.mk.injEq] at this; exact this)
      | (have := M.f_inj (Prod.ext e2 e1); simp only [Prod.mk.injEq] at this; exact this)
  surj a b := ⟨(a, b), rfl, rfl⟩

def OA.prod {S T : Type} (O1 : OA S) (O2 : OA T) : OA (S × T) where
  R := O1.R × O2.R
  c i x := (O1.c i x.1, O2.c i x.2)
  det i j hij x y h1 h2 :=
    Prod.ext (O1.det i j hij _ _ (congrArg Prod.fst h1) (congrArg Prod.fst h2))
      (O2.det i j hij _ _ (congrArg Prod.snd h1) (congrArg Prod.snd h2))
  surj a b := by
    obtain ⟨x1, h1, h1'⟩ := O1.surj a.1 b.1
    obtain ⟨x2, h2, h2'⟩ := O2.surj a.2 b.2
    exact ⟨(x1, x2), Prod.ext h1 h2, Prod.ext h1' h2'⟩

theorem lin_det {K : Type} [CommRing K] (a b a' b' : K) (h : IsUnit (a * b' - a' * b))
    (x y x' y' : K) (h1 : a * x + b * y = a * x' + b * y') (h2 : a' * x + b' * y = a' * x' + b' * y') :
    x = x' ∧ y = y' := by
  constructor
  · have e : (a * b' - a' * b) * (x - x') = 0 := by linear_combination b' * h1 - b * h2
    exact sub_eq_zero.mp ((h.mul_right_eq_zero).mp e)
  · have e : (a * b' - a' * b) * (y - y') = 0 := by linear_combination a * h2 - a' * h1
    exact sub_eq_zero.mp ((h.mul_right_eq_zero).mp e)

def linOA (K : Type) [CommRing K] (a2 b2 a3 b3 : K) (u1 : IsUnit a2) (u2 : IsUnit b2)
    (u3 : IsUnit a3) (u4 : IsUnit b3) (u5 : IsUnit (a2 * b3 - a3 * b2)) : OA K where
  R := K × K
  c i p := ![1, 0, a2, a3] i * p.1 + ![0, 1, b2, b3] i * p.2
  det i j hij := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ e1 e2
    suffices h : x = x' ∧ y = y' by obtain ⟨rfl, rfl⟩ := h; rfl
    refine lin_det _ _ _ _ ?_ x y x' y' e1 e2
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp
    all_goals first
      | exact u1 | exact u2 | exact u3 | exact u4 | exact u5
      | exact u1.neg | exact u2.neg | exact u3.neg | exact u4.neg
      | (have := u5.neg; ring_nf at this ⊢; exact this)
  surj a b := ⟨(a, b), by simp, by simp⟩

theorem isUnit_two_of_odd {n : ℕ} (h : n % 2 = 1) : IsUnit (2 : ZMod n) := by
  have hc : Nat.Coprime 2 n := by
    show Nat.gcd 2 n = 1
    rw [Nat.gcd_rec, h]; rfl
  have : IsUnit ((2 : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).2 hc
  simpa using this

def oddOA (n : ℕ) (h : n % 2 = 1) : OA (ZMod n) :=
  linOA (ZMod n) 1 1 1 (-1) isUnit_one isUnit_one isUnit_one isUnit_one.neg
    (by have := (isUnit_two_of_odd h).neg; ring_nf at this ⊢; exact this)

theorem mols_odd (n : ℕ) (h : n % 2 = 1) : Nonempty (MOLS n) := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨(oddOA n h).toMOLS (Fintype.equivFinOfCardEq (ZMod.card n))⟩

theorem mols_mul {a b : ℕ} (M1 : MOLS a) (M2 : MOLS b) : Nonempty (MOLS (a * b)) :=
  ⟨((ofMOLS M1).prod (ofMOLS M2)).toMOLS finProdFinEquiv⟩

end MX

-- ===== E2.lean =====
namespace MX

def dig (N k : ℕ) : ℕ := N / 16 ^ k % 16

def tf (n : ℕ) (hn : 0 < n) (NP NQ : ℕ) (p : Fin n × Fin n) : Fin n × Fin n :=
  (⟨dig NP (p.1.val * n + p.2.val) % n, Nat.mod_lt _ hn⟩, ⟨dig NQ (p.1.val * n + p.2.val) % n, Nat.mod_lt _ hn⟩)

def mkT (n : ℕ) (hn : 0 < n) (NP NQ NR NC : ℕ)
    (h0 : ∀ p, tf n hn NR NC (tf n hn NP NQ p) = p)
    (h1 : ∀ r, Function.Injective fun c => (tf n hn NP NQ (r, c)).1)
    (h2 : ∀ r, Function.Injective fun c => (tf n hn NP NQ (r, c)).2)
    (h3 : ∀ c, Function.Injective fun r => (tf n hn NP NQ (r, c)).1)
    (h4 : ∀ c, Function.Injective fun r => (tf n hn NP NQ (r, c)).2) : MOLS n :=
  ⟨tf n hn NP NQ, Function.LeftInverse.injective (g := tf n hn NR NC) h0, h1, h2, h3, h4⟩

def M4 : MOLS 4 := mkT 4 (by norm_num) 3607421788997419299 3468089678396326674
  3468072992197714224 3468056564453085699
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def M8 : MOLS 8 := mkT 8 (by norm_num) 514631494928646303341455936939146235248427799039887685160188751890747765264 14650829345046748877112246722012837689969094235904073787632533748873585452064
  51122203673520322882442293195780679994220456866114220401698338342804573722464 2914104635443946629862734605572771357128210270425227027869776978387848730464
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def M10 : MOLS 10 := mkT 10 (by norm_num) 1040942105455301892771634040882451813872568095867130441171589985425170171961877871074992549955490524976080603055959667075 167267742243911300048546892578361474541098348729585971427767332345865802084307145788318823724315455096073574033789060950
  1173591738148762839852866612867202862263532021379456872413084082036605761379263042511398205944561109536527730621620516200 1347278715759167927227605530026937676641347617682302347844719855041262404203526402696731588736113193936812932946427155075
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def M14 : MOLS 14 := mkT 14 (by norm_num) 22199942270719811057654877839803569676220495089394616178734104373353978555460911369489721019061149970028361778625474994043859933187400863660102202299277515814351023776172123766137887113907524536540653232564661684778276652706018699493524 77691990756037286633725129812444848127043405220608409098424805626998943868224954092781975328905378674163897608577132922405553066622047750029633224173515988675659484911773960698581845068127477885835030018248692070656880197181530652881424
  70203557097149506248664598590979894158351691469839417306886808779305910913205194303643792031575307278827127964861839643961972659269701309918111890044731146503153438700827218003054258480978446020693208381918024656021829762161168060461274 22668042042778419995913555707031085348483953816930549769081385911660918329209434738016220690037585895332061761465080715664251783980935541266872026058403496893976505401537590445869661601478573946642689182486375093639648954118508016738949
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end MX

-- ===== E3.lean =====
namespace MX

def P4 : Fin 4 → Fin 4 → Fin 4 := ![![3, 2, 1, 0], ![2, 3, 0, 1], ![1, 0, 3, 2], ![0, 1, 2, 3]]
def Q4 : Fin 4 → Fin 4 → Fin 4 := ![![2, 1, 3, 0], ![3, 0, 2, 1], ![0, 3, 1, 2], ![1, 2, 0, 3]]
def T4 (k : Fin 4) (a b : Fin 4) : Fin 4 := ![a, b, P4 a b, Q4 a b] k

theorem T4_det : ∀ (i j : Fin 4), i ≠ j → ∀ a b a' b' : Fin 4, T4 i a b = T4 i a' b' →
    T4 j a b = T4 j a' b' → a = a' ∧ b = b' := by decide

theorem T4_33 : ∀ k, T4 k 3 3 = 3 := by decide

theorem T4_0 (a b : Fin 4) : T4 0 a b = a := rfl
theorem T4_1 (a b : Fin 4) : T4 1 a b = b := rfl

inductive WRow (t u : ℕ) where
  | A : ZMod t → ZMod t → ZMod 3 → ZMod 3 → WRow t u
  | B : ZMod t → ZMod t → Fin 4 → Fin 4 → WRow t u
  | C : ZMod u → ZMod u → WRow t u

def zz {t : ℕ} (x y : ZMod t) : ZMod t := x + 3 * y

def WRow.valid {t u : ℕ} : WRow t u → Prop
  | .A x y _ _ => u ≤ (zz x y).val
  | .B x y a b => (zz x y).val < u ∧ ¬ (a = 3 ∧ b = 3)
  | .C _ _ => True

def lin (K : Type) [CommRing K] (k : Fin 4) (x y : K) : K := ![1, 0, 1, 1] k * x + ![0, 1, 1, 2] k * y
def linC {u : ℕ} (k : Fin 4) (x y : ZMod u) : ZMod u := ![1, 0, 1, 1] k * x + ![0, 1, 1, -1] k * y
def back (v : Fin 4) : ZMod 3 := (v.val : ZMod 3)

def WRow.coord {t u : ℕ} (k : Fin 4) : WRow t u → (ZMod t × ZMod 3) ⊕ ZMod u
  | .A x y a b => Sum.inl (lin (ZMod t) k x y, lin (ZMod 3) k a b)
  | .B x y a b => if (T4 k a b).val < 3 then Sum.inl (lin (ZMod t) k x y, back (T4 k a b))
      else Sum.inr (((zz x y).val : ℕ) : ZMod u)
  | .C h h' => Sum.inr (linC k h h')

theorem lin_det' {K : Type} [CommRing K] (h2 : IsUnit (2 : K)) (i j : Fin 4) (hij : i ≠ j)
    (x y x' y' : K) (e1 : lin K i x y = lin K i x' y') (e2 : lin K j x y = lin K j x' y') :
    x = x' ∧ y = y' := by
  have := (linOA K 1 1 1 2 isUnit_one isUnit_one isUnit_one h2 (by norm_num)).det i j hij (x, y) (x', y') e1 e2
  exact Prod.mk.inj this

theorem linC_det {u : ℕ} (hu : u % 2 = 1) (i j : Fin 4) (hij : i ≠ j)
    (x y x' y' : ZMod u) (e1 : linC i x y = linC i x' y') (e2 : linC j x y = linC j x' y') :
    x = x' ∧ y = y' := by
  have := (oddOA u hu).det i j hij (x, y) (x', y') e1 e2
  exact Prod.mk.inj this

theorem zz_det {t : ℕ} (h2 : IsUnit (2 : ZMod t)) (h3 : IsUnit (3 : ZMod t)) (i : Fin 4)
    (x y x' y' : ZMod t) (e1 : lin (ZMod t) i x y = lin (ZMod t) i x' y') (e2 : zz x y = zz x' y') :
    x = x' ∧ y = y' := by
  unfold zz at e2
  have e2' : 1 * x + 3 * y = 1 * x' + 3 * y' := by simpa using e2
  unfold lin at e1
  fin_cases i <;> simp at e1
  · exact lin_det 1 0 1 3 (by norm_num; exact h3) x y x' y' (by simpa using e1) e2'
  · exact lin_det 0 1 1 3 (by norm_num) x y x' y' (by simpa using e1) e2'
  · exact lin_det 1 1 1 3 (by norm_num; exact h2) x y x' y' (by simpa using e1) e2'
  · exact lin_det 1 2 1 3 (by norm_num) x y x' y' (by simpa using e1) e2'

theorem back_inj {v w : Fin 4} (hv : v.val < 3) (hw : w.val < 3) (h : back v = back w) : v = w := by
  have := congrArg ZMod.val h
  simp only [back, ZMod.val_natCast] at this
  exact Fin.ext (by omega)

theorem zcast_inj {t u : ℕ} [NeZero t] {a b : ZMod t} (ha : a.val < u) (hb : b.val < u)
    (h : ((a.val : ℕ) : ZMod u) = ((b.val : ℕ) : ZMod u)) : a = b := by
  have := congrArg ZMod.val h
  simp only [ZMod.val_natCast] at this
  exact ZMod.val_injective t (by rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact this)

theorem T4_eq3 {v : Fin 4} (h : ¬ v.val < 3) : v = 3 := Fin.ext (by have := v.isLt; simp; omega)

theorem B_not_both {a b : Fin 4} (hab : ¬ (a = 3 ∧ b = 3)) {i j : Fin 4} (hij : i ≠ j)
    (hi : ¬ (T4 i a b).val < 3) (hj : ¬ (T4 j a b).val < 3) : False := by
  apply hab
  have := T4_det i j hij a b 3 3 (by rw [T4_33, T4_eq3 hi]) (by rw [T4_33, T4_eq3 hj])
  exact this

section
variable {t u : ℕ} [NeZero t] [NeZero u]

theorem wdet (h2 : IsUnit (2 : ZMod t)) (h3 : IsUnit (3 : ZMod t)) (hu : u % 2 = 1)
    (i j : Fin 4) (hij : i ≠ j) (ρ ρ' : WRow t u) (hρ : ρ.valid) (hρ' : ρ'.valid)
    (e1 : ρ.coord i = ρ'.coord i) (e2 : ρ.coord j = ρ'.coord j) : ρ = ρ' := by
  have h23 : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  cases ρ with
  | A x y a b =>
    cases ρ' with
    | A x' y' a' b' =>
      simp only [WRow.coord, Sum.inl.injEq, Prod.mk.injEq] at e1 e2
      obtain ⟨rfl, rfl⟩ := lin_det' h2 i j hij x y x' y' e1.1 e2.1
      obtain ⟨rfl, rfl⟩ := lin_det' h23 i j hij a b a' b' e1.2 e2.2
      rfl
    | B x' y' a' b' =>
      simp only [WRow.coord] at e1 e2
      split_ifs at e1 e2 <;> simp only [Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq] at e1 e2
      obtain ⟨rfl, rfl⟩ := lin_det' h2 i j hij x y x' y' e1.1 e2.1
      simp only [WRow.valid] at hρ hρ'
      omega
    | C h h' => simp [WRow.coord] at e1
  | B x y a b =>
    cases ρ' with
    | A x' y' a' b' =>
      simp only [WRow.coord] at e1 e2
      split_ifs at e1 e2 <;> simp only [Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq] at e1 e2
      obtain ⟨rfl, rfl⟩ := lin_det' h2 i j hij x y x' y' e1.1 e2.1
      simp only [WRow.valid] at hρ hρ'
      omega
    | B x' y' a' b' =>
      simp only [WRow.valid] at hρ hρ'
      simp only [WRow.coord] at e1 e2
      by_cases c1 : (T4 i a b).val < 3 <;> by_cases c2 : (T4 j a b).val < 3 <;>
        by_cases c3 : (T4 i a' b').val < 3 <;> by_cases c4 : (T4 j a' b').val < 3 <;>
        simp only [c1, c2, c3, c4, if_true, if_false, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
          reduceCtorEq] at e1 e2
      · obtain ⟨rfl, rfl⟩ := lin_det' h2 i j hij x y x' y' e1.1 e2.1
        obtain ⟨rfl, rfl⟩ := T4_det i j hij a b a' b' (back_inj c1 c3 e1.2) (back_inj c2 c4 e2.2)
        rfl
      · obtain ⟨rfl, rfl⟩ := zz_det h2 h3 i x y x' y' e1.1 (zcast_inj hρ.1 hρ'.1 e2)
        obtain ⟨rfl, rfl⟩ := T4_det i j hij a b a' b' (back_inj c1 c3 e1.2)
          (by rw [T4_eq3 c2, T4_eq3 c4])
        rfl
      · obtain ⟨rfl, rfl⟩ := zz_det h2 h3 j x y x' y' e2.1 (zcast_inj hρ.1 hρ'.1 e1)
        obtain ⟨rfl, rfl⟩ := T4_det i j hij a b a' b' (by rw [T4_eq3 c1, T4_eq3 c3])
          (back_inj c2 c4 e2.2)
        rfl
      · exact (B_not_both hρ.2 hij c1 c2).elim
    | C h h' =>
      simp only [WRow.valid] at hρ
      simp only [WRow.coord] at e1 e2
      by_cases c1 : (T4 i a b).val < 3 <;> by_cases c2 : (T4 j a b).val < 3 <;>
        simp only [c1, c2, if_true, if_false, reduceCtorEq] at e1 e2
      exact (B_not_both hρ.2 hij c1 c2).elim
  | C h h' =>
    cases ρ' with
    | A x' y' a' b' => simp [WRow.coord] at e1
    | B x' y' a' b' =>
      simp only [WRow.valid] at hρ'
      simp only [WRow.coord] at e1 e2
      by_cases c1 : (T4 i a' b').val < 3 <;> by_cases c2 : (T4 j a' b').val < 3 <;>
        simp only [c1, c2, if_true, if_false, reduceCtorEq] at e1 e2
      exact (B_not_both hρ'.2 hij c1 c2).elim
    | C g g' =>
      simp only [WRow.coord, Sum.inr.injEq] at e1 e2
      obtain ⟨rfl, rfl⟩ := linC_det hu i j hij h h' g g' e1 e2
      rfl

end


section
variable {t u : ℕ} [NeZero t] [NeZero u]

def emb (a : ZMod 3) : Fin 4 := ⟨a.val, lt_trans (ZMod.val_lt a) (by norm_num)⟩

theorem back_emb (a : ZMod 3) : back (emb a) = a := by simp [back, emb]
theorem emb_lt (a : ZMod 3) : (emb a).val < 3 := ZMod.val_lt a
theorem emb_ne3 (a : ZMod 3) : emb a ≠ 3 := fun h => by
  have h1 := congrArg Fin.val h
  have h2 := ZMod.val_lt a
  simp [emb] at h1
  omega

theorem lin0 {K : Type} [CommRing K] (x y : K) : lin K 0 x y = x := by simp [lin]
theorem lin1 {K : Type} [CommRing K] (x y : K) : lin K 1 x y = y := by simp [lin]
theorem linC0 (x y : ZMod u) : linC 0 x y = x := by simp [linC]
theorem linC1 (x y : ZMod u) : linC 1 x y = y := by simp [linC]
theorem three_lt : ¬ ((3 : Fin 4).val < 3) := by decide

theorem wsurj (h3 : IsUnit (3 : ZMod t)) (hut : u ≤ t) (a b : (ZMod t × ZMod 3) ⊕ ZMod u) :
    ∃ ρ : WRow t u, ρ.valid ∧ ρ.coord 0 = a ∧ ρ.coord 1 = b := by
  rcases a with ⟨x, α⟩ | h <;> rcases b with ⟨y, β⟩ | h'
  · by_cases hz : (zz x y).val < u
    · refine ⟨.B x y (emb α) (emb β), ⟨hz, fun h => emb_ne3 α h.1⟩, ?_, ?_⟩
      · simp only [WRow.coord, T4_0, emb_lt, if_true, lin0, back_emb]
      · simp only [WRow.coord, T4_1, emb_lt, if_true, lin1, back_emb]
    · refine ⟨.A x y α β, by simp only [WRow.valid]; omega, ?_, ?_⟩
      · simp only [WRow.coord, lin0]
      · simp only [WRow.coord, lin1]
  · set y : ZMod t := ↑(h3.unit⁻¹) * ((h'.val : ZMod t) - x) with hy
    have hzz : zz x y = (h'.val : ZMod t) := by
      simp only [zz, hy]; rw [← mul_assoc, IsUnit.mul_val_inv]; ring
    have hlt : h'.val < u := ZMod.val_lt h'
    have hv : (zz x y).val = h'.val := by rw [hzz, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    refine ⟨.B x y (emb α) 3, ⟨by omega, fun h => emb_ne3 α h.1⟩, ?_, ?_⟩
    · simp only [WRow.coord, T4_0, emb_lt, if_true, lin0, back_emb]
    · simp only [WRow.coord, T4_1, three_lt, if_false, hv, ZMod.natCast_zmod_val]
  · set x : ZMod t := (h.val : ZMod t) - 3 * y with hx
    have hzz : zz x y = (h.val : ZMod t) := by simp only [zz, hx]; ring
    have hlt : h.val < u := ZMod.val_lt h
    have hv : (zz x y).val = h.val := by rw [hzz, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    refine ⟨.B x y 3 (emb β), ⟨by omega, fun h => emb_ne3 β h.2⟩, ?_, ?_⟩
    · simp only [WRow.coord, T4_0, three_lt, if_false, hv, ZMod.natCast_zmod_val]
    · simp only [WRow.coord, T4_1, emb_lt, if_true, lin1, back_emb]
  · exact ⟨.C h h', trivial, by simp only [WRow.coord, linC0], by simp only [WRow.coord, linC1]⟩

def wOA (h2 : IsUnit (2 : ZMod t)) (h3 : IsUnit (3 : ZMod t)) (hu : u % 2 = 1) (hut : u ≤ t) :
    OA ((ZMod t × ZMod 3) ⊕ ZMod u) where
  R := {ρ : WRow t u // ρ.valid}
  c k ρ := ρ.1.coord k
  det i j hij ρ ρ' e1 e2 := Subtype.ext (wdet h2 h3 hu i j hij ρ.1 ρ'.1 ρ.2 ρ'.2 e1 e2)
  surj a b := by
    obtain ⟨ρ, hv, h0, h1⟩ := wsurj h3 hut a b
    exact ⟨⟨ρ, hv⟩, h0, h1⟩

end

theorem mols_wilson (t u : ℕ) (ht : t % 6 = 1 ∨ t % 6 = 5) (hu : u % 2 = 1) (hut : u ≤ t) :
    Nonempty (MOLS (3 * t + u)) := by
  have : NeZero t := ⟨by omega⟩
  have : NeZero u := ⟨by omega⟩
  have h2 : IsUnit (2 : ZMod t) := isUnit_two_of_odd (by omega)
  have h3 : IsUnit (3 : ZMod t) := by
    have hc : Nat.Coprime 3 t := by
      show Nat.gcd 3 t = 1
      rw [Nat.gcd_rec]
      rcases (by omega : t % 3 = 1 ∨ t % 3 = 2) with h | h <;> rw [h] <;> rfl
    have := (ZMod.isUnit_iff_coprime 3 t).2 hc
    simpa using this
  have hcard : Fintype.card ((ZMod t × ZMod 3) ⊕ ZMod u) = 3 * t + u := by
    simp [ZMod.card]; ring
  exact ⟨(wOA h2 h3 hu hut).toMOLS (Fintype.equivFinOfCardEq hcard)⟩

end MX

-- ===== E5.lean =====
namespace MX

theorem mols_zero : Nonempty (MOLS 0) :=
  ⟨⟨id, Function.injective_id, fun r => r.elim0, fun r => r.elim0, fun c => c.elim0, fun c => c.elim0⟩⟩

theorem no2 : ¬ Nonempty (MOLS 2) := by
  rintro ⟨M⟩
  have key : ∀ a b c d e f : Fin 2, c ≠ a → d ≠ b → e ≠ a → f ≠ b → (c, d) = (e, f) := by
    decide
  have h := key (M.f (0, 0)).1 (M.f (0, 0)).2 (M.f (0, 1)).1 (M.f (0, 1)).2 (M.f (1, 0)).1 (M.f (1, 0)).2
    (fun h => absurd (M.r₁_inj 0 h) (by decide))
    (fun h => absurd (M.r₂_inj 0 h) (by decide))
    (fun h => absurd (M.c₁_inj 0 h) (by decide))
    (fun h => absurd (M.c₂_inj 0 h) (by decide))
  have := M.f_inj (by simpa using h)
  simp at this

theorem choose_t (n : ℕ) (h4 : n % 4 = 2) (h18 : 18 ≤ n) (h30 : n ≠ 30) :
    ∃ t, (t % 6 = 1 ∨ t % 6 = 5) ∧ 3 * t ≤ n ∧ n ≤ 4 * t := by
  by_cases hn : 48 ≤ n
  · rcases (by omega : n / 3 % 6 = 0 ∨ n / 3 % 6 = 1 ∨ n / 3 % 6 = 2 ∨ n / 3 % 6 = 3 ∨
        n / 3 % 6 = 4 ∨ n / 3 % 6 = 5) with h | h | h | h | h | h
    · exact ⟨n / 3 - 1, by omega, by omega, by omega⟩
    · exact ⟨n / 3, by omega, by omega, by omega⟩
    · exact ⟨n / 3 - 1, by omega, by omega, by omega⟩
    · exact ⟨n / 3 - 2, by omega, by omega, by omega⟩
    · exact ⟨n / 3 - 3, by omega, by omega, by omega⟩
    · exact ⟨n / 3, by omega, by omega, by omega⟩
  · interval_cases n <;>
      first
      | (exfalso; omega)
      | exact ⟨5, by decide⟩
      | exact ⟨7, by decide⟩
      | exact ⟨11, by decide⟩
      | exact ⟨13, by decide⟩

theorem exists_mols : ∀ n, n ≠ 2 → n ≠ 6 → Nonempty (MOLS n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h2 h6
  rcases Nat.even_or_odd n with he | ho
  · rcases (by rcases he with ⟨k, hk⟩; omega : n % 4 = 0 ∨ n % 4 = 2) with h4 | h4
    · by_cases hn0 : n = 0
      · subst hn0; exact mols_zero
      obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
      by_cases hk2 : k = 2
      · subst hk2; exact ⟨M8⟩
      by_cases hk6 : k = 6
      · subst hk6
        obtain ⟨M3⟩ := mols_odd 3 rfl
        have := mols_mul M8 M3
        exact this
      obtain ⟨Mk⟩ := ih k (by omega) hk2 hk6
      exact mols_mul M4 Mk
    · by_cases h10 : n = 10
      · subst h10; exact ⟨M10⟩
      by_cases h14 : n = 14
      · subst h14; exact ⟨M14⟩
      by_cases h30 : n = 30
      · subst h30
        obtain ⟨M3⟩ := mols_odd 3 rfl
        have := mols_mul M3 M10
        exact this
      obtain ⟨t, ht, h1, h2'⟩ := choose_t n h4 (by omega) h30
      have := mols_wilson t (n - 3 * t) ht (by omega) (by omega)
      rwa [show 3 * t + (n - 3 * t) = n by omega] at this
  · exact mols_odd n (Nat.odd_iff.mp ho)

end MX

theorem solution {n : ℕ} : Nonempty (MOLS n) ↔ n ≠ 2 ∧ n ≠ 6 := by
  constructor
  · intro h
    refine ⟨fun h2 => ?_, fun h6 => ?_⟩
    · subst h2; exact MX.no2 h
    · subst h6; exact S6.no6 h
  · rintro ⟨h2, h6⟩
    exact MX.exists_mols n h2 h6
