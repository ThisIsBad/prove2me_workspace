import Mathlib
import Definitions.Def_DotySW_Deranged_sigma

namespace Gb14

variable {V : Type*}

def zwalk (α β : V → V) (u : V) : ℕ → V
  | 0 => u
  | t + 1 => if t % 2 = 0 then α (zwalk α β u t) else β (zwalk α β u t)

theorem zwalk_succ (α β : V → V) (u : V) (t : ℕ) :
    zwalk α β u (t + 1) = if t % 2 = 0 then α (zwalk α β u t) else β (zwalk α β u t) := rfl

theorem zwalk_zero (α β : V → V) (u : V) : zwalk α β u 0 = u := rfl

theorem zwalk_two_mul (α β : V → V) (u : V) (j : ℕ) :
    zwalk α β u (2 * j) = (β ∘ α)^[j] u := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, zwalk_succ, zwalk_succ]
    have h1 : ¬ ((2 * j + 1) % 2 = 0) := by omega
    have h0 : (2 * j) % 2 = 0 := by omega
    rw [if_neg h1, if_pos h0, ih, Function.iterate_succ_apply']
    rfl

theorem abstract_main [Fintype V] [DecidableEq V] (α β : V → V)
    (hα : Function.Involutive α) (hβ : Function.Involutive β)
    (hfix : ∀ x, ¬ (α x = x ∧ β x = x)) (ψ : V → Bool)
    (hψα : ∀ x, α x ≠ x → ψ (α x) = !ψ x) (hψβ : ∀ x, β x ≠ x → ψ (β x) = !ψ x)
    (R : V → V → Prop) (hR : ∀ x y, R x y → y = α x ∨ y = β x)
    (hRα : ∀ x, α x ≠ x → R x (α x)) (hRβ : ∀ x, β x ≠ x → R x (β x))
    (u : V) (hu : β u = u) :
    ∃ v, v ≠ u ∧ (α v = v ∨ β v = v) ∧ Relation.ReflTransGen R u v ∧
      (β v = v → ψ v = !ψ u) ∧ (α v = v → ψ v = ψ u) ∧
      ∀ w, Relation.ReflTransGen R u w → (α w = w ∨ β w = w) → w = u ∨ w = v := by
  classical
  set w := zwalk α β u with hw
  have hw0 : w 0 = u := rfl
  have hwS : ∀ t, w (t + 1) = if t % 2 = 0 then α (w t) else β (w t) := fun t => rfl
  have hαu : α u ≠ u := fun h => hfix u ⟨h, hu⟩
  -- existence of a return
  have hex : ∃ t, 1 ≤ t ∧ (α (w t) = w t ∨ β (w t) = w t) := by
    let π : Equiv.Perm V :=
      (Function.Involutive.toPerm α hα).trans (Function.Involutive.toPerm β hβ)
    have hπ : ∀ j, (π ^ j) u = w (2 * j) := by
      intro j
      rw [hw, zwalk_two_mul, ← Equiv.Perm.iterate_eq_pow]
      rfl
    have hp0 : 0 < orderOf π := orderOf_pos π
    have h2p : w (2 * orderOf π) = u := by
      rw [← hπ, pow_orderOf_eq_one]; rfl
    obtain ⟨q, hq⟩ : ∃ q, 2 * orderOf π = q + 1 := ⟨2 * orderOf π - 1, by omega⟩
    have hq2 : ¬ (q % 2 = 0) := by omega
    rw [hq, hwS, if_neg hq2] at h2p
    have hwq : w q = u := by rw [← hu, ← h2p, hβ]
    exact ⟨q, by omega, Or.inr (by rw [hwq, hu])⟩
  obtain ⟨hT1, hTfix⟩ := Nat.find_spec hex
  have hTmin : ∀ t, 1 ≤ t → t < Nat.find hex → ¬ (α (w t) = w t ∨ β (w t) = w t) := by
    intro t h1 h2 h3
    exact Nat.find_min hex h2 ⟨h1, h3⟩
  set T := Nat.find hex with hTdef
  have hmove : ∀ t, t < T → (t % 2 = 0 → α (w t) ≠ w t) ∧ (t % 2 = 1 → β (w t) ≠ w t) := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      exact ⟨fun _ => by rw [hw0]; exact hαu, fun h => by omega⟩
    · have := hTmin t hpos ht
      push Not at this
      exact ⟨fun _ => this.1, fun _ => this.2⟩
  have hpar : ∀ t, t ≤ T → ψ (w t) = if t % 2 = 0 then ψ u else !ψ u := by
    intro t
    induction t with
    | zero => intro _; rw [hw0]; simp
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      obtain ⟨m1, m2⟩ := hmove t (by omega)
      rw [hwS]
      by_cases h : t % 2 = 0
      · rw [if_pos h, hψα _ (m1 h), ih', if_pos h, if_neg (by omega)]
      · have h' : t % 2 = 1 := by omega
        rw [if_neg h, hψβ _ (m2 h'), ih', if_neg h, if_pos (by omega)]
        simp
  have hTodd : T % 2 = 1 → β (w T) = w T ∧ α (w T) ≠ w T := by
    intro hTo
    obtain ⟨q, hq⟩ : ∃ q, T = q + 1 := ⟨T - 1, by omega⟩
    have hq0 : q % 2 = 0 := by omega
    have hwT : w T = α (w q) := by rw [hq, hwS, if_pos hq0]
    have hna : α (w T) ≠ w T := by
      intro h
      have h1 : α (w q) = w q := by
        have : w q = α (w T) := by rw [hwT, hα]
        rw [← hwT, this, h]
      exact (hmove q (by omega)).1 hq0 h1
    refine ⟨?_, hna⟩
    rcases hTfix with h | h
    · exact absurd h hna
    · exact h
  have hTeven : T % 2 = 0 → α (w T) = w T ∧ β (w T) ≠ w T := by
    intro hTe
    obtain ⟨q, hq⟩ : ∃ q, T = q + 1 := ⟨T - 1, by omega⟩
    have hq1 : q % 2 = 1 := by omega
    have hwT : w T = β (w q) := by rw [hq, hwS, if_neg (by omega)]
    have hnb : β (w T) ≠ w T := by
      intro h
      have h1 : β (w q) = w q := by
        have : w q = β (w T) := by rw [hwT, hβ]
        rw [← hwT, this, h]
      exact (hmove q (by omega)).2 hq1 h1
    refine ⟨?_, hnb⟩
    rcases hTfix with h | h
    · exact h
    · exact absurd h hnb
  have hreach : ∀ t, Relation.ReflTransGen R u (w t) := by
    intro t
    induction t with
    | zero => exact Relation.ReflTransGen.refl
    | succ t ih =>
      rw [hwS]
      split_ifs with h
      · by_cases hm : α (w t) = w t
        · rw [hm]; exact ih
        · exact ih.tail (hRα _ hm)
      · by_cases hm : β (w t) = w t
        · rw [hm]; exact ih
        · exact ih.tail (hRβ _ hm)
  have hαmem : ∀ t, t ≤ T → ∃ t', t' ≤ T ∧ α (w t) = w t' := by
    intro t ht
    by_cases h : t % 2 = 0
    · rcases Nat.lt_or_ge t T with hlt | hge
      · exact ⟨t + 1, by omega, by rw [hwS, if_pos h]⟩
      · have hTt : t = T := le_antisymm ht hge
        exact ⟨t, ht, by rw [hTt] at h ⊢; exact (hTeven h).1⟩
    · obtain ⟨q, hq⟩ : ∃ q, t = q + 1 := ⟨t - 1, by omega⟩
      have hq0 : q % 2 = 0 := by omega
      refine ⟨q, by omega, ?_⟩
      rw [hq, hwS, if_pos hq0, hα]
  have hβmem : ∀ t, t ≤ T → ∃ t', t' ≤ T ∧ β (w t) = w t' := by
    intro t ht
    by_cases h : t % 2 = 1
    · rcases Nat.lt_or_ge t T with hlt | hge
      · exact ⟨t + 1, by omega, by rw [hwS, if_neg (by omega)]⟩
      · have hTt : t = T := le_antisymm ht hge
        exact ⟨t, ht, by rw [hTt] at h ⊢; exact (hTodd h).1⟩
    · rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        exact ⟨0, by omega, by rw [hw0, hu]⟩
      · obtain ⟨q, hq⟩ : ∃ q, t = q + 1 := ⟨t - 1, by omega⟩
        have hq1 : ¬ (q % 2 = 0) := by omega
        refine ⟨q, by omega, ?_⟩
        rw [hq, hwS, if_neg hq1, hβ]
  have hclos : ∀ y, Relation.ReflTransGen R u y → ∃ t, t ≤ T ∧ y = w t := by
    intro y hy
    induction hy with
    | refl => exact ⟨0, by omega, hw0.symm⟩
    | tail _ hbc ih =>
      obtain ⟨t, ht, rfl⟩ := ih
      rcases hR _ _ hbc with h | h
      · obtain ⟨t', ht', e⟩ := hαmem t ht
        exact ⟨t', ht', h.trans e⟩
      · obtain ⟨t', ht', e⟩ := hβmem t ht
        exact ⟨t', ht', h.trans e⟩
  refine ⟨w T, ?_, hTfix, hreach T, ?_, ?_, ?_⟩
  · intro heq
    by_cases h : T % 2 = 1
    · have := hpar T le_rfl
      rw [if_neg (by omega), heq] at this
      cases hψu : ψ u <;> simp [hψu] at this
    · have := (hTeven (by omega)).1
      rw [heq] at this
      exact hαu this
  · intro hb
    by_cases h : T % 2 = 1
    · have := hpar T le_rfl
      rw [if_neg (by omega)] at this
      exact this
    · exact absurd hb (hTeven (by omega)).2
  · intro ha
    by_cases h : T % 2 = 0
    · have := hpar T le_rfl
      rw [if_pos h] at this
      exact this
    · exact absurd ha (hTodd (by omega)).2
  · intro y hy hfy
    obtain ⟨t, ht, rfl⟩ := hclos y hy
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0; left; exact hw0
    · rcases Nat.lt_or_ge t T with hlt | hge
      · exact absurd hfy (hTmin t hpos hlt)
      · right; rw [le_antisymm ht hge]

end Gb14

namespace Gb14
open WalledBrauer.Blocks

variable {N : ℕ}

def unTop (v : Fin 3 × Fin N) : Node N := if v.1 = 0 then Sum.inl v.2 else Sum.inr v.2
def unBot (v : Fin 3 × Fin N) : Node N := if v.1 = 2 then Sum.inr v.2 else Sum.inl v.2
def unOuter (v : Fin 3 × Fin N) : Node N := if v.1 = 0 then Sum.inl v.2 else Sum.inr v.2

theorem unTop_embTop (x : Node N) : unTop (embTop x) = x := by
  cases x <;> simp [unTop, embTop]
theorem unBot_embBot (x : Node N) : unBot (embBot x) = x := by
  cases x <;> simp [unBot, embBot]
theorem unOuter_embOuter (x : Node N) : unOuter (embOuter x) = x := by
  cases x <;> simp [unOuter, embOuter]
theorem embTop_ne_two (x : Node N) : (embTop x).1 ≠ 2 := by
  cases x <;> simp [embTop]
theorem embBot_ne_zero (x : Node N) : (embBot x).1 ≠ 0 := by
  cases x <;> simp [embBot]
theorem embOuter_ne_one (x : Node N) : (embOuter x).1 ≠ 1 := by
  cases x <;> simp [embOuter]
theorem embTop_unTop (v : Fin 3 × Fin N) (h : v.1 ≠ 2) : embTop (unTop v) = v := by
  rcases v with ⟨a, b⟩
  fin_cases a <;> simp_all [unTop, embTop]
theorem embBot_unBot (v : Fin 3 × Fin N) (h : v.1 ≠ 0) : embBot (unBot v) = v := by
  rcases v with ⟨a, b⟩
  fin_cases a <;> simp_all [unBot, embBot]
theorem embOuter_unOuter (v : Fin 3 × Fin N) (h : v.1 ≠ 1) : embOuter (unOuter v) = v := by
  rcases v with ⟨a, b⟩
  fin_cases a <;> simp_all [unOuter, embOuter]
theorem embOuter_injective : Function.Injective (embOuter (n := N)) := by
  intro x y h
  rw [← unOuter_embOuter x, h, unOuter_embOuter]
theorem embTop_injective : Function.Injective (embTop (n := N)) := by
  intro x y h
  rw [← unTop_embTop x, h, unTop_embTop]
theorem embBot_injective : Function.Injective (embBot (n := N)) := by
  intro x y h
  rw [← unBot_embBot x, h, unBot_embBot]

def αT (A : Node N → Node N) (v : Fin 3 × Fin N) : Fin 3 × Fin N :=
  if v.1 = 2 then v else embTop (A (unTop v))
def βB (B : Node N → Node N) (v : Fin 3 × Fin N) : Fin 3 × Fin N :=
  if v.1 = 0 then v else embBot (B (unBot v))

theorem αT_embTop (A : Node N → Node N) (x : Node N) : αT A (embTop x) = embTop (A x) := by
  simp [αT, embTop_ne_two, unTop_embTop]
theorem βB_embBot (B : Node N → Node N) (x : Node N) : βB B (embBot x) = embBot (B x) := by
  simp [βB, embBot_ne_zero, unBot_embBot]

theorem αT_invol (A : Node N → Node N) (hA : Function.Involutive A) :
    Function.Involutive (αT A) := by
  intro v
  by_cases h : v.1 = 2
  · simp [αT, h]
  · conv_lhs => rw [← embTop_unTop v h]
    rw [αT_embTop, αT_embTop, hA, embTop_unTop v h]
theorem βB_invol (B : Node N → Node N) (hB : Function.Involutive B) :
    Function.Involutive (βB B) := by
  intro v
  by_cases h : v.1 = 0
  · simp [βB, h]
  · conv_lhs => rw [← embBot_unBot v h]
    rw [βB_embBot, βB_embBot, hB, embBot_unBot v h]

theorem αT_fix_iff (A : Node N → Node N) (hA : ∀ x, A x ≠ x) (v : Fin 3 × Fin N) :
    αT A v = v ↔ v.1 = 2 := by
  constructor
  · intro h
    by_contra h2
    rw [← embTop_unTop v h2, αT_embTop] at h
    exact hA _ (embTop_injective h)
  · intro h; simp [αT, h]
theorem βB_fix_iff (B : Node N → Node N) (hB : ∀ x, B x ≠ x) (v : Fin 3 × Fin N) :
    βB B v = v ↔ v.1 = 0 := by
  constructor
  · intro h
    by_contra h2
    rw [← embBot_unBot v h2, βB_embBot] at h
    exact hB _ (embBot_injective h)
  · intro h; simp [βB, h]

theorem adj_imp (A B : Node N → Node N) (hA : Function.Involutive A) (hB : Function.Involutive B)
    {u v : Fin 3 × Fin N} (h : (stackGraph A B).Adj u v) : v = αT A u ∨ v = βB B u := by
  unfold stackGraph at h
  rw [SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h⟩ := h
  rcases h with (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩) | (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
  · left; rw [αT_embTop]
  · right; rw [βB_embBot]
  · left; rw [αT_embTop, hA]
  · right; rw [βB_embBot, hB]

theorem adj_α (A B : Node N → Node N) {u : Fin 3 × Fin N} (h : αT A u ≠ u) :
    (stackGraph A B).Adj u (αT A u) := by
  have hu2 : u.1 ≠ 2 := by intro h2; apply h; simp [αT, h2]
  have hu : u = embTop (unTop u) := (embTop_unTop u hu2).symm
  unfold stackGraph; rw [SimpleGraph.fromRel_adj]
  refine ⟨fun e => h e.symm, Or.inl (Or.inl ⟨unTop u, hu, ?_⟩)⟩
  simp [αT, hu2]
theorem adj_β (A B : Node N → Node N) {u : Fin 3 × Fin N} (h : βB B u ≠ u) :
    (stackGraph A B).Adj u (βB B u) := by
  have hu0 : u.1 ≠ 0 := by intro h0; apply h; simp [βB, h0]
  have hu : u = embBot (unBot u) := (embBot_unBot u hu0).symm
  unfold stackGraph; rw [SimpleGraph.fromRel_adj]
  refine ⟨fun e => h e.symm, Or.inl (Or.inr ⟨unBot u, hu, ?_⟩)⟩
  simp [βB, hu0]

def psiV (r : ℕ) (v : Fin 3 × Fin N) : Bool :=
  if v.1 = 1 then (if v.2.val < r then true else false) else (if v.2.val < r then false else true)
def chi (r : ℕ) (x : Node N) : Bool := if x.pos.val < r then !x.isNorth else x.isNorth

theorem psiV_embTop (r : ℕ) (x : Node N) : psiV r (embTop x) = chi r x := by
  cases x with
  | inl a => by_cases h : a.val < r <;> simp [psiV, embTop, chi, Node.isNorth, Node.pos, h]
  | inr a => by_cases h : a.val < r <;> simp [psiV, embTop, chi, Node.isNorth, Node.pos, h]
theorem psiV_embBot (r : ℕ) (x : Node N) : psiV r (embBot x) = !chi r x := by
  cases x with
  | inl a => by_cases h : a.val < r <;> simp [psiV, embBot, chi, Node.isNorth, Node.pos, h]
  | inr a => by_cases h : a.val < r <;> simp [psiV, embBot, chi, Node.isNorth, Node.pos, h]
theorem psiV_embOuter (r : ℕ) (x : Node N) :
    psiV r (embOuter x) = if x.isNorth then chi r x else !chi r x := by
  cases x with
  | inl a => by_cases h : a.val < r <;> simp [psiV, embOuter, chi, Node.isNorth, Node.pos, h]
  | inr a => by_cases h : a.val < r <;> simp [psiV, embOuter, chi, Node.isNorth, Node.pos, h]

theorem chi_flip_of_walled {r s : ℕ} (f : Node (r + s) → Node (r + s)) (hf : IsWalled r s f)
    (x : Node (r + s)) : chi r (f x) = !chi r x := by
  obtain ⟨h1, h2⟩ := hf x
  generalize f x = y at h1 h2 ⊢
  rcases x with a | a <;> rcases y with b | b <;>
    by_cases ha : a.val < r <;> by_cases hb : b.val < r <;>
    simp [Node.isNorth, Node.pos, chi, ha, hb] at h1 h2 ⊢

theorem walled_of_chi_flip {r s : ℕ} (f : Node (r + s) → Node (r + s))
    (hf : ∀ x, chi r (f x) = !chi r x) : IsWalled r s f := by
  intro x
  have h := hf x
  generalize f x = y at h ⊢
  rcases x with a | a <;> rcases y with b | b <;>
    by_cases ha : a.val < r <;> by_cases hb : b.val < r <;>
    simp [Node.isNorth, Node.pos, chi, ha, hb] at h ⊢

end Gb14

namespace Gb14
open WalledBrauer.Blocks

variable {N : ℕ}

theorem fixed_iff_row (A B : Node N → Node N) (hA : ∀ x, A x ≠ x) (hB : ∀ x, B x ≠ x)
    (w : Fin 3 × Fin N) : (αT A w = w ∨ βB B w = w) ↔ w.1 ≠ 1 := by
  rw [αT_fix_iff A hA, βB_fix_iff B hB]
  rcases w with ⟨a, b⟩
  fin_cases a <;> simp

theorem outer_main (r : ℕ) (A B : Node N → Node N) (hA : IsBrauerDiagram A)
    (hB : IsBrauerDiagram B)
    (hAc : ∀ x, chi r (A x) = !chi r x) (hBc : ∀ x, chi r (B x) = !chi r x)
    (u : Fin 3 × Fin N) (hu : u.1 ≠ 1) :
    ∃ v, v ≠ u ∧ v.1 ≠ 1 ∧ Relation.ReflTransGen (stackGraph A B).Adj u v ∧
      (v.1 = u.1 → psiV r v = !psiV r u) ∧ (v.1 ≠ u.1 → psiV r v = psiV r u) ∧
      ∀ w, Relation.ReflTransGen (stackGraph A B).Adj u w → w.1 ≠ 1 → w = u ∨ w = v := by
  have hAi : Function.Involutive A := fun x => (hA x).1
  have hBi : Function.Involutive B := fun x => (hB x).1
  have hAf : ∀ x, A x ≠ x := fun x => (hA x).2
  have hBf : ∀ x, B x ≠ x := fun x => (hB x).2
  have hfix : ∀ x, ¬ (αT A x = x ∧ βB B x = x) := by
    intro x ⟨h1, h2⟩
    rw [αT_fix_iff A hAf] at h1
    rw [βB_fix_iff B hBf] at h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hψα : ∀ v, αT A v ≠ v → psiV r (αT A v) = !psiV r v := by
    intro v hv
    have h2 : v.1 ≠ 2 := fun h => hv ((αT_fix_iff A hAf v).2 h)
    rw [← embTop_unTop v h2, αT_embTop, psiV_embTop, psiV_embTop, hAc]
  have hψβ : ∀ v, βB B v ≠ v → psiV r (βB B v) = !psiV r v := by
    intro v hv
    have h0 : v.1 ≠ 0 := fun h => hv ((βB_fix_iff B hBf v).2 h)
    rw [← embBot_unBot v h0, βB_embBot, psiV_embBot, psiV_embBot, hBc]
  have hrow : u.1 = 0 ∨ u.1 = 2 := by
    rcases u with ⟨a, b⟩
    fin_cases a <;> simp_all
  rcases hrow with h0 | h2
  · have hu' : βB B u = u := (βB_fix_iff B hBf u).2 h0
    obtain ⟨v, hvu, hvfix, hvr, hb, ha, huniq⟩ :=
      abstract_main (αT A) (βB B) (αT_invol A hAi) (βB_invol B hBi) hfix (psiV r) hψα hψβ
        (stackGraph A B).Adj (fun x y h => adj_imp A B hAi hBi h) (fun x h => adj_α A B h)
        (fun x h => adj_β A B h) u hu'
    have hv1 : v.1 ≠ 1 := (fixed_iff_row A B hAf hBf v).1 hvfix
    refine ⟨v, hvu, hv1, hvr, ?_, ?_, ?_⟩
    · intro h; exact hb ((βB_fix_iff B hBf v).2 (h.trans h0))
    · intro h
      apply ha
      rw [αT_fix_iff A hAf]
      rw [h0] at h
      rcases v with ⟨a, b⟩
      fin_cases a <;> simp_all
    · intro w hw hw1
      exact huniq w hw ((fixed_iff_row A B hAf hBf w).2 hw1)
  · have hu' : αT A u = u := (αT_fix_iff A hAf u).2 h2
    have hfix' : ∀ x, ¬ (βB B x = x ∧ αT A x = x) := fun x h => hfix x ⟨h.2, h.1⟩
    obtain ⟨v, hvu, hvfix, hvr, ha, hb, huniq⟩ :=
      abstract_main (βB B) (αT A) (βB_invol B hBi) (αT_invol A hAi) hfix' (psiV r) hψβ hψα
        (stackGraph A B).Adj (fun x y h => (adj_imp A B hAi hBi h).symm) (fun x h => adj_β A B h)
        (fun x h => adj_α A B h) u hu'
    have hv1 : v.1 ≠ 1 := (fixed_iff_row A B hAf hBf v).1 hvfix.symm
    refine ⟨v, hvu, hv1, hvr, ?_, ?_, ?_⟩
    · intro h; exact ha ((αT_fix_iff A hAf v).2 (h.trans h2))
    · intro h
      apply hb
      rw [βB_fix_iff B hBf]
      rw [h2] at h
      rcases v with ⟨a, b⟩
      fin_cases a <;> simp_all
    · intro w hw hw1
      exact huniq w hw ((fixed_iff_row A B hAf hBf w).2 hw1).symm

theorem bool_aux (cx cy px py nx ny : Bool) (hx : px = if nx then cx else !cx)
    (hy : py = if ny then cy else !cy) (hsame : ny = nx → py = !px)
    (hdiff : ny ≠ nx → py = px) : cy = !cx := by
  subst hx hy
  cases nx <;> cases ny <;> cases cx <;> cases cy <;> simp_all

theorem embOuter_fst_eq_iff (x y : Node N) :
    (embOuter y).1 = (embOuter x).1 ↔ y.isNorth = x.isNorth := by
  cases x <;> cases y <;> simp [embOuter, Node.isNorth]

theorem partner (r : ℕ) (A B : Node N → Node N) (hA : IsBrauerDiagram A)
    (hB : IsBrauerDiagram B)
    (hAc : ∀ x, chi r (A x) = !chi r x) (hBc : ∀ x, chi r (B x) = !chi r x) (x : Node N) :
    ∃ y, y ≠ x ∧ (stackGraph A B).Reachable (embOuter x) (embOuter y) ∧ chi r y = !chi r x ∧
      ∀ z, (stackGraph A B).Reachable (embOuter x) (embOuter z) → z = x ∨ z = y := by
  obtain ⟨v, hvu, hv1, hvr, hsame, hdiff, huniq⟩ :=
    outer_main r A B hA hB hAc hBc (embOuter x) (embOuter_ne_one x)
  obtain ⟨y, rfl⟩ : ∃ y, v = embOuter y := ⟨unOuter v, (embOuter_unOuter v hv1).symm⟩
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro h; apply hvu; rw [h]
  · rw [SimpleGraph.reachable_iff_reflTransGen]; exact hvr
  · exact bool_aux (chi r x) (chi r y) (psiV r (embOuter x)) (psiV r (embOuter y)) x.isNorth
      y.isNorth (psiV_embOuter r x) (psiV_embOuter r y)
      (fun h => hsame ((embOuter_fst_eq_iff x y).2 h))
      (fun h => hdiff (fun h' => h ((embOuter_fst_eq_iff x y).1 h')))
  · intro z hz
    rw [SimpleGraph.reachable_iff_reflTransGen] at hz
    rcases huniq _ hz (embOuter_ne_one z) with h | h
    · left; exact embOuter_injective h
    · right; exact embOuter_injective h

theorem rawComp_spec (r : ℕ) (A B : Node N → Node N) (hA : IsBrauerDiagram A)
    (hB : IsBrauerDiagram B)
    (hAc : ∀ x, chi r (A x) = !chi r x) (hBc : ∀ x, chi r (B x) = !chi r x) (x : Node N) :
    rawComp A B x ≠ x ∧ (stackGraph A B).Reachable (embOuter x) (embOuter (rawComp A B x)) ∧
    chi r (rawComp A B x) = !chi r x ∧
    ∀ z, (stackGraph A B).Reachable (embOuter x) (embOuter z) → z = x ∨ z = rawComp A B x := by
  obtain ⟨y, hyx, hr, hc, hu⟩ := partner r A B hA hB hAc hBc x
  have h : ∃ y, y ≠ x ∧ (stackGraph A B).Reachable (embOuter x) (embOuter y) := ⟨y, hyx, hr⟩
  have hy : rawComp A B x = y := by
    unfold rawComp
    rw [dif_pos h]
    obtain ⟨h1, h2⟩ := Classical.choose_spec h
    rcases hu _ h2 with h3 | h3
    · exact absurd h3 h1
    · exact h3
  rw [hy]
  exact ⟨hyx, hr, hc, hu⟩

theorem rawComp_brauer (r : ℕ) (A B : Node N → Node N) (hA : IsBrauerDiagram A)
    (hB : IsBrauerDiagram B)
    (hAc : ∀ x, chi r (A x) = !chi r x) (hBc : ∀ x, chi r (B x) = !chi r x) :
    IsBrauerDiagram (rawComp A B) := by
  intro x
  obtain ⟨h1, h2, -, -⟩ := rawComp_spec r A B hA hB hAc hBc x
  refine ⟨?_, h1⟩
  obtain ⟨-, -, -, h4⟩ := rawComp_spec r A B hA hB hAc hBc (rawComp A B x)
  rcases h4 x h2.symm with h | h
  · exact absurd h.symm h1
  · exact h.symm

theorem val_dite' {α : Type*} {P : α → Prop} (c : Prop) {inst : Decidable c} (f : α) (hf : c → P f)
    (g : Subtype P) (hc : c) : ((if h : c then ⟨f, hf h⟩ else g : Subtype P)).1 = f := by
  rw [dif_pos hc]

theorem comp_val {r s : ℕ} (D₁ D₂ : WalledDiagram r s) :
    (WalledDiagram.comp D₁ D₂).1 = rawComp D₁.1 D₂.1 := by
  have hAc := chi_flip_of_walled D₁.1 D₁.2.2
  have hBc := chi_flip_of_walled D₂.1 D₂.2.2
  have hbr := rawComp_brauer r D₁.1 D₂.1 D₁.2.1 D₂.2.1 hAc hBc
  have hw : IsWalled r s (rawComp D₁.1 D₂.1) := walled_of_chi_flip _ (fun x =>
    (rawComp_spec r D₁.1 D₂.1 D₁.2.1 D₂.2.1 hAc hBc x).2.2.1)
  have h1 : (D₁.toBrauer.comp D₂.toBrauer).1 = rawComp D₁.1 D₂.1 := by
    unfold BrauerDiagram.comp
    exact val_dite' _ _ (fun h => h) _ hbr
  unfold WalledDiagram.comp
  rw [h1]
  unfold WalledDiagram.ofPairing
  exact val_dite' _ _ (fun h => h) _ ⟨hbr, hw⟩

theorem comp_spec {r s : ℕ} (D₁ D₂ : WalledDiagram r s) (x : Node (r + s)) :
    (stackGraph D₁.1 D₂.1).Reachable (embOuter x) (embOuter ((WalledDiagram.comp D₁ D₂).1 x)) ∧
    ∀ z, (stackGraph D₁.1 D₂.1).Reachable (embOuter x) (embOuter z) →
      z = x ∨ z = (WalledDiagram.comp D₁ D₂).1 x := by
  rw [comp_val]
  obtain ⟨-, h2, -, h4⟩ := rawComp_spec r D₁.1 D₂.1 D₁.2.1 D₂.2.1
    (chi_flip_of_walled D₁.1 D₁.2.2) (chi_flip_of_walled D₂.1 D₂.2.2) x
  exact ⟨h2, h4⟩

end Gb14

namespace Gb14
open WalledBrauer.Blocks DotySW.Deranged

variable {N : ℕ}

def lab {n : ℕ} (i k j : Fin N → Fin n) (v : Fin 3 × Fin N) : Fin n :=
  if v.1 = 0 then i v.2 else if v.1 = 1 then k v.2 else j v.2

theorem lab_embTop {n : ℕ} (i k j : Fin N → Fin n) (x : Node N) :
    lab i k j (embTop x) = Sum.elim i k x := by
  cases x <;> simp [lab, embTop]
theorem lab_embBot {n : ℕ} (i k j : Fin N → Fin n) (x : Node N) :
    lab i k j (embBot x) = Sum.elim k j x := by
  cases x <;> simp [lab, embBot]
theorem lab_embOuter {n : ℕ} (i k j : Fin N → Fin n) (x : Node N) :
    lab i k j (embOuter x) = Sum.elim i j x := by
  cases x <;> simp [lab, embOuter]
theorem lab_outer {n : ℕ} (i k j : Fin N → Fin n) (v : Fin 3 × Fin N) (hv : v.1 ≠ 1) :
    lab i k j v = lab i i j v := by
  unfold lab
  by_cases h0 : v.1 = 0
  · simp [h0]
  · simp [h0, hv]

theorem cond_iff {n : ℕ} (A B : Node N → Node N) (hA : IsBrauerDiagram A)
    (hB : IsBrauerDiagram B) (i k j : Fin N → Fin n) :
    ((∀ x, Sum.elim i k x = Sum.elim i k (A x)) ∧ (∀ x, Sum.elim k j x = Sum.elim k j (B x))) ↔
      ∀ u v, (stackGraph A B).Reachable u v → lab i k j u = lab i k j v := by
  have hAi : Function.Involutive A := fun x => (hA x).1
  have hBi : Function.Involutive B := fun x => (hB x).1
  have hAf : ∀ x, A x ≠ x := fun x => (hA x).2
  have hBf : ∀ x, B x ≠ x := fun x => (hB x).2
  constructor
  · rintro ⟨h1, h2⟩ u v huv
    rw [SimpleGraph.reachable_iff_reflTransGen] at huv
    induction huv with
    | refl => rfl
    | @tail b c _ hbc ih =>
      rw [ih]
      rcases adj_imp A B hAi hBi hbc with h | h
      · rw [h]
        by_cases hb2 : b.1 = 2
        · simp [αT, hb2]
        · rw [← embTop_unTop b hb2, αT_embTop, lab_embTop, lab_embTop, h1]
      · rw [h]
        by_cases hb0 : b.1 = 0
        · simp [βB, hb0]
        · rw [← embBot_unBot b hb0, βB_embBot, lab_embBot, lab_embBot, h2]
  · intro h
    constructor
    · intro x
      rw [← lab_embTop i k j, ← lab_embTop i k j]
      apply h
      have hne : αT A (embTop x) ≠ embTop x := by
        rw [αT_embTop]; exact fun e => hAf x (embTop_injective e)
      have := adj_α A B hne
      rw [αT_embTop] at this
      exact this.reachable
    · intro x
      rw [← lab_embBot i k j, ← lab_embBot i k j]
      apply h
      have hne : βB B (embBot x) ≠ embBot x := by
        rw [βB_embBot]; exact fun e => hBf x (embBot_injective e)
      have := adj_β A B hne
      rw [βB_embBot] at this
      exact this.reachable

noncomputable def extendφ {n : ℕ} (G : SimpleGraph (Fin 3 × Fin N)) (i j : Fin N → Fin n)
    (ψ : {c : G.ConnectedComponent // ∀ v, G.connectedComponentMk v = c → v.1 = 1} → Fin n)
    (c : G.ConnectedComponent) : Fin n := by
  classical
  exact if h : (∀ v, G.connectedComponentMk v = c → v.1 = 1) then ψ ⟨c, h⟩
    else lab i i j (Classical.choose (show ∃ v, G.connectedComponentMk v = c ∧ v.1 ≠ 1 by
      push Not at h; exact h))

theorem extend_inner {n : ℕ} (G : SimpleGraph (Fin 3 × Fin N)) (i j : Fin N → Fin n)
    (ψ : {c : G.ConnectedComponent // ∀ v, G.connectedComponentMk v = c → v.1 = 1} → Fin n)
    (c : G.ConnectedComponent) (h : ∀ v, G.connectedComponentMk v = c → v.1 = 1) :
    extendφ G i j ψ c = ψ ⟨c, h⟩ := by
  unfold extendφ
  exact dif_pos h

theorem extend_outer {n : ℕ} (G : SimpleGraph (Fin 3 × Fin N)) (i j : Fin N → Fin n)
    (ψ : {c : G.ConnectedComponent // ∀ v, G.connectedComponentMk v = c → v.1 = 1} → Fin n)
    (c : G.ConnectedComponent) (h : ¬ ∀ v, G.connectedComponentMk v = c → v.1 = 1) :
    ∃ v, G.connectedComponentMk v = c ∧ v.1 ≠ 1 ∧ extendφ G i j ψ c = lab i i j v := by
  have hex : ∃ v, G.connectedComponentMk v = c ∧ v.1 ≠ 1 := by push Not at h; exact h
  refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2, ?_⟩
  unfold extendφ
  rw [dif_neg h]

open scoped Classical in
theorem card_K {n : ℕ} (A B : Node N → Node N) (i j : Fin N → Fin n) :
    Nat.card {k : Fin N → Fin n //
        ∀ u v, (stackGraph A B).Reachable u v → lab i k j u = lab i k j v} =
      if (∀ u v, u.1 ≠ 1 → v.1 ≠ 1 → (stackGraph A B).Reachable u v → lab i i j u = lab i i j v)
      then n ^ loops A B else 0 := by
  set G := stackGraph A B with hG
  let F := {φ : G.ConnectedComponent → Fin n //
    ∀ v, v.1 ≠ 1 → φ (G.connectedComponentMk v) = lab i i j v}
  have key : ∀ φ : F, ∀ v, lab i (fun a => φ.1 (G.connectedComponentMk (1, a))) j v =
      φ.1 (G.connectedComponentMk v) := by
    intro φ v
    rcases v with ⟨a, b⟩
    fin_cases a
    · have := φ.2 (0, b) (by simp)
      simp only [lab] at this ⊢
      simp [this]
    · simp [lab]
    · have := φ.2 (2, b) (by simp)
      simp only [lab] at this ⊢
      simp [this]
  let e1 : {k : Fin N → Fin n //
      ∀ u v, G.Reachable u v → lab i k j u = lab i k j v} ≃ F :=
    { toFun := fun k => ⟨SimpleGraph.ConnectedComponent.lift (lab i k.1 j)
          (fun v w p _ => k.2 v w p.reachable), fun v hv => by
            rw [SimpleGraph.ConnectedComponent.lift_mk]; exact lab_outer i k.1 j v hv⟩
      invFun := fun φ => ⟨fun a => φ.1 (G.connectedComponentMk (1, a)), fun u v huv => by
          rw [key, key, SimpleGraph.ConnectedComponent.eq.2 huv]⟩
      left_inv := fun k => by
        apply Subtype.ext
        funext a
        simp only [SimpleGraph.ConnectedComponent.lift_mk]
        simp [lab]
      right_inv := fun φ => by
        apply Subtype.ext
        funext c
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h v =>
          simp only [SimpleGraph.ConnectedComponent.lift_mk]
          exact key φ v }
  rw [Nat.card_congr e1]
  split_ifs with hcons
  · let Inner := {c : G.ConnectedComponent // ∀ v, G.connectedComponentMk v = c → v.1 = 1}
    let e2 : F ≃ (Inner → Fin n) :=
      { toFun := fun φ c => φ.1 c.1
        invFun := fun ψ => ⟨extendφ G i j ψ, fun v hv => by
          have h : ¬ ∀ w, G.connectedComponentMk w = G.connectedComponentMk v → w.1 = 1 :=
            fun h => hv (h v rfl)
          obtain ⟨v', hv', hv'1, he⟩ := extend_outer G i j ψ _ h
          rw [he]
          exact hcons v' v hv'1 hv (SimpleGraph.ConnectedComponent.eq.1 hv')⟩
        left_inv := fun φ => by
          apply Subtype.ext
          funext c
          change extendφ G i j (fun c => φ.1 c.1) c = φ.1 c
          by_cases h : ∀ v, G.connectedComponentMk v = c → v.1 = 1
          · rw [extend_inner G i j _ c h]
          · obtain ⟨v', hv', hv'1, he⟩ := extend_outer G i j (fun c => φ.1 c.1) c h
            rw [he, ← φ.2 v' hv'1, hv']
        right_inv := fun ψ => by
          funext c
          exact extend_inner G i j ψ c.1 c.2 }
    rw [Nat.card_congr e2, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun φ => hcons ?_⟩
    intro u v hu hv huv
    rw [← φ.2 u hu, ← φ.2 v hv, SimpleGraph.ConnectedComponent.eq.2 huv]

end Gb14

namespace Gb14
open WalledBrauer.Blocks DotySW.Deranged

theorem cons_iff {n r s : ℕ} (D₁ D₂ : WalledDiagram r s) (i j : Fin (r + s) → Fin n) :
    (∀ u v, u.1 ≠ 1 → v.1 ≠ 1 → (stackGraph D₁.1 D₂.1).Reachable u v →
        lab i i j u = lab i i j v) ↔
      ∀ x, Sum.elim i j x = Sum.elim i j ((WalledDiagram.comp D₁ D₂).1 x) := by
  constructor
  · intro h x
    rw [← lab_embOuter i i j, ← lab_embOuter i i j]
    exact h _ _ (embOuter_ne_one _) (embOuter_ne_one _) (comp_spec D₁ D₂ x).1
  · intro h u v hu hv huv
    rw [← embOuter_unOuter u hu, ← embOuter_unOuter v hv] at huv ⊢
    rw [lab_embOuter, lab_embOuter]
    rcases (comp_spec D₁ D₂ (unOuter u)).2 _ huv with e | e
    · rw [e]
    · rw [e]; exact h _

theorem diagOp_mul {n r s : ℕ} (D₁ D₂ : WalledDiagram r s) :
    diagOp n D₁ * diagOp n D₂ =
      (n : ℂ) ^ loops D₁.1 D₂.1 • diagOp n (WalledDiagram.comp D₁ D₂) := by
  ext i j
  simp only [Matrix.mul_apply, diagOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hcount : (∑ k : Fin (r + s) → Fin n,
      (if ∀ x, Sum.elim i k x = Sum.elim i k (D₁.1 x) then (1 : ℂ) else 0) *
        (if ∀ x, Sum.elim k j x = Sum.elim k j (D₂.1 x) then (1 : ℂ) else 0)) =
      (Nat.card {k : Fin (r + s) → Fin n // ∀ u v, (stackGraph D₁.1 D₂.1).Reachable u v →
        lab i k j u = lab i k j v} : ℂ) := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight
      (fun k => (cond_iff D₁.1 D₂.1 D₁.2.1 D₂.2.1 i k j).symm))]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h1 : (∀ x, Sum.elim i k x = Sum.elim i k (D₁.1 x))
    · by_cases h2 : (∀ x, Sum.elim k j x = Sum.elim k j (D₂.1 x))
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, mul_one]
      · rw [if_pos h1, if_neg h2, mul_zero, if_neg (not_and_of_not_right _ h2)]
    · rw [if_neg h1, zero_mul, if_neg (not_and_of_not_left _ h1)]
  rw [hcount, card_K]
  by_cases hc : (∀ u v : Fin 3 × Fin (r + s), u.1 ≠ 1 → v.1 ≠ 1 →
      (stackGraph D₁.1 D₂.1).Reachable u v → lab i i j u = lab i i j v)
  · rw [if_pos hc, if_pos ((cons_iff D₁ D₂ i j).1 hc)]; simp
  · rw [if_neg hc, if_neg (fun h => hc ((cons_iff D₁ D₂ i j).2 h))]; simp

theorem diagOp_one (n r s : ℕ) : diagOp n (WalledDiagram.one r s) = 1 := by
  ext i j
  simp only [diagOp, Matrix.of_apply, Matrix.one_apply, WalledDiagram.one]
  congr 1
  apply propext
  constructor
  · intro h
    funext a
    have := h (Sum.inl a)
    simpa using this
  · intro h x
    subst h
    cases x <;> rfl

noncomputable def Φ (n r s : ℕ) (M : Matrix (WalledDiagram r s) (WalledDiagram r s) ℂ) :
    Op n (r + s) :=
  ∑ D : WalledDiagram r s, M D (WalledDiagram.one r s) • diagOp n D

theorem Φ_add (n r s : ℕ) (M M' : Matrix (WalledDiagram r s) (WalledDiagram r s) ℂ) :
    Φ n r s (M + M') = Φ n r s M + Φ n r s M' := by
  simp [Φ, add_smul, Finset.sum_add_distrib]

theorem Φ_smul (n r s : ℕ) (c : ℂ) (M : Matrix (WalledDiagram r s) (WalledDiagram r s) ℂ) :
    Φ n r s (c • M) = c • Φ n r s M := by
  simp [Φ, Finset.smul_sum, mul_smul]

theorem Φ_one (n r s : ℕ) : Φ n r s 1 = 1 := by
  unfold Φ
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp [diagOp_one]

theorem Φ_leftMul_mul (n r s : ℕ) (A : WalledDiagram r s)
    (M : Matrix (WalledDiagram r s) (WalledDiagram r s) ℂ) :
    Φ n r s (leftMul ℂ (n : ℂ) A * M) = diagOp n A * Φ n r s M := by
  unfold Φ
  rw [Finset.mul_sum]
  simp only [Matrix.mul_apply, leftMul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [Matrix.mul_smul, diagOp_mul, smul_smul]
  simp only [ite_mul, zero_mul, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  rw [mul_comm]

theorem Φ_mul (n r s : ℕ) (x : Matrix (WalledDiagram r s) (WalledDiagram r s) ℂ)
    (hx : x ∈ walledBrauerSubalgebra ℂ r s (n : ℂ)) :
    ∀ M, Φ n r s (x * M) = Φ n r s x * Φ n r s M := by
  unfold walledBrauerSubalgebra at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨A, rfl⟩ := hx
    intro M
    rw [Φ_leftMul_mul]
    have := Φ_leftMul_mul n r s A 1
    rw [mul_one, Φ_one, mul_one] at this
    rw [this]
  | algebraMap c =>
    intro M
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Φ_smul, Φ_smul, Φ_one,
      smul_mul_assoc, one_mul]
  | add x y _ _ hx hy =>
    intro M
    rw [add_mul, Φ_add, Φ_add, hx, hy, add_mul]
  | mul x y _ _ hx hy =>
    intro M
    rw [mul_assoc, hx, hy, hx y, mul_assoc]

def toSub {n r s : ℕ} (x : WB n r s) : ↥(walledBrauerSubalgebra ℂ r s (n : ℂ)) := x

theorem sigma_eq (n r s : ℕ) (x : WB n r s) : sigma n r s x = Φ n r s (toSub x).1 := rfl

theorem toSub_mul {n r s : ℕ} (x y : WB n r s) : (toSub (x * y)).1 = (toSub x).1 * (toSub y).1 :=
  rfl

theorem toSub_one {n r s : ℕ} : (toSub (1 : WB n r s)).1 = 1 := rfl

theorem sigma_mul_main (n r s : ℕ) :
    (∀ x y : WB n r s, sigma n r s (x * y) = sigma n r s x * sigma n r s y) ∧
    sigma n r s 1 = 1 ∧
    ∀ D₁ D₂ : WalledDiagram r s,
      diagOp n D₁ * diagOp n D₂ =
        (n : ℂ) ^ loops D₁.1 D₂.1 • diagOp n (WalledDiagram.comp D₁ D₂) := by
  refine ⟨fun x y => ?_, ?_, fun D₁ D₂ => diagOp_mul D₁ D₂⟩
  · rw [sigma_eq, sigma_eq, sigma_eq, toSub_mul]
    exact Φ_mul n r s _ (toSub x).2 _
  · rw [sigma_eq, toSub_one, Φ_one]

end Gb14

open WalledBrauer.Blocks DotySW.Deranged

theorem solution (n r s : ℕ) :
    (∀ x y : WB n r s, sigma n r s (x * y) = sigma n r s x * sigma n r s y) ∧
    sigma n r s 1 = 1 ∧
    ∀ D₁ D₂ : WalledDiagram r s,
      diagOp n D₁ * diagOp n D₂ =
        (n : ℂ) ^ loops D₁.1 D₂.1 • diagOp n (WalledDiagram.comp D₁ D₂) :=
  Gb14.sigma_mul_main n r s
