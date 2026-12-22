import Mathlib
import Definitions.Def_EditPRC_Boost_SelfMatching
set_option linter.all false

open Classical

namespace Eo8L

variable {Γ : Type} {n n' : ℕ}

noncomputable def eq' (s : Fin n → Γ) (s' : Fin n' → Γ) (a b : ℕ) : ℕ :=
  if ∃ ha : a < n, ∃ hb : b < n', s ⟨a, ha⟩ = s' ⟨b, hb⟩ then 1 else 0

noncomputable def L (s : Fin n → Γ) (s' : Fin n' → Γ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | i + 1, j + 1 => max (max (L s s' i (j + 1)) (L s s' (i + 1) j)) (L s s' i j + eq' s s' i j)

variable (s : Fin n → Γ) (s' : Fin n' → Γ)

theorem L_zero_left (j : ℕ) : L s s' 0 j = 0 := by simp [L]
theorem L_zero_right (i : ℕ) : L s s' i 0 = 0 := by cases i <;> simp [L]
theorem L_succ (i j : ℕ) : L s s' (i+1) (j+1) =
    max (max (L s s' i (j + 1)) (L s s' (i + 1) j)) (L s s' i j + eq' s s' i j) := by simp [L]

theorem eq'_le (a b : ℕ) : eq' s s' a b ≤ 1 := by unfold eq'; split_ifs <;> omega

theorem L_mono_left (i j : ℕ) : L s s' i j ≤ L s s' (i+1) j := by
  cases j with
  | zero => simp [L_zero_right]
  | succ j => rw [L_succ]; omega

theorem L_mono_right (i j : ℕ) : L s s' i j ≤ L s s' i (j+1) := by
  cases i with
  | zero => simp [L_zero_left]
  | succ i => rw [L_succ]; omega

theorem L_lip_left : ∀ j i, L s s' (i+1) j ≤ L s s' i j + 1 := by
  intro j
  induction j with
  | zero => intro i; simp [L_zero_right]
  | succ j ih =>
    intro i
    rw [L_succ]
    have h1 := ih i
    have h2 := L_mono_right s s' i j
    have h3 := eq'_le s s' i j
    omega

theorem L_lip_right : ∀ i j, L s s' i (j+1) ≤ L s s' i j + 1 := by
  intro i
  induction i with
  | zero => intro j; simp [L_zero_left]
  | succ i ih =>
    intro j
    rw [L_succ]
    have h1 := ih j
    have h2 := L_mono_left s s' i j
    have h3 := eq'_le s s' i j
    omega

/-- traceback -/
noncomputable def tb : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | _ + 1, 0 => []
  | i + 1, j + 1 =>
    if eq' s s' i j = 1 then (i, j) :: tb i j
    else if L s s' (i + 1) j ≤ L s s' i (j + 1) then tb i (j + 1) else tb (i + 1) j

theorem tb_zero_left (j : ℕ) : tb s s' 0 j = [] := by simp [tb]
theorem tb_zero_right (i : ℕ) : tb s s' i 0 = [] := by cases i <;> simp [tb]
theorem tb_succ (i j : ℕ) : tb s s' (i+1) (j+1) =
    if eq' s s' i j = 1 then (i, j) :: tb s s' i j
    else if L s s' (i + 1) j ≤ L s s' i (j + 1) then tb s s' i (j + 1) else tb s s' (i + 1) j := by
  simp [tb]

theorem tb_prop : ∀ i j, (tb s s' i j).length = L s s' i j ∧
    (∀ p ∈ tb s s' i j, p.1 < i ∧ p.2 < j ∧ eq' s s' p.1 p.2 = 1) ∧
    (tb s s' i j).Pairwise (fun p q => q.1 < p.1 ∧ q.2 < p.2) := by
  intro i
  induction i with
  | zero => intro j; simp [tb_zero_left, L_zero_left]
  | succ i ihi =>
    intro j
    induction j with
    | zero => simp [tb_zero_right, L_zero_right]
    | succ j ihj =>
      rw [tb_succ, L_succ]
      have a1 := L_lip_left s s' j i
      have a2 := L_lip_right s s' i j
      have a3 := L_mono_left s s' i j
      have a4 := L_mono_right s s' i j
      have a5 := eq'_le s s' i j
      by_cases he : eq' s s' i j = 1
      · rw [if_pos he]
        obtain ⟨l1, l2, l3⟩ := ihi j
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_cons, l1]; omega
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _, he⟩
          · obtain ⟨b1, b2, b3⟩ := l2 p hp
            exact ⟨by omega, by omega, b3⟩
        · refine List.Pairwise.cons ?_ l3
          intro q hq
          obtain ⟨b1, b2, _⟩ := l2 q hq
          exact ⟨b1, b2⟩
      · rw [if_neg he]
        have he0 : eq' s s' i j = 0 := by omega
        split_ifs with hc
        · obtain ⟨l1, l2, l3⟩ := ihi (j + 1)
          refine ⟨by rw [l1]; omega, fun p hp => ?_, l3⟩
          obtain ⟨b1, b2, b3⟩ := l2 p hp
          exact ⟨by omega, b2, b3⟩
        · obtain ⟨l1, l2, l3⟩ := ihj
          refine ⟨by rw [l1]; omega, fun p hp => ?_, l3⟩
          obtain ⟨b1, b2, b3⟩ := l2 p hp
          exact ⟨b1, by omega, b3⟩

/-- common matchings within prefixes -/
def CM (i j t : ℕ) : Prop :=
  ∃ f g : Fin t → ℕ, StrictMono f ∧ StrictMono g ∧ (∀ l, f l < i) ∧ (∀ l, g l < j) ∧
    ∀ l, eq' s s' (f l) (g l) = 1

theorem CM_le_L : ∀ i j t, CM s s' i j t → t ≤ L s s' i j := by
  intro i
  induction i with
  | zero =>
    intro j t h
    obtain ⟨f, g, hf, hg, hfi, hgj, hm⟩ := h
    cases t with
    | zero => simp
    | succ t => exact absurd (hfi 0) (Nat.not_lt_zero _)
  | succ i ihi =>
    intro j
    induction j with
    | zero =>
      intro t h
      obtain ⟨f, g, hf, hg, hfi, hgj, hm⟩ := h
      cases t with
      | zero => simp
      | succ t => exact absurd (hgj 0) (Nat.not_lt_zero _)
    | succ j ihj =>
      intro t h
      rw [L_succ]
      cases t with
      | zero => simp
      | succ t =>
        obtain ⟨f, g, hf, hg, hfi, hgj, hm⟩ := h
        have hfl := hfi (Fin.last t)
        have hgl := hgj (Fin.last t)
        by_cases ha : f (Fin.last t) < i
        · have : CM s s' i (j+1) (t+1) := ⟨f, g, hf, hg, fun l =>
            lt_of_le_of_lt (hf.monotone (Fin.le_last l)) ha, hgj, hm⟩
          have := ihi (j+1) (t+1) this
          omega
        by_cases hb : g (Fin.last t) < j
        · have : CM s s' (i+1) j (t+1) := ⟨f, g, hf, hg, hfi, fun l =>
            lt_of_le_of_lt (hg.monotone (Fin.le_last l)) hb, hm⟩
          have := ihj (t+1) this
          omega
        have ea : f (Fin.last t) = i := by omega
        have eb : g (Fin.last t) = j := by omega
        have hmij : eq' s s' i j = 1 := by rw [← ea, ← eb]; exact hm _
        have : CM s s' i j t := ⟨fun l => f (Fin.castSucc l), fun l => g (Fin.castSucc l),
          hf.comp (Fin.strictMono_castSucc), hg.comp (Fin.strictMono_castSucc),
          fun l => by rw [← ea]; exact hf (Fin.castSucc_lt_last l),
          fun l => by rw [← eb]; exact hg (Fin.castSucc_lt_last l),
          fun l => hm _⟩
        have := ihi j t this
        omega


theorem pw_cases {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R →
    ∀ {p q : α}, p ∈ l → q ∈ l → p = q ∨ R p q ∨ R q p := by
  intro l
  induction l with
  | nil => intro _ p q hp; simp at hp
  | cons a l ih =>
    intro hl p q hp hq
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 hp with hp1 | hp1 <;> rcases List.mem_cons.1 hq with hq1 | hq1
    · exact Or.inl (hp1.trans hq1.symm)
    · subst hp1; exact Or.inr (Or.inl (hl.1 q hq1))
    · subst hq1; exact Or.inr (Or.inr (hl.1 p hp1))
    · exact ih hl.2 hp1 hq1

open EditPRC.Boost in
theorem analysis (ε : ℝ) (hε : 0 < ε) (hε9 : ε ≤ 9) (dd di : ℕ) (surv : Finset (Fin n))
    (emb : Fin n → Fin n') (hSM : IsSelfMatching ε s) (hID : IsInsDel s s' dd di surv emb) :
    (1 - ((dd : ℝ) + di) / n - 3 * Real.sqrt ε) * n ≤
      ((surv.filter (fun i : Fin n => ((i : ℕ), (emb i : ℕ)) ∈ tb s s' n n')).card : ℝ) := by
  obtain ⟨hc1, hc2, hmono, hsym⟩ := hID
  obtain ⟨P1, P2, P3⟩ := tb_prop s s' n n'
  set P := tb s s' n n' with hP
  have hnd : P.Nodup := by
    refine List.Pairwise.imp ?_ P3
    rintro p q ⟨h1, _⟩ h; rw [h] at h1; exact lt_irrefl _ h1
  -- injectivity of the coordinates on P
  have fst_inj : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q := by
    intro p hp q hq h
    rcases pw_cases P3 hp hq with h' | h' | h'
    · exact h'
    · omega
    · omega
  have snd_inj : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q := by
    intro p hp q hq h
    rcases pw_cases P3 hp hq with h' | h' | h'
    · exact h'
    · omega
    · omega
  have emb_inj : ∀ a ∈ surv, ∀ b ∈ surv, emb a = emb b → a = b := by
    intro a ha b hb h
    rcases lt_trichotomy a b with h' | h' | h'
    · have := hmono a ha b hb h'; rw [h] at this; exact absurd this (lt_irrefl _)
    · exact h'
    · have := hmono b hb a ha h'; rw [h] at this; exact absurd this (lt_irrefl _)
  -- Step 1: |surv| ≤ |P|
  have hS : surv.card ≤ P.length := by
    rw [P1]
    apply CM_le_L
    refine ⟨fun l => ((surv.orderEmbOfFin rfl l : Fin n) : ℕ),
      fun l => ((emb (surv.orderEmbOfFin rfl l)) : ℕ), ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact (surv.orderEmbOfFin rfl).strictMono hab
    · intro a b hab
      exact hmono _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _)
        ((surv.orderEmbOfFin rfl).strictMono hab)
    · intro l; exact (surv.orderEmbOfFin rfl l).isLt
    · intro l; exact (emb _).isLt
    · intro l
      unfold eq'
      rw [if_pos]
      exact ⟨(surv.orderEmbOfFin rfl l).isLt, (emb _).isLt,
        (hsym _ (Finset.orderEmbOfFin_mem _ _ _)).symm⟩
  -- the three classes
  set A := P.toFinset with hA
  have hAc : A.card = P.length := List.toFinset_card_of_nodup hnd
  set predB : ℕ × ℕ → Prop := fun p => ∃ i ∈ surv, (emb i : ℕ) = p.2 ∧ (i : ℕ) ≠ p.1
  set predI : ℕ × ℕ → Prop := fun p => ∀ i ∈ surv, (emb i : ℕ) ≠ p.2
  set Cf := surv.filter (fun i : Fin n => ((i : ℕ), (emb i : ℕ)) ∈ P)
  have hsplit : A ⊆ Cf.image (fun i : Fin n => ((i : ℕ), (emb i : ℕ))) ∪ A.filter predI ∪
      A.filter predB := by
    intro p hp
    by_cases h1 : predI p
    · simp only [Finset.mem_union, Finset.mem_filter]; left; right; exact ⟨hp, h1⟩
    · simp only [predI, not_forall, not_not] at h1
      obtain ⟨i, hi, he⟩ := h1
      by_cases h2 : (i : ℕ) = p.1
      · simp only [Finset.mem_union]; left; left
        rw [Finset.mem_image]
        refine ⟨i, ?_, ?_⟩
        · simp only [Cf, Finset.mem_filter]
          refine ⟨hi, ?_⟩
          have : ((i : ℕ), (emb i : ℕ)) = p := Prod.ext h2 he
          rw [this]; exact List.mem_toFinset.1 hp
        · exact Prod.ext h2 he
      · simp only [Finset.mem_union, Finset.mem_filter]; right
        exact ⟨hp, i, hi, he, h2⟩
  have hcard := Finset.card_le_card hsplit
  have hc3 := Finset.card_union_le (Cf.image (fun i : Fin n => ((i : ℕ), (emb i : ℕ))) ∪ A.filter predI)
    (A.filter predB)
  have hc4 := Finset.card_union_le (Cf.image (fun i : Fin n => ((i : ℕ), (emb i : ℕ)))) (A.filter predI)
  have hc5 := Finset.card_image_le (s := Cf) (f := fun i => ((i : ℕ), (emb i : ℕ)))
  -- Step 4: inserted
  have hI : (A.filter predI).card ≤ di := by
    have hinj : Set.InjOn Prod.snd ((A.filter predI : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p hp q hq h
      simp only [Finset.coe_filter, Set.mem_setOf_eq, A, List.mem_toFinset] at hp hq
      exact snd_inj p hp.1 q hq.1 h
    rw [← Finset.card_image_of_injOn hinj]
    have hsub : (A.filter predI).image Prod.snd ⊆
        Finset.range n' \ surv.image (fun i => (emb i : ℕ)) := by
      intro j hj
      simp only [Finset.mem_image, Finset.mem_filter, A, List.mem_toFinset] at hj
      obtain ⟨p, ⟨hp, hpI⟩, rfl⟩ := hj
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image, not_exists, not_and]
      exact ⟨(P2 p hp).2.1, fun i hi => hpI i hi⟩
    refine le_trans (Finset.card_le_card hsub) ?_
    rw [Finset.card_sdiff_of_subset]
    · rw [Finset.card_range, Finset.card_image_of_injOn]
      · omega
      · intro a ha b hb h
        exact emb_inj a ha b hb (Fin.ext h)
    · intro j hj
      simp only [Finset.mem_image] at hj
      obtain ⟨i, _, rfl⟩ := hj
      exact Finset.mem_range.2 (emb i).isLt
  -- Step 5: bad pairs form an off-diagonal self matching
  have hB : ((A.filter predB).card : ℝ) < ε * n := by
    by_contra hcon
    push_neg at hcon
    apply hSM
    set Q := (P.filter (fun p => decide (predB p))).reverse with hQ
    have hQc : Q.length = (A.filter predB).card := by
      rw [hQ, List.length_reverse, ← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1
      ext p; simp [A]
    have hQpw : Q.Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2) := by
      rw [hQ, List.pairwise_reverse]
      exact P3.filter _
    have hQmem : ∀ p ∈ Q, p ∈ P ∧ predB p := by
      intro p hp
      rw [hQ, List.mem_reverse, List.mem_filter] at hp
      exact ⟨hp.1, by simpa using hp.2⟩
    refine ⟨Q.length, by rw [hQc]; exact hcon, ?_⟩
    have hlt : ∀ l : Fin Q.length, (Q.get l).1 < n := fun l =>
      (P2 _ (hQmem _ (List.get_mem _ _)).1).1
    have hex : ∀ l : Fin Q.length, ∃ i ∈ surv, (emb i : ℕ) = (Q.get l).2 ∧ (i : ℕ) ≠ (Q.get l).1 :=
      fun l => (hQmem _ (List.get_mem _ _)).2
    choose g hg using hex
    refine ⟨fun l => ⟨(Q.get l).1, hlt l⟩, g, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      have := List.pairwise_iff_get.1 hQpw a b hab
      exact this.1
    · intro a b hab
      have h1 := (List.pairwise_iff_get.1 hQpw a b hab).2
      rw [← (hg a).2.1, ← (hg b).2.1] at h1
      rcases lt_trichotomy (g a) (g b) with h | h | h
      · exact h
      · rw [h] at h1; exact absurd h1 (lt_irrefl _)
      · have := hmono _ (hg b).1 _ (hg a).1 h
        exact absurd (lt_trans h1 this) (lt_irrefl _)
    · intro l h
      apply (hg l).2.2
      rw [← h]
    · intro l
      have hp := (hQmem _ (List.get_mem Q l)).1
      have he := (P2 _ hp).2.2
      unfold eq' at he
      split_ifs at he with hh
      obtain ⟨ha, hb, hs⟩ := hh
      rw [← hsym _ (hg l).1]
      have : emb (g l) = ⟨(Q.get l).2, hb⟩ := Fin.ext (hg l).2.1
      rw [this]
      exact hs
  -- combine
  have hfin : (P.length : ℝ) ≤ Cf.card + di + (A.filter predB).card := by
    have : P.length ≤ Cf.card + di + (A.filter predB).card := by omega
    exact_mod_cast this
  have hSr : ((surv.card : ℕ) : ℝ) ≤ P.length := by exact_mod_cast hS
  have hsc : (surv.card : ℝ) + dd = n := by exact_mod_cast hc1
  have hsq : ε ≤ 3 * Real.sqrt ε := by
    have h1 := Real.sq_sqrt hε.le
    have h2 : Real.sqrt ε ≤ 3 := by
      rw [show (3:ℝ) = Real.sqrt 9 by rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hε9
    nlinarith [Real.sqrt_nonneg ε]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have : (1 - ((dd : ℝ) + di) / n - 3 * Real.sqrt ε) * n = n - dd - di - 3 * Real.sqrt ε * n := by
      rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hnr.ne']; ring
    rw [this]
    have h3 : ε * n ≤ 3 * Real.sqrt ε * n := mul_le_mul_of_nonneg_right hsq hnr.le
    linarith

end Eo8L


open SmaleNinth

namespace Eo8T

noncomputable def prog2 : RAMProgram := [
  -- 0
  .load 2 0, .pinc 0, .load 3 0, .const 1 1, .pset 2 2, .pset 3 2,
  -- 6
  .pset 4 2, .add 20 2 0, .jle 20 15, .pinc 2, .pinc 3, .pinc 4,
  -- 12
  .pdec 5, .sub 20 20 1, .jle 0 8, .add 20 3 0, .jle 20 22, .pinc 3,
  -- 18
  .pinc 2, .pinc 2, .sub 20 20 1, .jle 0 16, .pinc 3, .pinc 2,
  -- 24
  .pinc 2, .const 4 1, .pset 0 2, .sub 8 4 2, .jle 8 30, .jle 0 67,
  -- 30
  .load 6 0, .const 5 1, .pcopy 1 4, .sub 8 5 3, .jle 8 36, .jle 0 62,
  -- 36
  .load 7 1, .sub 8 6 7, .div 9 8 8, .sub 9 1 9, .load 11 3, .pdec 3,
  -- 42
  .load 12 3, .pinc 3, .pdec 2, .load 13 2, .pinc 2, .sub 11 11 12,
  -- 48
  .sub 13 13 12, .sub 11 1 11, .sub 13 1 13, .sub 9 1 9, .mul 11 11 13, .mul 11 11 9,
  -- 54
  .sub 11 1 11, .add 11 12 11, .store 2 11, .pinc 2, .pinc 3, .pinc 1,
  -- 60
  .add 5 5 1, .jle 0 33, .pinc 2, .pinc 3, .pinc 0, .add 4 4 1,
  -- 66
  .jle 0 27, .pcopy 2 3, .pdec 2, .pcopy 1 4, .pdec 1, .add 20 3 0,
  -- 72
  .jle 20 77, .pinc 2, .pinc 1, .sub 20 20 1, .jle 0 72, .add 4 2 0,
  -- 78
  .add 5 3 0, .pdec 0, .jle 4 117, .jle 5 117, .load 7 0, .load 8 1,
  -- 84
  .sub 9 7 8, .div 10 9 9, .pcopy 6 2, .add 20 3 1, .jle 20 92, .pdec 6,
  -- 90
  .sub 20 20 1, .jle 0 88, .jle 10 108, .load 11 6, .pdec 2, .load 12 2,
  -- 96
  .pinc 2, .sub 13 12 11, .jle 13 103, .pdec 2, .pdec 1, .sub 5 5 1,
  -- 102
  .jle 0 80, .pcopy 2 6, .pdec 0, .sub 4 4 1, .pinc 5, .jle 0 80,
  -- 108
  .store 5 5, .pcopy 2 6, .pdec 2, .pdec 0, .pdec 1, .sub 4 4 1,
  -- 114
  .sub 5 5 1, .pinc 5, .jle 0 80, .accept]


theorem b_init (x : ℤ → ℝ) :
    let c := (RAMStep prog2)^[8] ⟨0, fun _ => 0, fun _ => 0, x⟩
    c.pc = 8 ∧ c.regs 0 = 0 ∧ c.regs 1 = 1 ∧ c.regs 2 = x 0 ∧ c.regs 3 = x 1 ∧
    c.regs 20 = x 0 ∧ c.ptrs 0 = 1 ∧ c.ptrs 2 = 2 ∧ c.ptrs 3 = 2 ∧ c.ptrs 4 = 2 ∧
    c.ptrs 5 = 0 ∧ c.mem = x := by
  simp [Function.iterate_succ_apply', RAMStep, prog2]

theorem b_A (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : ¬ regs 20 ≤ 0) (h0 : regs 0 ≤ 0) :
    let c := (RAMStep prog2)^[7] ⟨8, regs, ptrs, mem⟩
    c.pc = 8 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 20 = regs 20 - regs 1 ∧ c.ptrs 0 = ptrs 0 ∧ c.ptrs 2 = ptrs 2 + 1 ∧
    c.ptrs 3 = ptrs 3 + 1 ∧ c.ptrs 4 = ptrs 4 + 1 ∧ c.ptrs 5 = ptrs 5 - 1 ∧ c.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h, h0]

theorem b_Aexit (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : regs 20 ≤ 0) :
    let c := (RAMStep prog2)^[2] ⟨8, regs, ptrs, mem⟩
    c.pc = 16 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 20 = regs 3 + regs 0 ∧ c.ptrs 0 = ptrs 0 ∧ c.ptrs 2 = ptrs 2 ∧
    c.ptrs 3 = ptrs 3 ∧ c.ptrs 4 = ptrs 4 ∧ c.ptrs 5 = ptrs 5 ∧ c.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h]

theorem b_B (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : ¬ regs 20 ≤ 0) (h0 : regs 0 ≤ 0) :
    let c := (RAMStep prog2)^[6] ⟨16, regs, ptrs, mem⟩
    c.pc = 16 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 20 = regs 20 - regs 1 ∧ c.ptrs 0 = ptrs 0 ∧ c.ptrs 2 = ptrs 2 + 1 + 1 ∧
    c.ptrs 3 = ptrs 3 + 1 ∧ c.ptrs 4 = ptrs 4 ∧ c.ptrs 5 = ptrs 5 ∧ c.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h, h0]

theorem b_Bexit (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : regs 20 ≤ 0) :
    let c := (RAMStep prog2)^[6] ⟨16, regs, ptrs, mem⟩
    c.pc = 27 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 4 = 1 ∧ c.ptrs 0 = 2 ∧ c.ptrs 2 = ptrs 2 + 1 + 1 ∧
    c.ptrs 3 = ptrs 3 + 1 ∧ c.ptrs 4 = ptrs 4 ∧ c.ptrs 5 = ptrs 5 ∧ c.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h]

theorem b_Oenter (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : regs 4 - regs 2 ≤ 0) :
    let c := (RAMStep prog2)^[5] ⟨27, regs, ptrs, mem⟩
    c.pc = 33 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 4 = regs 4 ∧ c.regs 5 = 1 ∧ c.regs 6 = mem (ptrs 0) ∧ c.ptrs 0 = ptrs 0 ∧
    c.ptrs 1 = ptrs 4 ∧ c.ptrs 2 = ptrs 2 ∧
    c.ptrs 3 = ptrs 3 ∧ c.ptrs 4 = ptrs 4 ∧ c.ptrs 5 = ptrs 5 ∧ c.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem b_body (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : regs 5 - regs 3 ≤ 0)
    (h0 : regs 0 ≤ 0) :
    let c := (RAMStep prog2)^[28] ⟨33, regs, ptrs, mem⟩
    let m := regs 1 - (regs 6 - mem (ptrs 1)) / (regs 6 - mem (ptrs 1))
    let up := mem (ptrs 3)
    let dg := mem (ptrs 3 - 1)
    let lf := mem (ptrs 2 - 1)
    let v := dg + (regs 1 - (regs 1 - (up - dg)) * (regs 1 - (lf - dg)) * (regs 1 - m))
    c.pc = 33 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 4 = regs 4 ∧ c.regs 5 = regs 5 + regs 1 ∧ c.regs 6 = regs 6 ∧ c.ptrs 0 = ptrs 0 ∧
    c.ptrs 1 = ptrs 1 + 1 ∧ c.ptrs 2 = ptrs 2 + 1 ∧
    c.ptrs 3 = ptrs 3 + 1 ∧ c.ptrs 4 = ptrs 4 ∧ c.ptrs 5 = ptrs 5 ∧
    c.mem = Function.update mem (ptrs 2) v := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h, h0]

theorem b_Iexit (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : ¬ regs 5 - regs 3 ≤ 0)
    (h0 : regs 0 ≤ 0) :
    let c := (RAMStep prog2)^[8] ⟨33, regs, ptrs, mem⟩
    c.pc = 27 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 4 = regs 4 + regs 1 ∧ c.ptrs 0 = ptrs 0 + 1 ∧ c.ptrs 2 = ptrs 2 + 1 ∧
    c.ptrs 3 = ptrs 3 + 1 ∧ c.ptrs 4 = ptrs 4 ∧ c.ptrs 5 = ptrs 5 ∧ c.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h, h0]

theorem b_Oexit (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : ¬ regs 4 - regs 2 ≤ 0)
    (h0 : regs 0 ≤ 0) :
    let c := (RAMStep prog2)^[8] ⟨27, regs, ptrs, mem⟩
    c.pc = 72 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 20 = regs 3 + regs 0 ∧ c.ptrs 0 = ptrs 0 ∧ c.ptrs 1 = ptrs 4 - 1 ∧
    c.ptrs 2 = ptrs 3 - 1 ∧ c.ptrs 5 = ptrs 5 ∧ c.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h, h0]

theorem b_C (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : ¬ regs 20 ≤ 0) (h0 : regs 0 ≤ 0) :
    let c := (RAMStep prog2)^[5] ⟨72, regs, ptrs, mem⟩
    c.pc = 72 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 20 = regs 20 - regs 1 ∧ c.ptrs 0 = ptrs 0 ∧ c.ptrs 1 = ptrs 1 + 1 ∧
    c.ptrs 2 = ptrs 2 + 1 ∧ c.ptrs 5 = ptrs 5 ∧ c.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h, h0]

theorem b_Cexit (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : regs 20 ≤ 0) :
    let c := (RAMStep prog2)^[4] ⟨72, regs, ptrs, mem⟩
    c.pc = 80 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 4 = regs 2 + regs 0 ∧ c.regs 5 = regs 3 + regs 0 ∧ c.ptrs 0 = ptrs 0 - 1 ∧
    c.ptrs 1 = ptrs 1 ∧ c.ptrs 2 = ptrs 2 ∧ c.ptrs 5 = ptrs 5 ∧ c.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h]

theorem b_Tenter (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h4 : ¬ regs 4 ≤ 0)
    (h5 : ¬ regs 5 ≤ 0) :
    let c := (RAMStep prog2)^[8] ⟨80, regs, ptrs, mem⟩
    c.pc = 88 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 4 = regs 4 ∧ c.regs 5 = regs 5 ∧
    c.regs 10 = (mem (ptrs 0) - mem (ptrs 1)) / (mem (ptrs 0) - mem (ptrs 1)) ∧
    c.regs 20 = regs 3 + regs 1 ∧ c.ptrs 0 = ptrs 0 ∧ c.ptrs 1 = ptrs 1 ∧
    c.ptrs 2 = ptrs 2 ∧ c.ptrs 5 = ptrs 5 ∧ c.ptrs 6 = ptrs 2 ∧ c.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h4, h5]

theorem b_W (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : ¬ regs 20 ≤ 0) (h0 : regs 0 ≤ 0) :
    let c := (RAMStep prog2)^[4] ⟨88, regs, ptrs, mem⟩
    c.pc = 88 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 4 = regs 4 ∧ c.regs 5 = regs 5 ∧ c.regs 10 = regs 10 ∧
    c.regs 20 = regs 20 - regs 1 ∧ c.ptrs 0 = ptrs 0 ∧ c.ptrs 1 = ptrs 1 ∧
    c.ptrs 2 = ptrs 2 ∧ c.ptrs 5 = ptrs 5 ∧ c.ptrs 6 = ptrs 6 - 1 ∧ c.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h, h0]

theorem b_Wexit (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : regs 20 ≤ 0) :
    RAMStep prog2 ⟨88, regs, ptrs, mem⟩ = ⟨92, regs, ptrs, mem⟩ := by
  simp [RAMStep, prog2, h]

theorem b_EQ (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : regs 10 ≤ 0) (h0 : regs 0 ≤ 0) :
    let c := (RAMStep prog2)^[10] ⟨92, regs, ptrs, mem⟩
    c.pc = 80 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 4 = regs 4 - regs 1 ∧ c.regs 5 = regs 5 - regs 1 ∧ c.ptrs 0 = ptrs 0 - 1 ∧
    c.ptrs 1 = ptrs 1 - 1 ∧ c.ptrs 2 = ptrs 6 - 1 ∧ c.ptrs 5 = ptrs 5 + 1 ∧
    c.mem = Function.update mem (ptrs 5) (regs 5) := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h, h0]

theorem b_UP (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : ¬ regs 10 ≤ 0)
    (hc : mem (ptrs 2 - 1) - mem (ptrs 6) ≤ 0) (h0 : regs 0 ≤ 0) :
    let c := (RAMStep prog2)^[12] ⟨92, regs, ptrs, mem⟩
    c.pc = 80 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 4 = regs 4 - regs 1 ∧ c.regs 5 = regs 5 ∧ c.ptrs 0 = ptrs 0 - 1 ∧
    c.ptrs 1 = ptrs 1 ∧ c.ptrs 2 = ptrs 6 ∧ c.ptrs 5 = ptrs 5 + 1 ∧ c.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h, h0, hc]

theorem b_LEFT (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : ¬ regs 10 ≤ 0)
    (hc : ¬ mem (ptrs 2 - 1) - mem (ptrs 6) ≤ 0) (h0 : regs 0 ≤ 0) :
    let c := (RAMStep prog2)^[11] ⟨92, regs, ptrs, mem⟩
    c.pc = 80 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 4 = regs 4 ∧ c.regs 5 = regs 5 - regs 1 ∧ c.ptrs 0 = ptrs 0 ∧
    c.ptrs 1 = ptrs 1 - 1 ∧ c.ptrs 2 = ptrs 2 - 1 ∧ c.ptrs 5 = ptrs 5 ∧ c.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h, h0, hc]

theorem b_H1 (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h : regs 4 ≤ 0) :
    RAMStep prog2 ⟨80, regs, ptrs, mem⟩ = ⟨117, regs, ptrs, mem⟩ := by
  simp [RAMStep, prog2, h]

theorem b_H2 (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ) (h4 : ¬ regs 4 ≤ 0) (h : regs 5 ≤ 0) :
    (RAMStep prog2)^[2] ⟨80, regs, ptrs, mem⟩ = ⟨117, regs, ptrs, mem⟩ := by
  simp [Function.iterate_succ_apply', RAMStep, prog2, h, h4]

theorem b_halt (c : RAMConfig) (h : c.pc = 117) : RAMStep prog2 c = c := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  simp only at h; subst h
  simp [RAMStep, prog2]

theorem halted_117 (c : RAMConfig) (h : c.pc = 117) : RAMHaltedWith prog2 c true := by
  unfold RAMHaltedWith; rw [h]; simp [prog2]

end Eo8T

namespace Eo8T
open Eo8L EditPRC.Boost

variable {Γ : Type} [Fintype Γ]

theorem run_add (R : RAMProgram) (x : ℤ → ℝ) (a b : ℕ) :
    RAMRun R x (a + b) = (RAMStep R)^[b] (RAMRun R x a) := by
  unfold RAMRun; rw [add_comm, Function.iterate_add_apply]

def cell (n n' i j : ℕ) : ℤ := (2 : ℤ) + n + n' + (i : ℤ) * ((n' : ℤ) + 1) + j

theorem cell_ge (n n' i j : ℕ) : (2 : ℤ) + n + n' ≤ cell n n' i j := by
  unfold cell; have : (0:ℤ) ≤ (i:ℤ) * ((n':ℤ) + 1) := by positivity
  omega

theorem cell_inj {n n' i j i' j' : ℕ} (hj : j ≤ n') (hj' : j' ≤ n')
    (h : cell n n' i j = cell n n' i' j') : i = i' ∧ j = j' := by
  unfold cell at h
  have h1 : i * (n' + 1) + j = i' * (n' + 1) + j' := by
    have : (i : ℤ) * ((n' : ℤ) + 1) + j = (i' : ℤ) * ((n' : ℤ) + 1) + j' := by omega
    exact_mod_cast this
  have e1 : (i * (n' + 1) + j) / (n' + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n'), Nat.div_eq_of_lt (by omega)]
    simp
  have e2 : (i' * (n' + 1) + j') / (n' + 1) = i' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n'), Nat.div_eq_of_lt (by omega)]
    simp
  have hi : i = i' := by rw [← e1, ← e2, h1]
  subst hi
  exact ⟨rfl, by omega⟩

theorem cell_succ (n n' i j : ℕ) : cell n n' i j + 1 = cell n n' i (j + 1) := by
  unfold cell; push_cast; ring
theorem cell_pred (n n' i j : ℕ) : cell n n' i (j + 1) - 1 = cell n n' i j := by
  unfold cell; push_cast; ring
theorem cell_row (n n' i : ℕ) : cell n n' i (n' + 1) + 1 = cell n n' (i + 1) 1 := by
  unfold cell; push_cast; ring
theorem cell_up (n n' i j : ℕ) : cell n n' (i + 1) j - ((n' : ℤ) + 1) = cell n n' i j := by
  unfold cell; push_cast; ring

section
variable {n n' : ℕ} (s : Fin n → Γ) (s' : Fin n' → Γ)

theorem x0 : ramInput2 s s' 0 = n := by unfold ramInput2; simp
theorem x1 : ramInput2 s s' 1 = n' := by unfold ramInput2; simp
theorem xs (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n) :
    ramInput2 s s' (1 + (i : ℤ)) = symReal (s ⟨i - 1, by omega⟩) := by
  unfold ramInput2
  rw [if_neg (by omega), if_neg (by omega), dif_pos (by omega)]
  congr 3; omega
theorem xs' (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n') :
    ramInput2 s s' (1 + (n : ℤ) + j) = symReal (s' ⟨j - 1, by omega⟩) := by
  unfold ramInput2
  rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  congr 3; omega
theorem xhi (a : ℤ) (h : (2 : ℤ) + n + n' ≤ a) : ramInput2 s s' a = 0 := by
  unfold ramInput2
  rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
theorem xneg (a : ℤ) (h : a < 0) : ramInput2 s s' a = 0 := by
  unfold ramInput2
  rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_neg (by omega)]

theorem symReal_inj {a b : Γ} (h : symReal a = symReal b) : a = b := by
  unfold symReal at h
  have : ((Fintype.equivFin Γ a : ℕ) : ℝ) = ((Fintype.equivFin Γ b : ℕ) : ℝ) := by linarith
  have : (Fintype.equivFin Γ a : ℕ) = (Fintype.equivFin Γ b : ℕ) := by exact_mod_cast this
  exact (Fintype.equivFin Γ).injective (Fin.ext this)

theorem eq_real (i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n') :
    1 - (ramInput2 s s' (1 + (i : ℤ)) - ramInput2 s s' (1 + (n : ℤ) + j)) /
      (ramInput2 s s' (1 + (i : ℤ)) - ramInput2 s s' (1 + (n : ℤ) + j)) =
      (eq' s s' (i - 1) (j - 1) : ℝ) := by
  rw [xs s s' i hi1 hi2, xs' s s' j hj1 hj2]
  unfold eq'
  by_cases hs : s ⟨i - 1, by omega⟩ = s' ⟨j - 1, by omega⟩
  · rw [hs, if_pos ⟨by omega, by omega, hs⟩]; simp
  · have : symReal (s ⟨i - 1, by omega⟩) - symReal (s' ⟨j - 1, by omega⟩) ≠ 0 := by
      intro h; exact hs (symReal_inj (sub_eq_zero.1 h))
    rw [div_self this, if_neg]
    · norm_num
    · rintro ⟨_, _, h⟩; exact hs h

theorem L_formula (i j : ℕ) :
    (L s s' i j : ℝ) + (1 - (1 - ((L s s' i (j+1) : ℝ) - L s s' i j)) *
      (1 - ((L s s' (i+1) j : ℝ) - L s s' i j)) * (1 - (eq' s s' i j : ℝ))) =
      L s s' (i+1) (j+1) := by
  have a1 := L_mono_right s s' i j
  have a2 := L_lip_right s s' i j
  have b1 := L_mono_left s s' i j
  have b2 := L_lip_left s s' j i
  have c1 := eq'_le s s' i j
  rw [L_succ]
  rcases (show L s s' i (j+1) = L s s' i j ∨ L s s' i (j+1) = L s s' i j + 1 by omega) with hu | hu <;>
  rcases (show L s s' (i+1) j = L s s' i j ∨ L s s' (i+1) j = L s s' i j + 1 by omega) with hl | hl <;>
  rcases (show eq' s s' i j = 0 ∨ eq' s s' i j = 1 by omega) with hm | hm <;>
  · rw [hu, hl, hm]
    push_cast
    simp only [max_def]
    split_ifs <;> first | linarith | (exfalso; linarith)

def MemOK (mem : ℤ → ℝ) (i j : ℕ) : Prop :=
  (∀ a : ℤ, a < (2 : ℤ) + n + n' → mem a = ramInput2 s s' a) ∧
  ∀ i' j', i' ≤ n → j' ≤ n' → (i' < i ∨ i' = 0 ∨ j' = 0 ∨ (i' = i ∧ j' < j)) →
    mem (cell n n' i' j') = (L s s' i' j' : ℝ)

def RB (c : RAMConfig) : Prop :=
  c.regs 0 = 0 ∧ c.regs 1 = 1 ∧ c.regs 2 = n ∧ c.regs 3 = n'

def ILA (k : ℕ) (c : RAMConfig) : Prop :=
  c.pc = 8 ∧ RB (n := n) (n' := n') c ∧ c.regs 20 = (n : ℝ) - k ∧ c.ptrs 0 = 1 ∧
  c.ptrs 2 = 2 + (k : ℤ) ∧ c.ptrs 3 = 2 + (k : ℤ) ∧ c.ptrs 4 = 2 + (k : ℤ) ∧
  c.ptrs 5 = -(k : ℤ) ∧ c.mem = ramInput2 s s'

def ILB (k : ℕ) (c : RAMConfig) : Prop :=
  c.pc = 16 ∧ RB (n := n) (n' := n') c ∧ c.regs 20 = (n' : ℝ) - k ∧
  c.ptrs 2 = 2 + (n : ℤ) + 2 * k ∧ c.ptrs 3 = 2 + (n : ℤ) + k ∧ c.ptrs 4 = 2 + (n : ℤ) ∧
  c.ptrs 5 = -(n : ℤ) ∧ c.mem = ramInput2 s s'

def OI (i : ℕ) (c : RAMConfig) : Prop :=
  c.pc = 27 ∧ RB (n := n) (n' := n') c ∧ c.regs 4 = i ∧ c.ptrs 0 = 1 + (i : ℤ) ∧
  c.ptrs 2 = cell n n' i 1 ∧ c.ptrs 3 = cell n n' (i - 1) 1 ∧ c.ptrs 4 = 2 + (n : ℤ) ∧
  c.ptrs 5 = -(n : ℤ) ∧ MemOK s s' c.mem i 0

def II (i j : ℕ) (c : RAMConfig) : Prop :=
  c.pc = 33 ∧ RB (n := n) (n' := n') c ∧ c.regs 4 = i ∧ c.regs 5 = j ∧
  c.regs 6 = ramInput2 s s' (1 + (i : ℤ)) ∧ c.ptrs 0 = 1 + (i : ℤ) ∧
  c.ptrs 1 = 1 + (n : ℤ) + j ∧
  c.ptrs 2 = cell n n' i j ∧ c.ptrs 3 = cell n n' (i - 1) j ∧ c.ptrs 4 = 2 + (n : ℤ) ∧
  c.ptrs 5 = -(n : ℤ) ∧ MemOK s s' c.mem i j

def ILC (k : ℕ) (c : RAMConfig) : Prop :=
  c.pc = 72 ∧ RB (n := n) (n' := n') c ∧ c.regs 20 = (n' : ℝ) - k ∧
  c.ptrs 0 = 2 + (n : ℤ) ∧ c.ptrs 1 = 1 + (n : ℤ) + k ∧ c.ptrs 2 = cell n n' n k ∧
  c.ptrs 5 = -(n : ℤ) ∧ MemOK s s' c.mem (n + 1) 0

theorem ila_start : ILA s s' 0 (RAMRun prog2 (ramInput2 s s') 8) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := b_init (ramInput2 s s')
  unfold RAMRun
  refine ⟨h1, ⟨h2, h3, by rw [h4, x0], by rw [h5, x1]⟩, by rw [h6, x0]; simp, h7, by rw [h8]; simp,
    by rw [h9]; simp, by rw [h10]; simp, by rw [h11]; simp, h12⟩

theorem ila_step (k : ℕ) (c : RAMConfig) (h : ILA s s' k c) (hk : k < n) :
    ILA s s' (k + 1) ((RAMStep prog2)^[7] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, ⟨r0, r1, r2, r3⟩, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only at h1 r0 r1 r2 r3 h3 h4 h5 h6 h7 h8 h9
  subst h1
  have hpos : ¬ regs 20 ≤ 0 := by
    rw [h3]; have : (k : ℝ) < n := by exact_mod_cast hk
    linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := b_A regs ptrs mem hpos (by rw [r0])
  refine ⟨g1, ⟨by rw [g2, r0], by rw [g3, r1], by rw [g4, r2], by rw [g5, r3]⟩, ?_, by rw [g7, h4],
    ?_, ?_, ?_, ?_, by rw [g12, h9]⟩
  · rw [g6, h3, r1]; push_cast; ring
  · rw [g8, h5]; push_cast; ring
  · rw [g9, h6]; push_cast; ring
  · rw [g10, h7]; push_cast; ring
  · rw [g11, h8]; push_cast; ring

theorem ila_run : ∀ k ≤ n, ILA s s' k (RAMRun prog2 (ramInput2 s s') (8 + 7 * k)) := by
  intro k
  induction k with
  | zero => intro _; exact ila_start s s'
  | succ k ih =>
    intro hk
    have := ila_step s s' k _ (ih (by omega)) (by omega)
    rw [show 8 + 7 * (k + 1) = (8 + 7 * k) + 7 by ring, run_add]
    exact this

theorem ila_exit (c : RAMConfig) (h : ILA s s' n c) :
    ILB s s' 0 ((RAMStep prog2)^[2] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, ⟨r0, r1, r2, r3⟩, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only at h1 r0 r1 r2 r3 h3 h4 h5 h6 h7 h8 h9
  subst h1
  have hz : regs 20 ≤ 0 := by rw [h3]; simp
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := b_Aexit regs ptrs mem hz
  refine ⟨g1, ⟨by rw [g2, r0], by rw [g3, r1], by rw [g4, r2], by rw [g5, r3]⟩,
    by rw [g6, r3, r0]; simp, by rw [g8, h5]; simp, by rw [g9, h6]; simp, by rw [g10, h7],
    by rw [g11, h8], by rw [g12, h9]⟩

theorem ilb_step (k : ℕ) (c : RAMConfig) (h : ILB s s' k c) (hk : k < n') :
    ILB s s' (k + 1) ((RAMStep prog2)^[6] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, ⟨r0, r1, r2, r3⟩, h3, h5, h6, h7, h8, h9⟩ := h
  simp only at h1 r0 r1 r2 r3 h3 h5 h6 h7 h8 h9
  subst h1
  have hpos : ¬ regs 20 ≤ 0 := by
    rw [h3]; have : (k : ℝ) < n' := by exact_mod_cast hk
    linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := b_B regs ptrs mem hpos (by rw [r0])
  refine ⟨g1, ⟨by rw [g2, r0], by rw [g3, r1], by rw [g4, r2], by rw [g5, r3]⟩, ?_,
    ?_, ?_, by rw [g10, h7], by rw [g11, h8], by rw [g12, h9]⟩
  · rw [g6, h3, r1]; push_cast; ring
  · rw [g8, h5]; push_cast; ring
  · rw [g9, h6]; push_cast; ring

theorem ilb_run (t0 : ℕ) (h0 : ILB s s' 0 (RAMRun prog2 (ramInput2 s s') t0)) :
    ∀ k ≤ n', ILB s s' k (RAMRun prog2 (ramInput2 s s') (t0 + 6 * k)) := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
    intro hk
    have := ilb_step s s' k _ (ih (by omega)) (by omega)
    rw [show t0 + 6 * (k + 1) = (t0 + 6 * k) + 6 by ring, run_add]
    exact this

theorem ilb_exit (c : RAMConfig) (h : ILB s s' n' c) :
    OI s s' 1 ((RAMStep prog2)^[6] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, ⟨r0, r1, r2, r3⟩, h3, h5, h6, h7, h8, h9⟩ := h
  simp only at h1 r0 r1 r2 r3 h3 h5 h6 h7 h8 h9
  subst h1
  have hz : regs 20 ≤ 0 := by rw [h3]; simp
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := b_Bexit regs ptrs mem hz
  refine ⟨g1, ⟨by rw [g2, r0], by rw [g3, r1], by rw [g4, r2], by rw [g5, r3]⟩,
    by rw [g6]; simp, by rw [g7]; simp, ?_, ?_, by rw [g10, h7], by rw [g11, h8], ?_⟩
  · rw [g8, h5]; unfold cell; push_cast; ring
  · rw [g9, h6]; unfold cell; simp only [Nat.sub_self, Nat.cast_zero, zero_mul]; push_cast; ring
  · rw [g12, h9]
    refine ⟨fun a _ => rfl, ?_⟩
    intro i' j' _ _ hc
    rw [xhi s s' _ (cell_ge n n' i' j')]
    rcases hc with hc | hc | hc | hc
    · have : i' = 0 := by omega
      subst this; simp [L_zero_left]
    · subst hc; simp [L_zero_left]
    · subst hc; simp [L_zero_right]
    · omega

theorem o_enter (i : ℕ) (c : RAMConfig) (h : OI s s' i c) (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    II s s' i 1 ((RAMStep prog2)^[5] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, ⟨r0, r1, r2, r3⟩, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only at h1 r0 r1 r2 r3 h4 h5 h6 h7 h8 h9 h10
  subst h1
  have hle : regs 4 - regs 2 ≤ 0 := by
    rw [h4, r2]; have : (i : ℝ) ≤ n := by exact_mod_cast hi2
    linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ :=
    b_Oenter regs ptrs mem hle
  refine ⟨g1, ⟨by rw [g2, r0], by rw [g3, r1], by rw [g4, r2], by rw [g5, r3]⟩, by rw [g6, h4],
    by rw [g7]; simp, ?_, by rw [g9, h5], ?_, by rw [g11, h6], by rw [g12, h7], by rw [g13, h8],
    by rw [g14, h9], ?_⟩
  · rw [g8, h5]; exact h10.1 (1 + (i : ℤ)) (by omega)
  · rw [g10, h8]; push_cast; ring
  · rw [g15]
    refine ⟨h10.1, ?_⟩
    intro i' j' hi' hj' hc
    apply h10.2 i' j' hi' hj'
    omega

set_option maxHeartbeats 1000000 in
theorem i_step (i0 j0 : ℕ) (c : RAMConfig)
    (h : II s s' (i0 + 1) (j0 + 1) c) (hi2 : i0 + 1 ≤ n) (hj2 : j0 + 1 ≤ n') :
    II s s' (i0 + 1) (j0 + 2) ((RAMStep prog2)^[28] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, ⟨r0, r1, r2, r3⟩, h4, h5, h6, h7, h8, h9, h10, h11, h12, h14⟩ := h
  simp only at h1 r0 r1 r2 r3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h14
  subst h1
  have hle : regs 5 - regs 3 ≤ 0 := by
    rw [h5, r3]; have : ((j0 + 1 : ℕ) : ℝ) ≤ n' := by exact_mod_cast hj2
    linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ :=
    b_body regs ptrs mem hle (by rw [r0])
  have hm : regs 1 - (regs 6 - mem (ptrs 1)) / (regs 6 - mem (ptrs 1)) =
      (eq' s s' i0 j0 : ℝ) := by
    rw [r1, h6, h8, h14.1 (1 + (n : ℤ) + ((j0 + 1 : ℕ) : ℤ)) (by push_cast; omega)]
    have := eq_real s s' (i0 + 1) (j0 + 1) (by omega) hi2 (by omega) hj2
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at this
    exact this
  have hup : mem (ptrs 3) = (L s s' i0 (j0 + 1) : ℝ) := by
    rw [h10]; simp only [Nat.add_sub_cancel]
    exact h14.2 i0 (j0 + 1) (by omega) hj2 (Or.inl (by omega))
  have hdg : mem (ptrs 3 - 1) = (L s s' i0 j0 : ℝ) := by
    rw [h10]; simp only [Nat.add_sub_cancel]; rw [cell_pred]
    exact h14.2 i0 j0 (by omega) (by omega) (Or.inl (by omega))
  have hlf : mem (ptrs 2 - 1) = (L s s' (i0 + 1) j0 : ℝ) := by
    rw [h9, cell_pred]
    exact h14.2 (i0 + 1) j0 hi2 (by omega) (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))
  have hv : mem (ptrs 3 - 1) + (regs 1 - (regs 1 - (mem (ptrs 3) - mem (ptrs 3 - 1))) *
      (regs 1 - (mem (ptrs 2 - 1) - mem (ptrs 3 - 1))) *
      (regs 1 - (regs 1 - (regs 6 - mem (ptrs 1)) / (regs 6 - mem (ptrs 1))))) =
      (L s s' (i0 + 1) (j0 + 1) : ℝ) := by
    rw [hm, hup, hdg, hlf, r1]
    exact L_formula s s' i0 j0
  refine ⟨g1, ⟨by rw [g2, r0], by rw [g3, r1], by rw [g4, r2], by rw [g5, r3]⟩, by rw [g6, h4],
    ?_, by rw [g8, h6], by rw [g9, h7], ?_, ?_, ?_, by rw [g13, h11], by rw [g14, h12], ?_⟩
  · rw [g7, h5, r1]; push_cast; ring
  · rw [g10, h8]; push_cast; ring
  · rw [g11, h9, cell_succ]
  · rw [g12, h10, cell_succ]
  · rw [g15, hv, h9]
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [Function.update_of_ne (by have := cell_ge n n' (i0 + 1) (j0 + 1); omega)]
      exact h14.1 a ha
    · intro i' j' hi' hj' hc
      by_cases he : i' = i0 + 1 ∧ j' = j0 + 1
      · obtain ⟨rfl, rfl⟩ := he
        rw [Function.update_self]
      · rw [Function.update_of_ne]
        · apply h14.2 i' j' hi' hj'
          omega
        · intro hh
          exact he (cell_inj hj' hj2 hh)

theorem i_run (i0 : ℕ) (hi2 : i0 + 1 ≤ n) (t0 : ℕ)
    (h0 : II s s' (i0 + 1) 1 (RAMRun prog2 (ramInput2 s s') t0)) :
    ∀ j ≤ n', II s s' (i0 + 1) (j + 1) (RAMRun prog2 (ramInput2 s s') (t0 + 28 * j)) := by
  intro j
  induction j with
  | zero => intro _; simpa using h0
  | succ j ih =>
    intro hj
    have := i_step s s' i0 j _ (ih (by omega)) hi2 (by omega)
    rw [show t0 + 28 * (j + 1) = (t0 + 28 * j) + 28 by ring, run_add]
    exact this

theorem i_exit (i0 : ℕ) (c : RAMConfig) (h : II s s' (i0 + 1) (n' + 1) c) :
    OI s s' (i0 + 2) ((RAMStep prog2)^[8] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, ⟨r0, r1, r2, r3⟩, h4, h5, h6, h7, h8, h9, h10, h11, h12, h14⟩ := h
  simp only at h1 r0 r1 r2 r3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h14
  subst h1
  have hgt : ¬ regs 5 - regs 3 ≤ 0 := by rw [h5, r3]; push_cast; linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ :=
    b_Iexit regs ptrs mem hgt (by rw [r0])
  refine ⟨g1, ⟨by rw [g2, r0], by rw [g3, r1], by rw [g4, r2], by rw [g5, r3]⟩, ?_, ?_, ?_, ?_,
    by rw [g10, h11], by rw [g11, h12], ?_⟩
  · rw [g6, h4, r1]; push_cast; ring
  · rw [g7, h7]; push_cast; ring
  · rw [g8, h9]; exact cell_row n n' (i0 + 1)
  · rw [g9, h10]; simp only [Nat.add_sub_cancel]
    rw [show i0 + 2 - 1 = i0 + 1 by omega]; exact cell_row n n' i0
  · rw [g12]
    refine ⟨h14.1, ?_⟩
    intro i' j' hi' hj' hc
    apply h14.2 i' j' hi' hj'
    omega

theorem o_run : ∀ k ≤ n, OI s s' (k + 1)
      (RAMRun prog2 (ramInput2 s s') (7 * n + 6 * n' + 16 + k * (28 * n' + 13))) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hA := ila_exit s s' _ (ila_run s s' n le_rfl)
    rw [← run_add] at hA
    have hB := ilb_exit s s' _ (ilb_run s s' _ hA n' le_rfl)
    rw [← run_add] at hB
    rw [show 7 * n + 6 * n' + 16 + 0 * (28 * n' + 13) = 8 + 7 * n + 2 + 6 * n' + 6 by ring]
    exact hB
  | succ k ih =>
    intro hk
    have h1 := o_enter s s' (k + 1) _ (ih (by omega)) (by omega) (by omega)
    rw [← run_add] at h1
    have h2 := i_run s s' k (by omega) _ h1 n' le_rfl
    have h3 := i_exit s s' k _ h2
    rw [← run_add] at h3
    rw [show 7 * n + 6 * n' + 16 + (k + 1) * (28 * n' + 13) =
      7 * n + 6 * n' + 16 + k * (28 * n' + 13) + 5 + 28 * n' + 8 by ring]
    exact h3

theorem o_exit (c : RAMConfig) (h : OI s s' (n + 1) c) :
    ILC s s' 0 ((RAMStep prog2)^[8] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, ⟨r0, r1, r2, r3⟩, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only at h1 r0 r1 r2 r3 h4 h5 h6 h7 h8 h9 h10
  subst h1
  have hgt : ¬ regs 4 - regs 2 ≤ 0 := by rw [h4, r2]; push_cast; linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ :=
    b_Oexit regs ptrs mem hgt (by rw [r0])
  refine ⟨g1, ⟨by rw [g2, r0], by rw [g3, r1], by rw [g4, r2], by rw [g5, r3]⟩,
    by rw [g6, r3, r0]; simp, ?_, ?_, ?_, by rw [g10, h9], by rw [g11]; exact h10⟩
  · rw [g7, h5]; push_cast; ring
  · rw [g8, h8]; push_cast; ring
  · rw [g9, h7]; simp only [Nat.add_sub_cancel]; unfold cell; push_cast; ring

theorem ilc_step (k : ℕ) (c : RAMConfig) (h : ILC s s' k c) (hk : k < n') :
    ILC s s' (k + 1) ((RAMStep prog2)^[5] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, ⟨r0, r1, r2, r3⟩, h3, h4, h5, h6, h7, h8⟩ := h
  simp only at h1 r0 r1 r2 r3 h3 h4 h5 h6 h7 h8
  subst h1
  have hpos : ¬ regs 20 ≤ 0 := by
    rw [h3]; have : (k : ℝ) < n' := by exact_mod_cast hk
    linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := b_C regs ptrs mem hpos (by rw [r0])
  refine ⟨g1, ⟨by rw [g2, r0], by rw [g3, r1], by rw [g4, r2], by rw [g5, r3]⟩, ?_,
    by rw [g7, h4], ?_, ?_, by rw [g10, h7], by rw [g11]; exact h8⟩
  · rw [g6, h3, r1]; push_cast; ring
  · rw [g8, h5]; push_cast; ring
  · rw [g9, h6, cell_succ]

theorem ilc_run (t0 : ℕ) (h0 : ILC s s' 0 (RAMRun prog2 (ramInput2 s s') t0)) :
    ∀ k ≤ n', ILC s s' k (RAMRun prog2 (ramInput2 s s') (t0 + 5 * k)) := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
    intro hk
    have := ilc_step s s' k _ (ih (by omega)) (by omega)
    rw [show t0 + 5 * (k + 1) = (t0 + 5 * k) + 5 by ring, run_add]
    exact this

end

end Eo8T

namespace Eo8T
open Eo8L EditPRC.Boost

variable {Γ : Type} [Fintype Γ]

section
variable {n n' : ℕ} (s : Fin n → Γ) (s' : Fin n' → Γ)

def MemTB (mem : ℤ → ℝ) (i j : ℕ) : Prop :=
  (∀ a : ℤ, 0 ≤ a → a < (2 : ℤ) + n + n' → mem a = ramInput2 s s' a) ∧
  (∀ i' j', i' ≤ n → j' ≤ n' → mem (cell n n' i' j') = (L s s' i' j' : ℝ)) ∧
  ∃ W : List (ℕ × ℕ), tb s s' n n' = W ++ tb s s' i j ∧ (∀ p ∈ W, i ≤ p.1) ∧
    (∀ a b : ℕ, (a, b) ∈ W → mem (-1 - (a : ℤ)) = (b : ℝ) + 1) ∧
    (∀ a : ℕ, (∀ b, (a, b) ∉ W) → mem (-1 - (a : ℤ)) = 0)

def TBI (i j : ℕ) (c : RAMConfig) : Prop :=
  c.pc = 80 ∧ RB (n := n) (n' := n') c ∧ c.regs 4 = i ∧ c.regs 5 = j ∧
  c.ptrs 0 = 1 + (i : ℤ) ∧ c.ptrs 1 = 1 + (n : ℤ) + j ∧ c.ptrs 2 = cell n n' i j ∧
  c.ptrs 5 = -(i : ℤ) ∧ i ≤ n ∧ j ≤ n' ∧ MemTB s s' c.mem i j

def FinalMem (mem : ℤ → ℝ) : Prop :=
  (∀ a b : ℕ, (a, b) ∈ tb s s' n n' → mem (-1 - (a : ℤ)) = (b : ℝ) + 1) ∧
  (∀ a : ℕ, (∀ b, (a, b) ∉ tb s s' n n') → mem (-1 - (a : ℤ)) = 0)

theorem ilc_exit (c : RAMConfig) (h : ILC s s' n' c) :
    TBI s s' n n' ((RAMStep prog2)^[4] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, ⟨r0, r1, r2, r3⟩, h3, h4, h5, h6, h7, h8⟩ := h
  simp only at h1 r0 r1 r2 r3 h3 h4 h5 h6 h7 h8
  subst h1
  have hz : regs 20 ≤ 0 := by rw [h3]; simp
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := b_Cexit regs ptrs mem hz
  refine ⟨g1, ⟨by rw [g2, r0], by rw [g3, r1], by rw [g4, r2], by rw [g5, r3]⟩,
    by rw [g6, r2, r0]; simp, by rw [g7, r3, r0]; simp, ?_, by rw [g9, h5], by rw [g10, h6],
    by rw [g11, h7], le_rfl, le_rfl, ?_⟩
  · rw [g8, h4]; ring
  · rw [g12]
    refine ⟨fun a _ ha => h8.1 a ha, fun i' j' hi' hj' => h8.2 i' j' hi' hj' (Or.inl (by omega)),
      [], by simp, by simp, by simp, ?_⟩
    intro a _
    rw [h8.1 (-1 - (a : ℤ)) (by omega), xneg s s' (-1 - (a : ℤ)) (by omega)]

theorem walk (k : ℕ) : ∀ (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ), regs 0 = 0 → regs 1 = 1 →
    regs 20 = k →
    let c := (RAMStep prog2)^[4 * k + 1] ⟨88, regs, ptrs, mem⟩
    c.pc = 92 ∧ c.regs 0 = regs 0 ∧ c.regs 1 = regs 1 ∧ c.regs 2 = regs 2 ∧ c.regs 3 = regs 3 ∧
    c.regs 4 = regs 4 ∧ c.regs 5 = regs 5 ∧ c.regs 10 = regs 10 ∧ c.ptrs 0 = ptrs 0 ∧
    c.ptrs 1 = ptrs 1 ∧ c.ptrs 2 = ptrs 2 ∧ c.ptrs 5 = ptrs 5 ∧ c.ptrs 6 = ptrs 6 - k ∧
    c.mem = mem := by
  induction k with
  | zero =>
    intro regs ptrs mem _ _ h20
    have : regs 20 ≤ 0 := by rw [h20]; simp
    dsimp only
    simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_one]
    rw [b_Wexit regs ptrs mem this]
    simp
  | succ k ih =>
    intro regs ptrs mem h0 h1 h20
    have hpos : ¬ regs 20 ≤ 0 := by rw [h20]; push_cast; linarith
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ :=
      b_W regs ptrs mem hpos (by rw [h0])
    dsimp only
    rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by ring, Function.iterate_add_apply]
    generalize hc : (RAMStep prog2)^[4] ⟨88, regs, ptrs, mem⟩ = c at *
    obtain ⟨pc, regs', ptrs', mem'⟩ := c
    simp only at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15
    subst g1
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩ :=
      ih regs' ptrs' mem' (by rw [g2, h0]) (by rw [g3, h1]) (by rw [g9, h20, h1]; push_cast; ring)
    refine ⟨f1, by rw [f2, g2], by rw [f3, g3], by rw [f4, g4], by rw [f5, g5], by rw [f6, g6],
      by rw [f7, g7], by rw [f8, g8], by rw [f9, g10], by rw [f10, g11], by rw [f11, g12],
      by rw [f12, g13], ?_, by rw [f14, g15]⟩
    rw [f13, g14]; push_cast; ring

theorem tb_step (i0 j0 : ℕ) (c : RAMConfig) (h : TBI s s' (i0 + 1) (j0 + 1) c) :
    ∃ d i' j', d ≤ 4 * n' + 25 ∧ i' + j' < i0 + 1 + j0 + 1 ∧
      TBI s s' i' j' ((RAMStep prog2)^[d] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, ⟨r0, r1, r2, r3⟩, h4, h5, h6, h7, h8, h9, hi, hj, hM⟩ := h
  simp only at h1 r0 r1 r2 r3 h4 h5 h6 h7 h8 h9 hM
  subst h1
  obtain ⟨M1, M2, W, hW1, hW2, hW3, hW4⟩ := hM
  have p4 : ¬ regs 4 ≤ 0 := by rw [h4]; push_cast; linarith
  have p5 : ¬ regs 5 ≤ 0 := by rw [h5]; push_cast; linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ :=
    b_Tenter regs ptrs mem p4 p5
  -- the symbol comparison
  have hr10 : 1 - (mem (ptrs 0) - mem (ptrs 1)) / (mem (ptrs 0) - mem (ptrs 1)) =
      (eq' s s' i0 j0 : ℝ) := by
    rw [h6, h7, M1 (1 + ((i0 + 1 : ℕ) : ℤ)) (by omega) (by push_cast; omega),
      M1 (1 + (n : ℤ) + ((j0 + 1 : ℕ) : ℤ)) (by omega) (by push_cast; omega)]
    have := eq_real s s' (i0 + 1) (j0 + 1) (by omega) hi (by omega) hj
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at this
    exact this
  generalize hc1 : (RAMStep prog2)^[8] ⟨80, regs, ptrs, mem⟩ = c1 at *
  obtain ⟨pc1, regs1, ptrs1, mem1⟩ := c1
  simp only at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15
  subst g1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩ :=
    walk (n' + 1) regs1 ptrs1 mem1 (by rw [g2, r0]) (by rw [g3, r1])
      (by rw [g9, r3, r1]; push_cast; ring)
  generalize hc2 : (RAMStep prog2)^[4 * (n' + 1) + 1] ⟨88, regs1, ptrs1, mem1⟩ = c2 at *
  obtain ⟨pc2, regs2, ptrs2, mem2⟩ := c2
  simp only at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  subst f1
  have e2 : regs2 0 = 0 := by rw [f2, g2, r0]
  have e1 : regs2 1 = 1 := by rw [f3, g3, r1]
  have eP6 : ptrs2 6 = cell n n' i0 (j0 + 1) := by
    rw [f13, g14, h8, ← cell_up n n' i0 (j0 + 1)]; push_cast; ring
  have eP2 : ptrs2 2 = cell n n' (i0 + 1) (j0 + 1) := by rw [f11, g12, h8]
  have eM : mem2 = mem := by rw [f14, g15]
  have hr10' : regs2 10 = 1 - (eq' s s' i0 j0 : ℝ) := by rw [f8, g8, ← hr10]; ring
  have hcomp : ∀ d, (RAMStep prog2)^[8 + (4 * (n' + 1) + 1) + d] ⟨80, regs, ptrs, mem⟩ =
      (RAMStep prog2)^[d] ⟨92, regs2, ptrs2, mem2⟩ := by
    intro d
    rw [show 8 + (4 * (n' + 1) + 1) + d = d + ((4 * (n' + 1) + 1) + 8) by ring,
      Function.iterate_add_apply, Function.iterate_add_apply, hc1, hc2]
  have hE := eq'_le s s' i0 j0
  by_cases heq : eq' s s' i0 j0 = 1
  · -- diagonal move
    have h10 : regs2 10 ≤ 0 := by rw [hr10', heq]; simp
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ := b_EQ regs2 ptrs2 mem2 h10 (by rw [e2])
    refine ⟨8 + (4 * (n' + 1) + 1) + 10, i0, j0, by omega, by omega, ?_⟩
    rw [hcomp]
    refine ⟨k1, ⟨by rw [k2, e2], by rw [k3, e1], by rw [k4, f4, g4, r2], by rw [k5, f5, g5, r3]⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega, ?_⟩
    · rw [k6, f6, g6, h4, e1]; push_cast; ring
    · rw [k7, f7, g7, h5, e1]; push_cast; ring
    · rw [k8, f9, g10, h6]; push_cast; ring
    · rw [k9, f10, g11, h7]; push_cast; ring
    · rw [k10, eP6, cell_pred]
    · rw [k11, f12, g13, h9]; push_cast; ring
    · rw [k12, eM, f12, g13, h9, f7, g7, h5]
      have hne : ∀ a : ℤ, 0 ≤ a → a ≠ -((i0 + 1 : ℕ) : ℤ) := by intro a ha; push_cast; omega
      refine ⟨fun a ha hb => ?_, fun i' j' hi' hj' => ?_, W ++ [(i0, j0)], ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (hne a ha)]; exact M1 a ha hb
      · rw [Function.update_of_ne (hne (cell n n' i' j') (by have := cell_ge n n' i' j'; omega))]
        exact M2 i' j' hi' hj'
      · rw [hW1, tb_succ, if_pos heq]; simp
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · have := hW2 p hp; omega
        · simp at hp; subst hp; exact le_rfl
      · intro a b hab
        rcases List.mem_append.1 hab with hab | hab
        · have := hW2 _ hab
          simp only at this
          rw [Function.update_of_ne (by push_cast; omega)]
          exact hW3 a b hab
        · simp at hab
          obtain ⟨ha1, hb1⟩ := hab
          rw [ha1, hb1, show -1 - (i0 : ℤ) = -((i0 + 1 : ℕ) : ℤ) by push_cast; ring,
            Function.update_self]
          simp
      · intro a ha
        have hna : a ≠ i0 := by
          intro e; subst e; exact ha j0 (List.mem_append_right _ (by simp))
        rw [Function.update_of_ne (by push_cast; omega)]
        exact hW4 a (fun b hb => ha b (List.mem_append_left _ hb))
  · have he0 : eq' s s' i0 j0 = 0 := by omega
    have h10 : ¬ regs2 10 ≤ 0 := by rw [hr10', he0]; simp
    have hlf : mem2 (ptrs2 2 - 1) = (L s s' (i0 + 1) j0 : ℝ) := by
      rw [eM, eP2, cell_pred]; exact M2 _ _ hi (by omega)
    have hup : mem2 (ptrs2 6) = (L s s' i0 (j0 + 1) : ℝ) := by
      rw [eM, eP6]; exact M2 _ _ (by omega) hj
    by_cases hcmp : mem2 (ptrs2 2 - 1) - mem2 (ptrs2 6) ≤ 0
    · -- up move
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ :=
        b_UP regs2 ptrs2 mem2 h10 hcmp (by rw [e2])
      have hle : L s s' (i0 + 1) j0 ≤ L s s' i0 (j0 + 1) := by
        rw [hlf, hup] at hcmp
        have : (L s s' (i0 + 1) j0 : ℝ) ≤ L s s' i0 (j0 + 1) := by linarith
        exact_mod_cast this
      refine ⟨8 + (4 * (n' + 1) + 1) + 12, i0, j0 + 1, by omega, by omega, ?_⟩
      rw [hcomp]
      refine ⟨k1, ⟨by rw [k2, e2], by rw [k3, e1], by rw [k4, f4, g4, r2], by rw [k5, f5, g5, r3]⟩,
        ?_, by rw [k7, f7, g7, h5], ?_, by rw [k9, f10, g11, h7], by rw [k10, eP6], ?_,
        by omega, hj, ?_⟩
      · rw [k6, f6, g6, h4, e1]; push_cast; ring
      · rw [k8, f9, g10, h6]; push_cast; ring
      · rw [k11, f12, g13, h9]; push_cast; ring
      · rw [k12, eM]
        refine ⟨M1, M2, W, ?_, fun p hp => by have := hW2 p hp; omega, hW3, hW4⟩
        rw [hW1, tb_succ, if_neg heq, if_pos hle]
    · -- left move
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ :=
        b_LEFT regs2 ptrs2 mem2 h10 hcmp (by rw [e2])
      have hle : ¬ L s s' (i0 + 1) j0 ≤ L s s' i0 (j0 + 1) := by
        rw [hlf, hup] at hcmp
        intro hh
        have : (L s s' (i0 + 1) j0 : ℝ) ≤ L s s' i0 (j0 + 1) := by exact_mod_cast hh
        exact hcmp (by linarith)
      refine ⟨8 + (4 * (n' + 1) + 1) + 11, i0 + 1, j0, by omega, by omega, ?_⟩
      rw [hcomp]
      refine ⟨k1, ⟨by rw [k2, e2], by rw [k3, e1], by rw [k4, f4, g4, r2], by rw [k5, f5, g5, r3]⟩,
        by rw [k6, f6, g6, h4], ?_, by rw [k8, f9, g10, h6], ?_, ?_, by rw [k11, f12, g13, h9],
        hi, by omega, ?_⟩
      · rw [k7, f7, g7, h5, e1]; push_cast; ring
      · rw [k9, f10, g11, h7]; push_cast; ring
      · rw [k10, eP2, cell_pred]
      · rw [k12, eM]
        refine ⟨M1, M2, W, ?_, hW2, hW3, hW4⟩
        rw [hW1, tb_succ, if_neg heq, if_neg hle]

theorem tb_halt (i j : ℕ) (c : RAMConfig) (h : TBI s s' i j c) (hij : i = 0 ∨ j = 0) :
    ((RAMStep prog2)^[2] c).pc = 117 ∧ FinalMem s s' ((RAMStep prog2)^[2] c).mem := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, ⟨r0, r1, r2, r3⟩, h4, h5, h6, h7, h8, h9, hi, hj, hM⟩ := h
  simp only at h1 r0 r1 r2 r3 h4 h5 h6 h7 h8 h9 hM
  subst h1
  obtain ⟨M1, M2, W, hW1, hW2, hW3, hW4⟩ := hM
  have htb : tb s s' i j = [] := by
    rcases hij with rfl | rfl
    · exact tb_zero_left s s' j
    · exact tb_zero_right s s' i
  rw [htb, List.append_nil] at hW1
  have hc : (RAMStep prog2)^[2] ⟨80, regs, ptrs, mem⟩ = ⟨117, regs, ptrs, mem⟩ := by
    by_cases h4' : regs 4 ≤ 0
    · show RAMStep prog2 (RAMStep prog2 ⟨80, regs, ptrs, mem⟩) = _
      rw [b_H1 regs ptrs mem h4', b_halt ⟨117, regs, ptrs, mem⟩ rfl]
    · have : regs 5 ≤ 0 := by
        rcases hij with rfl | rfl
        · exact absurd (by rw [h4]; simp) h4'
        · rw [h5]; simp
      exact b_H2 regs ptrs mem h4' this
  rw [hc]
  refine ⟨rfl, fun a b hab => hW3 a b (hW1 ▸ hab), fun a ha => hW4 a (fun b hb => ha b (hW1 ▸ hb))⟩

theorem tb_loop : ∀ m, ∀ i j t, i + j = m →
    TBI s s' i j (RAMRun prog2 (ramInput2 s s') t) →
    ∃ t', t' ≤ t + m * (4 * n' + 25) + 2 ∧
      (RAMRun prog2 (ramInput2 s s') t').pc = 117 ∧
      FinalMem s s' (RAMRun prog2 (ramInput2 s s') t').mem := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i j t hm h
    rcases Nat.eq_zero_or_pos i with hi | hi
    · obtain ⟨a1, a2⟩ := tb_halt s s' i j _ h (Or.inl hi)
      rw [← run_add] at a1 a2
      exact ⟨t + 2, by omega, a1, a2⟩
    rcases Nat.eq_zero_or_pos j with hj | hj
    · obtain ⟨a1, a2⟩ := tb_halt s s' i j _ h (Or.inr hj)
      rw [← run_add] at a1 a2
      exact ⟨t + 2, by omega, a1, a2⟩
    obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
    obtain ⟨d, i', j', hd, hlt, hT⟩ := tb_step s s' i0 j0 _ h
    rw [← run_add] at hT
    obtain ⟨t', ht', a1, a2⟩ := ih (i' + j') (by omega) i' j' (t + d) rfl hT
    refine ⟨t', ?_, a1, a2⟩
    have : (i' + j') * (4 * n' + 25) + (4 * n' + 25) ≤ m * (4 * n' + 25) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega

theorem full_run : ∃ t', t' ≤ 28 * n * n' + 20 * n + 11 * n' + 28 + (n + n') * (4 * n' + 25) + 2 ∧
      (RAMRun prog2 (ramInput2 s s') t').pc = 117 ∧
      FinalMem s s' (RAMRun prog2 (ramInput2 s s') t').mem := by
  have hO := o_run s s' n le_rfl
  have hC := o_exit s s' _ hO
  rw [← run_add] at hC
  have hC2 := ilc_run s s' _ hC n' le_rfl
  have hT := ilc_exit s s' _ hC2
  rw [← run_add] at hT
  obtain ⟨t', ht', a1, a2⟩ := tb_loop s s' (n + n') n n' _ rfl hT
  refine ⟨t', ?_, a1, a2⟩
  have : 7 * n + 6 * n' + 16 + n * (28 * n' + 13) + 8 + 5 * n' + 4 =
      28 * n * n' + 20 * n + 11 * n' + 28 := by ring
  omega

end

end Eo8T

namespace Eo8T
open Eo8L EditPRC.Boost

theorem matches_iff {Γ : Type} [Fintype Γ] {n n' : ℕ} (s : Fin n → Γ) (s' : Fin n' → Γ)
    (mem : ℤ → ℝ) (hF : FinalMem s s' mem) (i j : ℕ) :
    mem (-1 - (i : ℤ)) = (j : ℝ) + 1 ↔ (i, j) ∈ tb s s' n n' := by
  constructor
  · intro h
    by_cases hb : ∃ b, (i, b) ∈ tb s s' n n'
    · obtain ⟨b, hb⟩ := hb
      rw [hF.1 i b hb] at h
      have : (b : ℝ) = j := by linarith
      have : b = j := by exact_mod_cast this
      rw [← this]; exact hb
    · push_neg at hb
      rw [hF.2 i hb] at h
      have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      linarith
  · intro h; exact hF.1 i j h

theorem part316 (Γ : Type) [Fintype Γ] :
    ∃ C : ℝ, ∀ ε : ℝ, ∃ R : SmaleNinth.RAMProgram,
      ∀ (n n' : ℕ) (s : Fin n → Γ) (s' : Fin n' → Γ) (dd di : ℕ) (surv : Finset (Fin n))
        (emb : Fin n → Fin n'),
        IsSelfMatching ε s → IsInsDel s s' dd di surv emb → di ≤ n →
        ∃ t : ℕ, (t : ℝ) ≤ C * (n : ℝ) ^ 2 / Real.sqrt ε + C ∧
          SmaleNinth.RAMHaltedWith R (SmaleNinth.RAMRun R (ramInput2 s s') t) true ∧
          (∀ i₁ i₂ j : ℕ, i₁ < n → i₂ < n → j < n' →
            RAMMatches (SmaleNinth.RAMRun R (ramInput2 s s') t) i₁ j →
            RAMMatches (SmaleNinth.RAMRun R (ramInput2 s s') t) i₂ j → i₁ = i₂) ∧
          (1 - ((dd : ℝ) + di) / n - 3 * Real.sqrt ε) * n ≤
            ((surv.filter (fun i : Fin n => RAMMatches (SmaleNinth.RAMRun R (ramInput2 s s') t)
              (i : ℕ) (emb i : ℕ))).card : ℝ) := by
  refine ⟨400, fun ε => ?_⟩
  by_cases hε : 0 < ε ∧ ε < 1 / 9
  · refine ⟨prog2, ?_⟩
    intro n n' s s' dd di surv emb hSM hID hdi
    obtain ⟨t', ht', a1, a2⟩ := full_run s s'
    have hsq0 : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε.1
    have hsq1 : Real.sqrt ε ≤ 1 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith [hε.2])
    refine ⟨t', ?_, halted_117 _ a1, ?_, ?_⟩
    · have hsurv : surv.card ≤ n := by
        have := Finset.card_le_univ surv; simpa using this
      have hn' : n' ≤ 2 * n := by
        have h1 := hID.2.1
        omega
      have h1 : n * n' ≤ n * (2 * n) := Nat.mul_le_mul_left _ hn'
      have h2 : (n + n') * (4 * n' + 25) ≤ (3 * n) * (8 * n + 25) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 := Nat.le_mul_self n
      have hnat : t' ≤ 400 * n ^ 2 + 400 := by nlinarith
      have hreal : (t' : ℝ) ≤ 400 * (n : ℝ) ^ 2 + 400 := by exact_mod_cast hnat
      have h4 : 400 * (n : ℝ) ^ 2 ≤ 400 * (n : ℝ) ^ 2 / Real.sqrt ε := by
        rw [le_div_iff₀ hsq0]
        have : 0 ≤ 400 * (n : ℝ) ^ 2 := by positivity
        nlinarith
      linarith
    · intro i₁ i₂ j _ _ _ hm1 hm2
      unfold RAMMatches at hm1 hm2
      have m1 := (matches_iff s s' _ a2 i₁ j).1 hm1
      have m2 := (matches_iff s s' _ a2 i₂ j).1 hm2
      obtain ⟨_, _, P3⟩ := tb_prop s s' n n'
      rcases pw_cases P3 m1 m2 with h | h | h
      · exact (Prod.ext_iff.1 h).1
      · exact absurd h.2 (lt_irrefl _)
      · exact absurd h.2 (lt_irrefl _)
    · have hf : surv.filter (fun i : Fin n => RAMMatches (SmaleNinth.RAMRun prog2 (ramInput2 s s') t')
          (i : ℕ) (emb i : ℕ)) = surv.filter (fun i : Fin n => ((i : ℕ), (emb i : ℕ)) ∈ tb s s' n n') := by
        apply Finset.filter_congr
        intro i _
        unfold RAMMatches
        exact matches_iff s s' _ a2 i (emb i)
      rw [hf]
      exact analysis s s' ε hε.1 (by linarith [hε.2]) dd di surv emb hSM hID
  · refine ⟨[SmaleNinth.RAMInstr.accept], ?_⟩
    intro n n' s s' dd di surv emb hSM hID hdi
    by_cases hε0 : ε ≤ 0
    · exfalso
      apply hSM
      refine ⟨0, by rw [Nat.cast_zero]; exact mul_nonpos_of_nonpos_of_nonneg hε0 (Nat.cast_nonneg n), ?_⟩
      exact ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
        fun a => a.elim0⟩
    have hε1 : 1 / 9 ≤ ε := by
      by_contra hc; exact hε ⟨by linarith, by linarith⟩
    have hsq : 1 / 3 ≤ Real.sqrt ε := by
      have : Real.sqrt (1 / 9) = 1 / 3 := by
        rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← this]; exact Real.sqrt_le_sqrt hε1
    have hsq0 : 0 < Real.sqrt ε := by linarith
    refine ⟨0, by simp only [Nat.cast_zero]; positivity,
      by simp [SmaleNinth.RAMHaltedWith, SmaleNinth.RAMRun], ?_, ?_⟩
    · intro i₁ i₂ j _ _ _ hm1 _
      unfold RAMMatches at hm1
      simp only [SmaleNinth.RAMRun, Function.iterate_zero, id] at hm1
      rw [xneg s s' (-1 - (i₁ : ℤ)) (by omega)] at hm1
      have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      linarith
    · have hδ : 0 ≤ ((dd : ℝ) + di) / n := by positivity
      have : (1 - ((dd : ℝ) + di) / n - 3 * Real.sqrt ε) * n ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg n)
      exact le_trans this (Nat.cast_nonneg _)

end Eo8T

open EditPRC.Boost in
theorem solution (Γ : Type) [Fintype Γ] :
    ∃ C : ℝ, ∀ ε : ℝ, ∃ R : SmaleNinth.RAMProgram,
      ∀ (n n' : ℕ) (s : Fin n → Γ) (s' : Fin n' → Γ) (dd di : ℕ) (surv : Finset (Fin n))
        (emb : Fin n → Fin n'),
        IsSelfMatching ε s → IsInsDel s s' dd di surv emb → di ≤ n →
        ∃ t : ℕ, (t : ℝ) ≤ C * (n : ℝ) ^ 2 / Real.sqrt ε + C ∧
          SmaleNinth.RAMHaltedWith R (SmaleNinth.RAMRun R (ramInput2 s s') t) true ∧
          (∀ i₁ i₂ j : ℕ, i₁ < n → i₂ < n → j < n' →
            RAMMatches (SmaleNinth.RAMRun R (ramInput2 s s') t) i₁ j →
            RAMMatches (SmaleNinth.RAMRun R (ramInput2 s s') t) i₂ j → i₁ = i₂) ∧
          (1 - ((dd : ℝ) + di) / n - 3 * Real.sqrt ε) * n ≤
            ((surv.filter (fun i : Fin n => RAMMatches (SmaleNinth.RAMRun R (ramInput2 s s') t)
              (i : ℕ) (emb i : ℕ))).card : ℝ) :=
  Eo8T.part316 Γ
