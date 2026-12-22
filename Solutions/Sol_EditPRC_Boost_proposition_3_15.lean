import Mathlib
import Definitions.Def_EditPRC_Boost_SelfMatching
import Definitions.Def_EditPRC_Boost_Machine

open Classical

namespace Eo8

variable {Γ : Type} {n : ℕ}

/-- symbols at 0-indexed positions a, b match off-diagonally -/
noncomputable def mt (s : Fin n → Γ) (a b : ℕ) : ℕ :=
  if ∃ ha : a < n, ∃ hb : b < n, a ≠ b ∧ s ⟨a, ha⟩ = s ⟨b, hb⟩ then 1 else 0

noncomputable def dp (s : Fin n → Γ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | i + 1, j + 1 => max (max (dp s i (j + 1)) (dp s (i + 1) j)) (dp s i j + mt s i j)

theorem dp_zero_left (s : Fin n → Γ) (j : ℕ) : dp s 0 j = 0 := by simp [dp]
theorem dp_zero_right (s : Fin n → Γ) (i : ℕ) : dp s i 0 = 0 := by cases i <;> simp [dp]
theorem dp_succ (s : Fin n → Γ) (i j : ℕ) : dp s (i+1) (j+1) =
    max (max (dp s i (j + 1)) (dp s (i + 1) j)) (dp s i j + mt s i j) := by simp [dp]

theorem mt_le (s : Fin n → Γ) (a b : ℕ) : mt s a b ≤ 1 := by unfold mt; split_ifs <;> omega

theorem dp_mono_left (s : Fin n → Γ) (i j : ℕ) : dp s i j ≤ dp s (i+1) j := by
  cases j with
  | zero => simp [dp_zero_right]
  | succ j => rw [dp_succ]; omega

theorem dp_mono_right (s : Fin n → Γ) (i j : ℕ) : dp s i j ≤ dp s i (j+1) := by
  cases i with
  | zero => simp [dp_zero_left]
  | succ i => rw [dp_succ]; omega

theorem dp_lip_left (s : Fin n → Γ) : ∀ j i, dp s (i+1) j ≤ dp s i j + 1 := by
  intro j
  induction j with
  | zero => intro i; simp [dp_zero_right]
  | succ j ih =>
    intro i
    rw [dp_succ]
    have h1 := ih i
    have h2 := dp_mono_right s i j
    have h3 := mt_le s i j
    omega

theorem dp_lip_right (s : Fin n → Γ) : ∀ i j, dp s i (j+1) ≤ dp s i j + 1 := by
  intro i
  induction i with
  | zero => intro j; simp [dp_zero_left]
  | succ i ih =>
    intro j
    rw [dp_succ]
    have h1 := ih j
    have h2 := dp_mono_left s i j
    have h3 := mt_le s i j
    omega

/-- prefix matchings -/
def PM (s : Fin n → Γ) (i j t : ℕ) : Prop :=
  ∃ f g : Fin t → ℕ, StrictMono f ∧ StrictMono g ∧ (∀ l, f l < i) ∧ (∀ l, g l < j) ∧
    ∀ l, mt s (f l) (g l) = 1

theorem PM_mono (s : Fin n → Γ) {i j t i' j' : ℕ} (h : PM s i j t) (hi : i ≤ i') (hj : j ≤ j') :
    PM s i' j' t := by
  obtain ⟨f, g, hf, hg, hfi, hgj, hm⟩ := h
  exact ⟨f, g, hf, hg, fun l => lt_of_lt_of_le (hfi l) hi, fun l => lt_of_lt_of_le (hgj l) hj, hm⟩

theorem PM_zero (s : Fin n → Γ) (i j : ℕ) : PM s i j 0 :=
  ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
    fun a => a.elim0, fun a => a.elim0⟩

theorem PM_snoc (s : Fin n → Γ) {i j t : ℕ} (h : PM s i j t) (hm : mt s i j = 1) :
    PM s (i+1) (j+1) (t+1) := by
  obtain ⟨f, g, hf, hg, hfi, hgj, hmm⟩ := h
  refine ⟨Fin.snoc f i, Fin.snoc g j, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · have ha : a.val < t := lt_trans hab b'.isLt
      have : a = Fin.castSucc ⟨a.val, ha⟩ := rfl
      rw [this]; simp only [Fin.snoc_castSucc]
      exact hf (show (⟨a.val, ha⟩ : Fin t) < b' from hab)
    · have ha : a.val < t := hab
      have : a = Fin.castSucc ⟨a.val, ha⟩ := rfl
      rw [this]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact hfi _
  · intro a b hab
    rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · have ha : a.val < t := lt_trans hab b'.isLt
      have : a = Fin.castSucc ⟨a.val, ha⟩ := rfl
      rw [this]; simp only [Fin.snoc_castSucc]
      exact hg (show (⟨a.val, ha⟩ : Fin t) < b' from hab)
    · have ha : a.val < t := hab
      have : a = Fin.castSucc ⟨a.val, ha⟩ := rfl
      rw [this]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact hgj _
  · intro l
    rcases Fin.eq_castSucc_or_eq_last l with ⟨l', rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]; exact lt_trans (hfi l') (Nat.lt_succ_self _)
    · simp
  · intro l
    rcases Fin.eq_castSucc_or_eq_last l with ⟨l', rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]; exact lt_trans (hgj l') (Nat.lt_succ_self _)
    · simp
  · intro l
    rcases Fin.eq_castSucc_or_eq_last l with ⟨l', rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]; exact hmm l'
    · simp [hm]

theorem PM_dp (s : Fin n → Γ) : ∀ i j, PM s i j (dp s i j) := by
  intro i
  induction i with
  | zero => intro j; rw [dp_zero_left]; exact PM_zero s _ _
  | succ i ihi =>
    intro j
    induction j with
    | zero => rw [dp_zero_right]; exact PM_zero s _ _
    | succ j ihj =>
      rw [dp_succ]
      by_cases h1 : dp s i (j+1) ≥ dp s (i+1) j ∧ dp s i (j+1) ≥ dp s i j + mt s i j
      · have : max (max (dp s i (j + 1)) (dp s (i + 1) j)) (dp s i j + mt s i j) = dp s i (j+1) := by
          omega
        rw [this]; exact PM_mono s (ihi (j+1)) (Nat.le_succ _) le_rfl
      by_cases h2 : dp s (i+1) j ≥ dp s i j + mt s i j
      · have : max (max (dp s i (j + 1)) (dp s (i + 1) j)) (dp s i j + mt s i j) = dp s (i+1) j := by
          omega
        rw [this]; exact PM_mono s ihj le_rfl (Nat.le_succ _)
      · have : max (max (dp s i (j + 1)) (dp s (i + 1) j)) (dp s i j + mt s i j) =
            dp s i j + mt s i j := by omega
        rw [this]
        have hm := mt_le s i j
        rcases (show mt s i j = 0 ∨ mt s i j = 1 by omega) with h | h
        · rw [h]; exact PM_mono s (ihi j) (Nat.le_succ _) (Nat.le_succ _)
        · rw [h]; exact PM_snoc s (ihi j) h

theorem PM_le_dp (s : Fin n → Γ) : ∀ i j t, PM s i j t → t ≤ dp s i j := by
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
      rw [dp_succ]
      cases t with
      | zero => simp
      | succ t =>
        obtain ⟨f, g, hf, hg, hfi, hgj, hm⟩ := h
        have hfl := hfi (Fin.last t)
        have hgl := hgj (Fin.last t)
        by_cases ha : f (Fin.last t) < i
        · have : PM s i (j+1) (t+1) := ⟨f, g, hf, hg, fun l =>
            lt_of_le_of_lt (hf.monotone (Fin.le_last l)) ha, hgj, hm⟩
          have := ihi (j+1) (t+1) this
          omega
        by_cases hb : g (Fin.last t) < j
        · have : PM s (i+1) j (t+1) := ⟨f, g, hf, hg, hfi, fun l =>
            lt_of_le_of_lt (hg.monotone (Fin.le_last l)) hb, hm⟩
          have := ihj (t+1) this
          omega
        have ea : f (Fin.last t) = i := by omega
        have eb : g (Fin.last t) = j := by omega
        have hmij : mt s i j = 1 := by rw [← ea, ← eb]; exact hm _
        have : PM s i j t := ⟨fun l => f (Fin.castSucc l), fun l => g (Fin.castSucc l),
          hf.comp (Fin.strictMono_castSucc), hg.comp (Fin.strictMono_castSucc),
          fun l => by rw [← ea]; exact hf (Fin.castSucc_lt_last l),
          fun l => by rw [← eb]; exact hg (Fin.castSucc_lt_last l),
          fun l => hm _⟩
        have := ihi j t this
        omega

theorem offdiag_iff_PM (s : Fin n → Γ) (t : ℕ) :
    EditPRC.Boost.IsOffDiagSelfMatching s t ↔ PM s n n t := by
  constructor
  · rintro ⟨f, g, hf, hg, hne, heq⟩
    refine ⟨fun l => (f l).val, fun l => (g l).val, fun a b h => hf h, fun a b h => hg h,
      fun l => (f l).isLt, fun l => (g l).isLt, fun l => ?_⟩
    unfold mt
    rw [if_pos]
    exact ⟨(f l).isLt, (g l).isLt, fun h => hne l (Fin.ext h), heq l⟩
  · rintro ⟨f, g, hf, hg, hfi, hgj, hm⟩
    refine ⟨fun l => ⟨f l, hfi l⟩, fun l => ⟨g l, hgj l⟩, fun a b h => hf h, fun a b h => hg h,
      ?_, ?_⟩
    · intro l h
      have := hm l
      unfold mt at this
      split_ifs at this with hh
      obtain ⟨_, _, hne, _⟩ := hh
      exact hne (congrArg Fin.val h)
    · intro l
      have := hm l
      unfold mt at this
      split_ifs at this with hh
      obtain ⟨_, _, _, he⟩ := hh
      exact he

theorem sm_iff_dp (s : Fin n → Γ) (ε : ℝ) :
    EditPRC.Boost.IsSelfMatching ε s ↔ ((dp s n n : ℕ) : ℝ) < ε * n := by
  unfold EditPRC.Boost.IsSelfMatching
  constructor
  · intro h
    by_contra hc
    exact h ⟨dp s n n, not_lt.1 hc, (offdiag_iff_PM s _).2 (PM_dp s n n)⟩
  · rintro h ⟨t, ht, hm⟩
    have := PM_le_dp s n n t ((offdiag_iff_PM s t).1 hm)
    have : (t : ℝ) ≤ dp s n n := by exact_mod_cast this
    linarith

end Eo8
open SmaleNinth

namespace Eo8R

noncomputable def prog (ε : ℝ) : RAMProgram := [
  .load 2 0, .const 1 1, .const 16 ε, .pset 2 (-2), .pset 3 (-2), .add 6 2 0,
  -- 6
  .jle 6 10, .pdec 2, .sub 6 6 1, .jle 0 6,
  -- 10
  .pdec 2, .const 3 1, .pset 0 1,
  -- 13
  .sub 7 3 2, .jle 7 16, .jle 0 56,
  -- 16
  .load 5 0, .const 4 1, .pset 1 1,
  -- 19
  .sub 7 4 2, .jle 7 22, .jle 0 51,
  -- 22
  .load 6 1, .sub 8 5 6, .div 9 8 8, .sub 9 1 9, .sub 10 3 4, .div 10 10 10, .mul 9 9 10,
  -- 29
  .load 11 3, .pinc 3, .load 12 3, .pdec 3, .pinc 2, .load 13 2, .pdec 2,
  -- 36
  .sub 11 11 12, .sub 13 13 12, .sub 11 1 11, .sub 13 1 13, .sub 9 1 9, .mul 11 11 13,
  -- 42
  .mul 11 11 9, .sub 11 1 11, .add 11 12 11, .store 2 11, .pdec 2, .pdec 3, .pinc 1,
  -- 49
  .add 4 4 1, .jle 0 19,
  -- 51
  .pdec 2, .pdec 3, .pinc 0, .add 3 3 1, .jle 0 13,
  -- 56
  .mul 14 2 16, .sub 15 14 11, .jle 15 60, .accept, .reject]

theorem blk_init (ε : ℝ) (x : ℤ → ℝ) (hx : x 0 = x 0) :
    let s' := (RAMStep (prog ε))^[6] ⟨0, fun _ => 0, fun _ => 0, x⟩
    s'.pc = 6 ∧ s'.regs 0 = 0 ∧ s'.regs 1 = 1 ∧ s'.regs 2 = x 0 ∧ s'.regs 16 = ε ∧
    s'.regs 6 = x 0 ∧ s'.regs 11 = 0 ∧ s'.ptrs 0 = 0 ∧ s'.ptrs 2 = -2 ∧ s'.ptrs 3 = -2 ∧
    s'.mem = x := by
  simp [Function.iterate_succ_apply', RAMStep, prog]

theorem blk_iloop (ε : ℝ) (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ)
    (h : ¬ regs 6 ≤ 0) (h0 : regs 0 ≤ 0) :
    let s' := (RAMStep (prog ε))^[4] ⟨6, regs, ptrs, mem⟩
    s'.pc = 6 ∧ s'.regs 0 = regs 0 ∧ s'.regs 1 = regs 1 ∧ s'.regs 2 = regs 2 ∧
    s'.regs 16 = regs 16 ∧
    s'.regs 6 = regs 6 - regs 1 ∧ s'.regs 11 = regs 11 ∧ s'.ptrs 0 = ptrs 0 ∧
    s'.ptrs 2 = ptrs 2 - 1 ∧ s'.ptrs 3 = ptrs 3 ∧ s'.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog, h, h0]

theorem blk_iexit (ε : ℝ) (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ)
    (h : regs 6 ≤ 0) :
    let s' := (RAMStep (prog ε))^[4] ⟨6, regs, ptrs, mem⟩
    s'.pc = 13 ∧ s'.regs 0 = regs 0 ∧ s'.regs 1 = regs 1 ∧ s'.regs 2 = regs 2 ∧
    s'.regs 16 = regs 16 ∧ s'.regs 3 = 1 ∧ s'.regs 11 = regs 11 ∧ s'.ptrs 0 = 1 ∧
    s'.ptrs 2 = ptrs 2 - 1 ∧ s'.ptrs 3 = ptrs 3 ∧ s'.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog, h]

theorem blk_oenter (ε : ℝ) (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ)
    (h : regs 3 - regs 2 ≤ 0) :
    let s' := (RAMStep (prog ε))^[5] ⟨13, regs, ptrs, mem⟩
    s'.pc = 19 ∧ s'.regs 0 = regs 0 ∧ s'.regs 1 = regs 1 ∧ s'.regs 2 = regs 2 ∧
    s'.regs 16 = regs 16 ∧ s'.regs 3 = regs 3 ∧ s'.regs 4 = 1 ∧ s'.regs 5 = mem (ptrs 0) ∧
    s'.regs 11 = regs 11 ∧ s'.ptrs 0 = ptrs 0 ∧ s'.ptrs 1 = 1 ∧
    s'.ptrs 2 = ptrs 2 ∧ s'.ptrs 3 = ptrs 3 ∧ s'.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog, h]

theorem blk_ofinal (ε : ℝ) (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ)
    (h : ¬ regs 3 - regs 2 ≤ 0) (h0 : regs 0 ≤ 0) :
    let s' := (RAMStep (prog ε))^[6] ⟨13, regs, ptrs, mem⟩
    s'.pc = (if regs 2 * regs 16 - regs 11 ≤ 0 then 60 else 59) := by
  by_cases hc : regs 2 * regs 16 - regs 11 ≤ 0
  · simp [Function.iterate_succ_apply', RAMStep, prog, h, h0, hc]
  · simp [Function.iterate_succ_apply', RAMStep, prog, h, h0, hc]

theorem blk_iend (ε : ℝ) (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ)
    (h : ¬ regs 4 - regs 2 ≤ 0) (h0 : regs 0 ≤ 0) :
    let s' := (RAMStep (prog ε))^[8] ⟨19, regs, ptrs, mem⟩
    s'.pc = 13 ∧ s'.regs 0 = regs 0 ∧ s'.regs 1 = regs 1 ∧ s'.regs 2 = regs 2 ∧
    s'.regs 16 = regs 16 ∧ s'.regs 3 = regs 3 + regs 1 ∧
    s'.regs 11 = regs 11 ∧ s'.ptrs 0 = ptrs 0 + 1 ∧
    s'.ptrs 2 = ptrs 2 - 1 ∧ s'.ptrs 3 = ptrs 3 - 1 ∧ s'.mem = mem := by
  simp [Function.iterate_succ_apply', RAMStep, prog, h, h0]

theorem blk_body (ε : ℝ) (regs : ℕ → ℝ) (ptrs : ℕ → ℤ) (mem : ℤ → ℝ)
    (h : regs 4 - regs 2 ≤ 0) (h0 : regs 0 ≤ 0) :
    let s' := (RAMStep (prog ε))^[31] ⟨19, regs, ptrs, mem⟩
    let m := (regs 1 - (regs 5 - mem (ptrs 1)) / (regs 5 - mem (ptrs 1))) *
      ((regs 3 - regs 4) / (regs 3 - regs 4))
    let up := mem (ptrs 3)
    let dg := mem (ptrs 3 + 1)
    let lf := mem (ptrs 2 + 1)
    let v := dg + (regs 1 - (regs 1 - (up - dg)) * (regs 1 - (lf - dg)) * (regs 1 - m))
    s'.pc = 19 ∧ s'.regs 0 = regs 0 ∧ s'.regs 1 = regs 1 ∧ s'.regs 2 = regs 2 ∧
    s'.regs 16 = regs 16 ∧ s'.regs 3 = regs 3 ∧ s'.regs 4 = regs 4 + regs 1 ∧
    s'.regs 5 = regs 5 ∧ s'.regs 11 = v ∧ s'.ptrs 0 = ptrs 0 ∧ s'.ptrs 1 = ptrs 1 + 1 ∧
    s'.ptrs 2 = ptrs 2 - 1 ∧ s'.ptrs 3 = ptrs 3 - 1 ∧
    s'.mem = Function.update mem (ptrs 2) v := by
  simp [Function.iterate_succ_apply', RAMStep, prog, h, h0]

end Eo8R
-- part 1 assembly (to be appended after dp + ram block lemmas)
namespace Eo8R
open Eo8 EditPRC.Boost

variable {Γ : Type} [Fintype Γ]

def cell (n i j : ℕ) : ℤ := -(1 + (i : ℤ) * ((n : ℤ) + 1) + j)

theorem cell_neg (n i j : ℕ) : cell n i j < 0 := by
  unfold cell; have : (0:ℤ) ≤ (i:ℤ) * ((n:ℤ)+1) := by positivity
  omega

theorem cell_inj {n i j i' j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) (h : cell n i j = cell n i' j') :
    i = i' ∧ j = j' := by
  unfold cell at h
  have h1 : i * (n + 1) + j = i' * (n + 1) + j' := by
    have : (i : ℤ) * ((n : ℤ) + 1) + j = (i' : ℤ) * ((n : ℤ) + 1) + j' := by omega
    exact_mod_cast this
  have e1 : (i * (n + 1) + j) / (n + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n), Nat.div_eq_of_lt (by omega)]
    simp
  have e2 : (i' * (n + 1) + j') / (n + 1) = i' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n), Nat.div_eq_of_lt (by omega)]
    simp
  have hi : i = i' := by rw [← e1, ← e2, h1]
  subst hi
  constructor
  · rfl
  · omega

theorem cell_succ (n i j : ℕ) : cell n i j - 1 = cell n i (j + 1) := by
  unfold cell; push_cast; ring

theorem cell_pred (n i j : ℕ) : cell n i (j + 1) + 1 = cell n i j := by
  unfold cell; push_cast; ring

theorem cell_row (n i : ℕ) : cell n i (n + 1) - 1 = cell n (i + 1) 1 := by
  unfold cell; push_cast; ring

theorem symReal_inj {a b : Γ} (h : symReal a = symReal b) : a = b := by
  unfold symReal at h
  have : ((Fintype.equivFin Γ a : ℕ) : ℝ) = ((Fintype.equivFin Γ b : ℕ) : ℝ) := by linarith
  have : (Fintype.equivFin Γ a : ℕ) = (Fintype.equivFin Γ b : ℕ) := by exact_mod_cast this
  exact (Fintype.equivFin Γ).injective (Fin.ext this)

theorem input_pos {n : ℕ} (s : Fin n → Γ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n) :
    ramInput1 s (i : ℤ) = symReal (s ⟨i - 1, by omega⟩) := by
  unfold ramInput1
  rw [if_neg (by omega), dif_pos (by omega)]
  congr 3
  omega

theorem input_zero {n : ℕ} (s : Fin n → Γ) : ramInput1 s 0 = (n : ℝ) := by
  unfold ramInput1; simp

theorem input_neg {n : ℕ} (s : Fin n → Γ) (a : ℤ) (h : a < 0) : ramInput1 s a = 0 := by
  unfold ramInput1
  rw [if_neg (by omega), dif_neg (by omega)]

theorem divself (a : ℝ) : a / a = if a = 0 then 0 else 1 := by
  split_ifs with h
  · simp [h]
  · exact div_self h

theorem mt_real {n : ℕ} (s : Fin n → Γ) (i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hj1 : 1 ≤ j)
    (hj2 : j ≤ n) :
    (1 - (ramInput1 s i - ramInput1 s j) / (ramInput1 s i - ramInput1 s j)) *
      (((i : ℝ) - j) / ((i : ℝ) - j)) = (Eo8.mt s (i - 1) (j - 1) : ℝ) := by
  rw [input_pos s i hi1 hi2, input_pos s j hj1 hj2, divself, divself]
  unfold Eo8.mt
  by_cases hs : s ⟨i - 1, by omega⟩ = s ⟨j - 1, by omega⟩
  · by_cases hij : i = j
    · subst hij; simp
    · have : (i : ℝ) - j ≠ 0 := by
        intro h; apply hij; exact_mod_cast (sub_eq_zero.1 h)
      rw [if_pos (by rw [hs]; ring), if_neg this, if_pos ⟨by omega, by omega, by omega, hs⟩]
      norm_num
  · have : symReal (s ⟨i - 1, by omega⟩) - symReal (s ⟨j - 1, by omega⟩) ≠ 0 := by
      intro h; exact hs (symReal_inj (sub_eq_zero.1 h))
    have hne : ¬ (∃ ha : i - 1 < n, ∃ hb : j - 1 < n, i - 1 ≠ j - 1 ∧
        s ⟨i - 1, ha⟩ = s ⟨j - 1, hb⟩) := by
      rintro ⟨_, _, _, h⟩; exact hs h
    rw [if_neg this, if_neg hne]; simp

theorem dp_formula {n : ℕ} (s : Fin n → Γ) (i j : ℕ) :
    (dp s i j : ℝ) + (1 - (1 - ((dp s i (j+1) : ℝ) - dp s i j)) *
      (1 - ((dp s (i+1) j : ℝ) - dp s i j)) * (1 - (Eo8.mt s i j : ℝ))) = dp s (i+1) (j+1) := by
  have a1 := dp_mono_right s i j
  have a2 := dp_lip_right s i j
  have b1 := dp_mono_left s i j
  have b2 := dp_lip_left s j i
  have c1 := mt_le s i j
  rw [dp_succ]
  rcases (show dp s i (j+1) = dp s i j ∨ dp s i (j+1) = dp s i j + 1 by omega) with hu | hu <;>
  rcases (show dp s (i+1) j = dp s i j ∨ dp s (i+1) j = dp s i j + 1 by omega) with hl | hl <;>
  rcases (show Eo8.mt s i j = 0 ∨ Eo8.mt s i j = 1 by omega) with hm | hm <;>
  · rw [hu, hl, hm]
    push_cast
    simp only [max_def]
    split_ifs <;> first | linarith | (exfalso; linarith)

end Eo8R
namespace Eo8R
open Eo8 EditPRC.Boost

variable {Γ : Type} [Fintype Γ]

theorem run_add (R : RAMProgram) (x : ℤ → ℝ) (a b : ℕ) :
    RAMRun R x (a + b) = (RAMStep R)^[b] (RAMRun R x a) := by
  unfold RAMRun; rw [add_comm, Function.iterate_add_apply]

def MemOK {n : ℕ} (s : Fin n → Γ) (mem : ℤ → ℝ) (i j : ℕ) : Prop :=
  (∀ a : ℤ, 0 ≤ a → mem a = ramInput1 s a) ∧
  ∀ i' j', i' ≤ n → j' ≤ n → (i' < i ∨ i' = 0 ∨ j' = 0 ∨ (i' = i ∧ j' < j)) →
    mem (cell n i' j') = (dp s i' j' : ℝ)

def IL {n : ℕ} (s : Fin n → Γ) (ε : ℝ) (k : ℕ) (c : RAMConfig) : Prop :=
  c.pc = 6 ∧ c.regs 0 = 0 ∧ c.regs 1 = 1 ∧ c.regs 2 = n ∧ c.regs 16 = ε ∧
  c.regs 6 = (n : ℝ) - k ∧ c.regs 11 = 0 ∧ c.ptrs 0 = 0 ∧ c.ptrs 2 = -2 - (k : ℤ) ∧
  c.ptrs 3 = -2 ∧ c.mem = ramInput1 s

def OI {n : ℕ} (s : Fin n → Γ) (ε : ℝ) (i : ℕ) (c : RAMConfig) : Prop :=
  c.pc = 13 ∧ c.regs 0 = 0 ∧ c.regs 1 = 1 ∧ c.regs 2 = n ∧ c.regs 16 = ε ∧ c.regs 3 = i ∧
  c.regs 11 = (dp s (i - 1) n : ℝ) ∧ c.ptrs 0 = i ∧ c.ptrs 2 = cell n i 1 ∧
  c.ptrs 3 = cell n (i - 1) 1 ∧ MemOK s c.mem i 0

def II {n : ℕ} (s : Fin n → Γ) (ε : ℝ) (i j : ℕ) (c : RAMConfig) : Prop :=
  c.pc = 19 ∧ c.regs 0 = 0 ∧ c.regs 1 = 1 ∧ c.regs 2 = n ∧ c.regs 16 = ε ∧ c.regs 3 = i ∧
  c.regs 4 = j ∧ c.regs 5 = ramInput1 s i ∧
  c.regs 11 = (if j = 1 then (dp s (i - 1) n : ℝ) else (dp s i (j - 1) : ℝ)) ∧
  c.ptrs 0 = i ∧ c.ptrs 1 = j ∧ c.ptrs 2 = cell n i j ∧ c.ptrs 3 = cell n (i - 1) j ∧
  MemOK s c.mem i j

theorem il_start {n : ℕ} (s : Fin n → Γ) (ε : ℝ) :
    IL s ε 0 (RAMRun (prog ε) (ramInput1 s) 6) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := blk_init ε (ramInput1 s) rfl
  unfold RAMRun
  refine ⟨h1, h2, h3, ?_, h5, ?_, h7, h8, ?_, h10, h11⟩
  · rw [h4, input_zero]
  · rw [h6, input_zero]; simp
  · rw [h9]; simp

theorem il_step {n : ℕ} (s : Fin n → Γ) (ε : ℝ) (k : ℕ) (c : RAMConfig) (h : IL s ε k c)
    (hk : k < n) : IL s ε (k + 1) ((RAMStep (prog ε))^[4] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1
  have hpos : ¬ regs 6 ≤ 0 := by
    rw [h6]; have : (k : ℝ) < n := by exact_mod_cast hk
    linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ :=
    blk_iloop ε regs ptrs mem hpos (by rw [h2])
  refine ⟨g1, by rw [g2, h2], by rw [g3, h3], by rw [g4, h4], by rw [g5, h5], ?_,
    by rw [g7, h7], by rw [g8, h8], ?_, by rw [g10, h10], by rw [g11, h11]⟩
  · rw [g6, h6, h3]; push_cast; ring
  · rw [g9, h9]; push_cast; ring

theorem il_run {n : ℕ} (s : Fin n → Γ) (ε : ℝ) :
    ∀ k ≤ n, IL s ε k (RAMRun (prog ε) (ramInput1 s) (6 + 4 * k)) := by
  intro k
  induction k with
  | zero => intro _; exact il_start s ε
  | succ k ih =>
    intro hk
    have := il_step s ε k _ (ih (by omega)) (by omega)
    rw [show 6 + 4 * (k + 1) = (6 + 4 * k) + 4 by ring, run_add]
    exact this

theorem il_exit {n : ℕ} (s : Fin n → Γ) (ε : ℝ) (c : RAMConfig) (h : IL s ε n c) :
    OI s ε 1 ((RAMStep (prog ε))^[4] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1
  have hz : regs 6 ≤ 0 := by rw [h6]; simp
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := blk_iexit ε regs ptrs mem hz
  refine ⟨g1, by rw [g2, h2], by rw [g3, h3], by rw [g4, h4], by rw [g5, h5], by rw [g6]; simp,
    ?_, by rw [g8]; simp, ?_, ?_, ?_⟩
  · rw [g7, h7]; simp [dp_zero_left]
  · rw [g9, h9]; unfold cell; push_cast; ring
  · rw [g10, h10]; unfold cell; simp
  · rw [g11, h11]
    refine ⟨fun a _ => rfl, ?_⟩
    intro i' j' _ _ hc
    rw [input_neg s _ (cell_neg n i' j')]
    rcases hc with hc | hc | hc | hc
    · have : i' = 0 := by omega
      subst this; simp [dp_zero_left]
    · subst hc; simp [dp_zero_left]
    · subst hc; simp [dp_zero_right]
    · omega

theorem o_enter {n : ℕ} (s : Fin n → Γ) (ε : ℝ) (i : ℕ) (c : RAMConfig) (h : OI s ε i c)
    (hi2 : i ≤ n) : II s ε i 1 ((RAMStep (prog ε))^[5] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1
  have hle : regs 3 - regs 2 ≤ 0 := by
    rw [h6, h4]; have : (i : ℝ) ≤ n := by exact_mod_cast hi2
    linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ :=
    blk_oenter ε regs ptrs mem hle
  refine ⟨g1, by rw [g2, h2], by rw [g3, h3], by rw [g4, h4], by rw [g5, h5], by rw [g6, h6],
    by rw [g7]; simp, ?_, ?_, by rw [g10, h8], by rw [g11]; simp, by rw [g12, h9],
    by rw [g13, h10], ?_⟩
  · rw [g8, h8]; exact h11.1 _ (by positivity)
  · rw [g9, h7]; simp
  · rw [g14]
    refine ⟨h11.1, ?_⟩
    intro i' j' hi' hj' hc
    apply h11.2 i' j' hi' hj'
    omega

set_option maxHeartbeats 1000000 in
theorem i_step {n : ℕ} (s : Fin n → Γ) (ε : ℝ) (i0 j0 : ℕ) (c : RAMConfig)
    (h : II s ε (i0 + 1) (j0 + 1) c) (hi2 : i0 + 1 ≤ n) (hj2 : j0 + 1 ≤ n) :
    II s ε (i0 + 1) (j0 + 2) ((RAMStep (prog ε))^[31] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  subst h1
  have hle : regs 4 - regs 2 ≤ 0 := by
    rw [h7, h4]; have : ((j0 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj2
    linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ :=
    blk_body ε regs ptrs mem hle (by rw [h2])
  -- the values read
  have hm : (regs 1 - (regs 5 - mem (ptrs 1)) / (regs 5 - mem (ptrs 1))) *
      ((regs 3 - regs 4) / (regs 3 - regs 4)) = (Eo8.mt s i0 j0 : ℝ) := by
    rw [h3, h8, h11, h14.1 ((j0 + 1 : ℕ) : ℤ) (by omega), h6, h7]
    have := mt_real s (i0 + 1) (j0 + 1) (by omega) hi2 (by omega) hj2
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at this
    exact this
  have hup : mem (ptrs 3) = (dp s i0 (j0 + 1) : ℝ) := by
    rw [h13]; simp only [Nat.add_sub_cancel]
    exact h14.2 i0 (j0 + 1) (by omega) hj2 (Or.inl (by omega))
  have hdg : mem (ptrs 3 + 1) = (dp s i0 j0 : ℝ) := by
    rw [h13]; simp only [Nat.add_sub_cancel]; rw [cell_pred]
    exact h14.2 i0 j0 (by omega) (by omega) (Or.inl (by omega))
  have hlf : mem (ptrs 2 + 1) = (dp s (i0 + 1) j0 : ℝ) := by
    rw [h12, cell_pred]
    exact h14.2 (i0 + 1) j0 hi2 (by omega) (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))
  have hv : mem (ptrs 3 + 1) + (regs 1 - (regs 1 - (mem (ptrs 3) - mem (ptrs 3 + 1))) *
      (regs 1 - (mem (ptrs 2 + 1) - mem (ptrs 3 + 1))) *
      (regs 1 - (regs 1 - (regs 5 - mem (ptrs 1)) / (regs 5 - mem (ptrs 1))) *
      ((regs 3 - regs 4) / (regs 3 - regs 4)))) = (dp s (i0 + 1) (j0 + 1) : ℝ) := by
    rw [hm, hup, hdg, hlf, h3]
    exact dp_formula s i0 j0
  refine ⟨g1, by rw [g2, h2], by rw [g3, h3], by rw [g4, h4], by rw [g5, h5], by rw [g6, h6],
    ?_, by rw [g8, h8], ?_, by rw [g10, h10], ?_, ?_, ?_, ?_⟩
  · rw [g7, h7, h3]; push_cast; ring
  · rw [g9, hv]; simp
  · rw [g11, h11]; push_cast; ring
  · rw [g12, h12, cell_succ]
  · rw [g13, h13, cell_succ]
  · rw [g14, hv, h12]
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [Function.update_of_ne (by have := cell_neg n (i0 + 1) (j0 + 1); omega)]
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

theorem i_run {n : ℕ} (s : Fin n → Γ) (ε : ℝ) (i0 : ℕ) (hi2 : i0 + 1 ≤ n) (t0 : ℕ)
    (h0 : II s ε (i0 + 1) 1 (RAMRun (prog ε) (ramInput1 s) t0)) :
    ∀ j ≤ n, II s ε (i0 + 1) (j + 1) (RAMRun (prog ε) (ramInput1 s) (t0 + 31 * j)) := by
  intro j
  induction j with
  | zero => intro _; simpa using h0
  | succ j ih =>
    intro hj
    have := i_step s ε i0 j _ (ih (by omega)) hi2 (by omega)
    rw [show t0 + 31 * (j + 1) = (t0 + 31 * j) + 31 by ring, run_add]
    exact this

theorem i_exit {n : ℕ} (s : Fin n → Γ) (ε : ℝ) (i0 : ℕ) (c : RAMConfig)
    (h : II s ε (i0 + 1) (n + 1) c) (hi2 : i0 + 1 ≤ n) :
    OI s ε (i0 + 2) ((RAMStep (prog ε))^[8] c) := by
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  subst h1
  have hgt : ¬ regs 4 - regs 2 ≤ 0 := by
    rw [h7, h4]; push_cast; linarith
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ :=
    blk_iend ε regs ptrs mem hgt (by rw [h2])
  refine ⟨g1, by rw [g2, h2], by rw [g3, h3], by rw [g4, h4], by rw [g5, h5], ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [g6, h6, h3]; push_cast; ring
  · rw [g7, h9, if_neg (by omega)]; simp
  · rw [g8, h10]; push_cast; ring
  · rw [g9, h12]; exact cell_row n (i0 + 1)
  · rw [g10, h13]; simp only [Nat.add_sub_cancel]
    rw [show i0 + 2 - 1 = i0 + 1 by omega]; exact cell_row n i0
  · rw [g11]
    refine ⟨h14.1, ?_⟩
    intro i' j' hi' hj' hc
    apply h14.2 i' j' hi' hj'
    omega

theorem o_run {n : ℕ} (s : Fin n → Γ) (ε : ℝ) :
    ∀ k ≤ n, OI s ε (k + 1)
      (RAMRun (prog ε) (ramInput1 s) (4 * n + 10 + k * (31 * n + 13))) := by
  intro k
  induction k with
  | zero =>
    intro _
    have := il_exit s ε _ (il_run s ε n le_rfl)
    rw [show 4 * n + 10 + 0 * (31 * n + 13) = (6 + 4 * n) + 4 by ring, run_add]
    exact this
  | succ k ih =>
    intro hk
    have h1 := o_enter s ε (k + 1) _ (ih (by omega)) (by omega)
    rw [← run_add] at h1
    have h2 := i_run s ε k (by omega) _ h1 n le_rfl
    have h3 := i_exit s ε k _ h2 (by omega)
    rw [← run_add] at h3
    rw [show 4 * n + 10 + (k + 1) * (31 * n + 13) =
      4 * n + 10 + k * (31 * n + 13) + 5 + 31 * n + 8 by ring]
    exact h3

theorem part1 (Γ : Type) [Fintype Γ] : ∃ C : ℕ, ∀ ε : ℝ, ∃ R : SmaleNinth.RAMProgram,
      ∀ (n : ℕ) (s : Fin n → Γ), ∃ b : Bool,
        SmaleNinth.RAMDecidesInTime R (ramInput1 s) (C * n ^ 2 + C) b ∧
        (b = true ↔ IsSelfMatching ε s) := by
  refine ⟨64, fun ε => ⟨prog ε, fun n s => ?_⟩⟩
  have hO := o_run s ε n le_rfl
  generalize hc : RAMRun (prog ε) (ramInput1 s) (4 * n + 10 + n * (31 * n + 13)) = c at hO
  obtain ⟨pc, regs, ptrs, mem⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hO
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1
  have hgt : ¬ regs 3 - regs 2 ≤ 0 := by rw [h6, h4]; push_cast; linarith
  have hf := blk_ofinal ε regs ptrs mem hgt (by rw [h2])
  simp only at hf
  refine ⟨decide (¬ (regs 2 * regs 16 - regs 11 ≤ 0)),
    ⟨4 * n + 10 + n * (31 * n + 13) + 6, ?_, ?_⟩, ?_⟩
  · nlinarith
  · rw [run_add, hc]
    unfold RAMHaltedWith
    rw [hf]
    by_cases hh : regs 2 * regs 16 - regs 11 ≤ 0
    · simp [hh, prog]
    · simp [hh, prog]
  · rw [sm_iff_dp, h4, h5, h7]
    simp only [Nat.add_sub_cancel, decide_eq_true_eq, not_le]
    constructor <;> intro h <;> linarith

end Eo8R
namespace Eo8P

variable {Γ : Type} [Fintype Γ] {n : ℕ}

theorem count_constr (T : ℕ) (f g : Fin T → Fin n) (hf : StrictMono f) (hg : StrictMono g)
    (hne : ∀ l, f l ≠ g l) :
    (Finset.univ.filter (fun s : Fin n → Γ => ∀ l, s (f l) = s (g l))).card ≤
      Fintype.card Γ ^ (n - T) := by
  set D : Finset (Fin n) := Finset.univ.image (fun l => max (f l) (g l)) with hD
  have hmono : StrictMono (fun l => max (f l) (g l)) := by
    intro a b hab
    have h1 := hf hab
    have h2 := hg hab
    simp only
    rcases le_total (f b) (g b) with h | h
    · rw [max_eq_right h]; exact max_lt (lt_of_lt_of_le h1 h) h2
    · rw [max_eq_left h]; exact max_lt h1 (lt_of_lt_of_le h2 h)
  have hDc : D.card = T := by
    rw [hD, Finset.card_image_of_injective _ hmono.injective]; simp
  have hinj : Set.InjOn (fun s : Fin n → Γ => fun v : {v // v ∉ D} => s v.1)
      ((Finset.univ.filter (fun s : Fin n → Γ => ∀ l, s (f l) = s (g l))) : Set (Fin n → Γ)) := by
    intro s hs s' hs' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hs hs'
    have key : ∀ k, ∀ v : Fin n, v.val = k → s v = s' v := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro v hv
        by_cases hvD : v ∈ D
        · obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hvD
          rcases le_total (f l) (g l) with h | h
          · rw [max_eq_right h] at hl
            have hlt : f l < g l := lt_of_le_of_ne h (hne l)
            rw [← hl, ← hs l, ← hs' l]
            exact ih (f l).val (by rw [← hv, ← hl]; exact hlt) _ rfl
          · rw [max_eq_left h] at hl
            have hlt : g l < f l := lt_of_le_of_ne h (fun e => hne l e.symm)
            rw [← hl, hs l, hs' l]
            exact ih (g l).val (by rw [← hv, ← hl]; exact hlt) _ rfl
        · exact congrFun heq ⟨v, hvD⟩
    funext v
    exact key v.val v rfl
  have h1 := Finset.card_le_card_of_injOn _ (fun s _ => Finset.mem_univ _) hinj
  refine le_trans h1 ?_
  rw [Finset.card_univ, Fintype.card_fun]
  apply le_of_eq
  congr 1
  rw [Fintype.card_subtype, Finset.filter_not, Finset.card_sdiff]
  simp [hDc]

theorem not_sm_witness (ε : ℝ) (s : Fin n → Γ) (h : ¬ EditPRC.Boost.IsSelfMatching ε s) :
    ∃ f g : Fin (⌈ε * n⌉₊) → Fin n, StrictMono f ∧ StrictMono g ∧ (∀ l, f l ≠ g l) ∧
      ∀ l, s (f l) = s (g l) := by
  unfold EditPRC.Boost.IsSelfMatching at h
  push_neg at h
  obtain ⟨t, ht, f, g, hf, hg, hne, heq⟩ := h
  have hT : ⌈ε * n⌉₊ ≤ t := Nat.ceil_le.2 ht
  refine ⟨fun l => f (Fin.castLE hT l), fun l => g (Fin.castLE hT l), ?_, ?_, ?_, ?_⟩
  · intro a b hab; exact hf (show (Fin.castLE hT a) < (Fin.castLE hT b) from hab)
  · intro a b hab; exact hg (show (Fin.castLE hT a) < (Fin.castLE hT b) from hab)
  · intro l; exact hne _
  · intro l; exact heq _

theorem card_strictMono (T : ℕ) :
    (Finset.univ.filter (fun f : Fin T → Fin n => StrictMono f)).card ≤ n.choose T := by
  have : Set.InjOn (fun f : Fin T → Fin n => Finset.univ.image f)
      ((Finset.univ.filter (fun f : Fin T → Fin n => StrictMono f)) : Set (Fin T → Fin n)) := by
    intro f hf f' hf' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hf hf'
    simp only at heq
    have hc : (Finset.univ.image f).card = T := by
      rw [Finset.card_image_of_injective _ hf.injective]; simp
    have e1 := Finset.orderEmbOfFin_unique hc (fun x => Finset.mem_image_of_mem f (Finset.mem_univ x)) hf
    have hc' : (Finset.univ.image f').card = T := by
      rw [Finset.card_image_of_injective _ hf'.injective]; simp
    have e2 := Finset.orderEmbOfFin_unique hc' (fun x => Finset.mem_image_of_mem f' (Finset.mem_univ x)) hf'
    have key : ∀ (A B : Finset (Fin n)) (hA : A.card = T) (hB : B.card = T), A = B →
        ∀ x, A.orderEmbOfFin hA x = B.orderEmbOfFin hB x := by
      rintro A B hA hB rfl x; rfl
    funext x
    have a1 := congrFun e1 x
    have a2 := congrFun e2 x
    try simp only at a1 a2
    rw [a1, a2]
    exact key _ _ hc hc' heq x
  have h1 := Finset.card_le_card_of_injOn (t := Finset.powersetCard T (Finset.univ : Finset (Fin n)))
    _ ?_ this
  · refine le_trans h1 ?_
    rw [Finset.card_powersetCard]; simp
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hf
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hf.injective]; simp⟩

theorem card_bad (ε : ℝ) :
    ((Finset.univ.filter (fun s : Fin n → Γ => ¬ EditPRC.Boost.IsSelfMatching ε s)).card : ℝ) ≤
      ((n.choose ⌈ε * n⌉₊ : ℕ) : ℝ) ^ 2 * (Fintype.card Γ : ℝ) ^ (n - ⌈ε * n⌉₊) := by
  set T := ⌈ε * n⌉₊
  set SMf := Finset.univ.filter (fun f : Fin T → Fin n => StrictMono f)
  set P := (SMf ×ˢ SMf).filter (fun p => ∀ l, p.1 l ≠ p.2 l)
  have hsub : Finset.univ.filter (fun s : Fin n → Γ => ¬ EditPRC.Boost.IsSelfMatching ε s) ⊆
      P.biUnion (fun p => Finset.univ.filter (fun s : Fin n → Γ => ∀ l, s (p.1 l) = s (p.2 l))) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨f, g, hf, hg, hne, heq⟩ := not_sm_witness ε s hs
    rw [Finset.mem_biUnion]
    refine ⟨(f, g), ?_, ?_⟩
    · simp [P, SMf, hf, hg, hne]
    · simp [heq]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := P)
    (t := fun p => Finset.univ.filter (fun s : Fin n → Γ => ∀ l, s (p.1 l) = s (p.2 l)))
  have h3 : ∑ p ∈ P, (Finset.univ.filter (fun s : Fin n → Γ => ∀ l, s (p.1 l) = s (p.2 l))).card
      ≤ ∑ p ∈ P, Fintype.card Γ ^ (n - T) := by
    apply Finset.sum_le_sum
    intro p hp
    simp only [P, SMf, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    exact count_constr T p.1 p.2 hp.1.1 hp.1.2 hp.2
  have h4 : P.card ≤ n.choose T ^ 2 := by
    have := Finset.card_filter_le (SMf ×ˢ SMf) (fun p => ∀ l, p.1 l ≠ p.2 l)
    rw [Finset.card_product] at this
    have h5 := card_strictMono (n := n) T
    calc P.card ≤ SMf.card * SMf.card := this
      _ ≤ n.choose T * n.choose T := Nat.mul_le_mul h5 h5
      _ = n.choose T ^ 2 := by ring
  rw [Finset.sum_const, smul_eq_mul] at h3
  have : (Finset.univ.filter (fun s : Fin n → Γ => ¬ EditPRC.Boost.IsSelfMatching ε s)).card ≤
      n.choose T ^ 2 * Fintype.card Γ ^ (n - T) :=
    le_trans h1 (le_trans h2 (le_trans h3 (Nat.mul_le_mul_right _ h4)))
  exact_mod_cast this

theorem choose_bound (n T : ℕ) (hT : 1 ≤ T) :
    ((n.choose T : ℕ) : ℝ) ≤ ((n : ℝ) * Real.exp 1 / T) ^ T := by
  have h1 : ((n.choose T : ℕ) : ℝ) ≤ (n : ℝ) ^ T / (T.factorial : ℝ) := Nat.choose_le_pow_div T n
  have h2 : (T : ℝ) ^ T / (T.factorial : ℝ) ≤ Real.exp T :=
    Real.pow_div_factorial_le_exp (T : ℝ) (by positivity) T
  have hf : (0 : ℝ) < T.factorial := by exact_mod_cast Nat.factorial_pos T
  have hTp : (0 : ℝ) < (T : ℝ) ^ T := by have : (0:ℝ) < T := by exact_mod_cast hT
                                         positivity
  refine le_trans h1 ?_
  rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
  rw [div_le_div_iff₀ hf hTp]
  rw [div_le_iff₀ hf] at h2
  have hn : (0:ℝ) ≤ (n:ℝ)^T := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hn]

end Eo8P
namespace Eo8P
open EditPRC.Boost

theorem ratio_bound (n T : ℕ) (ε G : ℝ) (hε : 0 < ε) (hT1 : 1 ≤ T) (hTn : ε * n ≤ T)
    (hG : 2 * Real.exp 2 * (1 / ε ^ 2) ≤ G) :
    ((n.choose T : ℕ) : ℝ) ^ 2 ≤ (G / 2) ^ T := by
  have h1 := choose_bound n T hT1
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT1
  have he := Real.exp_pos 1
  have h2 : (n : ℝ) * Real.exp 1 / T ≤ Real.exp 1 / ε := by
    rw [div_le_div_iff₀ hTpos hε]
    nlinarith
  have h0 : 0 ≤ (n : ℝ) * Real.exp 1 / T := by positivity
  have h3 : ((n.choose T : ℕ) : ℝ) ^ 2 ≤ (((n:ℝ) * Real.exp 1 / T) ^ 2) ^ T := by
    calc ((n.choose T : ℕ) : ℝ) ^ 2 ≤ (((n:ℝ) * Real.exp 1 / T) ^ T) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ = (((n:ℝ) * Real.exp 1 / T) ^ 2) ^ T := by rw [← pow_mul, ← pow_mul, Nat.mul_comm T 2]
  refine le_trans h3 (pow_le_pow_left₀ (by positivity) ?_ T)
  have h4 : ((n:ℝ) * Real.exp 1 / T) ^ 2 ≤ (Real.exp 1 / ε) ^ 2 := pow_le_pow_left₀ h0 h2 2
  have h5 : (Real.exp 1 / ε) ^ 2 = Real.exp 2 * (1 / ε ^ 2) := by
    rw [div_pow, ← Real.exp_nat_mul]; norm_num; ring
  linarith

theorem unif_sm (Γ : Type) [Fintype Γ] (ε : ℝ) (hε : 0 < ε)
    (hG : 2 * Real.exp 2 * (1 / ε ^ 2) ≤ (Fintype.card Γ : ℝ)) (n : ℕ) :
    1 - (2 : ℝ) ^ (-(ε * n)) ≤ unifProb (fun s : Fin n → Γ => IsSelfMatching ε s) := by
  have hGpos : (0 : ℝ) < Fintype.card Γ := by
    have : 0 < 2 * Real.exp 2 * (1 / ε ^ 2) := by positivity
    linarith
  set G : ℝ := (Fintype.card Γ : ℝ) with hGdef
  set T := ⌈ε * n⌉₊ with hTdef
  have hTn : ε * n ≤ T := Nat.le_ceil _
  have hbad := card_bad (Γ := Γ) (n := n) ε
  rw [← hTdef] at hbad
  set B := (Finset.univ.filter (fun s : Fin n → Γ => ¬ IsSelfMatching ε s)).card with hB
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Γ))) (fun s : Fin n → Γ => IsSelfMatching ε s)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsplit
  have hGn : (0:ℝ) < G ^ n := by positivity
  have hu : unifProb (fun s : Fin n → Γ => IsSelfMatching ε s) = 1 - (B : ℝ) / G ^ n := by
    unfold unifProb
    rw [Fintype.card_fun, Fintype.card_fin]
    have hc : ((Finset.univ.filter (fun s : Fin n → Γ => IsSelfMatching ε s)).card : ℝ) =
        G ^ n - B := by
      rw [hB, hGdef]
      have := congrArg (Nat.cast (R := ℝ)) hsplit
      push_cast at this
      linarith
    push_cast
    rw [hc, ← hGdef, sub_div, div_self hGn.ne']
  rw [hu]
  have hpow : 0 < (2:ℝ) ^ (-(ε * n)) := Real.rpow_pos_of_pos (by norm_num) _
  rcases Nat.lt_or_ge n T with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt hlt] at hbad
    simp at hbad
    have : (B : ℝ) = 0 := by exact_mod_cast hbad
    rw [this]; simp; linarith
  rcases Nat.eq_zero_or_pos T with hT0 | hT1
  · have hn : n = 0 := by
      have : ε * n ≤ 0 := by rw [hT0] at hTn; simpa using hTn
      have : (n:ℝ) ≤ 0 := by nlinarith
      exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le n)
    subst hn
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, sub_self]
    have : (B : ℝ) ≤ G ^ 0 := by
      have := Finset.card_le_univ (Finset.univ.filter (fun s : Fin 0 → Γ => ¬ IsSelfMatching ε s))
      rw [Fintype.card_fun, Fintype.card_fin] at this
      simp only [pow_zero] at this ⊢
      exact_mod_cast this
    rw [sub_nonneg, div_le_one hGn]; exact this
  · have hr := ratio_bound n T ε G hε hT1 hTn hG
    have h1 : (B : ℝ) / G ^ n ≤ (1 / 2 : ℝ) ^ T := by
      rw [div_le_iff₀ hGn]
      have e1 : G ^ n = G ^ (n - T) * G ^ T := by rw [pow_sub_mul_pow _ hge]
      have hGT : 0 ≤ G ^ (n - T) := by positivity
      calc (B : ℝ) ≤ ((n.choose T : ℕ) : ℝ) ^ 2 * G ^ (n - T) := hbad
        _ ≤ (G / 2) ^ T * G ^ (n - T) := mul_le_mul_of_nonneg_right hr hGT
        _ = (1 / 2) ^ T * G ^ n := by rw [e1, div_pow, one_div_pow]; field_simp
    have h2 : (1 / 2 : ℝ) ^ T ≤ (2 : ℝ) ^ (-(ε * n)) := by
      have : (2 : ℝ) ^ (-(T : ℝ)) ≤ (2 : ℝ) ^ (-(ε * n)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast] at this
      rw [one_div_pow]; simpa [one_div] using this
    linarith

theorem part2 : ∀ (Γ : Type) [Fintype Γ] (ε : ℝ),
      2 * Real.exp 2 * ε ^ (-2 : ℤ) ≤ (Fintype.card Γ : ℝ) →
      ∀ (n : ℕ) (μ : PMF (Fin n → Γ)) (a : ℝ),
        |(μ.toOuterMeasure {s | IsSelfMatching ε s}).toReal -
            unifProb (fun s : Fin n → Γ => IsSelfMatching ε s)| ≤ a →
        1 - (2 : ℝ) ^ (-(ε * n)) - a ≤ (μ.toOuterMeasure {s | IsSelfMatching ε s}).toReal := by
  intro Γ _ ε hG n μ a ha
  have ha0 : 0 ≤ a := le_trans (abs_nonneg _) ha
  rcases le_or_gt ε 0 with hε | hε
  · have h1 : 1 ≤ (2 : ℝ) ^ (-(ε * n)) := by
      apply Real.one_le_rpow (by norm_num)
      have : ε * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε (Nat.cast_nonneg n)
      linarith
    have := ENNReal.toReal_nonneg (a := μ.toOuterMeasure {s | IsSelfMatching ε s})
    linarith
  · have hG' : 2 * Real.exp 2 * (1 / ε ^ 2) ≤ (Fintype.card Γ : ℝ) := by
      have : ε ^ (-2 : ℤ) = 1 / ε ^ 2 := by
        rw [zpow_neg, one_div]; norm_cast
      rw [← this]; exact hG
    have hu := unif_sm Γ ε hε hG' n
    have := (abs_le.1 ha).1
    linarith

end Eo8P

open EditPRC.Boost in
theorem solution :
    (∀ (Γ : Type) [Fintype Γ], ∃ C : ℕ, ∀ ε : ℝ, ∃ R : SmaleNinth.RAMProgram,
      ∀ (n : ℕ) (s : Fin n → Γ), ∃ b : Bool,
        SmaleNinth.RAMDecidesInTime R (ramInput1 s) (C * n ^ 2 + C) b ∧
        (b = true ↔ IsSelfMatching ε s)) ∧
    (∀ (Γ : Type) [Fintype Γ] (ε : ℝ),
      2 * Real.exp 2 * ε ^ (-2 : ℤ) ≤ (Fintype.card Γ : ℝ) →
      ∀ (n : ℕ) (μ : PMF (Fin n → Γ)) (a : ℝ),
        |(μ.toOuterMeasure {s | IsSelfMatching ε s}).toReal -
            unifProb (fun s : Fin n → Γ => IsSelfMatching ε s)| ≤ a →
        1 - (2 : ℝ) ^ (-(ε * n)) - a ≤ (μ.toOuterMeasure {s | IsSelfMatching ε s}).toReal) :=
  ⟨fun Γ _ => Eo8R.part1 Γ, Eo8P.part2⟩
