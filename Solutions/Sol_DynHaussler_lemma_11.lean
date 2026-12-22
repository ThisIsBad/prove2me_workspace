import Mathlib
import Definitions.Def_DynHaussler_rank

set_option autoImplicit false

/-! ### Generic adaptive shattering -/

section Common
variable {H' N : Type*}

/-- Recursive form of shattering by a depth-`n` tree. -/
def SH (R : H' → N → Bool → Prop) : ℕ → Set H' → Prop
  | 0, V => V.Nonempty
  | n + 1, V => ∃ a : N, ∀ b : Bool, SH R n {h ∈ V | R h a b}

theorem SH_mono (R : H' → N → Bool → Prop) : ∀ (n : ℕ) {V W : Set H'}, V ⊆ W →
    SH R n V → SH R n W
  | 0, _, _, hVW, h => h.mono hVW
  | n + 1, _, _, hVW, ⟨a, h⟩ => ⟨a, fun b => SH_mono R n (fun _ hf => ⟨hVW hf.1, hf.2⟩) (h b)⟩

theorem SH_nonempty (R : H' → N → Bool → Prop) : ∀ (n : ℕ) {V : Set H'}, SH R n V → V.Nonempty
  | 0, _, h => h
  | n + 1, _, ⟨_, h⟩ => (SH_nonempty R n (h true)).mono (fun _ hf => hf.1)

theorem SH_pred (R : H' → N → Bool → Prop) : ∀ (n : ℕ) {V : Set H'}, SH R (n + 1) V → SH R n V
  | 0, _, ⟨_, h⟩ => (SH_nonempty R 0 (h true)).mono (fun _ hf => hf.1)
  | n + 1, _, ⟨a, h⟩ => ⟨a, fun b => SH_pred R n (h b)⟩

theorem SH_le (R : H' → N → Bool → Prop) {m n : ℕ} (hmn : m ≤ n) {V : Set H'} (h : SH R n V) :
    SH R m V := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (SH_pred R n h)

theorem SH_iff (R : H' → N → Bool → Prop) : ∀ (n : ℕ) (V : Set H'), SH R n V ↔
    ∃ z : (t : Fin n) → (Fin t → Bool) → N, ∀ b : Fin n → Bool, ∃ h ∈ V, ∀ t : Fin n,
      R h (z t (NondualOpt.histPrefix b t)) (b t)
  | 0, V => by
      constructor
      · rintro ⟨h, hh⟩
        exact ⟨fun t => t.elim0, fun _ => ⟨h, hh, fun t => t.elim0⟩⟩
      · rintro ⟨_, hz⟩
        obtain ⟨h, hh, _⟩ := hz (fun _ => true)
        exact ⟨h, hh⟩
  | n + 1, V => by
      constructor
      · rintro ⟨a, ha⟩
        have := fun b => (SH_iff R n _).1 (ha b)
        choose zs hzs using this
        refine ⟨fun t => Fin.cases (motive := fun t : Fin (n+1) => (Fin t → Bool) → N)
          (fun _ => a) (fun t' h => zs (h ⟨0, Nat.succ_pos _⟩) t' (fun i => h i.succ)) t, ?_⟩
        intro b
        obtain ⟨h, hh, ht⟩ := hzs (b 0) (fun i => b i.succ)
        refine ⟨h, hh.1, fun t => ?_⟩
        refine Fin.cases ?_ (fun t' => ?_) t
        · exact hh.2
        · exact ht t'
      · rintro ⟨z, hz⟩
        refine ⟨z 0 (fun i => i.elim0), fun b0 => (SH_iff R n _).2 ?_⟩
        refine ⟨fun t h => z t.succ (Fin.cons b0 h), fun b => ?_⟩
        obtain ⟨h, hh, ht⟩ := hz (Fin.cons b0 b)
        refine ⟨h, ⟨hh, ?_⟩, fun t => ?_⟩
        · have := ht 0
          rw [Fin.cons_zero] at this
          convert this using 2
          funext i; exact i.elim0
        · have := ht t.succ
          rw [Fin.cons_succ] at this
          convert this using 2
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem iSup_SH_ge (R : H' → N → Bool → Prop) {V : Set H'} {n : ℕ} (h : SH R n V) :
    (n : ℕ∞) ≤ ⨆ (n : ℕ) (_ : SH R n V), (n : ℕ∞) :=
  le_iSup₂ (f := fun (n : ℕ) (_ : SH R n V) => (n : ℕ∞)) n h

theorem SH_of_le_iSup (R : H' → N → Bool → Prop) {V : Set H'} (hV : V.Nonempty) {n : ℕ}
    (h : (n : ℕ∞) ≤ ⨆ (n : ℕ) (_ : SH R n V), (n : ℕ∞)) : SH R n V := by
  by_contra hn
  have h0 : n ≠ 0 := by rintro rfl; exact hn hV
  have : (⨆ (n : ℕ) (_ : SH R n V), (n : ℕ∞)) ≤ ((n - 1 : ℕ) : ℕ∞) := by
    refine iSup₂_le (fun k hk => ?_)
    have : k < n := by
      by_contra hkn
      exact hn (SH_le R (not_lt.1 hkn) hk)
    exact_mod_cast Nat.le_sub_one_of_lt this
  have := h.trans this
  have : n ≤ n - 1 := by exact_mod_cast this
  omega

theorem not_SH_of_iSup_le (R : H' → N → Bool → Prop) {V : Set H'} {n : ℕ}
    (h : (⨆ (n : ℕ) (_ : SH R n V), (n : ℕ∞)) ≤ n) : ¬ SH R (n + 1) V := by
  intro hs
  have := (iSup_SH_ge R hs).trans h
  have : n + 1 ≤ n := by exact_mod_cast this
  omega

/-- The fat-shattering relation. -/
def Rfat {X : Type*} (η : ℝ) (h : X → ℝ) (a : X × ℝ) (b : Bool) : Prop :=
  η / 2 ≤ (if b then (1 : ℝ) else -1) * (h a.1 - a.2)

theorem sfat_eq {X : Type*} (V : Set (X → ℝ)) (η : ℝ) :
    NondualOpt.sfat V η = ⨆ (n : ℕ) (_ : SH (Rfat η) n V), (n : ℕ∞) := by
  unfold NondualOpt.sfat
  refine iSup_congr (fun n => iSup_congr_Prop ?_ (fun _ => rfl))
  rw [SH_iff]
  constructor
  · rintro ⟨z, s, h⟩
    exact ⟨fun t p => (z t p, s t p), h⟩
  · rintro ⟨z, h⟩
    exact ⟨fun t p => (z t p).1, fun t p => (z t p).2, h⟩

theorem le_sfat_iff {X : Type*} {V : Set (X → ℝ)} (hV : V.Nonempty) (η : ℝ) (n : ℕ) :
    (n : ℕ∞) ≤ NondualOpt.sfat V η ↔ SH (Rfat η) n V := by
  rw [sfat_eq]
  exact ⟨SH_of_le_iSup _ hV, iSup_SH_ge _⟩

theorem sfat_le_iff {X : Type*} {V : Set (X → ℝ)} (η : ℝ) (n : ℕ) :
    NondualOpt.sfat V η ≤ n ↔ ¬ SH (Rfat η) (n + 1) V := by
  rw [sfat_eq]
  refine ⟨not_SH_of_iSup_le _, fun h => iSup₂_le (fun k hk => ?_)⟩
  have : k ≤ n := by
    by_contra hkn
    exact h (SH_le _ (by omega) hk)
  exact_mod_cast this

/-- Gluing two shattered trees along a gap. -/
theorem SH_glue {X : Type*} (η : ℝ) (V : Set (X → ℝ)) (x : X) (z₀ z₁ : ℝ) (hz : η ≤ z₁ - z₀)
    (r : ℕ) (h₀ : SH (Rfat η) r {f ∈ V | f x ≤ z₀}) (h₁ : SH (Rfat η) r {f ∈ V | z₁ ≤ f x}) :
    SH (Rfat η) (r + 1) V := by
  refine ⟨(x, (z₀ + z₁) / 2), fun b => ?_⟩
  cases b
  · refine SH_mono _ r (fun f hf => ⟨hf.1, ?_⟩) h₀
    have := hf.2
    simp only [Rfat, Bool.false_eq_true, if_false]; linarith
  · refine SH_mono _ r (fun f hf => ⟨hf.1, ?_⟩) h₁
    have := hf.2
    simp only [Rfat, if_true]; linarith

end Common

section RankC
open DynHaussler

theorem le_rank_iff {X : Type*} (η : ℝ) (V : Set (X → ℝ)) (n : ℕ) :
    (((n : ℕ∞)) : WithBot ℕ∞) ≤ rank η V ↔ SH (Rfat η) n V := by
  by_cases hV : V.Nonempty
  · rw [rank_of_nonempty η hV, WithBot.coe_le_coe, le_sfat_iff hV]
  · constructor
    · intro h
      rw [Set.not_nonempty_iff_eq_empty.1 hV, rank_empty] at h
      simp at h
    · intro h; exact absurd (SH_nonempty _ _ h) hV

theorem rank_lt_iff {X : Type*} (η : ℝ) (V : Set (X → ℝ)) (n : ℕ) :
    rank η V < (((n : ℕ∞)) : WithBot ℕ∞) ↔ ¬ SH (Rfat η) n V := by
  rw [← le_rank_iff, not_le]

end RankC

open DynHaussler in
theorem solution {X : Type*} [Nonempty X] (η : ℝ) (hη : 0 < η) (V : Set (X → ℝ))
    (hV01 : ∀ f ∈ V, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : X) (z₀ z₁ : ℝ) (hz : η ≤ z₁ - z₀)
    (r : ℕ) (h₀ : (((r : ℕ∞)) : WithBot ℕ∞) ≤ rank η {f ∈ V | f x ≤ z₀})
    (h₁ : (((r : ℕ∞)) : WithBot ℕ∞) ≤ rank η {f ∈ V | z₁ ≤ f x}) :
    ((r : ℕ∞) + 1) ≤ NondualOpt.sfat V η := by
  rw [le_rank_iff] at h₀ h₁
  have h := SH_glue η V x z₀ z₁ hz r h₀ h₁
  have := (le_sfat_iff (SH_nonempty _ _ h) η (r + 1)).2 h
  exact_mod_cast this

