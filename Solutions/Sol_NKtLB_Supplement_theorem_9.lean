import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_Supplement_GapMrnKtP
import Definitions.Def_NKtLB_Supplement_RrnKt
import Definitions.Def_NKtLB_Dense
import Definitions.Def_NKtLB_Supplement_PromiseIn
import Definitions.Def_NKtLB_Supplement_AMTIME
import Definitions.Def_NKtLB_Supplement_coAMTIME
import Definitions.Def_NKtLB_Supplement_AM
import Definitions.Def_NKtLB_Supplement_coAM
import Definitions.Def_NKtLB_Supplement_SIZEO
import Definitions.Def_NKtLB_Supplement_qpoly
import Definitions.Def_NKtLB_expBound

open NKtLB

namespace NKtLBCore

lemma moveHead_le (m : Move) (h : ℕ) : Machine.moveHead m h ≤ h + 1 := by
  cases m <;> simp [Machine.moveHead] <;> omega

lemma step_roHead_le (M : Machine) (O : Set (List Bool)) (inp : Inputs) (c : M.Cfg)
    (i : Fin 4) : (M.step O inp c).roHead i ≤ c.roHead i + 1 := by
  unfold Machine.step
  split_ifs <;> (try dsimp only) <;> first | omega | exact moveHead_le _ _

lemma run_succ (M : Machine) (O : Set (List Bool)) (inp : Inputs) (j : ℕ) :
    M.run O inp (j + 1) = M.step O inp (M.run O inp j) := by
  simp only [Machine.run]
  rw [Function.iterate_succ_apply']

lemma run_roHead_le (M : Machine) (O : Set (List Bool)) (inp : Inputs) (j : ℕ) (i : Fin 4) :
    (M.run O inp j).roHead i ≤ j := by
  induction j with
  | zero => simp [Machine.run, Machine.init]
  | succ j ih =>
    rw [run_succ]
    exact (step_roHead_le _ _ _ _ _).trans (by omega)

lemma step_halt (M : Machine) (O : Set (List Bool)) (inp : Inputs) (c : M.Cfg)
    (h : c.state = M.halt) : M.step O inp c = c := by
  unfold Machine.step
  simp [h]

lemma run_halt_mono (M : Machine) (O : Set (List Bool)) (inp : Inputs) (a b : ℕ)
    (h : (M.run O inp a).state = M.halt) (hab : a ≤ b) : M.run O inp b = M.run O inp a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [Machine.run] at h ⊢
  rw [add_comm, Function.iterate_add_apply]
  exact Function.iterate_fixed (step_halt _ _ _ _ h) k

lemma step_congr_input (M : Machine) (O : Set (List Bool)) (a a' x w r : List Bool)
    (c : M.Cfg) (h : a[c.roHead 0]? = a'[c.roHead 0]?) :
    M.step O ⟨a, x, w, r⟩ c = M.step O ⟨a', x, w, r⟩ c := by
  have hr : (fun i => Machine.readRO ((⟨a, x, w, r⟩ : Inputs).get i) (c.roHead i)) =
      (fun i => Machine.readRO ((⟨a', x, w, r⟩ : Inputs).get i) (c.roHead i)) := by
    funext i
    fin_cases i
    · show Machine.readRO a (c.roHead 0) = Machine.readRO a' (c.roHead 0)
      simp only [Machine.readRO, h]
    all_goals rfl
  unfold Machine.step
  rw [hr]

lemma run_congr_input (M : Machine) (O : Set (List Bool)) (a a' x w r : List Bool) (T : ℕ)
    (h : ∀ k < T, a[k]? = a'[k]?) :
    ∀ j ≤ T, M.run O ⟨a, x, w, r⟩ j = M.run O ⟨a', x, w, r⟩ j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [run_succ, run_succ, ih (by omega)]
    apply step_congr_input
    apply h
    have := run_roHead_le M O ⟨a', x, w, r⟩ j 0
    omega

/-- A machine that writes `s` and halts after one step. -/
def mkM (s : Sym) : Machine where
  nStates := 2
  start := 0
  halt := 1
  query := 1
  qyes := 1
  qno := 1
  works := 0
  δ := fun _ _ _ => (1, fun _ => Move.stay, fun _ => (s, Move.stay))

lemma mk_halts (s : Sym) (hs : s ≠ Sym.blank) (O : Set (List Bool)) (inp : Inputs) :
    (mkM s).HaltsWith O inp 1 [s] := by
  unfold Machine.HaltsWith Machine.run
  simp only [Function.iterate_one]
  unfold Machine.step Machine.init
  simp [mkM, Machine.Cfg.output, Machine.writeAt, Machine.outIdx, hs]

lemma dbl_length (l : List Bool) : (dbl l).length = 2 * l.length := by
  induction l with
  | nil => simp [dbl]
  | cons b l ih =>
    simp only [dbl, List.flatMap_cons, List.length_append] at ih ⊢
    simp [ih]; ring

lemma prog_prefix (code : Machine → List Bool) (M : Machine) (α : List Bool) (k : ℕ)
    (hk : k < (dbl (Nat.bits α.length).reverse).length) :
    (prog code M α)[k]? = (dbl (Nat.bits α.length).reverse)[k]? := by
  unfold prog
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hk]

theorem not_simulates (U : Machine) (code : Machine → List Bool) : ¬ Simulates U code := by
  intro hS
  obtain ⟨c1, h1⟩ := hS (mkM Sym.one)
  obtain ⟨c2, h2⟩ := hS (mkM Sym.zero)
  set T := 2 * c1 + 2 * c2 with hT
  set α := List.replicate (2 ^ T) true with hα
  have e1 := (h1 ∅ α [] [] [] 1).1 [Sym.one] (mk_halts _ (by decide) _ _)
  have e2 := (h2 ∅ α [] [] [] 1).1 [Sym.zero] (mk_halts _ (by decide) _ _)
  have t1 : c1 * (1 * (Nat.clog 2 1 + 1)) + c1 ≤ T := by simp [Nat.clog_one_right]; omega
  have t2 : c2 * (1 * (Nat.clog 2 1 + 1)) + c2 ≤ T := by simp [Nat.clog_one_right]; omega
  have r1 := run_halt_mono U ∅ _ _ T e1.1 t1
  have r2 := run_halt_mono U ∅ _ _ T e2.1 t2
  have hlen : T ≤ (dbl (Nat.bits α.length).reverse).length := by
    rw [dbl_length, List.length_reverse, Nat.size_eq_bits_len, hα, List.length_replicate,
      Nat.size_pow]
    omega
  have req := run_congr_input U ∅ (prog code (mkM Sym.one) α) (prog code (mkM Sym.zero) α)
    [] [] [] T (fun k hk => by
      rw [prog_prefix _ _ _ _ (by omega), prog_prefix _ _ _ _ (by omega)]) T le_rfl
  have o1 := e1.2
  have o2 := e2.2
  rw [← r1] at o1
  rw [← r2, ← req] at o2
  rw [o1] at o2
  simp at o2

theorem not_valid (U : Machine) (code : Machine → List Bool) : ¬ IsValidUniversal U code :=
  fun h => not_simulates U code h.2

end NKtLBCore

open NKtLB NKtLB.Supplement

theorem solution (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    ((∀ γ : ℝ, 1 / 2 < γ → γ < 1 → ∃ ε : ℝ, 0 < ε ∧
        ¬ PromiseIn (GapMrnKtP U (fun n => γ * n) (fun n => n - 1))
          (AMTIME (expBound ε) ∩ coAMTIME (expBound ε))) ∧
      (∀ γ : ℝ, 1 / 2 < γ → γ < 1 → ∃ ε : ℝ, 0 < ε ∧ ∀ L : Set (List Bool), NKtLB.Dense L →
        L ⊆ RrnKt U (fun n => γ * n) → L ∉ AMTIME (expBound ε) ∩ coAMTIME (expBound ε))) ∧
    (∀ γ : ℝ, 0 < γ →
      ¬ PromiseIn (GapMrnKtP U (fun n => (2 : ℝ) ^ (Real.logb 2 n ^ γ)) (fun n => n - 1))
          {L | ∃ c : ℕ, L ∈ AMTIME (qpoly c)} ∧
      ∀ L : Set (List Bool), NKtLB.Dense L → L ⊆ RrnKt U (fun n => (2 : ℝ) ^ (Real.logb 2 n ^ γ)) →
        L ∉ {L' | ∃ c : ℕ, L' ∈ coAMTIME (qpoly c)}) ∧
    (∀ γ : ℝ, 0 < γ → ∀ O : Set (List Bool), O ∈ AM ∩ coAM →
      ¬ PromiseIn (GapMrnKtP U (fun n => (2 : ℝ) ^ (Real.logb 2 n ^ γ)) (fun n => n - 1))
          {L | ∃ c : ℕ, L ∈ SIZEO O (qpoly c)} ∧
      ∀ L : Set (List Bool), NKtLB.Dense L → L ⊆ RrnKt U (fun n => (2 : ℝ) ^ (Real.logb 2 n ^ γ)) →
        L ∉ {L' | ∃ c : ℕ, L' ∈ SIZEO O (qpoly c)}) :=
  absurd hU (NKtLBCore.not_valid U code)
