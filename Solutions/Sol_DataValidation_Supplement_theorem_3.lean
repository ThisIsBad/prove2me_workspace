import Mathlib
import Definitions.Def_DataValidation_Supplement_Algorithms

set_option autoImplicit false

open DataValidation DataValidation.Supplement CookLevin

namespace M421

lemma cl_app : ∀ (a b : ℕ) (r r' : List Bool),
    CookLevin.encodeNat a ++ r = CookLevin.encodeNat b ++ r' → a = b ∧ r = r' := by
  intro a
  induction a with
  | zero => intro b r r' h; cases b <;> simp_all [CookLevin.encodeNat]
  | succ a ih =>
    intro b r r' h
    cases b with
    | zero => simp [CookLevin.encodeNat] at h
    | succ b =>
      simp only [CookLevin.encodeNat, List.cons_append, List.cons.injEq, true_and] at h
      have := ih b r r' h
      exact ⟨by omega, this.2⟩

lemma bits_inj (a b : ℕ) (h : a.bits = b.bits) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h]

lemma np_app (a b : ℕ) (r r' : List Bool)
    (h : NPBinary.encodeNat a ++ r = NPBinary.encodeNat b ++ r') : a = b ∧ r = r' := by
  unfold NPBinary.encodeNat at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := cl_app _ _ _ _ h
  have := List.append_inj h2 h1
  exact ⟨bits_inj _ _ this.1, this.2⟩

lemma flat_app {α : Type*} (enc : α → List Bool)
    (henc : ∀ a b r r', enc a ++ r = enc b ++ r' → a = b ∧ r = r') :
    ∀ (xs ys : List α) (r r' : List Bool), xs.length = ys.length →
      (xs.map enc).flatten ++ r = (ys.map enc).flatten ++ r' → xs = ys ∧ r = r' := by
  intro xs
  induction xs with
  | nil => intro ys r r' hl h; cases ys <;> simp_all
  | cons x xs ih =>
    intro ys r r' hl h
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at h
      obtain ⟨rfl, h2⟩ := henc _ _ _ _ h
      obtain ⟨h3, h4⟩ := ih ys r r' (by simpa using hl) h2
      exact ⟨by rw [h3], h4⟩

lemma list_app (xs ys : List ℕ) (r r' : List Bool)
    (h : NPBinary.encodeList xs ++ r = NPBinary.encodeList ys ++ r') : xs = ys ∧ r = r' := by
  unfold NPBinary.encodeList at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := cl_app _ _ _ _ h
  exact flat_app _ np_app xs ys r r' h1 h2

lemma hist_inj (I : Instance) : ∀ (h h' : I.History), h.length = h'.length →
    historyNumbers h = historyNumbers h' → h = h' := by
  intro h
  induction h with
  | nil => intro h' hl _; cases h' <;> simp_all
  | cons x xs ih =>
    intro h' hl he
    cases h' with
    | nil => simp at hl
    | cons y ys =>
      simp only [historyNumbers, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at he
      obtain ⟨e1, e2, e3, e4⟩ := he
      have hx : x = y := by
        obtain ⟨⟨u, v⟩, b⟩ := x
        obtain ⟨⟨u', v'⟩, b'⟩ := y
        have : b = b' := by cases b <;> cases b' <;> simp_all
        simp_all [Fin.ext_iff]
      rw [hx, ih ys (by simpa using hl) e4]

lemma act_inj (I : Instance) (a a' : Option I.Edge) (h : actionNumbers a = actionNumbers a') :
    a = a' := by
  cases a with
  | none => cases a' <;> simp_all [actionNumbers]
  | some e =>
    cases a' with
    | none => simp_all [actionNumbers]
    | some e' =>
      obtain ⟨u, v⟩ := e; obtain ⟨u', v'⟩ := e'
      simp_all [actionNumbers, Fin.ext_iff]

lemma hist_len (I : Instance) (h : I.History) : (historyNumbers h).length = 3 * h.length := by
  induction h with
  | nil => simp [historyNumbers]
  | cons x xs ih => simp only [historyNumbers, List.flatMap_cons] at ih ⊢; simp [ih]; ring

def encRow (I : Instance) (row : I.History × Option I.Edge) : List Bool :=
  NPBinary.encodeList ([row.1.length] ++ historyNumbers row.1 ++ actionNumbers row.2)

lemma row_app (I : Instance) (a b : I.History × Option I.Edge) (r r' : List Bool)
    (h : encRow I a ++ r = encRow I b ++ r') : a = b ∧ r = r' := by
  obtain ⟨h1, h2⟩ := list_app _ _ _ _ h
  refine ⟨?_, h2⟩
  simp only [List.singleton_append, List.cons_append, List.cons.injEq] at h1
  obtain ⟨hl, h3⟩ := h1
  have hl3 : (historyNumbers a.1).length = (historyNumbers b.1).length := by
    rw [hist_len, hist_len, hl]
  obtain ⟨h4, h5⟩ := List.append_inj h3 hl3
  exact Prod.ext (hist_inj I _ _ hl h4) (act_inj I _ _ h5)

lemma pol_app (I : Instance) (a b : FinitePolicy I) (r r' : List Bool)
    (h : encodeFinitePolicy a ++ r = encodeFinitePolicy b ++ r') : a.table = b.table ∧ r = r' := by
  unfold encodeFinitePolicy at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := cl_app _ _ _ _ h
  exact flat_app (encRow I) (row_app I) _ _ _ _ h1 h2

lemma fam_app (I : Instance) (a b : PolicyFamily I) (r r' : List Bool)
    (h : encodePolicyFamily a ++ r = encodePolicyFamily b ++ r') :
    a.policies.map (·.table) = b.policies.map (·.table) := by
  unfold encodePolicyFamily at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := cl_app _ _ _ _ h
  have key : ∀ (xs ys : List (FinitePolicy I)) (r r' : List Bool), xs.length = ys.length →
      (xs.map encodeFinitePolicy).flatten ++ r = (ys.map encodeFinitePolicy).flatten ++ r' →
      xs.map (·.table) = ys.map (·.table) := by
    intro xs
    induction xs with
    | nil => intro ys r r' hl _; cases ys <;> simp_all
    | cons x xs ih =>
      intro ys r r' hl h
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        simp only [List.map_cons, List.flatten_cons, List.append_assoc] at h
        obtain ⟨e1, e2⟩ := pol_app I _ _ _ _ h
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨e1, ih ys _ _ (by simpa using hl) e2⟩
  exact key _ _ _ _ h1 h2

lemma readBits_prefix (g : ℕ → CookLevin.Symbol) : ∀ (f f' i : ℕ), f ≤ f' →
    CookLevin.readBits f g i <+: CookLevin.readBits f' g i := by
  intro f
  induction f with
  | zero => intro f' i _; simp [CookLevin.readBits]
  | succ f ih =>
    intro f' i hf
    obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
    simp only [CookLevin.readBits]
    cases symBool? : CookLevin.symBool? (g i) with
    | none => simp
    | some b => exact List.cons_prefix_cons.mpr ⟨rfl, ih f'' (i+1) (by omega)⟩

def Ag (L s : ℕ) (c0 c1 : Config) : Prop :=
  c0.1 = c1.1 ∧ ∃ (a b : Tape) (r : List Tape), c0.2 = a :: r ∧ c1.2 = b :: r ∧ a.2 = b.2 ∧
    a.2 ≤ s ∧ ∀ i ≤ L, a.1 i = b.1 i

lemma ag_step (M : Machine) (L s : ℕ) (hs : s < L) (c0 c1 : Config)
    (h : c0 = c1 ∨ Ag L s c0 c1) : exe M c0 = exe M c1 ∨ Ag L (s+1) (exe M c0) (exe M c1) := by
  rcases h with rfl | ⟨hq, a, b, r, h0, h1, hh, hs', hc⟩
  · left; rfl
  obtain ⟨q0, l0⟩ := c0
  obtain ⟨q1, l1⟩ := c1
  simp only at hq h0 h1
  subst hq h0 h1
  have hr : read (a :: r) = read (b :: r) := by
    simp only [CookLevin.read, List.map_cons, List.cons.injEq, and_true]
    rw [← hh]; exact hc _ (by omega)
  unfold exe
  simp only
  split_ifs with hlt
  · unfold sem
    simp only
    rw [hr]
    generalize (M[q0]'hlt) (read (b :: r)) = res
    obtain ⟨q', acts⟩ := res
    cases acts with
    | nil => left; simp
    | cons x xs =>
      right
      refine ⟨rfl, act x a, act x b, (xs.zip r).map (fun p => act p.1 p.2), by simp, by simp, ?_, ?_, ?_⟩
      · simp [act, hh]
      · simp only [act]; split <;> omega
      · intro i hi; simp only [act]; rw [hh]; split_ifs <;> simp [hc i hi]
  · right; exact ⟨rfl, a, b, r, rfl, rfl, hh, by omega, hc⟩

lemma ag_exec (M : Machine) (L t : ℕ) (ht : t ≤ L) (c0 c1 : Config) (h : Ag L 0 c0 c1) :
    ∀ s ≤ t, execute M c0 s = execute M c1 s ∨ Ag L s (execute M c0 s) (execute M c1 s) := by
  intro s
  induction s with
  | zero => intro _; right; simpa using h
  | succ s ih =>
    intro hs
    simp only [execute_succ]
    exact ag_step M L s (by omega) _ _ (ih (by omega))

lemma contents_agree (P s0 s1 : List Bool) (i : ℕ) (hi : i ≤ P.length) :
    contents (boolsToSymbols (P ++ s0)) i = contents (boolsToSymbols (P ++ s1)) i := by
  unfold contents
  by_cases h0 : i = 0
  · simp [h0]
  · have h1 : i ≤ (boolsToSymbols (P ++ s0)).length := by simp; omega
    have h2 : i ≤ (boolsToSymbols (P ++ s1)).length := by simp; omega
    simp only [h0, if_false, h1, h2, if_true]
    simp only [boolsToSymbols, List.map_append]
    rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]

lemma start_ag (k : ℕ) (P s0 s1 : List Bool) :
    Ag P.length 0 (startConfig2 k (boolsToSymbols (P ++ s0)) [])
      (startConfig2 k (boolsToSymbols (P ++ s1)) []) :=
  ⟨rfl, _, _, _, rfl, rfl, rfl, le_refl _, fun i hi => contents_agree P s0 s1 i hi⟩


abbrev e01 (M : ℕ) : Fin (M+2) × Fin (M+2) := (0, 1)

abbrev I0 (M : ℕ) : Instance := ⟨M+2, ∅, fun _ => 0, fun _ => 0, fun _ => 0, 1⟩

abbrev I1 (M : ℕ) : Instance :=
  ⟨M+2, {e01 M}, fun e => if e = e01 M then 1 else 0, fun e => if e = e01 M then 1 else 0,
    fun e => if e = e01 M then 1 else 0, 1⟩

instance instDecI1 (M : ℕ) : DecidableEq (I1 M).Edge :=
  inferInstanceAs (DecidableEq (Fin (M+2) × Fin (M+2)))

lemma I0_E (M : ℕ) (e : (I0 M).Edge) : e ∉ (I0 M).E := Finset.notMem_empty e
lemma I1_E (M : ℕ) (e : (I1 M).Edge) : e ∈ (I1 M).E ↔ e = e01 M := Finset.mem_singleton
lemma I1_p (M : ℕ) (e : (I1 M).Edge) : (I1 M).p e = if e = e01 M then 1 else 0 := rfl
lemma I1_w (M : ℕ) (e : (I1 M).Edge) : (I1 M).w e = if e = e01 M then 1 else 0 := rfl
lemma I1_τ (M : ℕ) (e : (I1 M).Edge) : (I1 M).τ e = if e = e01 M then 1 else 0 := rfl
lemma I1_T (M : ℕ) : (I1 M).T = 1 := rfl
lemma I1_card (M : ℕ) : (I1 M).E.card = 1 := Finset.card_singleton _
lemma e01_ne (M : ℕ) : (0 : Fin (M+2)) ≠ 1 := by simp [Fin.ext_iff]

lemma path_e01 (M : ℕ) (a b : Fin (M+2)) (h : HasPath (I1 M).E a b) : a = 0 ∧ b = 1 := by
  induction h with
  | @single b h =>
    have h' := (I1_E M (a, b)).1 h
    simp only [e01, Prod.mk.injEq] at h'; exact h'
  | @tail b c _ h ih =>
    have h' := (I1_E M (b, c)).1 h
    simp only [e01, Prod.mk.injEq] at h'
    exact absurd (ih.2.symm.trans h'.1) (e01_ne M).symm

lemma dag0 (M : ℕ) : IsDAGValid (I0 M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v h
    cases h with
    | single h => exact I0_E M _ h
    | tail _ h => exact I0_E M _ h
  · intro e he; exact absurd he (I0_E M e)
  · intro e _; exact ⟨rfl, rfl, rfl⟩

lemma dag1 (M : ℕ) : IsDAGValid (I1 M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v h
    have := path_e01 M v v h
    exact e01_ne M (this.1.symm.trans this.2)
  · intro e he; rw [I1_E] at he; rw [I1_p, if_pos he]; norm_num
  · intro e he; rw [I1_E] at he; rw [I1_p, I1_w, I1_τ]; simp [he]

lemma unif0 (M : ℕ) : IsUniform 1 (I0 M) := by intro e he; exact absurd he (I0_E M e)

lemma unif1 (M : ℕ) : IsUniform 1 (I1 M) := by
  intro e he; rw [I1_E] at he; rw [I1_p, I1_τ]; simp [he]

lemma W_zero (I : Instance) (π : I.Policy) (h : π [] = none) : I.W π = 0 := by
  have hr : ∀ ω k, Instance.run π ω k = [] := by
    intro ω k
    induction k with
    | zero => rfl
    | succ k ih => simp only [Instance.run, ih, Instance.step, h]
  unfold Instance.W Instance.rewardOf Instance.finalHistory
  simp [hr, Instance.successes]

lemma none_of_valid0 (M : ℕ) (π : (I0 M).Policy) (hv : (I0 M).IsValidPolicy π) : π [] = none := by
  have ω : (I0 M).Outcome := fun e => absurd e.2 (I0_E M e.1)
  cases hπ : π [] with
  | none => rfl
  | some e =>
    have := hv ω 0 e hπ
    simp [Instance.run, Instance.probable, transReduction] at this
    classical
    exact absurd (Finset.mem_of_mem_filter _ this.1) (Finset.notMem_empty e)

def piStar (M : ℕ) : (I1 M).Policy := fun h => if h = [] then some (e01 M) else none

lemma piStar_valid (M : ℕ) : (I1 M).IsValidPolicy (piStar M) := by
  intro ω k e he
  by_cases h : Instance.run (piStar M) ω k = []
  · rw [h] at he ⊢
    simp only [piStar, if_true, Option.some.injEq] at he
    have he' : e = e01 M := he.symm
    rw [he']
    simp only [Instance.probable, Finset.mem_filter, transReduction, Finset.mem_sdiff]
    have hs : Instance.successes ([] : (I1 M).History) = ∅ := by simp [Instance.successes]
    refine ⟨⟨⟨(I1_E M _).2 rfl, by simp [hs]⟩, ?_⟩, by simp [Instance.probed], ?_⟩
    · intro hp
      have hE : ((I1 M).E \ Instance.successes ([] : (I1 M).History)).erase (e01 M) = ∅ := by
        rw [hs, Finset.sdiff_empty]; exact Finset.erase_singleton _
      rw [hE] at hp
      cases hp with
      | single h => exact Finset.notMem_empty _ h
      | tail _ h => exact Finset.notMem_empty _ h
    · simp [Instance.spent, I1_τ, I1_T]
  · simp [piStar, h] at he

lemma p_one (M : ℕ) (e : {e // e ∈ (I1 M).E}) : ((I1 M).p e : ℝ) = 1 := by
  have := e.2
  rw [I1_E] at this
  rw [I1_p, if_pos this]; norm_num

lemma W_le (M : ℕ) (π : (I1 M).Policy) :
    (I1 M).W π ≤ (Fintype.card (I1 M).Outcome : ℝ) := by
  unfold Instance.W
  have : (Fintype.card (I1 M).Outcome : ℝ) = ∑ _ω : (I1 M).Outcome, (1 : ℝ) := by simp
  rw [this]
  apply Finset.sum_le_sum
  intro ω _
  have h1 : Instance.outcomeProb ω ≤ 1 := by
    unfold Instance.outcomeProb
    apply Finset.prod_le_one
    · intro e _; rw [p_one]; split <;> norm_num
    · intro e _; rw [p_one]; split <;> norm_num
  have h2 : (Instance.rewardOf π ω : ℝ) ≤ 1 := by
    have : Instance.rewardOf π ω ≤ 1 := by
      unfold Instance.rewardOf
      calc _ ≤ ∑ e ∈ (Finset.univ : Finset (I1 M).Edge), (I1 M).w e :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = 1 := by simp only [I1_w]; simp
    exact_mod_cast this
  exact mul_le_one₀ h1 (by positivity) h2

lemma W_star (M : ℕ) : 1 ≤ (I1 M).W (piStar M) := by
  unfold Instance.W
  let ωT : (I1 M).Outcome := fun _ => true
  have hnn : ∀ ω : (I1 M).Outcome, 0 ≤ Instance.outcomeProb ω := by
    intro ω
    unfold Instance.outcomeProb
    apply Finset.prod_nonneg
    intro e _
    rw [p_one]; split <;> norm_num
  refine le_trans ?_ (Finset.single_le_sum (f := fun ω => Instance.outcomeProb ω *
    (Instance.rewardOf (piStar M) ω : ℝ)) (fun ω _ => mul_nonneg (hnn ω) (by positivity))
    (Finset.mem_univ ωT))
  have hprob : Instance.outcomeProb ωT = 1 := by
    unfold Instance.outcomeProb
    apply Finset.prod_eq_one
    intro e _
    simp only [ωT, if_true]; exact p_one M e
  have hrun : Instance.finalHistory (piStar M) ωT = [(e01 M, true)] := by
    unfold Instance.finalHistory
    rw [I1_card]
    simp only [Instance.run, Instance.step, piStar, if_true, (I1_E M _).2 rfl, dif_pos]
    rfl
  have hrew : Instance.rewardOf (piStar M) ωT = 1 := by
    unfold Instance.rewardOf
    rw [hrun]
    simp [Instance.successes, I1_w]
  simp only [hprob, hrew]
  norm_num

lemma value_ge (M : ℕ) : 1 ≤ (I1 M).value := by
  unfold Instance.value
  refine le_trans (W_star M) (le_csSup ?_ ?_)
  · refine ⟨(Fintype.card (I1 M).Outcome : ℝ), ?_⟩
    rintro r ⟨Ξ, _, μ, _, π, _, hint, rfl⟩
    calc ∫ ξ, (I1 M).W (π ξ) ∂μ ≤ ∫ _ξ, (Fintype.card (I1 M).Outcome : ℝ) ∂μ :=
          MeasureTheory.integral_mono hint (MeasureTheory.integrable_const _) (fun ξ => W_le M _)
      _ = _ := by simp
  · refine ⟨Unit, ⊤, MeasureTheory.Measure.dirac (), inferInstance, fun _ => piStar M,
      fun _ => piStar_valid M, MeasureTheory.integrable_const _, by simp⟩


lemma enc_transfer (M : ℕ) (Q : FinitePolicy (I0 M)) :
    encodeFinitePolicy (I := I1 M) ⟨Q.table⟩ = encodeFinitePolicy Q := by
  unfold encodeFinitePolicy
  congr 2
  apply List.map_congr_left
  intro row _
  obtain ⟨h, a⟩ := row
  cases a <;> rfl

lemma ta_transfer (M : ℕ) (l : List ((I0 M).History × Option (I0 M).Edge)) :
    tableAction (I := I1 M) l [] = tableAction l [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [tableAction]
    by_cases hx : ([] : (I0 M).History) = x.1
    · exact (if_pos hx).trans (if_pos hx).symm
    · exact (if_neg hx).trans (ih.trans (if_neg hx).symm)
lemma core (A : PolicyAlgorithm) (C : ℕ) (f : ℝ)
    (ht : A.time (I0 (2^(C+2))) ≤ C)
    (hv0 : (A.run (I0 (2^(C+2)))).IsValid)
    (hv1 : (I1 (2^(C+2))).value ≤ f * (A.run (I1 (2^(C+2)))).reward) : False := by
  set M := 2^(C+2) with hM
  set P := NPBinary.encodeNat (M+2) with hP
  obtain ⟨s0, hx0⟩ : ∃ s0, code (I0 M) 0 = P ++ s0 := ⟨_, by simp only [code, P, List.append_assoc]; rfl⟩
  obtain ⟨s1, hx1⟩ : ∃ s1, code (I1 M) 0 = P ++ s1 := ⟨_, by simp only [code, P, List.append_assoc]; rfl⟩
  have hL : C ≤ P.length := by
    have h1 : (M+2).bits.length ≤ P.length := by simp [P, NPBinary.encodeNat]
    rw [Nat.size_eq_bits_len] at h1
    have h2 := Nat.lt_size_self (M+2)
    by_contra hc
    push Not at hc
    have h3 : (M+2).size ≤ C + 1 := by omega
    have h4 : 2^((M+2).size) ≤ 2^(C+1) := Nat.pow_le_pow_right (by norm_num) h3
    have h5 : M = 2 * 2^(C+1) := by rw [hM, pow_succ]; ring
    omega
  obtain ⟨hk2, -, -⟩ := A.wf
  have c0 := A.computes (I0 M)
  have c1 := A.computes (I1 M)
  unfold OutputsIn at c0 c1
  rw [hx0] at c0
  rw [hx1] at c1
  have hag := ag_exec A.machine P.length (A.time (I0 M)) (le_trans ht hL) _ _
    (start_ag A.tapes P s0 s1) (A.time (I0 M)) le_rfl
  set D0 := execute A.machine (startConfig2 A.tapes (boolsToSymbols (P ++ s0)) [])
    (A.time (I0 M)) with hD0
  set D1 := execute A.machine (startConfig2 A.tapes (boolsToSymbols (P ++ s1)) [])
    (A.time (I0 M)) with hD1
  have hst : D0.1 = D1.1 ∧ tapeFun D0 (verdictTape A.tapes) = tapeFun D1 (verdictTape A.tapes) := by
    rcases hag with h | ⟨hq, a, b, r, h0, h1, -, -, -⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · refine ⟨hq, ?_⟩
      unfold tapeFun tapeAt verdictTape
      rw [h0, h1]
      obtain ⟨j, hj⟩ : ∃ j, A.tapes - 1 = j + 1 := ⟨A.tapes - 2, by omega⟩
      rw [hj]
      simp [List.getD_cons_succ]
  have hD1h : D1.1 = A.machine.length := hst.1 ▸ c0.1
  have hE1 : execute A.machine (startConfig2 A.tapes (boolsToSymbols (P ++ s1)) [])
      (A.time (I1 M)) = D1 := by
    rcases le_total (A.time (I0 M)) (A.time (I1 M)) with h | h
    · exact execute_of_halted_le hD1h h
    · exact (execute_of_halted_le c1.1 h).symm
  have o0 := c0.2
  have o1 := c1.2
  rw [hE1] at o1
  unfold outputOf at o0 o1
  rw [hst.2] at o0
  obtain ⟨u, v, huv⟩ : ∃ u v, encodePolicyFamily (A.run (I0 M)) ++ u =
      encodePolicyFamily (A.run (I1 M)) ++ v := by
    rw [← o0, ← o1]
    rcases le_total (A.time (I0 M) + 2) (A.time (I1 M) + 2) with h | h
    · obtain ⟨u, hu⟩ := readBits_prefix (tapeFun D1 (verdictTape A.tapes)) _ _ 1 h
      exact ⟨u, [], by simpa using hu⟩
    · obtain ⟨v, hv⟩ := readBits_prefix (tapeFun D1 (verdictTape A.tapes)) _ _ 1 h
      exact ⟨[], v, by simpa using hv.symm⟩
  let P0' : PolicyFamily (I1 M) :=
    ⟨(A.run (I0 M)).policies.map (fun Q => (⟨Q.table⟩ : FinitePolicy (I1 M))),
      by simpa using (A.run (I0 M)).nonempty⟩
  have hP0' : encodePolicyFamily P0' = encodePolicyFamily (A.run (I0 M)) := by
    simp only [P0', encodePolicyFamily, List.length_map, List.map_map]
    congr 2
    apply List.map_congr_left
    intro Q _
    exact enc_transfer M Q
  rw [← hP0'] at huv
  have htab := fam_app (I1 M) P0' _ u v huv
  have hnone : ∀ Q ∈ (A.run (I1 M)).policies, Q.toPolicy [] = none := by
    intro Q hQ
    have hm : Q.table ∈ P0'.policies.map (·.table) := by
      rw [htab]; exact List.mem_map_of_mem hQ
    obtain ⟨Q', hQ', hQt⟩ := List.mem_map.1 hm
    obtain ⟨Q0, hQ0, rfl⟩ := List.mem_map.1 hQ'
    have := none_of_valid0 M _ (hv0 Q0 hQ0)
    unfold FinitePolicy.toPolicy at this ⊢
    rw [← hQt]
    exact (ta_transfer M Q0.table).trans this
  have hrew : (A.run (I1 M)).reward = 0 := by
    unfold PolicyFamily.reward
    have : ((A.run (I1 M)).policies.map fun Q => (I1 M).W Q.toPolicy).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hx
      exact W_zero _ _ (hnone Q hQ)
    rw [this, zero_div]
  have := value_ge M
  rw [hrew, mul_zero] at hv1
  linarith

end M421

open M421 in
theorem solution : ¬ (∀ (p : ℚ) (hp0 : 0 < p) (hp1 : p ≤ 1),
    ∃ (A : PolicyAlgorithm) (C : ℕ), 0 < C ∧
      IsPolicyApproximationOn A (fun I => max 1 I.E.card)
        (fun I => IsDAGValid I ∧ IsUniform p I) ∧
      ∀ I, IsDAGValid I → 0 < I.T → IsUniform p I →
        A.time I ≤ C * (I.E.card * I.n * min I.E.card I.T + 1)) := by
  intro h
  obtain ⟨A, C, -, happ, htime⟩ := h 1 one_pos le_rfl
  refine core A C _ ?_ (happ (I0 (2^(C+2))) one_pos ⟨dag0 _, unif0 _⟩).2.1
    (happ (I1 (2^(C+2))) one_pos ⟨dag1 _, unif1 _⟩).2.2
  have := htime (I0 (2^(C+2))) (dag0 _) one_pos (unif0 _)
  simpa using this

