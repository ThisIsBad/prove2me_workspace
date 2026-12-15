import Mathlib
import Definitions.Def_DataValidation_Supplement_Algorithms

set_option autoImplicit false

open DataValidation DataValidation.Supplement CookLevin

namespace M421b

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



abbrev E3 : Finset (Fin 3 × Fin 3) := {(0,1),(0,2),(1,2)}

abbrev IA (W : ℕ) : Instance :=
  ⟨3, E3, fun e => if e = (0,1) then W else 0, fun e => if e ∈ E3 then 1 else 0,
    fun e => if e ∈ E3 then 1 else 0, 1⟩

abbrev IB (W : ℕ) : Instance :=
  ⟨3, E3, fun e => if e = (0,1) then W else if e = (1,2) then W+1 else 0,
    fun e => if e ∈ E3 then 1 else 0, fun e => if e ∈ E3 then 1 else 0, 1⟩

lemma elA (W : ℕ) : (IA W).edgeList = [(0,1),(0,2),(1,2)] := by
  unfold Instance.edgeList
  exact (by decide : ((List.finRange 3).product (List.finRange 3)).filter (· ∈ E3) = [(0,1),(0,2),(1,2)])
lemma elB (W : ℕ) : (IB W).edgeList = [(0,1),(0,2),(1,2)] := by
  unfold Instance.edgeList
  exact (by decide : ((List.finRange 3).product (List.finRange 3)).filter (· ∈ E3) = [(0,1),(0,2),(1,2)])

def pre : List Bool := NPBinary.encodeNat 3 ++ NPBinary.encodeNat 1 ++ NPBinary.encodeNat 0 ++
  CookLevin.encodeNat 18 ++ NPBinary.encodeNat 0 ++ NPBinary.encodeNat 1

lemma codeA (W : ℕ) : ∃ s, code (IA W) 0 = (pre ++ NPBinary.encodeNat W) ++ s := by
  simp only [code, elA, Instance.edgeNumbers, NPBinary.encodeList, pre, List.flatMap_cons,
    List.flatMap_nil, List.append_assoc, List.cons_append, List.nil_append, List.map_cons,
    List.flatten_cons, List.length_cons, List.append_nil]
  exact ⟨_, rfl⟩

lemma codeB (W : ℕ) : ∃ s, code (IB W) 0 = (pre ++ NPBinary.encodeNat W) ++ s := by
  simp only [code, elB, Instance.edgeNumbers, NPBinary.encodeList, pre, List.flatMap_cons,
    List.flatMap_nil, List.append_assoc, List.cons_append, List.nil_append, List.map_cons,
    List.flatten_cons, List.length_cons, List.append_nil]
  exact ⟨_, rfl⟩


lemma e3_lt : ∀ a b : Fin 3, (a, b) ∈ E3 → a < b := by decide

lemma lt_of_path3 (a b : Fin 3) (h : HasPath E3 a b) : a < b := by
  induction h with
  | @single b h => exact e3_lt _ _ h
  | @tail b c _ h ih => exact lt_trans ih (e3_lt _ _ h)

lemma valid3 (I : Instance) (hn : I.n = 3) : True := trivial

lemma ne01 (e : Fin 3 × Fin 3) (he : e ∉ E3) : e ≠ (0,1) := by
  rintro rfl; exact he (by decide)
lemma ne12 (e : Fin 3 × Fin 3) (he : e ∉ E3) : e ≠ (1,2) := by
  rintro rfl; exact he (by decide)

lemma validA (W : ℕ) : (IA W).IsValid := by
  refine ⟨fun v h => lt_irrefl _ (lt_of_path3 v v h),
    (by decide : ∀ u v x : Fin 3, (u,v) ∈ E3 → (v,x) ∈ E3 → (u,x) ∈ E3), ?_, ?_⟩
  · intro e he; simp [he]
  · intro e he; simp [he, ne01 e he]

lemma validB (W : ℕ) : (IB W).IsValid := by
  refine ⟨fun v h => lt_irrefl _ (lt_of_path3 v v h),
    (by decide : ∀ u v x : Fin 3, (u,v) ∈ E3 → (v,x) ∈ E3 → (u,x) ∈ E3), ?_, ?_⟩
  · intro e he; simp [he]
  · intro e he; simp [he, ne01 e he, ne12 e he]

lemma tourn (I : Instance) (hI : I.n = 3) (hE : HEq I.E E3) : True := trivial

lemma tournA (W : ℕ) : IsTournament (IA W) :=
  fun u v huv => (by decide : ∀ u v : Fin 3, u ≠ v → (u,v) ∈ E3 ∨ (v,u) ∈ E3) u v huv
lemma tournB (W : ℕ) : IsTournament (IB W) :=
  fun u v huv => (by decide : ∀ u v : Fin 3, u ≠ v → (u,v) ∈ E3 ∨ (v,u) ∈ E3) u v huv

lemma unitA (W : ℕ) : ∀ e ∈ (IA W).E, (IA W).p e = 1 ∧ 0 < (IA W).τ e := by
  intro e he; exact ⟨by simp [he], by simp [he]⟩
lemma unitB (W : ℕ) : ∀ e ∈ (IB W).E, (IB W).p e = 1 ∧ 0 < (IB W).τ e := by
  intro e he; exact ⟨by simp [he], by simp [he]⟩

lemma obt_sub {E R : Finset (Fin 3 × Fin 3)} (h : Obtainable E R) : R ⊆ E := by
  classical
  obtain ⟨l, _, hl, hi⟩ := h
  intro x hx
  rw [← hl, List.mem_toFinset] at hx
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
  have := hi i hi'
  unfold transReduction at this
  exact (Finset.mem_sdiff.1 (Finset.mem_of_mem_filter _ this)).1

lemma obt01 : Obtainable E3 {(0,1)} := by
  refine ⟨[(0,1)], by simp, by simp, ?_⟩
  intro i hi
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  simp only [List.getElem_cons_zero, List.take_zero, List.toFinset_nil, Finset.sdiff_empty]
  unfold transReduction
  classical
  refine Finset.mem_filter.2 ⟨by decide, ?_⟩
  have hS : E3.erase (0,1) = {(0,2),(1,2)} := by decide
  rw [hS]
  intro h
  cases h with
  | single h => exact absurd h (by decide)
  | @tail c _ _ h => exact (by decide : ∀ c : Fin 3, (c,1) ∉ ({(0,2),(1,2)} : Finset (Fin 3 × Fin 3))) c h

lemma obt12 : Obtainable E3 {(1,2)} := by
  refine ⟨[(1,2)], by simp, by simp, ?_⟩
  intro i hi
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  simp only [List.getElem_cons_zero, List.take_zero, List.toFinset_nil, Finset.sdiff_empty]
  unfold transReduction
  classical
  refine Finset.mem_filter.2 ⟨by decide, ?_⟩
  have hS : E3.erase (1,2) = {(0,1),(0,2)} := by decide
  rw [hS]
  intro h
  have key : ∀ a b : Fin 3, Relation.TransGen
      (fun a b => (a, b) ∈ ({(0,1),(0,2)} : Finset (Fin 3 × Fin 3))) a b → a = 0 := by
    intro a b h
    induction h with
    | @single b h => exact (by decide : ∀ a b : Fin 3,
        (a,b) ∈ ({(0,1),(0,2)} : Finset (Fin 3 × Fin 3)) → a = 0) _ _ h
    | tail _ _ ih => exact ih
  exact absurd (key _ _ h) (by decide)

end M421b

open M421b in
theorem solution : ¬ (∃ (A : SetAlgorithm) (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ I, I.IsValid → 0 < I.T → IsTournament I →
        (∀ e ∈ I.E, I.p e = 1 ∧ 0 < I.τ e) →
        FeasibleSet I (A.run I) ∧
          (∀ R : Finset I.Edge, FeasibleSet I R →
            setWeight I R ≤ setWeight I (A.run I)) ∧
          A.time I ≤ Nat.ceil
            (C * (2 : ℝ) ^ (C * I.T * Real.logb 2 (I.T + 1)) * (I.n + 1) ^ d)) := by
  rintro ⟨A, C, d, -, h⟩
  set K := Nat.ceil (C * (2 : ℝ) ^ (C * ((1:ℕ):ℝ) * Real.logb 2 (((1:ℕ):ℝ) + 1)) *
    (((3:ℕ):ℝ) + 1) ^ d) with hK
  set W := 2 ^ (K+1) with hW
  have hA := h (IA W) (validA W) one_pos (tournA W) (unitA W)
  have hB := h (IB W) (validB W) one_pos (tournB W) (unitB W)
  have ht : A.time (IA W) ≤ K := hA.2.2
  set P := pre ++ NPBinary.encodeNat W with hP
  obtain ⟨s0, hx0⟩ := codeA W
  obtain ⟨s1, hx1⟩ := codeB W
  have hL : K ≤ P.length := by
    have h1 : W.bits.length ≤ P.length := by simp [P, NPBinary.encodeNat]; omega
    rw [Nat.size_eq_bits_len, hW, Nat.size_pow] at h1
    omega
  obtain ⟨hk2, -, -⟩ := A.wf
  have c0 := A.computes (IA W)
  have c1 := A.computes (IB W)
  unfold OutputsIn at c0 c1
  rw [hx0] at c0
  rw [hx1] at c1
  have hag := ag_exec A.machine P.length (A.time (IA W)) (le_trans ht hL) _ _
    (start_ag A.tapes P s0 s1) (A.time (IA W)) le_rfl
  set D0 := execute A.machine (startConfig2 A.tapes (boolsToSymbols (P ++ s0)) [])
    (A.time (IA W)) with hD0
  set D1 := execute A.machine (startConfig2 A.tapes (boolsToSymbols (P ++ s1)) [])
    (A.time (IA W)) with hD1
  have hst : D0.1 = D1.1 ∧ tapeFun D0 (verdictTape A.tapes) = tapeFun D1 (verdictTape A.tapes) := by
    rcases hag with h | ⟨hq, a, b, r, h0, h1, -, -, -⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · refine ⟨hq, ?_⟩
      unfold tapeFun tapeAt verdictTape
      rw [h0, h1]
      obtain ⟨j, hj⟩ : ∃ j, A.tapes - 1 = j + 1 := ⟨A.tapes - 2, by omega⟩
      rw [hj]
      simp
  have hD1h : D1.1 = A.machine.length := hst.1 ▸ c0.1
  have hE1 : execute A.machine (startConfig2 A.tapes (boolsToSymbols (P ++ s1)) [])
      (A.time (IB W)) = D1 := by
    rcases le_total (A.time (IA W)) (A.time (IB W)) with h | h
    · exact execute_of_halted_le hD1h h
    · exact (execute_of_halted_le c1.1 h).symm
  have o0 := c0.2
  have o1 := c1.2
  rw [hE1] at o1
  unfold outputOf at o0 o1
  rw [hst.2] at o0
  obtain ⟨u, v, huv⟩ : ∃ u v, encodeEdgeSet (IA W) (A.run (IA W)) ++ u =
      encodeEdgeSet (IB W) (A.run (IB W)) ++ v := by
    rw [← o0, ← o1]
    rcases le_total (A.time (IA W) + 2) (A.time (IB W) + 2) with h | h
    · obtain ⟨u, hu⟩ := readBits_prefix (tapeFun D1 (verdictTape A.tapes)) _ _ 1 h
      exact ⟨u, [], by simpa using hu⟩
    · obtain ⟨v, hv⟩ := readBits_prefix (tapeFun D1 (verdictTape A.tapes)) _ _ 1 h
      exact ⟨[], v, by simpa using hv.symm⟩
  have heq := (List.append_inj huv (by simp [encodeEdgeSet, elA, elB])).1
  simp only [encodeEdgeSet, elA, elB, List.map_cons, List.map_nil, List.cons.injEq,
    decide_eq_decide] at heq
  have hmem : ((0:Fin 3),(1:Fin 3)) ∈ A.run (IB W) := by
    rw [← heq.1]
    have h01 := hA.2.1 {(0,1)} ⟨obt01, by rw [Finset.sum_singleton]; exact (by decide : (if ((0,1) : Fin 3 × Fin 3) ∈ E3 then 1 else 0) ≤ 1)⟩
    by_contra hn
    have hz : setWeight (IA W) (A.run (IA W)) = 0 := by
      unfold setWeight
      apply Finset.sum_eq_zero
      intro e he
      have : e ≠ (0,1) := fun h => hn (h ▸ he)
      simp [this]
    rw [hz] at h01
    simp [setWeight, hW] at h01
  have hsub := obt_sub hB.1.1
  have hcard : (A.run (IB W)).card ≤ 1 := by
    have h2 := hB.1.2
    have : ∑ e ∈ A.run (IB W), (IB W).τ e = (A.run (IB W)).card := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro e he
      simp [hsub he]
    have hT : (IB W).T = 1 := rfl
    omega
  have hRB : A.run (IB W) = {(0,1)} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun x hx =>
      Finset.card_le_one.1 hcard x hx _ hmem⟩
  have h12 := hB.2.1 {(1,2)} ⟨obt12, by rw [Finset.sum_singleton]; exact (by decide : (if ((1,2) : Fin 3 × Fin 3) ∈ E3 then 1 else 0) ≤ 1)⟩
  rw [hRB] at h12
  simp [setWeight] at h12
