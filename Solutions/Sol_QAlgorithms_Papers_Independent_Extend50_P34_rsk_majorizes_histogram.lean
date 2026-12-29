import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P34

noncomputable section

open scoped Matrix BigOperators

open MeasureTheory

open QAlgorithms.Papers.Independent.Extend50.P34

attribute [local instance] Classical.propDecidable

open QAlgorithms.Papers.Independent.Support50.P38 (tv wordMass)

open QAlgorithms.Papers.Independent.Advance50.P28 (counts)

namespace Ha2RSK

/-- column strictness between consecutive rows, plus weakly decreasing lengths -/
def Dom (R R' : List ℕ) : Prop :=
  R'.length ≤ R.length ∧ ∀ j, j < R'.length → R.getD j 0 < R'.getD j 0

def DomChain : List (List ℕ) → Prop
  | [] => True
  | [_] => True
  | R :: R' :: rest => Dom R R' ∧ DomChain (R' :: rest)

lemma domChain_cons_cons {R R' : List ℕ} {rest : List (List ℕ)} :
    DomChain (R :: R' :: rest) ↔ Dom R R' ∧ DomChain (R' :: rest) := Iff.rfl

lemma getD_set_self (R : List ℕ) (p b : ℕ) (h : p < R.length) : (R.set p b).getD p 0 = b := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp

lemma getD_set_ne (R : List ℕ) (p b j : ℕ) (h : j ≠ p) :
    (R.set p b).getD j 0 = R.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

lemma getD_append_len (R : List ℕ) (c : ℕ) : (R ++ [c]).getD R.length 0 = c := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp

lemma ir_spec (b : ℕ) (R : List ℕ) :
    ((insertRow b R).2 = none ∧ (insertRow b R).1 = R ++ [b] ∧ ∀ j < R.length, R.getD j 0 ≤ b) ∨
    (∃ p < R.length, (insertRow b R).2 = some (R.getD p 0) ∧ (insertRow b R).1 = R.set p b ∧
      b < R.getD p 0 ∧ ∀ j < p, R.getD j 0 ≤ b) := by
  induction R with
  | nil => exact Or.inl ⟨rfl, rfl, by simp⟩
  | cons a rest ih =>
    by_cases h : b < a
    · right
      refine ⟨0, by simp, ?_, ?_, ?_, ?_⟩
      · simp [insertRow, h]
      · simp [insertRow, h]
      · simpa using h
      · intro j hj; omega
    · rcases ih with ⟨h1, h2, h3⟩ | ⟨p, hp, h1, h2, h3, h4⟩
      · left
        refine ⟨?_, ?_, ?_⟩
        · simp [insertRow, h, h1]
        · simp [insertRow, h, h2]
        · intro j hj
          cases j with
          | zero => simp; omega
          | succ j => simp at hj ⊢; exact h3 j (by omega)
      · right
        refine ⟨p + 1, by simp; omega, ?_, ?_, ?_, ?_⟩
        · simp [insertRow, h, h1]
        · simp [insertRow, h, h2]
        · simpa using h3
        · intro j hj
          cases j with
          | zero => simp; omega
          | succ j => simp; exact h4 j (by omega)

lemma ir_perm (b : ℕ) (R : List ℕ) :
    ((insertRow b R).1 ++ (insertRow b R).2.toList).Perm (b :: R) := by
  induction R with
  | nil => simp [insertRow]
  | cons a rest ih =>
    by_cases h : b < a
    · simp only [insertRow, h, if_true, Option.toList_some, List.cons_append]
      exact (List.perm_append_singleton a rest).cons b
    · simp only [insertRow, h, if_false, List.cons_append]
      exact (ih.cons a).trans (List.Perm.swap b a rest)

lemma it_perm (T : List (List ℕ)) (b : ℕ) :
    (insertTableau b T).flatten.Perm (b :: T.flatten) := by
  induction T generalizing b with
  | nil => simp [insertTableau]
  | cons R rows ih =>
    have hp := ir_perm b R
    rcases h : insertRow b R with ⟨R', o⟩
    rw [h] at hp
    cases o with
    | none =>
      simp only [Option.toList_none, List.append_nil] at hp
      simp only [insertTableau, h, List.flatten_cons]
      exact hp.append_right _
    | some c =>
      simp only [Option.toList_some] at hp
      simp only [insertTableau, h, List.flatten_cons]
      have e1 : (R' ++ (insertTableau c rows).flatten).Perm (R' ++ (c :: rows.flatten)) :=
        (ih c).append_left _
      have e2 : (R' ++ (c :: rows.flatten)) = (R' ++ [c]) ++ rows.flatten := by simp
      have e3 : ((R' ++ [c]) ++ rows.flatten).Perm ((b :: R) ++ rows.flatten) := hp.append_right _
      exact e1.trans (by rw [e2]; exact e3)

lemma dom_append (R R2 : List ℕ) (c : ℕ) (h : Dom R R2) : Dom (R ++ [c]) R2 := by
  have h1 := h.1
  refine ⟨by simp; omega, fun j hj => ?_⟩
  rw [List.getD_append _ _ _ _ (by omega)]
  exact h.2 j hj

lemma L2 (rows : List (List ℕ)) : ∀ (R : List ℕ) (p b : ℕ), DomChain (R :: rows) →
    p < R.length → b < R.getD p 0 → (∀ j < p, R.getD j 0 ≤ b) →
    DomChain ((R.set p b) :: insertTableau (R.getD p 0) rows) := by
  induction rows with
  | nil =>
    intro R p b _ hp hb hR4
    show Dom (R.set p b) [R.getD p 0] ∧ True
    refine ⟨⟨by simp; omega, fun j hj => ?_⟩, trivial⟩
    simp at hj
    subst hj
    by_cases hp0 : p = 0
    · subst hp0; rw [getD_set_self R 0 b hp]; simpa using hb
    · rw [getD_set_ne R p b 0 (Ne.symm hp0)]
      have := hR4 0 (by omega)
      show R.getD 0 0 < R.getD p 0
      omega
  | cons R1 rest ih =>
    intro R p b hchain hp hb hR4
    obtain ⟨hD, hchain'⟩ := domChain_cons_cons.mp hchain
    rcases ir_spec (R.getD p 0) R1 with ⟨h1, h2, h3⟩ | ⟨p', hp', h1, h2, h3, h4⟩
    · have hsimp : insertTableau (R.getD p 0) (R1 :: rest) = (R1 ++ [R.getD p 0]) :: rest := by
        simp only [insertTableau]; rw [h2, h1]
      have hle : R1.length ≤ p := by
        by_contra hlt
        push Not at hlt
        have := hD.2 p hlt
        have := h3 p hlt
        omega
      rw [hsimp]
      refine domChain_cons_cons.mpr ⟨⟨by simp; omega, fun j hj => ?_⟩, ?_⟩
      · simp at hj
        by_cases hj' : j < R1.length
        · rw [List.getD_append _ _ _ _ hj', getD_set_ne R p b j (by omega)]
          exact hD.2 j hj'
        · have hjj : j = R1.length := by omega
          subst hjj
          rw [getD_append_len]
          by_cases hq : R1.length = p
          · rw [hq, getD_set_self R p b hp]; exact hb
          · rw [getD_set_ne R p b _ hq]
            have := hR4 R1.length (by omega)
            omega
      · cases rest with
        | nil => trivial
        | cons R2 rest' =>
          obtain ⟨hD1, hc1⟩ := domChain_cons_cons.mp hchain'
          exact domChain_cons_cons.mpr ⟨dom_append R1 R2 _ hD1, hc1⟩
    · have hsimp : insertTableau (R.getD p 0) (R1 :: rest) =
          (R1.set p' (R.getD p 0)) :: insertTableau (R1.getD p' 0) rest := by
        simp only [insertTableau]; rw [h2, h1]
      have hle : p' ≤ p := by
        by_contra hlt
        push Not at hlt
        have := hD.2 p (by omega)
        have := h4 p hlt
        omega
      have ih' := ih R1 p' (R.getD p 0) hchain' hp' h3 h4
      rw [hsimp]
      refine domChain_cons_cons.mpr ⟨⟨by simp; exact hD.1, fun j hj => ?_⟩, ih'⟩
      simp at hj
      by_cases hj' : j = p'
      · subst hj'
        rw [getD_set_self R1 j _ hp']
        by_cases hpp : j = p
        · rw [hpp, getD_set_self R p b hp]; exact hb
        · rw [getD_set_ne R p b j hpp]
          have := hR4 j (lt_of_le_of_ne hle hpp)
          omega
      · rw [getD_set_ne R1 p' _ j hj']
        have h5 := hD.2 j hj
        have h6 : (R.set p b).getD j 0 ≤ R.getD j 0 := by
          by_cases hjp : j = p
          · rw [hjp, getD_set_self R p b hp]; omega
          · rw [getD_set_ne R p b j hjp]
        omega

lemma it_good (b : ℕ) (T : List (List ℕ)) (hT : DomChain T) : DomChain (insertTableau b T) := by
  cases T with
  | nil => simp [insertTableau, DomChain]
  | cons R rows =>
    rcases ir_spec b R with ⟨h1, h2, h3⟩ | ⟨p, hp, h1, h2, h3, h4⟩
    · have hsimp : insertTableau b (R :: rows) = (R ++ [b]) :: rows := by
        simp only [insertTableau]; rw [h2, h1]
      rw [hsimp]
      cases rows with
      | nil => trivial
      | cons R2 rest =>
        obtain ⟨hD, hc⟩ := domChain_cons_cons.mp hT
        exact domChain_cons_cons.mpr ⟨dom_append R R2 b hD, hc⟩
    · have hsimp : insertTableau b (R :: rows) = (R.set p b) :: insertTableau (R.getD p 0) rows := by
        simp only [insertTableau]; rw [h2, h1]
      rw [hsimp]
      exact L2 rows R p b hT hp h3 h4

lemma foldl_props (l : List ℕ) : ∀ T0 : List (List ℕ), DomChain T0 →
    DomChain (l.foldl (fun T b => insertTableau b T) T0) ∧
    (l.foldl (fun T b => insertTableau b T) T0).flatten.Perm (l ++ T0.flatten) := by
  induction l with
  | nil => intro T0 h1; exact ⟨h1, List.Perm.refl _⟩
  | cons b l ih =>
    intro T0 h1
    obtain ⟨a1, a3⟩ := ih (insertTableau b T0) (it_good b T0 h1)
    refine ⟨a1, ?_⟩
    exact a3.trans (((it_perm T0 b).append_left l).trans List.perm_middle)

lemma chain_len_le : ∀ (R : List ℕ) (rest : List (List ℕ)), DomChain (R :: rest) →
    ∀ X ∈ rest, X.length ≤ R.length
  | R, [] => by simp
  | R, R1 :: rest => by
    intro h X hX
    obtain ⟨hD, h'⟩ := domChain_cons_cons.mp h
    rcases List.mem_cons.mp hX with e | e
    · rw [e]; exact hD.1
    · exact le_trans (chain_len_le R1 rest h' X e) hD.1

lemma chain_pairwise : ∀ T : List (List ℕ), DomChain T → (T.map List.length).Pairwise (· ≥ ·)
  | [] => by simp
  | R :: rest => by
    intro h
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨X, hX, rfl⟩ := List.mem_map.mp ha
      exact chain_len_le R rest h X hX
    · apply chain_pairwise rest
      cases rest with
      | nil => trivial
      | cons R1 rest' => exact (domChain_cons_cons.mp h).2

lemma chain_getD : ∀ (T : List (List ℕ)), DomChain T → ∀ i, Dom (T.getD i []) (T.getD (i+1) [])
  | [], _, i => by simp [Dom]
  | [R], _, i => by
      cases i with
      | zero => simp [Dom]
      | succ i => simp [Dom]
  | R :: R1 :: rest, h, i => by
      obtain ⟨hD, h'⟩ := domChain_cons_cons.mp h
      cases i with
      | zero => simpa using hD
      | succ i => simpa using chain_getD (R1 :: rest) h' i

def tab {n d : ℕ} (w : Fin n → Fin d) : List (List ℕ) :=
  (List.ofFn fun i => (w i).val).foldl (fun T b => insertTableau b T) []

lemma tab_props {n d : ℕ} (w : Fin n → Fin d) :
    DomChain (tab w) ∧ (tab w).flatten.Perm (List.ofFn fun i => (w i).val) := by
  have := foldl_props (List.ofFn fun i => (w i).val) [] trivial
  simpa [tab] using this

lemma mem_rsk_iff {n d : ℕ} (w : Fin n → Fin d) (c : ℕ × ℕ) :
    c ∈ rsk w ↔ c.1 < (tab w).length ∧ c.2 < ((tab w).getD c.1 []).length := by
  have hpw := chain_pairwise (tab w) (tab_props w).1
  have key : ∀ (M : List ℕ) (hM : M.SortedGE), M.Perm ((tab w).map List.length) →
      (c ∈ YoungDiagram.ofRowLens M hM ↔
        c.1 < (tab w).length ∧ c.2 < ((tab w).getD c.1 []).length) := by
    intro M hM hperm
    have e : M = (tab w).map List.length := List.Perm.eq_of_pairwise' hM.pairwise hpw hperm
    subst e
    rw [YoungDiagram.mem_ofRowLens]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : c.1 < (tab w).length := by simpa using h1
      refine ⟨h1', ?_⟩
      rw [List.getD_eq_getElem _ _ h1']
      simpa using h2
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h1, ?_⟩
      rw [List.getD_eq_getElem _ _ h1] at h2
      simpa using h2
  dsimp only [rsk]
  apply key
  exact List.mergeSort_perm _ _

def F {n d : ℕ} (w : Fin n → Fin d) (c : ℕ × ℕ) : ℕ := ((tab w).getD c.1 []).getD c.2 0

lemma col_strict {n d : ℕ} (w : Fin n → Fin d) :
    ∀ i m j, (i + m + 1, j) ∈ rsk w → F w (i, j) < F w (i + m + 1, j) := by
  intro i m j
  induction m with
  | zero =>
    intro h
    have h1 := ((mem_rsk_iff w _).mp h).2
    exact (chain_getD (tab w) (tab_props w).1 i).2 j h1
  | succ m ih =>
    intro h
    have h' : (i + m + 1, j) ∈ rsk w := (rsk w).up_left_mem (by omega) le_rfl h
    have h1 := ((mem_rsk_iff w _).mp h).2
    have := (chain_getD (tab w) (tab_props w).1 (i + m + 1)).2 j h1
    have := ih h'
    simp only [F] at *
    rw [show i + (m + 1) + 1 = i + m + 1 + 1 by omega]
    omega

lemma col_strict' {n d : ℕ} (w : Fin n → Fin d) (i i' j : ℕ) (h : i < i') (hc : (i', j) ∈ rsk w) :
    F w (i, j) < F w (i', j) := by
  obtain ⟨m, rfl⟩ : ∃ m, i' = i + m + 1 := ⟨i' - i - 1, by omega⟩
  exact col_strict w i m j hc

lemma count_le (μ : YoungDiagram) (G : ℕ × ℕ → ℕ)
    (hcol : ∀ i i' j, i < i' → (i', j) ∈ μ → G (i, j) < G (i', j)) (S' : Finset ℕ) (k : ℕ)
    (hk : S'.card ≤ k) :
    (μ.cells.filter (fun c => G c ∈ S')).card ≤ (μ.cells.filter (fun c => c.1 < k)).card := by
  have Hmap : ∀ (s : Finset (ℕ × ℕ)), s ⊆ μ.cells →
      (s : Set (ℕ × ℕ)).MapsTo Prod.snd (Finset.range (μ.rowLen 0)) := by
    intro s hs x hx
    have hx' : x ∈ μ := (YoungDiagram.mem_cells _).mp (hs hx)
    have : (0, x.2) ∈ μ := μ.up_left_mem (Nat.zero_le _) le_rfl hx'
    simpa [Finset.mem_range] using YoungDiagram.mem_iff_lt_rowLen.mp this
  rw [Finset.card_eq_sum_card_fiberwise (Hmap _ (Finset.filter_subset _ _)),
    Finset.card_eq_sum_card_fiberwise (Hmap _ (Finset.filter_subset _ _))]
  apply Finset.sum_le_sum
  intro j _
  have hB : ((μ.cells.filter (fun c => c.1 < k)).filter (fun c => c.2 = j)) =
      (Finset.range (min k (μ.colLen j))) ×ˢ {j} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      YoungDiagram.mem_cells]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      subst h3
      exact ⟨lt_min h2 (YoungDiagram.mem_iff_lt_colLen.mp h1), rfl⟩
    · rintro ⟨h1, h3⟩
      subst h3
      exact ⟨⟨YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_lt_of_le h1 (min_le_right _ _)),
        lt_of_lt_of_le h1 (min_le_left _ _)⟩, rfl⟩
  rw [hB, Finset.card_product, Finset.card_range, Finset.card_singleton, mul_one]
  apply le_min
  · have hinj : Set.InjOn G ((μ.cells.filter (fun c => G c ∈ S')).filter (fun c => c.2 = j)) := by
      rintro ⟨a, b⟩ hx ⟨a', b'⟩ hy hxy
      rw [Finset.mem_coe] at hx hy
      simp only [Finset.mem_filter, YoungDiagram.mem_cells] at hx hy
      obtain ⟨⟨hx1, _⟩, hx2⟩ := hx
      obtain ⟨⟨hy1, _⟩, hy2⟩ := hy
      have hb : b = j := hx2
      have hb' : b' = j := hy2
      rw [hb] at hx1 hxy
      rw [hb'] at hy1 hxy
      rw [hb, hb']
      rcases lt_trichotomy a a' with h | h | h
      · exact absurd hxy (ne_of_lt (hcol a a' j h hy1))
      · rw [h]
      · exact absurd hxy (ne_of_gt (hcol a' a j h hx1))
    rw [← Finset.card_image_of_injOn hinj]
    refine le_trans (Finset.card_le_card ?_) hk
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  · rw [YoungDiagram.colLen_eq_card]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter] at hx
    rw [YoungDiagram.mem_col_iff]
    exact ⟨(YoungDiagram.mem_cells _).mp hx.1.1, hx.2⟩

lemma rows_card (μ : YoungDiagram) (k : ℕ) :
    (μ.cells.filter (fun c => c.1 < k)).card = ∑ i ∈ Finset.range k, μ.rowLen i := by
  have H : ((μ.cells.filter (fun c => c.1 < k)) : Set (ℕ × ℕ)).MapsTo Prod.fst (Finset.range k) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    simpa using hx.2
  rw [Finset.card_eq_sum_card_fiberwise H]
  apply Finset.sum_congr rfl
  intro i hi
  rw [YoungDiagram.rowLen_eq_card]
  congr 1
  ext c
  rw [Finset.mem_range] at hi
  simp only [Finset.mem_filter, YoungDiagram.row]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hi⟩, h3⟩

lemma countP_eq_card (R : List ℕ) (p : ℕ → Bool) :
    R.countP p = ((Finset.range R.length).filter (fun j => p (R.getD j 0) = true)).card := by
  induction R with
  | nil => simp
  | cons a R ih =>
    rw [List.countP_cons, ih, List.length_cons, Finset.card_filter, Finset.card_filter,
      Finset.sum_range_succ']
    simp [List.getD_cons_succ, List.getD_cons_zero]

lemma sum_range_getD (T : List (List ℕ)) (f : List ℕ → ℕ) :
    ∑ i ∈ Finset.range T.length, f (T.getD i []) = (T.map f).sum := by
  induction T with
  | nil => simp
  | cons R T ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    omega

lemma cells_count (T : List (List ℕ)) (s : Finset (ℕ × ℕ))
    (hs : ∀ c, c ∈ s ↔ c.1 < T.length ∧ c.2 < (T.getD c.1 []).length) (p : ℕ → Bool) :
    (s.filter (fun c => p ((T.getD c.1 []).getD c.2 0) = true)).card = T.flatten.countP p := by
  have H : ((s.filter (fun c => p ((T.getD c.1 []).getD c.2 0) = true)) : Set (ℕ × ℕ)).MapsTo
      Prod.fst (Finset.range T.length) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    simpa using ((hs x).mp hx.1).1
  rw [Finset.card_eq_sum_card_fiberwise H, List.countP_flatten]
  have hfib : ∀ i ∈ Finset.range T.length,
      ((s.filter (fun c => p ((T.getD c.1 []).getD c.2 0) = true)).filter
        (fun c => c.1 = i)).card = (T.getD i []).countP p := by
    intro i hi
    rw [countP_eq_card]
    apply Finset.card_nbij' (fun c => c.2) (fun j => (i, j))
    · intro c hc
      rw [Finset.mem_coe] at hc
      simp only [Finset.mem_filter] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have := (hs c).mp h1
      rw [Finset.mem_coe]
      simp only [Finset.mem_filter, Finset.mem_range]
      rw [← h3]
      exact ⟨this.2, h2⟩
    · intro j hj
      rw [Finset.mem_coe] at hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_coe]
      simp only [Finset.mem_filter]
      exact ⟨⟨(hs (i, j)).mpr ⟨Finset.mem_range.mp hi, hj.1⟩, hj.2⟩, by simp⟩
    · intro c hc
      rw [Finset.mem_coe] at hc
      simp only [Finset.mem_filter] at hc
      ext
      · exact hc.2.symm
      · rfl
    · intro j _
      rfl
  rw [Finset.sum_congr rfl hfib]
  exact sum_range_getD T _

lemma countP_ofFn : ∀ (n : ℕ) (g : Fin n → ℕ) (p : ℕ → Bool),
    (List.ofFn g).countP p = (Finset.univ.filter (fun m => p (g m) = true)).card
  | 0, g, p => by simp
  | n+1, g, p => by
    rw [List.ofFn_succ, List.countP_cons, countP_ofFn n, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]
    rw [add_comm]

end Ha2RSK

theorem solution
    (d n : ℕ) (hd : 0 < d) (w : Fin n → Fin d) :
    (rsk w).card = n ∧
      ∀ k : ℕ, k ≤ d → ∀ S : Finset (Fin d), S.card = k →
        (∑ i ∈ S, counts w i) ≤ ∑ i ∈ Finset.range k, (rsk w).rowLen i := by
  have hs : ∀ c, c ∈ (rsk w).cells ↔
      c.1 < (Ha2RSK.tab w).length ∧ c.2 < ((Ha2RSK.tab w).getD c.1 []).length := by
    intro c
    rw [YoungDiagram.mem_cells]
    exact Ha2RSK.mem_rsk_iff w c
  have hperm := (Ha2RSK.tab_props w).2
  constructor
  · have h1 := Ha2RSK.cells_count (Ha2RSK.tab w) (rsk w).cells hs (fun _ => true)
    simp only [eq_self_iff_true, Finset.filter_true, List.countP_true] at h1
    show (rsk w).cells.card = n
    rw [h1, hperm.length_eq, List.length_ofFn]
  · intro k _ S hS
    set S' : Finset ℕ := S.image Fin.val with hS'
    have hS'c : S'.card = k := by
      rw [hS', Finset.card_image_of_injective _ Fin.val_injective, hS]
    have e1 : ∑ i ∈ S, counts w i = (Finset.univ.filter (fun m : Fin n => w m ∈ S)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := w) (t := S)
        (by intro m hm; rw [Finset.mem_coe, Finset.mem_filter] at hm; exact hm.2)]
      apply Finset.sum_congr rfl
      intro a ha
      unfold counts
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨h ▸ ha, h⟩
      · intro h; exact h.2
    have e2 : (Finset.univ.filter (fun m : Fin n => w m ∈ S)).card =
        (List.ofFn fun i => (w i).val).countP (fun x => decide (x ∈ S')) := by
      rw [Ha2RSK.countP_ofFn]
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hS',
        Finset.mem_image]
      constructor
      · intro h; exact ⟨w m, h, rfl⟩
      · rintro ⟨x, hx, hxm⟩
        have : x = w m := Fin.ext hxm
        rw [← this]; exact hx
    have e3 := Ha2RSK.cells_count (Ha2RSK.tab w) (rsk w).cells hs (fun x => decide (x ∈ S'))
    rw [hperm.countP_eq] at e3
    rw [e1, e2, ← e3, ← Ha2RSK.rows_card]
    have := Ha2RSK.count_le (rsk w) (Ha2RSK.F w)
      (fun i i' j h hc => Ha2RSK.col_strict' w i i' j h hc) S' k (le_of_eq hS'c)
    simpa [Ha2RSK.F] using this
