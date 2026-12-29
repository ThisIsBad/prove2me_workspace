import Mathlib
import Definitions.Def_ChvatalSankoff_Traceback
import Definitions.Def_ChvatalSankoff_MatchPairs
import Definitions.Def_ChvatalSankoff_Automaton

set_option autoImplicit false

open ChvatalSankoff TernarySync.Alphabet

namespace CS23Aux

lemma lcs_bdd {α : Type*} (x y : List α) :
    BddAbove {k : ℕ | ∃ z : List α, z.Sublist x ∧ z.Sublist y ∧ z.length = k} :=
  ⟨x.length, by rintro k ⟨z, hz, -, rfl⟩; exact hz.length_le⟩

lemma le_lcs {α : Type*} {x y z : List α} (hx : z.Sublist x) (hy : z.Sublist y) :
    z.length ≤ lcs x y :=
  le_csSup (lcs_bdd x y) ⟨z, hx, hy, rfl⟩

lemma lcs_spec {α : Type*} (x y : List α) :
    ∃ z : List α, z.Sublist x ∧ z.Sublist y ∧ z.length = lcs x y := by
  have hne : Set.Nonempty {k : ℕ | ∃ z : List α, z.Sublist x ∧ z.Sublist y ∧ z.length = k} :=
    ⟨0, [], List.nil_sublist _, List.nil_sublist _, rfl⟩
  exact Nat.sSup_mem hne (lcs_bdd x y)

lemma lcs_le_left {α : Type*} (x y : List α) : lcs x y ≤ x.length := by
  obtain ⟨z, hz, -, h⟩ := lcs_spec x y
  rw [← h]; exact hz.length_le

lemma lcs_le_right {α : Type*} (x y : List α) : lcs x y ≤ y.length := by
  obtain ⟨z, -, hz, h⟩ := lcs_spec x y
  rw [← h]; exact hz.length_le

lemma lcs_mono {α : Type*} {x x' y y' : List α} (hx : x.Sublist x') (hy : y.Sublist y') :
    lcs x y ≤ lcs x' y' := by
  obtain ⟨z, h1, h2, hz⟩ := lcs_spec x y
  rw [← hz]; exact le_lcs (h1.trans hx) (h2.trans hy)

lemma sublist_dropLast {α : Type*} {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    l₁.dropLast.Sublist l₂.dropLast := by
  have := h.reverse.tail
  rw [List.tail_reverse, List.tail_reverse, List.reverse_sublist] at this
  exact this

lemma lcs_snoc_left_le {α : Type*} (x y : List α) (a : α) : lcs (x ++ [a]) y ≤ lcs x y + 1 := by
  obtain ⟨z, h1, h2, hz⟩ := lcs_spec (x ++ [a]) y
  have d1 := sublist_dropLast h1
  rw [List.dropLast_concat] at d1
  have d2 := (List.dropLast_sublist z).trans h2
  have := le_lcs d1 d2
  rw [List.length_dropLast] at this
  omega

lemma lcs_snoc_right_le {α : Type*} (x y : List α) (b : α) : lcs x (y ++ [b]) ≤ lcs x y + 1 := by
  obtain ⟨z, h1, h2, hz⟩ := lcs_spec x (y ++ [b])
  have d2 := sublist_dropLast h2
  rw [List.dropLast_concat] at d2
  have d1 := (List.dropLast_sublist z).trans h1
  have := le_lcs d1 d2
  rw [List.length_dropLast] at this
  omega

lemma lcs_snoc_snoc_eq {α : Type*} (x y : List α) (a : α) :
    lcs (x ++ [a]) (y ++ [a]) = lcs x y + 1 := by
  apply le_antisymm
  · obtain ⟨z, h1, h2, hz⟩ := lcs_spec (x ++ [a]) (y ++ [a])
    have d1 := sublist_dropLast h1
    have d2 := sublist_dropLast h2
    rw [List.dropLast_concat] at d1 d2
    have := le_lcs d1 d2
    rw [List.length_dropLast] at this
    omega
  · obtain ⟨z, h1, h2, hz⟩ := lcs_spec x y
    have := le_lcs (h1.append (List.Sublist.refl [a])) (h2.append (List.Sublist.refl [a]))
    simp only [List.length_append, List.length_singleton] at this
    omega

lemma sublist_of_snoc_ne {α : Type*} {z x : List α} {a : α} (h : z.Sublist (x ++ [a]))
    (hz : z.getLast? ≠ some a) : z.Sublist x := by
  rw [List.sublist_append_iff] at h
  obtain ⟨r1, r2, rfl, h1, h2⟩ := h
  rw [List.sublist_singleton] at h2
  rcases h2 with rfl | rfl
  · simpa using h1
  · simp at hz

lemma lcs_snoc_snoc_ne {α : Type*} (x y : List α) (a b : α) (hab : a ≠ b) :
    lcs (x ++ [a]) (y ++ [b]) = max (lcs x (y ++ [b])) (lcs (x ++ [a]) y) := by
  apply le_antisymm
  · obtain ⟨z, h1, h2, hz⟩ := lcs_spec (x ++ [a]) (y ++ [b])
    by_cases hl : z.getLast? = some a
    · have hb : z.getLast? ≠ some b := by
        rw [hl]; intro h; exact hab (Option.some.inj h)
      have := le_lcs h1 (sublist_of_snoc_ne h2 hb)
      rw [hz] at this
      exact le_max_of_le_right this
    · have := le_lcs (sublist_of_snoc_ne h1 hl) h2
      rw [hz] at this
      exact le_max_of_le_left this
  · exact max_le (lcs_mono (List.sublist_append_left _ _) (List.Sublist.refl _))
      (lcs_mono (List.Sublist.refl _) (List.sublist_append_left _ _))

lemma take_sym (A : List Bool) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ A.length) :
    A.take i = A.take (i - 1) ++ [sym A i] := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hk : k < A.length := by omega
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp [sym, hk]

lemma dp (A B : List Bool) (i j : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ A.length) (hj1 : 1 ≤ j)
    (hj : j ≤ B.length) :
    lcsTable A B i j = if sym A i = sym B j then lcsTable A B (i - 1) (j - 1) + 1
      else max (lcsTable A B (i - 1) j) (lcsTable A B i (j - 1)) := by
  unfold lcsTable
  rw [take_sym A i hi1 hi, take_sym B j hj1 hj]
  split_ifs with h
  · rw [h]; exact lcs_snoc_snoc_eq _ _ _
  · exact lcs_snoc_snoc_ne _ _ _ _ h

lemma L_mono (A B : List Bool) {i i' j j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
    lcsTable A B i j ≤ lcsTable A B i' j' :=
  lcs_mono (List.take_sublist_take_left hi) (List.take_sublist_take_left hj)

lemma L_inc_left (A B : List Bool) (i j : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ A.length) :
    lcsTable A B i j ≤ lcsTable A B (i - 1) j + 1 := by
  unfold lcsTable
  rw [take_sym A i hi1 hi]
  exact lcs_snoc_left_le _ _ _

lemma L_inc_right (A B : List Bool) (i j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ B.length) :
    lcsTable A B i j ≤ lcsTable A B i (j - 1) + 1 := by
  unfold lcsTable
  rw [take_sym B j hj1 hj]
  exact lcs_snoc_right_le _ _ _

lemma L_zero_left (A B : List Bool) (j : ℕ) : lcsTable A B 0 j = 0 := by
  unfold lcsTable
  have := lcs_le_left (A.take 0) (B.take j)
  simp only [List.take_zero, List.length_nil] at this
  simp only [List.take_zero]
  omega

lemma L_zero_right (A B : List Bool) (i : ℕ) : lcsTable A B i 0 = 0 := by
  unfold lcsTable
  have := lcs_le_right (A.take i) (B.take 0)
  simp only [List.take_zero, List.length_nil] at this
  simp only [List.take_zero]
  omega

lemma dc_zero (W : ℕ → ℕ → ℕ) (j : ℕ) : diagonalCells W 0 j = [] := by
  rw [diagonalCells]

lemma dc_succ_zero (W : ℕ → ℕ → ℕ) (i : ℕ) : diagonalCells W (i + 1) 0 = [] := by
  rw [diagonalCells]

lemma dc_up (W : ℕ → ℕ → ℕ) (i j : ℕ) (h : move W (i + 1) (j + 1) = Move.up) :
    diagonalCells W (i + 1) (j + 1) = diagonalCells W i (j + 1) := by
  rw [diagonalCells.eq_3, h]

lemma dc_left (W : ℕ → ℕ → ℕ) (i j : ℕ) (h : move W (i + 1) (j + 1) = Move.left) :
    diagonalCells W (i + 1) (j + 1) = diagonalCells W (i + 1) j := by
  rw [diagonalCells.eq_3, h]

lemma dc_diag (W : ℕ → ℕ → ℕ) (i j : ℕ) (h : move W (i + 1) (j + 1) = Move.diag) :
    diagonalCells W (i + 1) (j + 1) = diagonalCells W i j ++ [(i + 1, j + 1)] := by
  rw [diagonalCells.eq_3, h]

lemma move_up {W : ℕ → ℕ → ℕ} {i j : ℕ} (h : move W i j = Move.up) : W (i - 1) j = W i j := by
  unfold move at h; split_ifs at h with h1 h2 <;> simp_all

lemma move_left {W : ℕ → ℕ → ℕ} {i j : ℕ} (h : move W i j = Move.left) :
    W (i - 1) j ≠ W i j ∧ W i (j - 1) = W i j := by
  unfold move at h; split_ifs at h with h1 h2 <;> simp_all

lemma move_diag {W : ℕ → ℕ → ℕ} {i j : ℕ} (h : move W i j = Move.diag) :
    W (i - 1) j ≠ W i j ∧ W i (j - 1) ≠ W i j := by
  unfold move at h; split_ifs at h with h1 h2 <;> simp_all

lemma diag_facts (A B : List Bool) (i j : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ A.length) (hj1 : 1 ≤ j)
    (hj : j ≤ B.length) (h : move (lcsTable A B) i j = Move.diag) :
    sym A i = sym B j ∧ lcsTable A B i j = lcsTable A B (i - 1) (j - 1) + 1 ∧
      lcsTable A B (i - 1) j + 1 = lcsTable A B i j ∧
      lcsTable A B i (j - 1) + 1 = lcsTable A B i j := by
  obtain ⟨h1, h2⟩ := move_diag h
  have hdp := dp A B i j hi1 hi hj1 hj
  have m1 := L_mono A B (i := i - 1) (i' := i) (j := j) (j' := j) (by omega) le_rfl
  have m2 := L_mono A B (i := i) (i' := i) (j := j - 1) (j' := j) le_rfl (by omega)
  have i1 := L_inc_left A B i j hi1 hi
  have i2 := L_inc_right A B i j hj1 hj
  by_cases hs : sym A i = sym B j
  · rw [if_pos hs] at hdp
    refine ⟨hs, hdp, by omega, by omega⟩
  · rw [if_neg hs] at hdp
    exfalso
    rcases max_choice (lcsTable A B (i - 1) j) (lcsTable A B i (j - 1)) with hm | hm
    · rw [hm] at hdp; exact h1 hdp.symm
    · rw [hm] at hdp; exact h2 hdp.symm

lemma tb_mem (W : ℕ → ℕ → ℕ) : ∀ i j, ∀ c ∈ diagonalCells W i j,
    1 ≤ c.1 ∧ c.1 ≤ i ∧ 1 ≤ c.2 ∧ c.2 ≤ j ∧ move W c.1 c.2 = Move.diag := by
  intro i j
  refine diagonalCells.induct W (fun i j => ∀ c ∈ diagonalCells W i j,
    1 ≤ c.1 ∧ c.1 ≤ i ∧ 1 ≤ c.2 ∧ c.2 ≤ j ∧ move W c.1 c.2 = Move.diag) ?_ ?_ ?_ ?_ ?_ i j
  · intro x c hc; rw [dc_zero] at hc; simp at hc
  · intro x c hc; rw [dc_succ_zero] at hc; simp at hc
  · intro i j hm ih c hc
    rw [dc_up W i j hm] at hc
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih c hc
    exact ⟨a1, by omega, a3, a4, a5⟩
  · intro i j hm ih c hc
    rw [dc_left W i j hm] at hc
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih c hc
    exact ⟨a1, a2, a3, by omega, a5⟩
  · intro i j hm ih c hc
    rw [dc_diag W i j hm] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨a1, a2, a3, a4, a5⟩ := ih c hc
      exact ⟨a1, by omega, a3, by omega, a5⟩
    · simp only [List.mem_singleton] at hc
      subst hc
      exact ⟨by simp, le_rfl, by simp, le_rfl, hm⟩

lemma tb_pw (W : ℕ → ℕ → ℕ) : ∀ i j,
    (diagonalCells W i j).Pairwise (fun c c' => c.1 < c'.1 ∧ c.2 < c'.2) := by
  intro i j
  refine diagonalCells.induct W (fun i j =>
    (diagonalCells W i j).Pairwise (fun c c' => c.1 < c'.1 ∧ c.2 < c'.2)) ?_ ?_ ?_ ?_ ?_ i j
  · intro x; rw [dc_zero]; exact List.Pairwise.nil
  · intro x; rw [dc_succ_zero]; exact List.Pairwise.nil
  · intro i j hm ih; rw [dc_up W i j hm]; exact ih
  · intro i j hm ih; rw [dc_left W i j hm]; exact ih
  · intro i j hm ih
    rw [dc_diag W i j hm, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    obtain ⟨-, a2, -, a4, -⟩ := tb_mem W i j a ha
    exact ⟨by simp; omega, by simp; omega⟩

lemma tb_len (A B : List Bool) : ∀ i j, i ≤ A.length → j ≤ B.length →
    (diagonalCells (lcsTable A B) i j).length = lcsTable A B i j := by
  intro i j
  refine diagonalCells.induct (lcsTable A B) (fun i j => i ≤ A.length → j ≤ B.length →
    (diagonalCells (lcsTable A B) i j).length = lcsTable A B i j) ?_ ?_ ?_ ?_ ?_ i j
  · intro x _ _; rw [dc_zero, L_zero_left]; rfl
  · intro x _ _; rw [dc_succ_zero, L_zero_right]; rfl
  · intro i j hm ih hi hj
    rw [dc_up _ i j hm, ih (by omega) hj]
    have := move_up hm
    simpa using this
  · intro i j hm ih hi hj
    rw [dc_left _ i j hm, ih hi (by omega)]
    have := (move_left hm).2
    simpa using this
  · intro i j hm ih hi hj
    rw [dc_diag _ i j hm, List.length_append, ih (by omega) (by omega)]
    have := (diag_facts A B (i + 1) (j + 1) (by omega) hi (by omega) hj hm).2.1
    simp only [Nat.add_sub_cancel] at this
    simp [this]

lemma tb_val (A B : List Bool) : ∀ i j, i ≤ A.length → j ≤ B.length →
    ∀ k (hk : k < (diagonalCells (lcsTable A B) i j).length),
      lcsTable A B (diagonalCells (lcsTable A B) i j)[k].1
        (diagonalCells (lcsTable A B) i j)[k].2 = k + 1 := by
  intro i j
  refine diagonalCells.induct (lcsTable A B) (fun i j => i ≤ A.length → j ≤ B.length →
    ∀ k (hk : k < (diagonalCells (lcsTable A B) i j).length),
      lcsTable A B (diagonalCells (lcsTable A B) i j)[k].1
        (diagonalCells (lcsTable A B) i j)[k].2 = k + 1) ?_ ?_ ?_ ?_ ?_ i j
  · intro x _ _; rw [dc_zero]; intro k hk; simp at hk
  · intro x _ _; rw [dc_succ_zero]; intro k hk; simp at hk
  · intro i j hm ih hi hj
    rw [dc_up _ i j hm]
    exact ih (by omega) hj
  · intro i j hm ih hi hj
    rw [dc_left _ i j hm]
    exact ih hi (by omega)
  · intro i j hm ih hi hj
    rw [dc_diag _ i j hm]
    intro k hk
    by_cases hkl : k < (diagonalCells (lcsTable A B) i j).length
    · rw [List.getElem_append_left hkl]
      exact ih (by omega) (by omega) k hkl
    · have hk' : k = (diagonalCells (lcsTable A B) i j).length := by
        simp at hk; omega
      rw [List.getElem_concat_length hk']
      have := (diag_facts A B (i + 1) (j + 1) (by omega) hi (by omega) hj hm).2.1
      simp only [Nat.add_sub_cancel] at this
      rw [this, ← tb_len A B i j (by omega) (by omega), hk']

lemma tb_prefix (W : ℕ → ℕ → ℕ) : ∀ i j,
    ∀ k (hk : k < (diagonalCells W i j).length),
      diagonalCells W ((diagonalCells W i j)[k].1 - 1) ((diagonalCells W i j)[k].2 - 1) =
        (diagonalCells W i j).take k := by
  intro i j
  refine diagonalCells.induct W (fun i j =>
    ∀ k (hk : k < (diagonalCells W i j).length),
      diagonalCells W ((diagonalCells W i j)[k].1 - 1) ((diagonalCells W i j)[k].2 - 1) =
        (diagonalCells W i j).take k) ?_ ?_ ?_ ?_ ?_ i j
  · intro x; rw [dc_zero]; intro k hk; simp at hk
  · intro x; rw [dc_succ_zero]; intro k hk; simp at hk
  · intro i j hm ih
    rw [dc_up _ i j hm]
    exact ih
  · intro i j hm ih
    rw [dc_left _ i j hm]
    exact ih
  · intro i j hm ih
    rw [dc_diag _ i j hm]
    intro k hk
    by_cases hkl : k < (diagonalCells W i j).length
    · rw [List.getElem_append_left hkl, List.take_append_of_le_length hkl.le]
      exact ih k hkl
    · have hk' : k = (diagonalCells W i j).length := by
        simp at hk; omega
      rw [List.getElem_concat_length hk']
      simp only [Nat.add_sub_cancel]
      rw [hk', List.take_append_of_le_length le_rfl, List.take_length]

lemma tb_row (W : ℕ → ℕ → ℕ) : ∀ i j, ∀ c, (diagonalCells W i j).getLast? = some c →
    c.1 = i → ∀ j', c.2 < j' → j' ≤ j → W (i - 1) j' ≠ W i j' := by
  intro i j
  refine diagonalCells.induct W (fun i j => ∀ c, (diagonalCells W i j).getLast? = some c →
    c.1 = i → ∀ j', c.2 < j' → j' ≤ j → W (i - 1) j' ≠ W i j') ?_ ?_ ?_ ?_ ?_ i j
  · intro x c hc; rw [dc_zero] at hc; simp at hc
  · intro x c hc; rw [dc_succ_zero] at hc; simp at hc
  · intro i j hm ih c hc h1
    rw [dc_up _ i j hm] at hc
    have := (tb_mem W i (j + 1) c (List.mem_of_getLast? hc)).2.1
    omega
  · intro i j hm ih c hc h1 j' hj1 hj2
    rw [dc_left _ i j hm] at hc
    rcases Nat.lt_or_ge j' (j + 1) with hlt | hge
    · exact ih c hc h1 j' hj1 (by omega)
    · have : j' = j + 1 := by omega
      subst this
      exact (move_left hm).1
  · intro i j hm ih c hc h1 j' hj1 hj2
    rw [dc_diag _ i j hm] at hc
    simp at hc
    subst hc
    simp at hj1
    omega

lemma mmp_of (A B : List Bool) (i' j' i j k : ℕ) (hi : i ≤ A.length) (hj : j ≤ B.length)
    (h1 : i' < i) (h2 : j' < j) (hv' : lcsTable A B i' j' = k - 1) (hk1 : 1 ≤ k)
    (hv1 : lcsTable A B (i - 1) j = k - 1) (hv2 : lcsTable A B i (j - 1) = k - 1)
    (hs : sym A i = sym B j) :
    IsMinimalMatchPair ((A.take i).drop i', (B.take j).drop j') := by
  have len1 : ((A.take i).drop i').length = i - i' := by simp; omega
  have len2 : ((B.take j).drop j').length = j - j' := by simp; omega
  have get1 : ∀ a (ha : a < ((A.take i).drop i').length),
      ((A.take i).drop i')[a] = sym A (i' + a + 1) := by
    intro a ha
    simp only [List.getElem_drop, List.getElem_take]
    unfold sym
    rw [show i' + a + 1 - 1 = i' + a by omega, List.getD_eq_getElem _ _ (by omega)]
  have get2 : ∀ b (hb : b < ((B.take j).drop j').length),
      ((B.take j).drop j')[b] = sym B (j' + b + 1) := by
    intro b hb
    simp only [List.getElem_drop, List.getElem_take]
    unfold sym
    rw [show j' + b + 1 - 1 = j' + b by omega, List.getD_eq_getElem _ _ (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply List.ne_nil_of_length_pos; simp only; omega
  · apply List.ne_nil_of_length_pos; simp only; omega
  · simp only
    rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.some.injEq, get1, get2]
    convert hs using 2 <;> omega
  · simp only
    intro a b ha hb hnot heq
    rw [get1, get2] at heq
    have hdp := dp A B (i' + a + 1) (j' + b + 1) (by omega) (by omega) (by omega) (by omega)
    rw [if_pos heq] at hdp
    have hm := L_mono A B (i := i') (i' := i' + a + 1 - 1) (j := j') (j' := j' + b + 1 - 1)
      (by omega) (by omega)
    rcases Nat.lt_or_ge (a + 1) (i - i') with ha' | ha'
    · have := L_mono A B (i := i' + a + 1) (i' := i - 1) (j := j' + b + 1) (j' := j)
        (by omega) (by omega)
      omega
    · have hb' : b + 1 < j - j' := by
        by_contra hc
        exact hnot ⟨by omega, by omega⟩
      have := L_mono A B (i := i' + a + 1) (i' := i) (j := j' + b + 1) (j' := j - 1)
        (by omega) (by omega)
      omega


theorem canon_facts (n : ℕ) (A B : List Bool) (hA : A.length = n) (hB : B.length = n) :
    diagCell A B 0 = (0, 0) ∧
    (∀ k ≤ (diagCells A B).length,
      lcsTable A B (diagCell A B k).1 (diagCell A B k).2 = k) ∧
    (∀ k, 1 ≤ k → k ≤ (diagCells A B).length →
      1 ≤ (diagCell A B k).1 ∧ (diagCell A B k).1 ≤ n ∧ 1 ≤ (diagCell A B k).2 ∧
        (diagCell A B k).2 ≤ n) ∧
    (∀ k, 1 ≤ k → k ≤ (diagCells A B).length →
      (diagCell A B (k - 1)).1 < (diagCell A B k).1 ∧
        (diagCell A B (k - 1)).2 < (diagCell A B k).2) ∧
    (∀ k, 1 ≤ k → k ≤ (diagCells A B).length →
      sym A (diagCell A B k).1 = sym B (diagCell A B k).2) ∧
    (∀ k, 1 ≤ k → k ≤ (diagCells A B).length → IsMinimalMatchPair (canonicalPair A B k)) ∧
    (∀ k, 1 ≤ k → k ≤ (diagCells A B).length →
      lcsTable A B (diagCell A B k).1 ((diagCell A B k).2 - 1) = k - 1 ∧
      lcsTable A B ((diagCell A B k).1 - 1) (diagCell A B k).2 = k - 1) ∧
    (∀ k, 2 ≤ k → k ≤ (diagCells A B).length →
      ∀ (c : Bool) (l : ℤ), l < 0 → canonicalPair A B k = matchPair c l →
        ∀ j : ℕ, (diagCell A B (k - 1)).2 < j → j < (diagCell A B k).2 →
          lcsTable A B ((diagCell A B (k - 1)).1 - 1) j <
            lcsTable A B (diagCell A B (k - 1)).1 j) := by
  have hD : diagCells A B = diagonalCells (lcsTable A B) n n := by
    simp only [diagCells, hA, hB]
  have hlen : (diagCells A B).length = lcsTable A B n n := by
    rw [hD]; exact tb_len A B n n (by omega) (by omega)
  have hmem : ∀ c ∈ diagCells A B, 1 ≤ c.1 ∧ c.1 ≤ n ∧ 1 ≤ c.2 ∧ c.2 ≤ n ∧
      move (lcsTable A B) c.1 c.2 = Move.diag := by
    rw [hD]; exact tb_mem _ n n
  have hpw : (diagCells A B).Pairwise (fun c c' => c.1 < c'.1 ∧ c.2 < c'.2) := by
    rw [hD]; exact tb_pw _ n n
  have hval : ∀ k (hk : k < (diagCells A B).length),
      lcsTable A B (diagCells A B)[k].1 (diagCells A B)[k].2 = k + 1 := by
    rw [hD]; exact tb_val A B n n (by omega) (by omega)
  have hpre : ∀ k (hk : k < (diagCells A B).length),
      diagonalCells (lcsTable A B) ((diagCells A B)[k].1 - 1) ((diagCells A B)[k].2 - 1) =
        (diagCells A B).take k := by
    rw [hD]; exact tb_prefix _ n n
  have hdc0 : diagCell A B 0 = (0, 0) := by simp [diagCell]
  have hdc : ∀ k (h1 : 1 ≤ k) (h2 : k ≤ (diagCells A B).length),
      diagCell A B k = (diagCells A B)[k - 1]'(by omega) := by
    intro k h1 h2
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    unfold diagCell
    rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by omega)]
    simp
  -- cell facts
  have hcell : ∀ k, 1 ≤ k → k ≤ (diagCells A B).length →
      1 ≤ (diagCell A B k).1 ∧ (diagCell A B k).1 ≤ n ∧ 1 ≤ (diagCell A B k).2 ∧
        (diagCell A B k).2 ≤ n ∧ move (lcsTable A B) (diagCell A B k).1 (diagCell A B k).2 =
          Move.diag := by
    intro k h1 h2
    rw [hdc k h1 h2]
    exact hmem _ (List.getElem_mem _)
  have hval' : ∀ k ≤ (diagCells A B).length,
      lcsTable A B (diagCell A B k).1 (diagCell A B k).2 = k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; rw [hdc0]; exact L_zero_left A B 0
    · rw [hdc k hpos hk, hval (k - 1) (by omega)]; omega
  have hdiag : ∀ k, 1 ≤ k → k ≤ (diagCells A B).length →
      sym A (diagCell A B k).1 = sym B (diagCell A B k).2 ∧
      lcsTable A B ((diagCell A B k).1 - 1) (diagCell A B k).2 + 1 =
        lcsTable A B (diagCell A B k).1 (diagCell A B k).2 ∧
      lcsTable A B (diagCell A B k).1 ((diagCell A B k).2 - 1) + 1 =
        lcsTable A B (diagCell A B k).1 (diagCell A B k).2 := by
    intro k h1 h2
    obtain ⟨a1, a2, a3, a4, a5⟩ := hcell k h1 h2
    obtain ⟨b1, -, b3, b4⟩ := diag_facts A B _ _ a1 (by omega) a3 (by omega) a5
    exact ⟨b1, b3, b4⟩
  have hlt : ∀ k, 1 ≤ k → k ≤ (diagCells A B).length →
      (diagCell A B (k - 1)).1 < (diagCell A B k).1 ∧
        (diagCell A B (k - 1)).2 < (diagCell A B k).2 := by
    intro k h1 h2
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have : k = 1 := by omega
      subst this
      rw [hdc0]
      obtain ⟨a1, -, a3, -⟩ := hcell 1 le_rfl h2
      exact ⟨a1, a3⟩
    · rw [hdc k h1 h2, hdc (k - 1) (by omega) (by omega)]
      exact List.pairwise_iff_getElem.mp hpw (k - 1 - 1) (k - 1) (by omega) (by omega) (by omega)
  refine ⟨hdc0, hval', fun k h1 h2 => by
    obtain ⟨a1, a2, a3, a4, -⟩ := hcell k h1 h2
    exact ⟨a1, a2, a3, a4⟩, hlt, fun k h1 h2 => (hdiag k h1 h2).1, ?_, ?_, ?_⟩
  · -- minimal match pairs
    intro k h1 h2
    obtain ⟨a1, a2, a3, a4, -⟩ := hcell k h1 h2
    obtain ⟨b1, b2, b3⟩ := hdiag k h1 h2
    obtain ⟨c1, c2⟩ := hlt k h1 h2
    have v := hval' k h2
    have v' := hval' (k - 1) (by omega)
    unfold canonicalPair
    exact mmp_of A B _ _ _ _ k (by omega) (by omega) c1 c2 v' h1 (by omega) (by omega) b1
  · intro k h1 h2
    obtain ⟨b1, b2, b3⟩ := hdiag k h1 h2
    have v := hval' k h2
    omega
  · intro k hk2 hkm c l hl heq j hj1 hj2
    obtain ⟨a1, a2, a3, a4, -⟩ := hcell k (by omega) hkm
    have e1 : (diagCell A B k).1 = (diagCell A B (k - 1)).1 + 1 := by
      have := congrArg (fun p => p.1.length) heq
      simp only [canonicalPair, matchPair, if_neg (not_le.mpr hl)] at this
      simp at this
      obtain ⟨c1, -⟩ := hlt k (by omega) hkm
      omega
    have hk1 := hdc k (by omega) hkm
    have hk0 := hdc (k - 1) (by omega) (by omega)
    have hp := hpre (k - 1) (by omega)
    have hlast : (diagonalCells (lcsTable A B) ((diagCells A B)[k - 1].1 - 1)
        ((diagCells A B)[k - 1].2 - 1)).getLast? = some (diagCell A B (k - 1)) := by
      rw [hp, List.getLast?_take, if_neg (by omega), hk0,
        List.getElem?_eq_getElem (by omega)]
      simp
    have hrow := tb_row (lcsTable A B) _ _ _ hlast (by rw [← hk1]; omega) j hj1
      (by rw [← hk1]; omega)
    rw [← hk1, e1, Nat.add_sub_cancel] at hrow
    have := L_mono A B (i := (diagCell A B (k - 1)).1 - 1) (i' := (diagCell A B (k - 1)).1)
      (j := j) (j' := j) (by omega) le_rfl
    omega


lemma lcs_cons_cons {α : Type*} (U V : List α) (c : α) :
    lcs (c :: U) (c :: V) = 1 + lcs U V := by
  apply le_antisymm
  · obtain ⟨z, h1, h2, hz⟩ := lcs_spec (c :: U) (c :: V)
    have t1 := h1.tail
    have t2 := h2.tail
    simp only [List.tail_cons] at t1 t2
    have := le_lcs t1 t2
    rw [List.length_tail] at this
    omega
  · obtain ⟨z, h1, h2, hz⟩ := lcs_spec U V
    have := le_lcs (h1.cons₂ c) (h2.cons₂ c)
    simp only [List.length_cons] at this
    omega

lemma lcs_replicate (h : ℕ) (X Y : List Bool) :
    lcs (List.replicate h false ++ X) (List.replicate h false ++ Y) = h + lcs X Y := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append, lcs_cons_cons, ih]
    ring

lemma pad_shift (h n : ℕ) (A B : List Bool) (i j : ℕ) :
    lcsTable (List.replicate h false ++ A) (List.replicate h false ++ B) (h + i) (h + j) =
      h + lcsTable A B i j := by
  unfold lcsTable
  have e1 : (List.replicate h false ++ A).take (h + i) = List.replicate h false ++ A.take i := by
    have := List.take_length_add_append (l₁ := List.replicate h false) (l₂ := A) i
    simpa using this
  have e2 : (List.replicate h false ++ B).take (h + j) = List.replicate h false ++ B.take j := by
    have := List.take_length_add_append (l₁ := List.replicate h false) (l₂ := B) j
    simpa using this
  rw [e1, e2, lcs_replicate]

lemma pad_small (h n : ℕ) (A B : List Bool) (hA : A.length = n) (hB : B.length = n)
    (r s : ℕ) (hr : r ≤ h + n) (hs : s ≤ h + n) (hmin : min r s ≤ h) :
    lcsTable (List.replicate h false ++ A) (List.replicate h false ++ B) r s = min r s := by
  unfold lcsTable
  apply le_antisymm
  · apply le_min
    · have := lcs_le_left ((List.replicate h false ++ A).take r)
        ((List.replicate h false ++ B).take s)
      simp only [List.length_take, List.length_append, List.length_replicate] at this
      omega
    · have := lcs_le_right ((List.replicate h false ++ A).take r)
        ((List.replicate h false ++ B).take s)
      simp only [List.length_take, List.length_append, List.length_replicate] at this
      omega
  · have sub : ∀ (t : ℕ) (C : List Bool), min r s ≤ t → min r s ≤ h →
        (List.replicate (min r s) false).Sublist ((List.replicate h false ++ C).take t) := by
      intro t C ht hh
      rw [List.take_append, List.take_replicate]
      refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
      rw [List.replicate_sublist_replicate]
      omega
    have := le_lcs (sub r A (min_le_left _ _) hmin) (sub s B (min_le_right _ _) hmin)
    simpa using this

end CS23Aux

namespace CS31Aux

section Aut

variable {h : ℕ}

lemma border_tele (d : Fin h → Bool) (f : ℕ → ℤ)
    (hd : ∀ t : Fin h, (if d t = true then (1 : ℤ) else 0) = f ((t : ℕ) + 1) - f t) :
    ∀ r ≤ h, border d r = f r - f h := by
  intro r hr
  unfold border
  have e1 : ∀ t : Fin h, (if r ≤ (t : ℕ) ∧ d t = true then (1 : ℤ) else 0) =
      if r ≤ (t : ℕ) then f ((t : ℕ) + 1) - f t else 0 := by
    intro t
    have := hd t
    by_cases h1 : r ≤ (t : ℕ) <;> by_cases h2 : d t = true <;> simp_all
  rw [Finset.sum_congr rfl (fun t _ => e1 t)]
  rw [Fin.sum_univ_eq_sum_range (fun t => if r ≤ t then f (t + 1) - f t else 0) h]
  have key : ∀ N, r ≤ N →
      ∑ t ∈ Finset.range N, (if r ≤ t then f (t + 1) - f t else 0) = f N - f r := by
    intro N hN
    induction N with
    | zero =>
      have : r = 0 := by omega
      subst this; simp
    | succ N ih =>
      rcases Nat.lt_or_ge N r with hlt | hge
      · have : r = N + 1 := by omega
        subst this
        rw [Finset.sum_eq_zero]
        · simp
        · intro t ht
          simp at ht
          rw [if_neg (by omega)]
      · rw [Finset.sum_range_succ, ih hge, if_pos hge]
        ring
  rw [key h hr]
  ring

lemma border_h (d : Fin h → Bool) : border d h = 0 := by
  unfold border
  rw [Finset.sum_eq_zero]
  · simp
  · intro t _
    rw [if_neg]
    intro hc
    have := t.isLt
    omega

lemma border_diff (d : Fin h → Bool) (r : ℕ) (hr : r < h) :
    border d (r + 1) - border d r = if d ⟨r, hr⟩ = true then 1 else 0 := by
  unfold border
  have e1 : ∀ t : Fin h, (if r ≤ (t : ℕ) ∧ d t = true then (1 : ℤ) else 0) =
      (if r + 1 ≤ (t : ℕ) ∧ d t = true then 1 else 0) +
        (if t = ⟨r, hr⟩ then (if d t = true then 1 else 0) else 0) := by
    intro t
    by_cases h1 : (t : ℕ) = r
    · have : t = ⟨r, hr⟩ := Fin.ext h1
      subst this
      simp
    · have : t ≠ ⟨r, hr⟩ := fun e => h1 (by rw [e])
      rw [if_neg this, add_zero]
      by_cases h2 : d t = true
      · simp only [h2, and_true]
        by_cases h3 : r ≤ (t : ℕ)
        · rw [if_pos h3, if_pos (by omega)]
        · rw [if_neg h3, if_neg (by omega)]
      · simp [h2]
  rw [Finset.sum_congr rfl (fun t _ => e1 t), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma border_bool (d : Fin h → Bool) (r : ℕ) (hr : r < h) :
    0 ≤ border d (r + 1) - border d r ∧ border d (r + 1) - border d r ≤ 1 := by
  rw [border_diff d r hr]
  split_ifs <;> omega

variable (q : State h) (a b : ℕ → Bool)

lemma ft1 (r s : ℕ) (hr : r = h) (hs : s ≤ h) : fillTable q a b r s = border q.dy s := by
  rw [fillTable.eq_1, if_pos ⟨hr, hs⟩]

lemma ft2 (r s : ℕ) (hs : s = h) (hr : r < h) : fillTable q a b r s = border q.dx r := by
  rw [fillTable.eq_1, if_neg (by omega), if_pos ⟨hs, by omega⟩]

lemma ft4 (r s : ℕ) (hr : r = 0) (hs : h < s) : fillTable q a b r s = border q.dx 0 := by
  rw [fillTable.eq_1, if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_pos hr]

lemma ft5 (r s : ℕ) (hs : s = 0) (hr : h < r) : fillTable q a b r s = border q.dy 0 := by
  rw [fillTable.eq_1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    dif_neg (by omega), dif_pos hs]

lemma ft6 (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hreg : h < r ∨ h < s) :
    fillTable q a b r s = if a r = b s then fillTable q a b (r - 1) (s - 1) + 1
      else max (fillTable q a b (r - 1) s) (fillTable q a b r (s - 1)) := by
  rw [fillTable.eq_1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    dif_neg (by omega), dif_neg (by omega)]

/-- Increments of the automaton table lie in `{0,1}`. -/
lemma aut_inc (hh : 1 ≤ h) : ∀ n r s, r + s = n →
    (1 ≤ r → (h ≤ s ∨ h + 1 ≤ r) →
      0 ≤ fillTable q a b r s - fillTable q a b (r - 1) s ∧
        fillTable q a b r s - fillTable q a b (r - 1) s ≤ 1) ∧
    (1 ≤ s → (h ≤ r ∨ h + 1 ≤ s) →
      0 ≤ fillTable q a b r s - fillTable q a b r (s - 1) ∧
        fillTable q a b r s - fillTable q a b r (s - 1) ≤ 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r s hn
  by_cases c1 : r = h ∧ s ≤ h
  · obtain ⟨hr, hs⟩ := c1
    refine ⟨?_, ?_⟩
    · intro hr1 hc
      have hsh : s = h := by omega
      rw [hr, hsh, ft1 q a b h h rfl le_rfl, ft2 q a b (h - 1) h rfl (by omega), border_h]
      have := border_bool q.dx (h - 1) (by omega)
      rw [show h - 1 + 1 = h by omega, border_h] at this
      constructor <;> linarith [this.1, this.2]
    · intro hs1 _
      rw [ft1 q a b r s hr hs, ft1 q a b r (s - 1) hr (by omega)]
      have := border_bool q.dy (s - 1) (by omega)
      rw [show s - 1 + 1 = s by omega] at this
      exact this
  by_cases c2 : s = h ∧ r < h
  · obtain ⟨hs, hr⟩ := c2
    refine ⟨?_, ?_⟩
    · intro hr1 _
      rw [ft2 q a b r s hs hr, ft2 q a b (r - 1) s hs (by omega)]
      have := border_bool q.dx (r - 1) (by omega)
      rw [show r - 1 + 1 = r by omega] at this
      exact this
    · intro _ hc; omega
  by_cases c3 : r < h ∧ s < h
  · exact ⟨fun _ hc => by omega, fun _ hc => by omega⟩
  by_cases c4 : r = 0
  · have hs : h < s := by omega
    refine ⟨fun hc => absurd hc (by omega), ?_⟩
    intro hs1 _
    rw [ft4 q a b r s c4 hs]
    rcases Nat.lt_or_ge h (s - 1) with h1 | h1
    · rw [ft4 q a b r (s - 1) c4 h1]; simp
    · rw [ft2 q a b r (s - 1) (by omega) (by omega), c4]; simp
  by_cases c5 : s = 0
  · have hr : h < r := by omega
    refine ⟨?_, fun hc => absurd hc (by omega)⟩
    intro hr1 _
    rw [ft5 q a b r s c5 hr]
    rcases Nat.lt_or_ge h (r - 1) with h1 | h1
    · rw [ft5 q a b (r - 1) s c5 h1]; simp
    · rw [ft1 q a b (r - 1) s (by omega) (by omega), c5]; simp
  -- recursion case
  have hreg : h < r ∨ h < s := by omega
  have hr1 : 1 ≤ r := by omega
  have hs1 : 1 ≤ s := by omega
  have ih1 := (ih (r - 1 + s) (by omega) (r - 1) s rfl).2 hs1 (by omega)
  have ih2 := (ih (r + (s - 1)) (by omega) r (s - 1) rfl).1 hr1 (by omega)
  rw [ft6 q a b r s hr1 hs1 hreg]
  split_ifs with hm
  · refine ⟨fun _ _ => ⟨by linarith [ih1.2], by linarith [ih1.1]⟩,
      fun _ _ => ⟨by linarith [ih2.2], by linarith [ih2.1]⟩⟩
  · rcases le_total (fillTable q a b (r - 1) s) (fillTable q a b r (s - 1)) with hle | hle
    · rw [max_eq_right hle]
      refine ⟨fun _ _ => ⟨by linarith, by linarith [ih1.1, ih2.2]⟩,
        fun _ _ => ⟨by linarith, by linarith⟩⟩
    · rw [max_eq_left hle]
      refine ⟨fun _ _ => ⟨by linarith, by linarith⟩,
        fun _ _ => ⟨by linarith, by linarith [ih1.2, ih2.1]⟩⟩

lemma aut_V (hh : 1 ≤ h) (r s : ℕ) (hr : 1 ≤ r) (hc : h ≤ s ∨ h + 1 ≤ r) :
    0 ≤ fillTable q a b r s - fillTable q a b (r - 1) s ∧
      fillTable q a b r s - fillTable q a b (r - 1) s ≤ 1 :=
  (aut_inc q a b hh (r + s) r s rfl).1 hr hc

lemma aut_H (hh : 1 ≤ h) (r s : ℕ) (hs : 1 ≤ s) (hc : h ≤ r ∨ h + 1 ≤ s) :
    0 ≤ fillTable q a b r s - fillTable q a b r (s - 1) ∧
      fillTable q a b r s - fillTable q a b r (s - 1) ≤ 1 :=
  (aut_inc q a b hh (r + s) r s rfl).2 hs hc

lemma aut_col_mono (hh : 1 ≤ h) (s r : ℕ) (hc : h ≤ s ∨ h ≤ r) :
    ∀ r', r ≤ r' → fillTable q a b r s ≤ fillTable q a b r' s := by
  intro r' hr'
  induction r' with
  | zero =>
    have : r = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hr' with e | lt
    · rw [e]
    · have := aut_V q a b hh (k + 1) s (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at this
      linarith [ih (by omega)]

lemma aut_row_mono (hh : 1 ≤ h) (r s : ℕ) (hc : h ≤ r ∨ h ≤ s) :
    ∀ s', s ≤ s' → fillTable q a b r s ≤ fillTable q a b r s' := by
  intro s' hs'
  induction s' with
  | zero =>
    have : s = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hs' with e | lt
    · rw [e]
    · have := aut_H q a b hh r (k + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at this
      linarith [ih (by omega)]

/-- Comparison of the automaton table with a monotone table. -/
lemma aut_cmp (T : ℕ → ℕ → ℤ) (ρ σ : ℕ → ℕ) (c0 : ℤ) (α β : ℕ)
    (hTm : ∀ i i' j j', i ≤ i' → j ≤ j' → T i j ≤ T i' j')
    (hmatch : ∀ r s, 1 ≤ r → r ≤ α → 1 ≤ s → s ≤ β → a r = b s →
      T (ρ r) (σ s) = T (ρ r - 1) (σ s - 1) + 1)
    (hρm : ∀ r r', r ≤ r' → r' ≤ α → ρ r ≤ ρ r')
    (hρs : ∀ r, 1 ≤ r → r ≤ α → ρ (r - 1) + 1 ≤ ρ r)
    (hσm : ∀ s s', s ≤ s' → s' ≤ β → σ s ≤ σ s')
    (hσs : ∀ s, 1 ≤ s → s ≤ β → σ (s - 1) + 1 ≤ σ s)
    (hαh : h ≤ α) (hβh : h ≤ β)
    (hdx : ∀ r ≤ h, border q.dx r ≤ T (ρ r) (σ h) - c0)
    (hdy : ∀ s ≤ h, border q.dy s ≤ T (ρ h) (σ s) - c0) :
    ∀ n r s, r + s = n → r ≤ α → s ≤ β → (h ≤ r ∨ h ≤ s) →
      fillTable q a b r s ≤ T (ρ r) (σ s) - c0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r s hn hrα hsβ hreg0
  by_cases c1 : r = h ∧ s ≤ h
  · rw [ft1 q a b r s c1.1 c1.2, c1.1]; exact hdy s c1.2
  by_cases c2 : s = h ∧ r < h
  · rw [ft2 q a b r s c2.1 c2.2, c2.1]; exact hdx r c2.2.le
  by_cases c3 : r < h ∧ s < h
  · omega
  by_cases c4 : r = 0
  · have hs : h < s := by omega
    rw [ft4 q a b r s c4 hs, c4]
    have := hdx 0 (Nat.zero_le _)
    have := hTm (ρ 0) (ρ 0) (σ h) (σ s) le_rfl (hσm h s hs.le hsβ)
    linarith
  by_cases c5 : s = 0
  · have hr : h < r := by omega
    rw [ft5 q a b r s c5 hr, c5]
    have := hdy 0 (Nat.zero_le _)
    have := hTm (ρ h) (ρ r) (σ 0) (σ 0) (hρm h r hr.le hrα) le_rfl
    linarith
  have hreg : h < r ∨ h < s := by omega
  have hr1 : 1 ≤ r := by omega
  have hs1 : 1 ≤ s := by omega
  rw [ft6 q a b r s hr1 hs1 hreg]
  split_ifs with hm
  · have i1 := ih (r - 1 + (s - 1)) (by omega) (r - 1) (s - 1) rfl (by omega) (by omega)
      (by omega)
    have e := hmatch r s hr1 hrα hs1 hsβ hm
    have m1 := hTm (ρ (r - 1)) (ρ r - 1) (σ (s - 1)) (σ s - 1)
      (by have := hρs r hr1 hrα; omega) (by have := hσs s hs1 hsβ; omega)
    linarith
  · have i1 := ih (r - 1 + s) (by omega) (r - 1) s rfl (by omega) hsβ (by omega)
    have i2 := ih (r + (s - 1)) (by omega) r (s - 1) rfl hrα (by omega) (by omega)
    have m1 := hTm (ρ (r - 1)) (ρ r) (σ s) (σ s) (hρm (r - 1) r (by omega) hrα) le_rfl
    have m2 := hTm (ρ r) (ρ r) (σ (s - 1)) (σ s) le_rfl (hσm (s - 1) s (by omega) hsβ)
    apply max_le <;> linarith

end Aut

section TB

variable {h : ℕ} (W : ℕ → ℕ → ℤ)

lemma ta_hh (hh : 1 ≤ h) : tracebackAccepts h W h h = true := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [tracebackAccepts.eq_3, if_pos ⟨rfl, rfl⟩]

lemma ta_up (hh : 1 ≤ h) (i j : ℕ) (hi : h ≤ i) (hj : h ≤ j) (hne : ¬(i = h ∧ j = h))
    (h1 : W (i - 1) j = W i j) :
    tracebackAccepts h W i j = tracebackAccepts h W (i - 1) j := by
  obtain ⟨i', rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [tracebackAccepts.eq_3, if_neg hne, if_neg (by omega)]
  have : move W (i' + 1) (j' + 1) = Move.up := by unfold move; rw [if_pos h1]
  simp only [this, Nat.add_sub_cancel]

lemma ta_left (hh : 1 ≤ h) (i j : ℕ) (hi : h ≤ i) (hj : h ≤ j) (hne : ¬(i = h ∧ j = h))
    (h1 : W (i - 1) j ≠ W i j) (h2 : W i (j - 1) = W i j) :
    tracebackAccepts h W i j = tracebackAccepts h W i (j - 1) := by
  obtain ⟨i', rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [tracebackAccepts.eq_3, if_neg hne, if_neg (by omega)]
  have : move W (i' + 1) (j' + 1) = Move.left := by unfold move; rw [if_neg h1, if_pos h2]
  simp only [this, Nat.add_sub_cancel]

lemma ta_diag (hh : 1 ≤ h) (i j : ℕ) (hi : h ≤ i) (hj : h ≤ j) (hne : ¬(i = h ∧ j = h))
    (h1 : W (i - 1) j ≠ W i j) (h2 : W i (j - 1) ≠ W i j) :
    tracebackAccepts h W i j = tracebackAccepts h W (i - 1) (j - 1) := by
  obtain ⟨i', rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [tracebackAccepts.eq_3, if_neg hne, if_neg (by omega)]
  have : move W (i' + 1) (j' + 1) = Move.diag := by unfold move; rw [if_neg h1, if_neg h2]
  simp only [this, Nat.add_sub_cancel]

lemma ta_col (hh : 1 ≤ h) : ∀ R, h ≤ R → (∀ r, h < r → r ≤ R → W (r - 1) h = W r h) →
    tracebackAccepts h W R h = true := by
  intro R
  induction R with
  | zero => intro hR _; omega
  | succ k ih =>
    intro hR hc
    rcases Nat.eq_or_lt_of_le hR with e | lt
    · rw [← e]; exact ta_hh W hh
    · rw [ta_up W hh (k + 1) h hR le_rfl (by omega) (hc (k + 1) lt le_rfl)]
      simp only [Nat.add_sub_cancel]
      exact ih (by omega) (fun r h1 h2 => hc r h1 (by omega))

lemma ta_row (hh : 1 ≤ h) : ∀ S, h ≤ S →
    (∀ s, h < s → s ≤ S → W (h - 1) s ≠ W h s ∧ W h (s - 1) = W h s) →
    tracebackAccepts h W h S = true := by
  intro S
  induction S with
  | zero => intro hS _; omega
  | succ k ih =>
    intro hS hc
    rcases Nat.eq_or_lt_of_le hS with e | lt
    · rw [← e]; exact ta_hh W hh
    · obtain ⟨c1, c2⟩ := hc (k + 1) lt le_rfl
      rw [ta_left W hh h (k + 1) le_rfl hS (by omega) c1 c2]
      simp only [Nat.add_sub_cancel]
      exact ih (by omega) (fun s h1 h2 => hc s h1 (by omega))

end TB

end CS31Aux
namespace CS31Aux

open CS23Aux

section Step

variable {h : ℕ}

/-- Invariant: `x, y` are the real last symbols and the border values of `q` are lower bounds
of the real relative values of the table of `(AS, BS)` at the corner `(I, J)`. -/
def Inv (h : ℕ) (q : State h) (AS BS : List Bool) (I J : ℕ) : Prop :=
  (∀ t : Fin h, q.x t = sym AS (I - h + t + 1)) ∧ (∀ t : Fin h, q.y t = sym BS (J - h + t + 1)) ∧
  (∀ r ≤ h, border q.dx r ≤ (lcsTable AS BS (I - h + r) J : ℤ) - lcsTable AS BS I J) ∧
  (∀ s ≤ h, border q.dy s ≤ (lcsTable AS BS I (J - h + s) : ℤ) - lcsTable AS BS I J)

lemma sym_ofFn (f : Fin h → Bool) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ h) :
    sym (List.ofFn f) r = f ⟨r - 1, by omega⟩ := by
  unfold sym; rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp

lemma sym_app_left (X Y : List Bool) (r : ℕ) (h2 : r ≤ X.length) (h1 : 1 ≤ r) :
    sym (X ++ Y) r = sym X r := by
  unfold sym; rw [List.getD_append _ _ _ _ (by omega)]

lemma sym_app_right (X Y : List Bool) (r : ℕ) (h1 : X.length < r) :
    sym (X ++ Y) r = sym Y (r - X.length) := by
  unfold sym; rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega

lemma sym_get (X : List Bool) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ X.length) :
    sym X r = X[r - 1]'(by omega) := by
  unfold sym; rw [List.getD_eq_getElem]

lemma delta_eq (q : State h) (u' w' : List Bool)
    (hTA : tracebackAccepts h (fillTable q (sym (List.ofFn q.x ++ u')) (sym (List.ofFn q.y ++ w')))
      (List.ofFn q.x ++ u').length (List.ofFn q.y ++ w').length = true) :
    delta q (u', w') = some
      { x := fun t => sym (List.ofFn q.x ++ u') ((List.ofFn q.x ++ u').length - h + t + 1)
        y := fun t => sym (List.ofFn q.y ++ w') ((List.ofFn q.y ++ w').length - h + t + 1)
        dx := fun t => decide (fillTable q (sym (List.ofFn q.x ++ u')) (sym (List.ofFn q.y ++ w'))
            ((List.ofFn q.x ++ u').length - h + t + 1) (List.ofFn q.y ++ w').length -
          fillTable q (sym (List.ofFn q.x ++ u')) (sym (List.ofFn q.y ++ w'))
            ((List.ofFn q.x ++ u').length - h + t) (List.ofFn q.y ++ w').length = 1)
        dy := fun t => decide (fillTable q (sym (List.ofFn q.x ++ u')) (sym (List.ofFn q.y ++ w'))
            (List.ofFn q.x ++ u').length ((List.ofFn q.y ++ w').length - h + t + 1) -
          fillTable q (sym (List.ofFn q.x ++ u')) (sym (List.ofFn q.y ++ w'))
            (List.ofFn q.x ++ u').length ((List.ofFn q.y ++ w').length - h + t) = 1) } := by
  unfold delta
  simp only [hTA, if_true]

theorem step (hh : 2 ≤ h) (q : State h) (AS BS : List Bool) (I J I' J' : ℕ) (u' w' : List Bool)
    (hinv : Inv h q AS BS I J)
    (hI : h ≤ I) (hJ : h ≤ J) (hII : I < I') (hJJ : J < J')
    (hIA : I' ≤ AS.length) (hJB : J' ≤ BS.length)
    (hu1 : 1 ≤ u'.length) (hw1 : 1 ≤ w'.length)
    (hule : u'.length ≤ I' - I) (hwle : w'.length ≤ J' - J)
    (husfx : ∀ i (hi : i < u'.length), u'[i] = sym AS (I' - u'.length + i + 1))
    (hwsfx : ∀ j (hj : j < w'.length), w'[j] = sym BS (J' - w'.length + j + 1))
    (hubig : u'.length = I' - I ∨ h ≤ u'.length) (hwbig : w'.length = J' - J ∨ h ≤ w'.length)
    (hsym : sym AS I' = sym BS J')
    (hr1 : lcsTable AS BS (I' - 1) J' = lcsTable AS BS I J)
    (hr2 : lcsTable AS BS I' (J' - 1) = lcsTable AS BS I J)
    (hr3 : lcsTable AS BS I' J' = lcsTable AS BS I J + 1)
    (hcase : (w'.length = 1 ∧ J' = J + 1) ∨ (u'.length = 1 ∧ I' = I + 1 ∧
      ∀ j, J < j → j < J' → lcsTable AS BS (I - 1) j < lcsTable AS BS I j)) :
    ∃ q', delta q (u', w') = some q' ∧ Inv h q' AS BS I' J' := by
  obtain ⟨hx, hy, hdx, hdy⟩ := hinv
  obtain ⟨a, ha⟩ : ∃ a : List Bool, List.ofFn q.x ++ u' = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : List Bool, List.ofFn q.y ++ w' = b := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, a.length = α := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, b.length = β := ⟨_, rfl⟩
  have hα' : α = h + u'.length := by rw [← hα, ← ha]; simp
  have hβ' : β = h + w'.length := by rw [← hβ, ← hb]; simp
  obtain ⟨W, hW⟩ : ∃ W, fillTable q (sym a) (sym b) = W := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℕ, ∀ r, ρ r = if r ≤ h then I - h + r else I' - α + r :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℕ, ∀ s, σ s = if s ≤ h then J - h + s else J' - β + s :=
    ⟨_, fun _ => rfl⟩
  -- symbols
  have symA : ∀ r, 1 ≤ r → r ≤ α → sym a r = sym AS (ρ r) := by
    intro r h1 h2
    rw [← ha, hρ]
    by_cases hr : r ≤ h
    · rw [sym_app_left _ _ r (by simp; omega) h1, sym_ofFn q.x r h1 hr, hx, if_pos hr]
      congr 1; simp; omega
    · rw [sym_app_right _ _ r (by simp; omega), List.length_ofFn,
        sym_get u' (r - h) (by omega) (by omega), husfx, if_neg hr]
      congr 1; omega
  have symB : ∀ s, 1 ≤ s → s ≤ β → sym b s = sym BS (σ s) := by
    intro s h1 h2
    rw [← hb, hσ]
    by_cases hs : s ≤ h
    · rw [sym_app_left _ _ s (by simp; omega) h1, sym_ofFn q.y s h1 hs, hy, if_pos hs]
      congr 1; simp; omega
    · rw [sym_app_right _ _ s (by simp; omega), List.length_ofFn,
        sym_get w' (s - h) (by omega) (by omega), hwsfx, if_neg hs]
      congr 1; omega
  -- ρ, σ facts
  have hρm : ∀ r r', r ≤ r' → r' ≤ α → ρ r ≤ ρ r' := by
    intro r r' h1 h2; rw [hρ, hρ]; split_ifs <;> omega
  have hρs : ∀ r, 1 ≤ r → r ≤ α → ρ (r - 1) + 1 ≤ ρ r := by
    intro r h1 h2; rw [hρ, hρ]; split_ifs <;> omega
  have hρh : ρ h = I := by rw [hρ, if_pos le_rfl]; omega
  have hρα : ρ α = I' := by rw [hρ, if_neg (by omega)]; omega
  have hρb : ∀ r, 1 ≤ r → r ≤ α → 1 ≤ ρ r ∧ ρ r ≤ AS.length := by
    intro r h1 h2; rw [hρ]; split_ifs <;> omega
  have hσm : ∀ s s', s ≤ s' → s' ≤ β → σ s ≤ σ s' := by
    intro s s' h1 h2; rw [hσ, hσ]; split_ifs <;> omega
  have hσs : ∀ s, 1 ≤ s → s ≤ β → σ (s - 1) + 1 ≤ σ s := by
    intro s h1 h2; rw [hσ, hσ]; split_ifs <;> omega
  have hσh : σ h = J := by rw [hσ, if_pos le_rfl]; omega
  have hσβ : σ β = J' := by rw [hσ, if_neg (by omega)]; omega
  have hσb : ∀ s, 1 ≤ s → s ≤ β → 1 ≤ σ s ∧ σ s ≤ BS.length := by
    intro s h1 h2; rw [hσ]; split_ifs <;> omega
  have hTm' : ∀ i i' j j', i ≤ i' → j ≤ j' →
      (lcsTable AS BS i j : ℤ) ≤ lcsTable AS BS i' j' := fun i i' j j' h1 h2 => by
    exact_mod_cast L_mono AS BS h1 h2
  have hmatch : ∀ r s, 1 ≤ r → r ≤ α → 1 ≤ s → s ≤ β → sym a r = sym b s →
      (fun i j => (lcsTable AS BS i j : ℤ)) (ρ r) (σ s) =
        (fun i j => (lcsTable AS BS i j : ℤ)) (ρ r - 1) (σ s - 1) + 1 := by
    intro r s h1 h2 h3 h4 hm
    rw [symA r h1 h2, symB s h3 h4] at hm
    obtain ⟨b1, b2⟩ := hρb r h1 h2
    obtain ⟨c1, c2⟩ := hσb s h3 h4
    have := dp AS BS (ρ r) (σ s) b1 b2 c1 c2
    rw [if_pos hm] at this
    simp only
    rw [this]; push_cast; ring
  have hdx' : ∀ r ≤ h, border q.dx r ≤
      (fun i j => (lcsTable AS BS i j : ℤ)) (ρ r) (σ h) - (lcsTable AS BS I J : ℤ) := by
    intro r hr; simp only; rw [hρ, if_pos hr, hσh]; exact hdx r hr
  have hdy' : ∀ s ≤ h, border q.dy s ≤
      (fun i j => (lcsTable AS BS i j : ℤ)) (ρ h) (σ s) - (lcsTable AS BS I J : ℤ) := by
    intro s hs; simp only; rw [hσ, if_pos hs, hρh]; exact hdy s hs
  have hC : ∀ r s, r ≤ α → s ≤ β → (h ≤ r ∨ h ≤ s) →
      W r s ≤ (lcsTable AS BS (ρ r) (σ s) : ℤ) - lcsTable AS BS I J := by
    intro r s h1 h2 h3
    have := aut_cmp q (sym a) (sym b) (fun i j => (lcsTable AS BS i j : ℤ)) ρ σ
      (lcsTable AS BS I J : ℤ) α β (fun i i' j j' h1 h2 => hTm' i i' j j' h1 h2) hmatch hρm hρs
      hσm hσs (by omega) (by omega) hdx' hdy' (r + s) r s rfl h1 h2 h3
    rw [hW] at this; exact this
  have hWhh : W h h = 0 := by rw [← hW, ft1 q _ _ h h rfl le_rfl, border_h]
  have hcm : ∀ s r r', r ≤ r' → (h ≤ s ∨ h ≤ r) → W r s ≤ W r' s := by
    intro s r r' h1 h2; rw [← hW]; exact aut_col_mono q _ _ (by omega) s r h2 r' h1
  have hrm : ∀ r s s', s ≤ s' → (h ≤ r ∨ h ≤ s) → W r s ≤ W r s' := by
    intro r s s' h1 h2; rw [← hW]; exact aut_row_mono q _ _ (by omega) r s h2 s' h1
  have hsymab : sym a α = sym b β := by
    rw [symA α (by omega) le_rfl, symB β (by omega) le_rfl, hρα, hσβ]; exact hsym
  have hWab_rec : W α β = W (α - 1) (β - 1) + 1 := by
    rw [← hW, ft6 q _ _ α β (by omega) (by omega) (by omega), if_pos hsymab]
  have hr1' : (lcsTable AS BS (I' - 1) J' : ℤ) = lcsTable AS BS I J := by exact_mod_cast hr1
  have hr2' : (lcsTable AS BS I' (J' - 1) : ℤ) = lcsTable AS BS I J := by exact_mod_cast hr2
  have hr3' : (lcsTable AS BS I' J' : ℤ) = lcsTable AS BS I J + 1 := by exact_mod_cast hr3
  have key : W α β = 1 ∧ tracebackAccepts h W α β = true := by
    rcases hcase with ⟨hw1', hJ'⟩ | ⟨hu1', hI', h22⟩
    · -- case A : w' = [c]
      have hβh : β = h + 1 := by omega
      have hcol0 : ∀ r, h ≤ r → r ≤ α - 1 → W r h = 0 := by
        intro r h1 h2
        have lo := hcm h h r h1 (Or.inl le_rfl)
        have up := hC r h (by omega) (by omega) (Or.inr le_rfl)
        have e1 : ρ r ≤ I' - 1 := by
          have := hρm r (α - 1) h2 (by omega); have := hρs α (by omega) le_rfl
          omega
        have e2 := hTm' (ρ r) (I' - 1) (σ h) J' e1 (by omega)
        rw [hWhh] at lo
        linarith
      have hA1 : W α h ≤ 0 := by
        have up := hC α h le_rfl (by omega) (Or.inr le_rfl)
        have e2 := hTm' (ρ α) I' (σ h) (J' - 1) (by omega) (by omega)
        linarith
      have hA2 : W (α - 1) β ≤ 0 := by
        have up := hC (α - 1) β (by omega) le_rfl (Or.inr (by omega))
        have e1 : ρ (α - 1) ≤ I' - 1 := by have := hρs α (by omega) le_rfl; omega
        have e2 := hTm' (ρ (α - 1)) (I' - 1) (σ β) J' e1 (by omega)
        linarith
      have hab : W α β = 1 := by
        rw [hWab_rec, show β - 1 = h by omega, hcol0 (α - 1) (by omega) le_rfl]; rfl
      refine ⟨hab, ?_⟩
      rw [ta_diag W (by omega) α β (by omega) (by omega) (by omega) (by rw [hab]; omega)
        (by rw [hab, show β - 1 = h by omega]; omega)]
      rw [show β - 1 = h by omega]
      exact ta_col W (by omega) (α - 1) (by omega) (fun r h1 h2 => by
        rw [hcol0 (r - 1) (by omega) (by omega), hcol0 r (by omega) h2])
    · -- case B : u' = [c]
      have hαh : α = h + 1 := by omega
      have hrow0 : ∀ s, h ≤ s → s ≤ β - 1 → W h s = 0 := by
        intro s h1 h2
        have lo := hrm h h s h1 (Or.inl le_rfl)
        have up := hC h s (by omega) (by omega) (Or.inl le_rfl)
        have e2 := hTm' (ρ h) (I' - 1) (σ s) J' (by omega) (by have := hσm s β (by omega) le_rfl; omega)
        rw [hWhh] at lo
        linarith
      have hB1 : W h β ≤ 0 := by
        have up := hC h β (by omega) le_rfl (Or.inl le_rfl)
        have e2 := hTm' (ρ h) (I' - 1) (σ β) J' (by omega) (by omega)
        linarith
      have hB2 : W α (β - 1) ≤ 0 := by
        have up := hC α (β - 1) le_rfl (by omega) (Or.inl (by omega))
        have e1 : σ (β - 1) ≤ J' - 1 := by have := hσs β (by omega) le_rfl; omega
        have e2 := hTm' (ρ α) I' (σ (β - 1)) (J' - 1) (by omega) e1
        linarith
      have hneg : ∀ s, h < s → s < β → W (h - 1) s < 0 := by
        intro s h1 h2
        have up := hC (h - 1) s (by omega) (by omega) (Or.inr (by omega))
        have e0 : ρ (h - 1) = I - 1 := by rw [hρ, if_pos (by omega)]; omega
        have e1 : J < σ s := by
          have := hσm h (s - 1) (by omega) (by omega); have := hσs s (by omega) (by omega)
          omega
        have e2 : σ s < J' := by
          have := hσm (s + 1) β (by omega) le_rfl; have := hσs (s + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at this
          omega
        have e3 := h22 (σ s) e1 e2
        have e4 := hTm' I (I' - 1) (σ s) J' (by omega) (by omega)
        rw [e0] at up
        have e3' : (lcsTable AS BS (I - 1) (σ s) : ℤ) < lcsTable AS BS I (σ s) := by
          exact_mod_cast e3
        linarith
      have hab : W α β = 1 := by
        rw [hWab_rec, show α - 1 = h by omega, hrow0 (β - 1) (by omega) le_rfl]; rfl
      refine ⟨hab, ?_⟩
      rw [ta_diag W (by omega) α β (by omega) (by omega) (by omega)
        (by rw [hab, show α - 1 = h by omega]; omega) (by rw [hab]; omega)]
      rw [show α - 1 = h by omega]
      exact ta_row W (by omega) (β - 1) (by omega) (fun s h1 h2 =>
        ⟨by have := hneg s h1 (by omega); rw [hrow0 s (by omega) h2]; omega,
         by rw [hrow0 (s - 1) (by omega) (by omega), hrow0 s (by omega) h2]⟩)
  obtain ⟨hab, hTA⟩ := key
  have hd := delta_eq q u' w' (by rw [ha, hb, hα, hβ, hW]; exact hTA)
  rw [ha, hb, hα, hβ, hW] at hd
  refine ⟨_, hd, ?_, ?_, ?_, ?_⟩
  · intro t
    simp only
    have ht := t.isLt
    rw [symA _ (by omega) (by omega), hρ]
    congr 1
    split_ifs <;> omega
  · intro t
    simp only
    have ht := t.isLt
    rw [symB _ (by omega) (by omega), hσ]
    congr 1
    split_ifs <;> omega
  · intro r hr
    have tele := border_tele (h := h)
      (fun t => decide (W (α - h + t + 1) β - W (α - h + t) β = 1))
      (fun t => W (α - h + t) β) (by
        intro t
        have ht := t.isLt
        have hi := aut_V q (sym a) (sym b) (by omega) (α - h + t + 1) β (by omega) (by omega)
        rw [hW] at hi
        simp only [Nat.add_sub_cancel] at hi
        simp only [← Nat.add_assoc]
        by_cases e : W (α - h + ↑t + 1) β - W (α - h + ↑t) β = 1
        · simp [e]
        · simp only [e, decide_false]
          simp only [Bool.false_eq_true, if_false]
          omega) r hr
    rw [tele, show α - h + h = α by omega, hab]
    have up := hC (α - h + r) β (by omega) le_rfl (Or.inr (by omega))
    have e1 : ρ (α - h + r) ≤ I' - h + r := by rw [hρ]; split_ifs <;> omega
    have e2 := hTm' (ρ (α - h + r)) (I' - h + r) J' J' e1 le_rfl
    rw [hσβ] at up
    linarith
  · intro s hs
    have tele := border_tele (h := h)
      (fun t => decide (W α (β - h + t + 1) - W α (β - h + t) = 1))
      (fun t => W α (β - h + t)) (by
        intro t
        have ht := t.isLt
        have hi := aut_H q (sym a) (sym b) (by omega) α (β - h + t + 1) (by omega) (by omega)
        rw [hW] at hi
        simp only [Nat.add_sub_cancel] at hi
        simp only [← Nat.add_assoc]
        by_cases e : W α (β - h + ↑t + 1) - W α (β - h + ↑t) = 1
        · simp [e]
        · simp only [e, decide_false]
          simp only [Bool.false_eq_true, if_false]
          omega) s hs
    rw [tele, show β - h + h = β by omega, hab]
    have up := hC α (β - h + s) le_rfl (by omega) (Or.inl (by omega))
    have e1 : σ (β - h + s) ≤ J' - h + s := by rw [hσ]; split_ifs <;> omega
    have e2 := hTm' I' I' (σ (β - h + s)) (J' - h + s) le_rfl e1
    rw [hρα] at up
    linarith

end Step

end CS31Aux

namespace CS31Aux

open CS23Aux

section Assembly

variable {h : ℕ}

lemma mmp_form (p : List Bool × List Bool) (hp : IsMinimalMatchPair p) :
    ∃ (c : Bool) (l : ℤ), p = matchPair c l := by
  obtain ⟨u, w⟩ := p
  obtain ⟨hu, hw, hlast, hne⟩ := hp
  simp only at hu hw hlast hne
  obtain ⟨u0, c, rfl⟩ := (List.eq_nil_or_concat u).resolve_left hu
  obtain ⟨w0, d, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hw
  simp only [List.concat_eq_append] at hu hw hlast hne
  have hcd : c = d := by simpa using hlast
  subst hcd
  have key : ∀ i j (hi : i < u0.length + 1) (hj : j < w0.length + 1),
      ¬(i = u0.length ∧ j = w0.length) →
      (u0 ++ [c])[i]'(by simp; omega) ≠ (w0 ++ [c])[j]'(by simp; omega) :=
    fun i j hi hj hn => hne i j (by simp; omega) (by simp; omega) (by simp; omega)
  have gu : ∀ i (hi : i < u0.length), (u0 ++ [c])[i]'(by simp; omega) = u0[i] :=
    fun i hi => List.getElem_append_left hi
  have gw : ∀ j (hj : j < w0.length), (w0 ++ [c])[j]'(by simp; omega) = w0[j] :=
    fun j hj => List.getElem_append_left hj
  have gu' : (u0 ++ [c])[u0.length]'(by simp) = c := List.getElem_concat_length rfl _
  have gw' : (w0 ++ [c])[w0.length]'(by simp) = c := List.getElem_concat_length rfl _
  have bne : ∀ x y : Bool, x ≠ y → x = !y := by decide
  rcases Nat.eq_zero_or_pos w0.length with hw0 | hw0
  · have hrep : u0 = List.replicate u0.length (!c) := by
      rw [List.eq_replicate_iff]
      refine ⟨rfl, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have := key i w0.length (by omega) (by omega) (by omega)
      rw [gu i hi, gw'] at this
      exact bne _ _ this
    have hw0' : w0 = [] := List.eq_nil_of_length_eq_zero hw0
    subst hw0'
    refine ⟨c, (u0.length : ℤ), ?_⟩
    have e : matchPair c (u0.length : ℤ) = (List.replicate u0.length (!c) ++ [c], [c]) := by
      simp [matchPair]
    rw [e, ← hrep]
    simp
  · rcases Nat.eq_zero_or_pos u0.length with hu0 | hu0
    · have hrep : w0 = List.replicate w0.length (!c) := by
        rw [List.eq_replicate_iff]
        refine ⟨rfl, fun x hx => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        have := key u0.length j (by omega) (by omega) (by omega)
        rw [gu', gw j hj] at this
        exact bne _ _ (Ne.symm this)
      have hu0' : u0 = [] := List.eq_nil_of_length_eq_zero hu0
      subst hu0'
      refine ⟨c, -(w0.length : ℤ), ?_⟩
      have hneg : ¬ (0 ≤ -(w0.length : ℤ)) := by omega
      have e : matchPair c (-(w0.length : ℤ)) = ([c], List.replicate w0.length (!c) ++ [c]) := by
        simp only [matchPair, if_neg hneg, Int.natAbs_neg, Int.natAbs_natCast]
      rw [e, ← hrep]
      simp
    · exfalso
      have e1 := key 0 w0.length (by omega) (by omega) (by omega)
      have e2 := key u0.length 0 (by omega) (by omega) (by omega)
      have e3 := key 0 0 (by omega) (by omega) (by omega)
      rw [gu 0 hu0, gw'] at e1
      rw [gu', gw 0 hw0] at e2
      rw [gu 0 hu0, gw 0 hw0] at e3
      have : ∀ x y z : Bool, x ≠ z → z ≠ y → x ≠ y → False := by decide
      exact this _ _ _ e1 e2 e3

lemma sym_rep (m : ℕ) (x c : Bool) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ m + 1) :
    sym (List.replicate m x ++ [c]) r = if r ≤ m then x else c := by
  unfold sym
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  split_ifs with hr
  · rw [List.getElem_append_left (by simp; omega)]; simp
  · rw [List.getElem_concat_length (by simp; omega)]

lemma trunc_props (hh : 2 ≤ h) (c : Bool) (l : ℤ) (u w u' w' : List Bool)
    (hp : matchPair c l = (u, w)) (hp' : matchPair c (truncIndex h l) = (u', w')) :
    1 ≤ u'.length ∧ 1 ≤ w'.length ∧ u'.length ≤ u.length ∧ w'.length ≤ w.length ∧
    (u'.length = u.length ∨ h ≤ u'.length) ∧ (w'.length = w.length ∨ h ≤ w'.length) ∧
    (∀ r, 1 ≤ r → r ≤ u'.length → sym u' r = sym u (u.length - u'.length + r)) ∧
    (∀ r, 1 ≤ r → r ≤ w'.length → sym w' r = sym w (w.length - w'.length + r)) ∧
    ((w'.length = 1 ∧ w.length = 1) ∨ (u'.length = 1 ∧ u.length = 1 ∧ l < 0)) := by
  rcases le_or_gt 0 l with hl | hl
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, l = n := ⟨l.toNat, by omega⟩
    have ht : truncIndex h (n : ℤ) = ((min n (h - 1) : ℕ) : ℤ) := by
      unfold truncIndex
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp
      · rw [Int.sign_eq_one_of_pos (by omega), one_mul, abs_of_nonneg (by omega),
          Nat.cast_min, Nat.cast_sub (by omega)]
        simp
    rw [ht] at hp'
    have e : ∀ k : ℕ, matchPair c (k : ℤ) = (List.replicate k (!c) ++ [c], [c]) := by
      intro k; simp [matchPair]
    rw [e] at hp hp'
    simp only [Prod.mk.injEq] at hp hp'
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl⟩ := hp'
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    refine ⟨by omega, le_rfl, by omega, le_rfl, by omega, by simp, ?_, ?_, by simp⟩
    · intro r h1 h2
      rw [sym_rep _ _ _ r h1 h2, sym_rep _ _ _ _ (by omega) (by omega)]
      split_ifs <;> first | rfl | omega
    · intro r h1 h2
      congr 1; omega
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, l = -(n : ℤ) := ⟨(-l).toNat, by omega⟩
    subst hn
    have hn1 : 1 ≤ n := by omega
    have ht : truncIndex h (-(n : ℤ)) = -((min n (h - 1) : ℕ) : ℤ) := by
      unfold truncIndex
      rw [Int.sign_eq_neg_one_of_neg (by omega), abs_of_neg (by omega),
        Nat.cast_min, Nat.cast_sub (by omega)]
      simp
    rw [ht] at hp'
    have e : ∀ k : ℕ, 1 ≤ k → matchPair c (-(k : ℤ)) = ([c], List.replicate k (!c) ++ [c]) := by
      intro k hk
      have hneg : ¬ (0 ≤ -(k : ℤ)) := by omega
      simp only [matchPair, if_neg hneg, Int.natAbs_neg, Int.natAbs_natCast]
    rw [e n hn1] at hp
    rw [e _ (by omega)] at hp'
    simp only [Prod.mk.injEq] at hp hp'
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl⟩ := hp'
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    refine ⟨le_rfl, by omega, le_rfl, by omega, by simp, by omega, ?_, ?_,
      Or.inr ⟨by simp, by simp, by omega⟩⟩
    · intro r h1 h2
      congr 1; omega
    · intro r h1 h2
      rw [sym_rep _ _ _ r h1 h2, sym_rep _ _ _ _ (by omega) (by omega)]
      split_ifs <;> first | rfl | omega

lemma sym_block (X : List Bool) (I I' k : ℕ) (h1 : 1 ≤ k) (h2 : I + k ≤ I') (h3 : I' ≤ X.length) :
    sym ((X.take I').drop I) k = sym X (I + k) := by
  unfold sym
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
  simp only [List.getElem_drop, List.getElem_take]
  congr 1; omega

lemma sym_pad_right (A : List Bool) (i : ℕ) (hi : 1 ≤ i) :
    sym (List.replicate h false ++ A) (h + i) = sym A i := by
  rw [sym_app_right _ _ _ (by simp; omega)]
  congr 1; simp

lemma sym_pad_left (A : List Bool) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ h) :
    sym (List.replicate h false ++ A) r = false := by
  rw [sym_app_left _ _ _ (by simp; omega) h1]
  unfold sym
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

lemma run_snoc (q q1 : State h) (l : List (List Bool × List Bool)) (x : List Bool × List Bool)
    (h1 : run q l = some q1) : run q (l ++ [x]) = delta q1 x := by
  unfold run at *
  rw [List.foldlM_append, h1]
  simp

lemma start_inv (hh : 2 ≤ h) (n : ℕ) (A B : List Bool) (hA : A.length = n) (hB : B.length = n) :
    Inv h (startState h) (List.replicate h false ++ A) (List.replicate h false ++ B) h h := by
  have hb : ∀ r ≤ h, border (fun _ : Fin h => true) r = (r : ℤ) - h := by
    intro r hr
    have := border_tele (h := h) (fun _ => true) (fun t => (t : ℤ)) (by intro t; simp) r hr
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have := t.isLt
    simp only [startState]
    rw [sym_pad_left _ _ (by omega) (by omega)]
  · intro t
    have := t.isLt
    simp only [startState]
    rw [sym_pad_left _ _ (by omega) (by omega)]
  · intro r hr
    simp only [startState]
    rw [hb r hr, pad_small h n A B hA hB _ _ (by omega) (by omega) (by omega),
      pad_small h n A B hA hB _ _ (by omega) (by omega) (by omega)]
    simp only [min_self, show min (h - h + r) h = r by omega]
    omega
  · intro s hs
    simp only [startState]
    rw [hb s hs, pad_small h n A B hA hB _ _ (by omega) (by omega) (by omega),
      pad_small h n A B hA hB _ _ (by omega) (by omega) (by omega)]
    simp only [min_self, show min h (h - h + s) = s by omega]
    omega

end Assembly

end CS31Aux

open CS23Aux CS31Aux in
theorem solution (h : ℕ) (hh : 2 ≤ h) (n : ℕ) (A B : List Bool)
    (hA : A.length = n) (hB : B.length = n) :
    (run (startState h) ((canonicalDecomposition A B).map (truncate h))).isSome = true := by
  obtain ⟨F0, F1, F2, F3, F4, F5, F6, F7⟩ := canon_facts n A B hA hB
  obtain ⟨AS, hAS⟩ : ∃ AS, List.replicate h false ++ A = AS := ⟨_, rfl⟩
  obtain ⟨BS, hBS⟩ : ∃ BS, List.replicate h false ++ B = BS := ⟨_, rfl⟩
  have hASl : AS.length = h + n := by rw [← hAS]; simp [hA]
  have hBSl : BS.length = h + n := by rw [← hBS]; simp [hB]
  have hshift : ∀ i j, lcsTable AS BS (h + i) (h + j) = h + lcsTable A B i j := by
    intro i j; rw [← hAS, ← hBS]; exact pad_shift h n A B i j
  have hsmall : ∀ r s, r ≤ h + n → s ≤ h + n → min r s ≤ h → lcsTable AS BS r s = min r s := by
    intro r s h1 h2 h3; rw [← hAS, ← hBS]; exact pad_small h n A B hA hB r s h1 h2 h3
  have hsymA : ∀ i, 1 ≤ i → sym AS (h + i) = sym A i := by
    intro i hi; rw [← hAS]; exact sym_pad_right A i hi
  have hsymB : ∀ i, 1 ≤ i → sym BS (h + i) = sym B i := by
    intro i hi; rw [← hBS]; exact sym_pad_right B i hi
  have hlen : ((canonicalDecomposition A B).map (truncate h)).length =
      (diagCells A B).length := by simp [canonicalDecomposition]
  have hget : ∀ k (hk : k < (diagCells A B).length),
      ((canonicalDecomposition A B).map (truncate h))[k]'(by rw [hlen]; exact hk) =
        truncate h (canonicalPair A B (k + 1)) := by
    intro k hk; simp [canonicalDecomposition]
  have claim : ∀ k ≤ (diagCells A B).length, ∃ q,
      run (startState h) (((canonicalDecomposition A B).map (truncate h)).take k) = some q ∧
      Inv h q AS BS (h + (diagCell A B k).1) (h + (diagCell A B k).2) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨startState h, by simp [run], ?_⟩
      rw [F0, ← hAS, ← hBS]
      exact start_inv hh n A B hA hB
    | succ k ih =>
      intro hk
      obtain ⟨q, hq, hinv⟩ := ih (by omega)
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hlen]; omega), Option.toList_some,
        hget k (by omega), run_snoc _ q _ _ hq]
      have f2 := F2 (k + 1) (by omega) hk
      have f3 := F3 (k + 1) (by omega) hk
      simp only [Nat.add_sub_cancel] at f3
      have f4 := F4 (k + 1) (by omega) hk
      have f6 := F6 (k + 1) (by omega) hk
      simp only [Nat.add_sub_cancel] at f6
      have f1 := F1 (k + 1) hk
      have f1' := F1 k (by omega)
      have hcp : canonicalPair A B (k + 1) =
          ((A.take (diagCell A B (k + 1)).1).drop (diagCell A B k).1,
           (B.take (diagCell A B (k + 1)).2).drop (diagCell A B k).2) := by
        simp [canonicalPair]
      obtain ⟨c, l, hcl⟩ := mmp_form _ (F5 (k + 1) (by omega) hk)
      have hp : matchPair c l = ((A.take (diagCell A B (k + 1)).1).drop (diagCell A B k).1,
           (B.take (diagCell A B (k + 1)).2).drop (diagCell A B k).2) := by rw [← hcl, hcp]
      obtain ⟨u', w', hp'⟩ : ∃ u' w', matchPair c (truncIndex h l) = (u', w') := ⟨_, _, rfl⟩
      rw [hcl, truncate_matchPair, hp']
      obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := trunc_props hh c l _ _ u' w' hp hp'
      have hul : ((A.take (diagCell A B (k + 1)).1).drop (diagCell A B k).1).length =
          (diagCell A B (k + 1)).1 - (diagCell A B k).1 := by simp [hA]; omega
      have hwl : ((B.take (diagCell A B (k + 1)).2).drop (diagCell A B k).2).length =
          (diagCell A B (k + 1)).2 - (diagCell A B k).2 := by simp [hB]; omega
      rw [hul] at t3 t5 t7 t9
      rw [hwl] at t4 t6 t8 t9
      refine step hh q AS BS (h + (diagCell A B k).1) (h + (diagCell A B k).2)
        (h + (diagCell A B (k + 1)).1) (h + (diagCell A B (k + 1)).2) u' w' hinv
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) t1 t2
        (by omega) (by omega) ?_ ?_ (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
      · intro i0 hi0
        have e := sym_get u' (i0 + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at e
        rw [← e, t7 (i0 + 1) (by omega) (by omega),
          sym_block A _ _ _ (by omega) (by omega) (by omega), ← hsymA _ (by omega)]
        congr 1; omega
      · intro j0 hj0
        have e := sym_get w' (j0 + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at e
        rw [← e, t8 (j0 + 1) (by omega) (by omega),
          sym_block B _ _ _ (by omega) (by omega) (by omega), ← hsymB _ (by omega)]
        congr 1; omega
      · rw [hsymA _ f2.1, hsymB _ f2.2.2.1, f4]
      · rw [show h + (diagCell A B (k + 1)).1 - 1 = h + ((diagCell A B (k + 1)).1 - 1) by omega,
          hshift, hshift, f6.2, f1']
      · rw [show h + (diagCell A B (k + 1)).2 - 1 = h + ((diagCell A B (k + 1)).2 - 1) by omega,
          hshift, hshift, f6.1, f1']
      · rw [hshift, hshift, f1, f1']; ring
      · rcases t9 with ⟨-, hw1⟩ | ⟨-, hu1, hl⟩
        · left; refine ⟨by omega, by omega⟩
        · right
          refine ⟨by omega, by omega, ?_⟩
          intro jj hj1 hj2
          rcases Nat.eq_zero_or_pos k with k0 | kpos
          · subst k0
            rw [F0] at hj1 ⊢
            simp only [Nat.add_zero] at hj1 ⊢
            rw [hsmall _ _ (by omega) (by omega) (by omega),
              hsmall _ _ (by omega) (by omega) (by omega)]
            omega
          · have f7 := F7 (k + 1) (by omega) hk c l hl hcl (jj - h)
            simp only [Nat.add_sub_cancel] at f7
            have f2' := F2 k kpos (by omega)
            rw [show h + (diagCell A B k).1 - 1 = h + ((diagCell A B k).1 - 1) by omega,
              show jj = h + (jj - h) by omega, hshift, hshift]
            have := f7 (by omega) (by omega)
            omega
  obtain ⟨q, hq, -⟩ := claim (diagCells A B).length le_rfl
  rw [List.take_of_length_le (by rw [hlen])] at hq
  rw [hq]
  rfl
