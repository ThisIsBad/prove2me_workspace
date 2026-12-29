import Mathlib
import Definitions.Def_ChvatalSankoff_Traceback
import Definitions.Def_ChvatalSankoff_MatchPairs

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

end CS23Aux

open CS23Aux in
theorem solution (n : ℕ) (A B : List Bool) (hA : A.length = n) (hB : B.length = n) :
    (diagCells A B).Pairwise (fun c c' => c.1 < c'.1) ∧
    (diagCells A B).length = lcsTable A B n n ∧
    (∀ k ≤ (diagCells A B).length,
      lcsTable A B (diagCell A B k).1 (diagCell A B k).2 = k) ∧
    (∀ k, 1 ≤ k → k ≤ (diagCells A B).length → IsMinimalMatchPair (canonicalPair A B k)) ∧
    (∀ i j : ℕ, (diagCell A B (diagCells A B).length).1 < i → i ≤ n →
      (diagCell A B (diagCells A B).length).2 < j → j ≤ n → sym A i ≠ sym B j) ∧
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
  refine ⟨hpw.imp (fun h => h.1), hlen, hval', ?_, ?_, ?_, ?_⟩
  · -- minimal match pairs
    intro k h1 h2
    obtain ⟨a1, a2, a3, a4, -⟩ := hcell k h1 h2
    obtain ⟨b1, b2, b3⟩ := hdiag k h1 h2
    obtain ⟨c1, c2⟩ := hlt k h1 h2
    have v := hval' k h2
    have v' := hval' (k - 1) (by omega)
    unfold canonicalPair
    exact mmp_of A B _ _ _ _ k (by omega) (by omega) c1 c2 v' h1 (by omega) (by omega) b1
  · intro i j h1 h2 h3 h4 heq
    have v := hval' _ le_rfl
    have hdp := dp A B i j (by omega) (by omega) (by omega) (by omega)
    rw [if_pos heq] at hdp
    have m1 := L_mono A B (i := (diagCell A B (diagCells A B).length).1) (i' := i - 1)
      (j := (diagCell A B (diagCells A B).length).2) (j' := j - 1) (by omega) (by omega)
    have m2 := L_mono A B (i := i) (i' := n) (j := j) (j' := n) h2 h4
    omega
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
