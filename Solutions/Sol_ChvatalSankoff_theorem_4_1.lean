import Mathlib
import Definitions.Def_ChvatalSankoff_Constant
import Definitions.Def_ChvatalSankoff_Traceback
import Definitions.Def_ChvatalSankoff_MatchPairs
import Definitions.Def_ChvatalSankoff_Automaton
import Definitions.Def_ChvatalSankoff_Certificate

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

namespace CS31Aux
open CS23Aux in
theorem claim31 (h : ℕ) (hh : 2 ≤ h) (n : ℕ) (A B : List Bool)
    (hA : A.length = n) (hB : B.length = n) :
    ∀ k ≤ (diagCells A B).length, ∃ q,
      run (startState h) (((canonicalDecomposition A B).map (truncate h)).take k) = some q := by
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
  intro k hk
  obtain ⟨q, hq, -⟩ := claim k hk
  exact ⟨q, hq⟩

end CS31Aux


namespace CSG2Aux

open TernarySync.Alphabet

lemma lcs_bdd {α : Type*} (x y : List α) :
    BddAbove {k : ℕ | ∃ z : List α, z.Sublist x ∧ z.Sublist y ∧ z.length = k} :=
  ⟨x.length, by rintro k ⟨z, hz, -, rfl⟩; exact hz.length_le⟩

lemma le_lcs {α : Type*} {x y z : List α} (hx : z.Sublist x) (hy : z.Sublist y) :
    z.length ≤ lcs x y :=
  le_csSup (lcs_bdd x y) ⟨z, hx, hy, rfl⟩

lemma lcs_spec {α : Type*} (x y : List α) :
    ∃ z : List α, z.Sublist x ∧ z.Sublist y ∧ z.length = lcs x y :=
  by
    have hne : Set.Nonempty {k : ℕ | ∃ z : List α, z.Sublist x ∧ z.Sublist y ∧ z.length = k} :=
      ⟨0, [], List.nil_sublist _, List.nil_sublist _, rfl⟩
    exact Nat.sSup_mem hne (lcs_bdd x y)

lemma lcs_le_left {α : Type*} (x y : List α) : lcs x y ≤ x.length := by
  obtain ⟨z, hz, -, h⟩ := lcs_spec x y
  rw [← h]; exact hz.length_le

lemma lcs_append {α : Type*} (x1 x2 y1 y2 : List α) :
    lcs x1 y1 + lcs x2 y2 ≤ lcs (x1 ++ x2) (y1 ++ y2) := by
  obtain ⟨z1, h1, h1', e1⟩ := lcs_spec x1 y1
  obtain ⟨z2, h2, h2', e2⟩ := lcs_spec x2 y2
  have := le_lcs (h1.append h2) (h1'.append h2')
  simp only [List.length_append] at this
  omega

lemma sum_const_fun (k : ℕ) (x : ℝ) : ∑ _B : Fin k → Bool, x = 2 ^ k * x := by
  simp [Finset.sum_const, Finset.card_univ]

lemma superadd (m n : ℕ) : expectedLCS m + expectedLCS n ≤ expectedLCS (m + n) := by
  unfold expectedLCS
  set f : (Fin m → Bool) → (Fin m → Bool) → ℝ :=
    fun A B => (lcs (List.ofFn A) (List.ofFn B) : ℝ) with hf
  set g : (Fin n → Bool) → (Fin n → Bool) → ℝ :=
    fun A B => (lcs (List.ofFn A) (List.ofFn B) : ℝ) with hg
  have key : ∑ A1 : Fin m → Bool, ∑ A2 : Fin n → Bool, ∑ B1 : Fin m → Bool,
      ∑ B2 : Fin n → Bool, (f A1 B1 + g A2 B2) ≤
      ∑ A : Fin (m + n) → Bool, ∑ B : Fin (m + n) → Bool,
        (lcs (List.ofFn A) (List.ofFn B) : ℝ) := by
    rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_le_sum; intro A1 _; apply Finset.sum_le_sum; intro A2 _
    rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_le_sum; intro B1 _; apply Finset.sum_le_sum; intro B2 _
    have e : ∀ (k l : ℕ) (a : Fin k → Bool) (b : Fin l → Bool),
        List.ofFn (Fin.appendEquiv k l (a, b)) = List.ofFn a ++ List.ofFn b :=
      fun _ _ _ _ => List.ofFn_fin_append _ _
    rw [e, e, hf, hg]
    beta_reduce
    exact_mod_cast lcs_append _ _ _ _
  have e1 : ∑ A1 : Fin m → Bool, ∑ A2 : Fin n → Bool, ∑ B1 : Fin m → Bool,
      ∑ B2 : Fin n → Bool, (f A1 B1 + g A2 B2) =
      2 ^ n * 2 ^ n * (∑ A : Fin m → Bool, ∑ B : Fin m → Bool, f A B) +
      2 ^ m * 2 ^ m * (∑ A : Fin n → Bool, ∑ B : Fin n → Bool, g A B) := by
    simp only [Finset.sum_add_distrib, sum_const_fun, ← Finset.mul_sum]
    ring
  rw [e1] at key
  have h4 : (4 : ℝ) ^ (m + n) = 4 ^ m * 4 ^ n := pow_add 4 m n
  have h2 : ∀ k : ℕ, (2 : ℝ) ^ k * 2 ^ k = 4 ^ k := fun k => by
    rw [← mul_pow]; norm_num
  rw [h2, h2] at key
  have hm : (0 : ℝ) < 4 ^ m := by positivity
  have hn : (0 : ℝ) < 4 ^ n := by positivity
  rw [h4, div_add_div _ _ hm.ne' hn.ne']
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

lemma expected_nonneg (n : ℕ) : 0 ≤ expectedLCS n := by
  unfold expectedLCS; positivity

lemma expected_le (n : ℕ) : expectedLCS n ≤ n := by
  unfold expectedLCS
  rw [div_le_iff₀ (by positivity)]
  have : ∀ A B : Fin n → Bool, (lcs (List.ofFn A) (List.ofFn B) : ℝ) ≤ n := by
    intro A B
    have := lcs_le_left (List.ofFn A) (List.ofFn B)
    simp only [List.length_ofFn] at this
    exact_mod_cast this
  calc (∑ A : Fin n → Bool, ∑ B : Fin n → Bool, (lcs (List.ofFn A) (List.ofFn B) : ℝ))
      ≤ ∑ _A : Fin n → Bool, ∑ _B : Fin n → Bool, (n : ℝ) :=
        Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => this A B
    _ = n * 4 ^ n := by
        rw [sum_const_fun, sum_const_fun, ← mul_assoc, ← mul_pow]; norm_num; ring

end CSG2Aux

open CSG2Aux in
theorem gamma2_full :
    (∀ m n : ℕ, expectedLCS m + expectedLCS n ≤ expectedLCS (m + n)) ∧
    Filter.Tendsto (fun n : ℕ => expectedLCS n / (n : ℝ)) Filter.atTop (nhds gamma2) ∧
    IsLUB {t : ℝ | ∃ n : ℕ, 1 ≤ n ∧ t = expectedLCS n / (n : ℝ)} gamma2 := by
  set u : ℕ → ℝ := fun n => -expectedLCS n with hu_def
  have hu : Subadditive u := by
    intro m n
    simp only [hu_def]
    linarith [superadd m n]
  have hbdd : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [hu_def]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have hnr : (0 : ℝ) < n := by exact_mod_cast hpos
      rw [neg_div, neg_le_neg_iff, div_le_one hnr]
      exact expected_le n
  have ht := hu.tendsto_lim hbdd
  have ht2 : Filter.Tendsto (fun n : ℕ => expectedLCS n / (n : ℝ)) Filter.atTop
      (nhds (-hu.lim)) := by
    have := ht.neg
    refine this.congr ?_
    intro n; simp only [hu_def, neg_div, neg_neg]
  have hg : gamma2 = -hu.lim := ht2.limUnder_eq
  refine ⟨superadd, hg ▸ ht2, ?_⟩
  rw [hg]
  constructor
  · rintro _ ⟨n, hn, rfl⟩
    have := hu.lim_le_div hbdd (n := n) (by omega)
    simp only [hu_def, neg_div] at this
    linarith
  · intro b hb
    apply le_of_tendsto ht2
    rw [Filter.eventually_atTop]
    exact ⟨1, fun n hn => hb ⟨n, hn, rfl⟩⟩


namespace CS41Aux

/-- Sum of `f` over all binary words of length `a`. -/
def wsum : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | a + 1, f => wsum a (fun A => f (false :: A)) + wsum a (fun A => f (true :: A))

lemma wsum_zero (a : ℕ) : wsum a (fun _ => 0) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [wsum, ih, add_zero]

lemma wsum_add (a : ℕ) (f g : List Bool → ℝ) :
    wsum a (fun A => f A + g A) = wsum a f + wsum a g := by
  induction a generalizing f g with
  | zero => rfl
  | succ a ih =>
    simp only [wsum]
    have e1 := ih (fun A => f (false :: A)) (fun A => g (false :: A))
    have e2 := ih (fun A => f (true :: A)) (fun A => g (true :: A))
    try simp only at e1 e2
    rw [e1, e2]; ring

lemma wsum_mul (a : ℕ) (c : ℝ) (f : List Bool → ℝ) :
    wsum a (fun A => c * f A) = c * wsum a f := by
  induction a generalizing f with
  | zero => rfl
  | succ a ih =>
    simp only [wsum]
    have e1 := ih (fun A => f (false :: A))
    have e2 := ih (fun A => f (true :: A))
    try simp only at e1 e2
    rw [e1, e2]; ring

lemma wsum_sum {ι : Type*} (s : Finset ι) (a : ℕ) (f : ι → List Bool → ℝ) :
    wsum a (fun A => ∑ i ∈ s, f i A) = ∑ i ∈ s, wsum a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wsum_zero]
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have e := wsum_add a (f x) (fun A => ∑ i ∈ s, f i A)
    try simp only at e
    rw [e, ih]

lemma wsum_mono (a : ℕ) (f g : List Bool → ℝ) (hfg : ∀ A, A.length = a → f A ≤ g A) :
    wsum a f ≤ wsum a g := by
  induction a generalizing f g with
  | zero => exact hfg [] rfl
  | succ a ih =>
    simp only [wsum]
    exact add_le_add (ih _ _ (fun A hA => hfg _ (by simp [hA])))
      (ih _ _ (fun A hA => hfg _ (by simp [hA])))

lemma wsum_const (a : ℕ) (c : ℝ) : wsum a (fun _ => c) = 2 ^ a * c := by
  induction a with
  | zero => simp [wsum]
  | succ a ih => simp only [wsum, ih]; ring

lemma wsum_nonneg (a : ℕ) (f : List Bool → ℝ) (hf : ∀ A, 0 ≤ f A) : 0 ≤ wsum a f := by
  have := wsum_mono a (fun _ => 0) f (fun A _ => hf A)
  rwa [wsum_zero] at this

lemma wsum_ite (a : ℕ) (P : Prop) [Decidable P] (f : List Bool → ℝ) :
    wsum a (fun A => if P then f A else 0) = if P then wsum a f else 0 := by
  split_ifs
  · rfl
  · exact wsum_zero a

lemma wsum_prefix (u : List Bool) : ∀ (a : ℕ) (H : List Bool → ℝ),
    wsum a (fun A => if u <+: A then H (A.drop u.length) else 0) =
      if u.length ≤ a then wsum (a - u.length) H else 0 := by
  induction u with
  | nil => intro a H; simp
  | cons x u ih =>
    intro a H
    cases a with
    | zero => simp [wsum]
    | succ a =>
      simp only [wsum, List.cons_prefix_cons, List.length_cons, List.drop_succ_cons]
      cases x
      · simp only [true_and, Bool.false_eq_true, false_and, if_false, wsum_zero, add_zero]
        rw [ih a H]
        simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]
      · simp only [true_and, Bool.true_eq_false, false_and, if_false, wsum_zero, zero_add]
        rw [ih a H]
        simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]

lemma sum_fin_eq_wsum (a : ℕ) (f : List Bool → ℝ) :
    ∑ A : Fin a → Bool, f (List.ofFn A) = wsum a f := by
  induction a generalizing f with
  | zero => simp [wsum]
  | succ a ih =>
    rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ, Fintype.sum_bool]
    have e1 := ih (fun A => f (true :: A))
    have e2 := ih (fun A => f (false :: A))
    try simp only at e1 e2
    rw [e1, e2, wsum]; ring


section Trunc

variable {h : ℕ}

lemma mp_len (c : Bool) (l : ℤ) :
    (matchPair c l).1.length + (matchPair c l).2.length = l.natAbs + 2 := by
  unfold matchPair
  split_ifs <;> simp <;> omega

lemma trunc_pos (l : ℤ) (hl : 0 < l) : truncIndex h l = min l ((h : ℤ) - 1) := by
  unfold truncIndex; rw [Int.sign_eq_one_of_pos hl, abs_of_pos hl, one_mul]

lemma trunc_neg (l : ℤ) (hl : l < 0) : truncIndex h l = -min (-l) ((h : ℤ) - 1) := by
  unfold truncIndex; rw [Int.sign_eq_neg_one_of_neg hl, abs_of_neg hl]; ring

lemma trunc_zero : truncIndex h 0 = 0 := by simp [truncIndex]

lemma trunc_mem (hh : 2 ≤ h) (l : ℤ) :
    truncIndex h l ∈ Finset.Icc (-((h : ℤ) - 1)) ((h : ℤ) - 1) := by
  rw [Finset.mem_Icc]
  rcases lt_trichotomy l 0 with hl | hl | hl
  · rw [trunc_neg l hl, min_def]; split_ifs <;> omega
  · subst hl; rw [trunc_zero]; omega
  · rw [trunc_pos l hl, min_def]; split_ifs <;> omega

lemma fiber_le (hh : 2 ≤ h) (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (N : ℕ) (l' : ℤ)
    (hl' : l' ∈ Finset.Icc (-((h : ℤ) - 1)) ((h : ℤ) - 1)) :
    ∑ l ∈ Finset.Icc (-(N : ℤ)) N with truncIndex h l = l', z ^ (l.natAbs + 2) ≤
      weight h z l' := by
  rw [Finset.mem_Icc] at hl'
  unfold weight
  split_ifs with hsm
  · -- the fiber is contained in {l'}
    have hsub : (Finset.Icc (-(N : ℤ)) N).filter (fun l => truncIndex h l = l') ⊆ {l'} := by
      intro l hl
      rw [Finset.mem_filter] at hl
      rw [Finset.mem_singleton]
      obtain ⟨-, ht⟩ := hl
      rcases lt_trichotomy l 0 with h0 | h0 | h0
      · rw [trunc_neg l h0, min_def] at ht; split_ifs at ht <;> [omega; (exfalso; rw [abs_lt] at hsm; omega)]
      · subst h0; rw [trunc_zero] at ht; exact ht
      · rw [trunc_pos l h0, min_def] at ht; split_ifs at ht <;> [omega; (exfalso; rw [abs_lt] at hsm; omega)]
    calc _ ≤ ∑ l ∈ ({l'} : Finset ℤ), z ^ (l.natAbs + 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = z ^ (l'.natAbs + 2) := by simp
  · have habs : l'.natAbs = h - 1 := by
      rw [abs_lt] at hsm; push_neg at hsm; omega
    set F := (Finset.Icc (-(N : ℤ)) N).filter (fun l => truncIndex h l = l') with hF
    have hmemF : ∀ l ∈ F, l.sign = l'.sign ∧ h - 1 ≤ l.natAbs ∧ l.natAbs ≤ N := by
      intro l hl
      rw [hF, Finset.mem_filter, Finset.mem_Icc] at hl
      obtain ⟨⟨h1, h2⟩, ht⟩ := hl
      rcases lt_trichotomy l 0 with h0 | h0 | h0
      · rw [trunc_neg l h0, min_def] at ht
        have hl'n : l' < 0 := by split_ifs at ht <;> omega
        rw [Int.sign_eq_neg_one_of_neg h0, Int.sign_eq_neg_one_of_neg hl'n]
        split_ifs at ht <;> omega
      · subst h0; rw [trunc_zero] at ht; omega
      · rw [trunc_pos l h0, min_def] at ht
        have hl'p : 0 < l' := by split_ifs at ht <;> omega
        rw [Int.sign_eq_one_of_pos h0, Int.sign_eq_one_of_pos hl'p]
        split_ifs at ht <;> omega
    have hinj : Set.InjOn Int.natAbs (F : Set ℤ) := by
      intro l1 h1 l2 h2 he
      have s1 := (hmemF l1 h1).1
      have s2 := (hmemF l2 h2).1
      rw [← Int.sign_mul_natAbs l1, ← Int.sign_mul_natAbs l2, s1, s2, he]
    rw [← Finset.sum_image (f := fun j : ℕ => z ^ (j + 2)) hinj]
    have hsub : F.image Int.natAbs ⊆ Finset.Ico (h - 1) (N + 1) := by
      intro j hj
      rw [Finset.mem_image] at hj
      obtain ⟨l, hl, rfl⟩ := hj
      have := hmemF l hl
      rw [Finset.mem_Ico]; omega
    calc ∑ j ∈ F.image Int.natAbs, z ^ (j + 2)
        ≤ ∑ j ∈ Finset.Ico (h - 1) (N + 1), z ^ (j + 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = z ^ 2 * ∑ j ∈ Finset.Ico (h - 1) (N + 1), z ^ j := by
          rw [Finset.mul_sum]; congr 1; ext j; ring
      _ ≤ z ^ 2 * (z ^ (h - 1) / (1 - z)) := by
          gcongr; exact geom_sum_Ico_le_of_lt_one hz0.le hz1
      _ = z ^ (h + 1) / (1 - z) := by
          rw [show h + 1 = 2 + (h - 1) by omega, pow_add]; ring

end Trunc

/-- `Good m q A B`: `A` and `B` start with `m` minimal match pairs whose truncations are accepted
in turn by the automaton from `q`. -/
def Good {h : ℕ} : ℕ → State h → List Bool → List Bool → Prop
  | 0, _, _, _ => True
  | m + 1, q, A, B => ∃ (c : Bool) (l : ℤ), (matchPair c l).1 <+: A ∧ (matchPair c l).2 <+: B ∧
      ∃ q', delta q (matchPair c (truncIndex h l)) = some q' ∧
        Good m q' (A.drop (matchPair c l).1.length) (B.drop (matchPair c l).2.length)


section Main

variable {h : ℕ}

lemma elim_mul (o : Option (State h)) (v : State h → ℝ) (w : ℝ) :
    o.elim 0 (fun q' => w * v q') = o.elim 0 v * w := by
  cases o <;> simp [mul_comm]

open Classical in
lemma main_bound (hh : 2 ≤ h) (z lam : ℝ) (hz0 : 0 < z) (hz1 : z < 1 / 2) (hlam0 : 0 < lam)
    (S : Set (State h)) (v : State h → ℝ) (hS : IsCertificate delta z lam S v) (μ : ℝ)
    (hμ : 0 < μ) (hμv : ∀ q ∈ S, μ ≤ v q) :
    ∀ m, ∀ q ∈ S, ∀ a b : ℕ,
      μ * z ^ (a + b) * wsum a (fun A => wsum b (fun B => if Good m q A B then 1 else 0)) ≤
        lam ^ m * v q := by
  intro m
  induction m with
  | zero =>
    intro q hq a b
    have e0 : ∀ A B, (if Good 0 q A B then (1:ℝ) else 0) = 1 := fun A B => if_pos trivial
    simp only [e0, wsum_const, pow_zero, one_mul, mul_one]
    have e : z ^ (a + b) * (2 ^ a * 2 ^ b) = (2 * z) ^ (a + b) := by
      rw [mul_pow, pow_add (2:ℝ)]; ring
    have h2 : (2 * z) ^ (a + b) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h3 := hμv q hq
    calc μ * z ^ (a + b) * (2 ^ a * 2 ^ b) = μ * (2 * z) ^ (a + b) := by rw [← e]; ring
      _ ≤ μ * 1 := by gcongr
      _ ≤ v q := by linarith
  | succ m ih =>
    intro q hq a b
    set N : ℕ := a + b with hN
    let F : Bool → ℤ → List Bool → List Bool → ℝ := fun c l A B =>
      if (matchPair c l).1 <+: A ∧ (matchPair c l).2 <+: B ∧
        ∃ q', delta q (matchPair c (truncIndex h l)) = some q' ∧
          Good m q' (A.drop (matchPair c l).1.length) (B.drop (matchPair c l).2.length)
      then 1 else 0
    have hF0 : ∀ c l A B, 0 ≤ F c l A B := by
      intro c l A B; simp only [F]; split_ifs <;> norm_num
    -- step 1: pointwise bound
    have step1 : ∀ A B : List Bool, A.length = a → B.length = b →
        (if Good (m + 1) q A B then (1 : ℝ) else 0) ≤
          ∑ c : Bool, ∑ l ∈ Finset.Icc (-(N : ℤ)) N, F c l A B := by
      intro A B hA hB
      split_ifs with hG
      · obtain ⟨c, l, hu, hw, q', hq', hg⟩ := hG
        have hl := mp_len c l
        have hu' := hu.length_le
        have hw' := hw.length_le
        have hlmem : l ∈ Finset.Icc (-(N : ℤ)) N := by
          rw [Finset.mem_Icc]; omega
        have hFc : F c l A B = 1 := by
          simp only [F]; rw [if_pos ⟨hu, hw, q', hq', hg⟩]
        calc (1 : ℝ) = F c l A B := hFc.symm
          _ ≤ ∑ l ∈ Finset.Icc (-(N : ℤ)) N, F c l A B :=
              Finset.single_le_sum (fun l _ => hF0 c l A B) hlmem
          _ ≤ ∑ c : Bool, ∑ l ∈ Finset.Icc (-(N : ℤ)) N, F c l A B :=
              Finset.single_le_sum (f := fun c => ∑ l ∈ Finset.Icc (-(N : ℤ)) N, F c l A B)
                (fun c _ => Finset.sum_nonneg (fun l _ => hF0 c l A B)) (Finset.mem_univ c)
      · exact Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun l _ => hF0 c l A B))
    -- step 2: sum exchange
    have step2 : wsum a (fun A => wsum b (fun B => if Good (m + 1) q A B then 1 else 0)) ≤
        ∑ c : Bool, ∑ l ∈ Finset.Icc (-(N : ℤ)) N, wsum a (fun A => wsum b (fun B => F c l A B)) := by
      calc _ ≤ wsum a (fun A => wsum b (fun B =>
              ∑ c : Bool, ∑ l ∈ Finset.Icc (-(N : ℤ)) N, F c l A B)) :=
            wsum_mono a _ _ (fun A hA => wsum_mono b _ _ (fun B hB => step1 A B hA hB))
        _ = _ := by
          have e1 : ∀ A, wsum b (fun B => ∑ c : Bool, ∑ l ∈ Finset.Icc (-(N : ℤ)) N, F c l A B) =
              ∑ c : Bool, ∑ l ∈ Finset.Icc (-(N : ℤ)) N, wsum b (fun B => F c l A B) := by
            intro A
            rw [wsum_sum]
            congr 1; ext c
            rw [wsum_sum]
          simp only [e1]
          rw [wsum_sum]
          congr 1; ext c
          rw [wsum_sum]
    -- step 3: each term
    let R : Bool → ℤ → ℝ := fun c l =>
      (delta q (matchPair c (truncIndex h l))).elim 0 (fun q' => z ^ (l.natAbs + 2) * (lam ^ m * v q'))
    have step3 : ∀ c l, μ * z ^ (a + b) * wsum a (fun A => wsum b (fun B => F c l A B)) ≤ R c l := by
      intro c l
      have hmem : (c, truncIndex h l) ∈ inputs h := by
        simp only [inputs, Finset.mem_product, Finset.mem_univ, true_and]
        exact trunc_mem hh l
      cases hd : delta q (matchPair c (truncIndex h l)) with
      | none =>
        have : ∀ A B, F c l A B = 0 := by
          intro A B; simp only [F, hd]; simp
        simp only [this, wsum_zero, mul_zero, R, hd, Option.elim_none, le_refl]
      | some q' =>
        have hq'S : q' ∈ S := hS.closed q hq _ hmem q' hd
        have hvq' := hS.pos q' hq'S
        obtain ⟨u, w, hp⟩ : ∃ u w, matchPair c l = (u, w) := ⟨_, _, rfl⟩
        let g : List Bool → List Bool → ℝ := fun A' B' => if Good m q' A' B' then 1 else 0
        have hFe : ∀ A B, F c l A B =
            if u <+: A then (if w <+: B then g (A.drop u.length) (B.drop w.length) else 0) else 0 := by
          intro A B
          simp only [F, hd, g, hp, Option.some.injEq, exists_eq_left']
          by_cases h1 : u <+: A <;> by_cases h2 : w <+: B <;> simp [h1, h2]
        have hsum : wsum a (fun A => wsum b (fun B => F c l A B)) =
            if u.length ≤ a then (if w.length ≤ b then
              wsum (a - u.length) (fun A' => wsum (b - w.length) (fun B' => g A' B')) else 0) else 0 := by
          simp only [hFe]
          have e1 : ∀ A, wsum b (fun B => if u <+: A then
              (if w <+: B then g (A.drop u.length) (B.drop w.length) else 0) else 0) =
              if u <+: A then (if w.length ≤ b then
                wsum (b - w.length) (fun B' => g (A.drop u.length) B') else 0) else 0 := by
            intro A
            rw [wsum_ite, wsum_prefix w b (fun B' => g (A.drop u.length) B')]
          simp only [e1]
          rw [wsum_prefix u a (fun A' => if w.length ≤ b then
                wsum (b - w.length) (fun B' => g A' B') else 0)]
          split_ifs <;> simp [wsum_zero]
        have hRc : R c l = z ^ (l.natAbs + 2) * (lam ^ m * v q') := by simp only [R, hd, Option.elim_some]
        rw [hsum, hRc]
        have hRnn : 0 ≤ z ^ (l.natAbs + 2) * (lam ^ m * v q') := by positivity
        split_ifs with h1 h2
        · have IH := ih q' hq'S (a - u.length) (b - w.length)
          have hlen := mp_len c l
          simp only [hp] at hlen
          have epow : z ^ (a + b) = z ^ (l.natAbs + 2) * z ^ (a - u.length + (b - w.length)) := by
            rw [← pow_add]; congr 1; omega
          rw [epow]
          calc μ * (z ^ (l.natAbs + 2) * z ^ (a - u.length + (b - w.length))) *
                wsum (a - u.length) (fun A' => wsum (b - w.length) (fun B' => g A' B'))
              = z ^ (l.natAbs + 2) * (μ * z ^ (a - u.length + (b - w.length)) *
                wsum (a - u.length) (fun A' => wsum (b - w.length) (fun B' => g A' B'))) := by ring
            _ ≤ z ^ (l.natAbs + 2) * (lam ^ m * v q') := by gcongr
        · simp only [mul_zero]; exact hRnn
        · simp only [mul_zero]; exact hRnn
    -- step 4: regroup
    have step4 : ∑ c : Bool, ∑ l ∈ Finset.Icc (-(N : ℤ)) N, R c l ≤
        lam ^ m * rowSum delta z v q := by
      let φ : Bool → ℤ → ℝ := fun c l' => (delta q (matchPair c l')).elim 0 v
      have hφ : ∀ c, ∀ l' ∈ Finset.Icc (-((h : ℤ) - 1)) ((h : ℤ) - 1), 0 ≤ φ c l' := by
        intro c l' hl'
        simp only [φ]
        cases hd : delta q (matchPair c l') with
        | none => simp
        | some q' =>
          have hmem : (c, l') ∈ inputs h := by
            simp only [inputs, Finset.mem_product, Finset.mem_univ, true_and]; exact hl'
          exact (hS.pos q' (hS.closed q hq _ hmem q' hd)).le
      have hR : ∀ c l, R c l = lam ^ m * (φ c (truncIndex h l) * z ^ (l.natAbs + 2)) := by
        intro c l
        simp only [R, φ]
        cases delta q (matchPair c (truncIndex h l)) <;> simp; ring
      have hrow : rowSum delta z v q = ∑ c : Bool, ∑ l' ∈ Finset.Icc (-((h : ℤ) - 1)) ((h : ℤ) - 1),
          φ c l' * weight h z l' := by
        simp only [rowSum, inputs, Finset.sum_product, φ, elim_mul]
      rw [hrow, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c _
      simp only [hR]
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hlam0.le m)
      rw [← Finset.sum_fiberwise_of_maps_to (g := truncIndex h)
        (t := Finset.Icc (-((h : ℤ) - 1)) ((h : ℤ) - 1)) (fun l _ => trunc_mem hh l)]
      apply Finset.sum_le_sum
      intro l' hl'
      have e : ∑ l ∈ Finset.Icc (-(N : ℤ)) N with truncIndex h l = l',
          φ c (truncIndex h l) * z ^ (l.natAbs + 2) =
          φ c l' * ∑ l ∈ Finset.Icc (-(N : ℤ)) N with truncIndex h l = l', z ^ (l.natAbs + 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        rw [(Finset.mem_filter.mp hl).2]
      rw [e]
      exact mul_le_mul_of_nonneg_left (fiber_le hh z hz0 (by linarith) N l' hl') (hφ c l' hl')
    calc μ * z ^ (a + b) * wsum a (fun A => wsum b (fun B => if Good (m + 1) q A B then 1 else 0))
        ≤ μ * z ^ (a + b) * ∑ c : Bool, ∑ l ∈ Finset.Icc (-(N : ℤ)) N,
            wsum a (fun A => wsum b (fun B => F c l A B)) :=
          mul_le_mul_of_nonneg_left step2 (by positivity)
      _ = ∑ c : Bool, ∑ l ∈ Finset.Icc (-(N : ℤ)) N,
            μ * z ^ (a + b) * wsum a (fun A => wsum b (fun B => F c l A B)) := by
          rw [Finset.mul_sum]; congr 1; ext c; rw [Finset.mul_sum]
      _ ≤ ∑ c : Bool, ∑ l ∈ Finset.Icc (-(N : ℤ)) N, R c l :=
          Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun l _ => step3 c l))
      _ ≤ lam ^ m * rowSum delta z v q := step4
      _ ≤ lam ^ m * (lam * v q) := mul_le_mul_of_nonneg_left (hS.row_le q hq) (by positivity)
      _ = lam ^ (m + 1) * v q := by ring

end Main


lemma split_sum (n M : ℕ) (x : ℕ → ℝ) (D lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hD : 0 ≤ D) (hx1 : ∀ m, x m ≤ 1) (hx2 : ∀ m, x m ≤ lam ^ m * D) :
    ∑ m ∈ Finset.range n, x m ≤ M + D * lam ^ M / (1 - lam) := by
  have hpos : 0 ≤ D * lam ^ M / (1 - lam) := by
    apply div_nonneg (mul_nonneg hD (pow_nonneg hlam0 M)); linarith
  by_cases hMn : M ≤ n
  · rw [← Finset.sum_range_add_sum_Ico x hMn]
    have e1 : ∑ m ∈ Finset.range M, x m ≤ M := by
      calc ∑ m ∈ Finset.range M, x m ≤ ∑ m ∈ Finset.range M, (1 : ℝ) :=
            Finset.sum_le_sum (fun m _ => hx1 m)
        _ = M := by simp
    have e2 : ∑ m ∈ Finset.Ico M n, x m ≤ D * lam ^ M / (1 - lam) := by
      calc ∑ m ∈ Finset.Ico M n, x m ≤ ∑ m ∈ Finset.Ico M n, lam ^ m * D :=
            Finset.sum_le_sum (fun m _ => hx2 m)
        _ = D * ∑ m ∈ Finset.Ico M n, lam ^ m := by rw [Finset.mul_sum]; congr 1; ext m; ring
        _ ≤ D * (lam ^ M / (1 - lam)) := by
            gcongr; exact geom_sum_Ico_le_of_lt_one hlam0 hlam1
        _ = D * lam ^ M / (1 - lam) := by ring
    linarith
  · have : ∑ m ∈ Finset.range n, x m ≤ n := by
      calc ∑ m ∈ Finset.range n, x m ≤ ∑ m ∈ Finset.range n, (1 : ℝ) :=
            Finset.sum_le_sum (fun m _ => hx1 m)
        _ = n := by simp
    have hnM : (n : ℝ) ≤ M := by exact_mod_cast (by omega : n ≤ M)
    linarith

lemma pow_bound (z lam : ℝ) (hz0 : 0 < z) (hz1 : z < 1 / 2) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (n : ℕ) : lam ^ ⌈2 * Real.log (2 * z) / Real.log lam * n⌉₊ ≤ (2 * z) ^ (2 * n) := by
  have hll : Real.log lam < 0 := Real.log_neg hlam0 hlam1
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h1 := Nat.le_ceil (2 * Real.log (2 * z) / Real.log lam * n)
  have hne : Real.log lam ≠ 0 := hll.ne
  have h2 : 2 * Real.log (2 * z) / Real.log lam * n * Real.log lam = 2 * n * Real.log (2 * z) := by
    calc 2 * Real.log (2 * z) / Real.log lam * n * Real.log lam
        = 2 * Real.log (2 * z) * n * (Real.log lam / Real.log lam) := by ring
      _ = 2 * n * Real.log (2 * z) := by rw [div_self hne]; ring
  have h3 : (⌈2 * Real.log (2 * z) / Real.log lam * n⌉₊ : ℝ) * Real.log lam ≤
      2 * Real.log (2 * z) / Real.log lam * n * Real.log lam :=
    mul_le_mul_of_nonpos_right h1 hll.le
  push_cast
  linarith

open Classical in
theorem core (h : ℕ) (hh : 2 ≤ h) (z lam : ℝ) (hz0 : 0 < z) (hz1 : z < 1 / 2)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (S : Set (State h)) (v : State h → ℝ)
    (hS : IsCertificate delta z lam S v)
    (hcov : ∀ (n : ℕ) (A B : List Bool), A.length = n → B.length = n →
      TernarySync.Alphabet.lcs A B ≤ n ∧
        ∀ m ≤ TernarySync.Alphabet.lcs A B, Good m (startState h) A B)
    (hlim : Filter.Tendsto (fun n : ℕ => expectedLCS n / (n : ℝ)) Filter.atTop (nhds gamma2)) :
    gamma2 ≤ 2 * Real.log (2 * z) / Real.log lam := by
  obtain ⟨q1, hq1, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (· ∈ S)) v
    ⟨startState h, by simp [hS.start_mem]⟩
  have hμ : 0 < v q1 := hS.pos q1 (by simpa using hq1)
  have hμv : ∀ q ∈ S, v q1 ≤ v q := fun q hq => hmin q (by simpa using hq)
  have hv0 : 0 < v (startState h) := hS.pos _ hS.start_mem
  set θ := 2 * Real.log (2 * z) / Real.log lam with hθ
  set K := v (startState h) / v q1 with hK
  have hK0 : 0 ≤ K := by positivity
  have hθ0 : 0 < θ := by
    apply div_pos_of_neg_of_neg
    · have : Real.log (2 * z) < 0 := Real.log_neg (by positivity) (by linarith)
      linarith
    · exact Real.log_neg hlam0 hlam1
  have hbound : ∀ n : ℕ, expectedLCS n ≤ θ * n + 1 + K / (1 - lam) := by
    intro n
    have hsum : (∑ A : Fin n → Bool, ∑ B : Fin n → Bool,
        (TernarySync.Alphabet.lcs (List.ofFn A) (List.ofFn B) : ℝ)) =
        wsum n (fun A => wsum n (fun B => (TernarySync.Alphabet.lcs A B : ℝ))) := by
      calc _ = ∑ A : Fin n → Bool, wsum n (fun B =>
            (TernarySync.Alphabet.lcs (List.ofFn A) B : ℝ)) :=
            Finset.sum_congr rfl (fun A _ =>
              sum_fin_eq_wsum n (fun B => (TernarySync.Alphabet.lcs (List.ofFn A) B : ℝ)))
        _ = _ := sum_fin_eq_wsum n (fun A => wsum n (fun B => (TernarySync.Alphabet.lcs A B : ℝ)))
    let c : ℕ → ℝ := fun m =>
      wsum n (fun A => wsum n (fun B => if Good (m + 1) (startState h) A B then 1 else 0))
    have hpt : ∀ A B : List Bool, A.length = n → B.length = n →
        (TernarySync.Alphabet.lcs A B : ℝ) ≤
          ∑ m ∈ Finset.range n, (if Good (m + 1) (startState h) A B then (1 : ℝ) else 0) := by
      intro A B hA hB
      obtain ⟨hL, hG⟩ := hcov n A B hA hB
      calc (TernarySync.Alphabet.lcs A B : ℝ)
          = ∑ m ∈ Finset.range (TernarySync.Alphabet.lcs A B), (1 : ℝ) := by simp
        _ = ∑ m ∈ Finset.range (TernarySync.Alphabet.lcs A B),
              (if Good (m + 1) (startState h) A B then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl (fun m hm =>
              (if_pos (hG (m + 1) (by rw [Finset.mem_range] at hm; omega))).symm)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hL)
              (fun m _ _ => by split_ifs <;> norm_num)
    have hlcs : wsum n (fun A => wsum n (fun B => (TernarySync.Alphabet.lcs A B : ℝ))) ≤
        ∑ m ∈ Finset.range n, c m := by
      calc _ ≤ wsum n (fun A => wsum n (fun B => ∑ m ∈ Finset.range n,
              (if Good (m + 1) (startState h) A B then (1 : ℝ) else 0))) :=
            wsum_mono n _ _ (fun A hA => wsum_mono n _ _ (fun B hB => hpt A B hA hB))
        _ = _ := by
          have e1 : ∀ A, wsum n (fun B => ∑ m ∈ Finset.range n,
              (if Good (m + 1) (startState h) A B then (1 : ℝ) else 0)) =
              ∑ m ∈ Finset.range n, wsum n (fun B =>
                (if Good (m + 1) (startState h) A B then (1 : ℝ) else 0)) := fun A => wsum_sum _ _ _
          simp only [e1]
          rw [wsum_sum]
    have h4 : (0 : ℝ) < 4 ^ n := by positivity
    have hpow2 : (2 * z) ^ (2 * n) = 4 ^ n * z ^ (n + n) := by
      rw [mul_pow, pow_mul, show n + n = 2 * n by ring]; norm_num
    have hx1 : ∀ m, c m / 4 ^ n ≤ 1 := by
      intro m
      rw [div_le_one h4]
      calc c m ≤ wsum n (fun A => wsum n (fun B => (1 : ℝ))) :=
            wsum_mono n _ _ (fun A _ => wsum_mono n _ _ (fun B _ => by split_ifs <;> norm_num))
        _ = 4 ^ n := by rw [wsum_const, wsum_const]; rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    have hz2 : 0 < (2 * z) ^ (2 * n) := by positivity
    have hx2 : ∀ m, c m / 4 ^ n ≤ lam ^ m * (v (startState h) / (v q1 * (2 * z) ^ (2 * n))) := by
      intro m
      have hmb := main_bound hh z lam hz0 hz1 hlam0 S v hS (v q1) hμ hμv (m + 1) (startState h)
        hS.start_mem n n
      have hl : lam ^ (m + 1) ≤ lam ^ m := pow_le_pow_of_le_one hlam0.le hlam1.le (by omega)
      rw [mul_div_assoc', div_le_div_iff₀ h4 (by positivity)]
      calc c m * (v q1 * (2 * z) ^ (2 * n)) = 4 ^ n * (v q1 * z ^ (n + n) * c m) := by
            rw [hpow2]; ring
        _ ≤ 4 ^ n * (lam ^ (m + 1) * v (startState h)) := by gcongr
        _ ≤ 4 ^ n * (lam ^ m * v (startState h)) := by gcongr
        _ = _ := by ring
    have hc0 : ∀ m, 0 ≤ c m := fun m =>
      wsum_nonneg n _ (fun A => wsum_nonneg n _ (fun B => by split_ifs <;> norm_num))
    set M := ⌈θ * n⌉₊ with hM
    have hsplit := split_sum n M (fun m => c m / 4 ^ n)
      (v (startState h) / (v q1 * (2 * z) ^ (2 * n))) lam hlam0.le hlam1 (by positivity) hx1 hx2
    have hpb := pow_bound z lam hz0 hz1 hlam0 hlam1 n
    rw [← hθ, ← hM] at hpb
    have hD : v (startState h) / (v q1 * (2 * z) ^ (2 * n)) * lam ^ M ≤ K := by
      rw [hK, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hμ]
      calc v (startState h) * lam ^ M * v q1 ≤ v (startState h) * (2 * z) ^ (2 * n) * v q1 := by
            gcongr
        _ = _ := by ring
    have hMb : (M : ℝ) ≤ θ * n + 1 := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ θ * n)
      rw [← hM] at this; linarith
    have hEq : expectedLCS n ≤ ∑ m ∈ Finset.range n, c m / 4 ^ n := by
      unfold expectedLCS
      rw [hsum, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right hlcs h4.le
    have hD' : v (startState h) / (v q1 * (2 * z) ^ (2 * n)) * lam ^ M / (1 - lam) ≤
        K / (1 - lam) := div_le_div_of_nonneg_right hD (by linarith)
    linarith
  have hfin : ∀ n : ℕ, 1 ≤ n → expectedLCS n / n ≤ θ + (1 + K / (1 - lam)) / n := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hnpos, add_mul, div_mul_cancel₀ _ hnpos.ne']
    linarith [hbound n]
  have hg : Filter.Tendsto (fun n : ℕ => θ + (1 + K / (1 - lam)) / n) Filter.atTop
      (nhds (θ + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  have := le_of_tendsto_of_tendsto hlim hg (Filter.eventually_atTop.2 ⟨1, fun n hn => hfin n hn⟩)
  simpa using this

end CS41Aux

open CS23Aux CS31Aux in
theorem cover41 (h : ℕ) (hh : 2 ≤ h) (n : ℕ) (A B : List Bool) (hA : A.length = n)
    (hB : B.length = n) :
    TernarySync.Alphabet.lcs A B ≤ n ∧
      ∀ m ≤ TernarySync.Alphabet.lcs A B, CS41Aux.Good m (startState h) A B := by
  obtain ⟨F0, F1, F2, F3, F4, F5, F6, F7⟩ := canon_facts n A B hA hB
  have hD : diagCells A B = diagonalCells (lcsTable A B) n n := by
    simp only [diagCells, hA, hB]
  have hlenL : (diagCells A B).length = TernarySync.Alphabet.lcs A B := by
    rw [hD, tb_len A B n n (by omega) (by omega)]
    simp only [lcsTable]
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  refine ⟨hA ▸ lcs_le_left A B, ?_⟩
  have hlen : ((canonicalDecomposition A B).map (truncate h)).length =
      (diagCells A B).length := by simp [canonicalDecomposition]
  have hget : ∀ k (hk : k < (diagCells A B).length),
      ((canonicalDecomposition A B).map (truncate h))[k]'(by rw [hlen]; exact hk) =
        truncate h (canonicalPair A B (k + 1)) := by
    intro k hk; simp [canonicalDecomposition]
  have runs := claim31 h hh n A B hA hB
  have key : ∀ r k, k + r ≤ (diagCells A B).length → ∀ q,
      run (startState h) (((canonicalDecomposition A B).map (truncate h)).take k) = some q →
      CS41Aux.Good r q (A.drop (diagCell A B k).1) (B.drop (diagCell A B k).2) := by
    intro r
    induction r with
    | zero => intro k _ q _; exact trivial
    | succ r ih =>
      intro k hk q hq
      obtain ⟨q', hq'⟩ := runs (k + 1) (by omega)
      have hq'run := hq'
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hlen]; omega), Option.toList_some,
        hget k (by omega), run_snoc _ q _ _ hq] at hq'
      obtain ⟨c, l, hcl⟩ := mmp_form _ (F5 (k + 1) (by omega) (by omega))
      rw [hcl, truncate_matchPair] at hq'
      have f3 := F3 (k + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at f3
      have f2 := F2 (k + 1) (by omega) (by omega)
      have hcp : canonicalPair A B (k + 1) =
          ((A.take (diagCell A B (k + 1)).1).drop (diagCell A B k).1,
           (B.take (diagCell A B (k + 1)).2).drop (diagCell A B k).2) := by
        simp [canonicalPair]
      rw [hcp] at hcl
      have hul : ((A.take (diagCell A B (k + 1)).1).drop (diagCell A B k).1).length =
          (diagCell A B (k + 1)).1 - (diagCell A B k).1 := by simp [hA]; omega
      have hwl : ((B.take (diagCell A B (k + 1)).2).drop (diagCell A B k).2).length =
          (diagCell A B (k + 1)).2 - (diagCell A B k).2 := by simp [hB]; omega
      refine ⟨c, l, ?_, ?_, q', hq', ?_⟩
      · rw [← hcl]; dsimp only; rw [List.drop_take]; exact List.take_prefix _ _
      · rw [← hcl]; dsimp only; rw [List.drop_take]; exact List.take_prefix _ _
      · rw [← hcl]
        simp only [hul, hwl, List.drop_drop]
        have e1 : (diagCell A B k).1 + ((diagCell A B (k + 1)).1 - (diagCell A B k).1) =
            (diagCell A B (k + 1)).1 := by omega
        have e2 : (diagCell A B k).2 + ((diagCell A B (k + 1)).2 - (diagCell A B k).2) =
            (diagCell A B (k + 1)).2 := by omega
        have e1' : ((diagCell A B (k + 1)).1 - (diagCell A B k).1) + (diagCell A B k).1 =
            (diagCell A B (k + 1)).1 := by omega
        have e2' : ((diagCell A B (k + 1)).2 - (diagCell A B k).2) + (diagCell A B k).2 =
            (diagCell A B (k + 1)).2 := by omega
        simp only [e1, e2, e1', e2']
        exact ih (k + 1) (by omega) q' hq'run
  intro m hm
  have := key m 0 (by omega) (startState h) (by simp [run])
  simpa [F0] using this

theorem solution (h : ℕ) (hh : 2 ≤ h) (z lam : ℝ) (hz0 : 0 < z) (hz1 : z < 1 / 2)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (S : Set (State h)) (v : State h → ℝ)
    (hS : IsCertificate delta z lam S v) :
    gamma2 ≤ 2 * Real.log (2 * z) / Real.log lam :=
  CS41Aux.core h hh z lam hz0 hz1 hlam0 hlam1 S v hS
    (fun n A B hA hB => cover41 h hh n A B hA hB) gamma2_full.2.1
