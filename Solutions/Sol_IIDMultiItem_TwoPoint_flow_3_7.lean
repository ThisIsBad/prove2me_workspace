import Mathlib
import Definitions.Def_IIDMultiItem_TwoPoint_Flow
import Definitions.Def_IIDMultiItem_TwoPoint_Counts
import Definitions.Def_IIDMultiItem_TwoPoint_CountFlow

open IIDMultiItem.TwoPoint

section F37
variable {m : ℕ}

theorem binPmf_nonneg (N : ℕ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (k : ℕ) : 0 ≤ binPmf N q k := by
  unfold binPmf
  have : 0 ≤ 1 - q := by linarith
  positivity

theorem binGe_nonneg (N : ℕ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (k : ℕ) : 0 ≤ binGe N q k :=
  Finset.sum_nonneg fun _ _ => binPmf_nonneg N q h0 h1 _

theorem binGt_eq (N : ℕ) (q : ℝ) (r : ℕ) : binGt N q r = binGe N q (r + 1) := rfl

theorem binGe_zero (N : ℕ) (q : ℝ) : binGe N q 0 = 1 := by
  unfold binGe binPmf
  have h := add_pow q (1 - q) N
  rw [add_sub_cancel, one_pow] at h
  refine Eq.trans ?_ h.symm
  simp only [Nat.zero_le, Finset.filter_true]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem binGe_succ (N : ℕ) (q : ℝ) (r : ℕ) (hr : r ≤ N) :
    binGe N q r = binPmf N q r + binGe N q (r + 1) := by
  unfold binGe
  have : (Finset.range (N + 1)).filter (fun k => r ≤ k) =
      insert r ((Finset.range (N + 1)).filter (fun k => r + 1 ≤ k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp)]

theorem binGe_top (N : ℕ) (q : ℝ) : binGe N q (N + 1) = 0 := by
  unfold binGe
  rw [Finset.filter_false_of_mem, Finset.sum_empty]
  intro k hk
  have := Finset.mem_range.1 hk
  omega

theorem ic_insert (p : ℝ) (H S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S) :
    countIC p H (insert j S) S =
      if j ∉ H then weightD p H (insert j S)
      else if S ⊆ H then mass p H (insert j S) / ((insert j S).card : ℝ) else 0 := by
  have h1 : insert j S \ S = {j} := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h2⟩
      · exact h
      · exact absurd h h2
    · rintro rfl; exact ⟨Or.inl rfl, hj⟩
  unfold countIC
  rw [if_pos ⟨Finset.subset_insert _ _, by rw [h1, Finset.card_singleton]⟩, h1]
  by_cases hH : j ∈ H
  · rw [if_neg (show ¬ Disjoint {j} H by simpa using hH), if_neg (not_not.2 hH)]
    by_cases hS : S ⊆ H
    · rw [if_pos hS, if_pos (Finset.insert_subset hH hS)]
    · rw [if_neg hS, if_neg (fun h => hS ((Finset.subset_insert _ _).trans h))]
  · rw [if_pos (by simpa using hH), if_pos hH]

theorem ic_erase (p : ℝ) (H S : Finset (Fin m)) (j : Fin m) (hj : j ∈ S) :
    countIC p H S (S.erase j) =
      if j ∉ H then weightD p H S
      else if S ⊆ H then mass p H S / (S.card : ℝ) else 0 := by
  have := ic_insert p H (S.erase j) j (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at this
  rw [this]
  by_cases hH : j ∈ H
  · rw [if_neg (not_not.2 hH), if_neg (not_not.2 hH)]
    by_cases hS : S ⊆ H
    · rw [if_pos hS, if_pos ((Finset.erase_subset _ _).trans hS)]
    · rw [if_neg hS, if_neg]
      intro h
      apply hS
      rw [← Finset.insert_erase hj]
      exact Finset.insert_subset hH h
  · rw [if_pos hH, if_pos hH]

theorem ic_ne_zero (p : ℝ) (H S' S : Finset (Fin m)) (h : countIC p H S' S ≠ 0) :
    ∃ j, j ∉ S ∧ S' = insert j S := by
  unfold countIC at h
  by_cases hc : S ⊆ S' ∧ (S' \ S).card = 1
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hc.2
    have hjm : j ∈ S' \ S := by rw [hj]; exact Finset.mem_singleton_self j
    refine ⟨j, (Finset.mem_sdiff.1 hjm).2, ?_⟩
    rw [Finset.insert_eq, ← hj, Finset.sdiff_union_of_subset hc.1]
  · rw [if_neg hc] at h; exact absurd rfl h

theorem in_sum (p : ℝ) (H S : Finset (Fin m)) (g : Finset (Fin m) → ℝ) :
    ∑ S', countIC p H S' S * g S' =
      ∑ j ∈ Finset.univ \ S, countIC p H (insert j S) S * g (insert j S) := by
  have hinj : Set.InjOn (fun j => insert j S) ((Finset.univ \ S : Finset (Fin m)) : Set (Fin m)) := by
    intro j hj k hk h
    have hj' : j ∉ S := by simpa using hj
    have : j ∈ insert k S := by
      have h' : insert j S = insert k S := h
      rw [← h']; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 this with h | h
    · exact h
    · exact absurd h hj'
  rw [← Finset.sum_image (f := fun S' => countIC p H S' S * g S') hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S' _ hS' => ?_
  by_contra hne
  obtain ⟨j, hj, rfl⟩ := ic_ne_zero p H S' S (left_ne_zero_of_mul hne)
  exact hS' (Finset.mem_image.2 ⟨j, by simpa using hj, rfl⟩)

theorem out_sum (p : ℝ) (H S : Finset (Fin m)) :
    ∑ S', countIC p H S S' = ∑ j ∈ S, countIC p H S (S.erase j) := by
  have hinj : Set.InjOn (fun j => S.erase j) (S : Set (Fin m)) := Finset.erase_injOn S
  rw [← Finset.sum_image (f := fun S' => countIC p H S S') hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S' _ hS' => ?_
  by_contra hne
  obtain ⟨j, hj, rfl⟩ := ic_ne_zero p H S S' hne
  exact hS' (Finset.mem_image.2 ⟨j, Finset.mem_insert_self _ _, Finset.erase_insert hj⟩)

theorem fH_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H Q : Finset (Fin m)) : 0 < fH p H Q := by
  unfold fH
  have : 0 < 1 - p := by linarith
  positivity

theorem massAux_nonneg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H : Finset (Fin m)) (k : ℕ) :
    ∀ Q, 0 ≤ massAux p H k Q := by
  induction k with
  | zero => intro Q; exact (fH_pos p hp0 hp1 H Q).le
  | succ k ih =>
    intro Q
    unfold massAux
    exact add_nonneg (fH_pos p hp0 hp1 H Q).le
      (Finset.sum_nonneg fun j _ => div_nonneg (ih _) (Nat.cast_nonneg _))

theorem mass_eq (p : ℝ) (H Q : Finset (Fin m)) :
    mass p H Q = fH p H Q + ∑ j ∈ H \ Q, mass p H (insert j Q) / ((insert j Q).card : ℝ) := by
  unfold mass
  rcases h : (H \ Q).card with _ | k
  · rw [Finset.card_eq_zero.1 h, Finset.sum_empty, add_zero]; rfl
  · rw [massAux]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have : (H \ insert j Q).card = k := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem hj, h]; rfl
    rw [this]

theorem weightD_nonneg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H S : Finset (Fin m)) :
    0 ≤ weightD p H S := by
  unfold weightD
  exact div_nonneg (mul_nonneg (fH_pos p hp0 hp1 _ _).le
    (binGe_nonneg _ _ (by linarith) (by linarith) _)) (by positivity)

theorem ic_nonneg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H S' S : Finset (Fin m)) :
    0 ≤ countIC p H S' S := by
  unfold countIC
  split_ifs
  · exact weightD_nonneg p hp0 hp1 H S'
  · exact div_nonneg (massAux_nonneg p hp0 hp1 H _ _) (Nat.cast_nonneg _)
  · exact le_rfl
  · exact le_rfl

theorem pmf_split (p : ℝ) (H S : Finset (Fin m)) :
    setPmf p m S = fH p H (S ∩ H) *
      ((1 - p) ^ (S \ H).card * p ^ ((Finset.univ \ H).card - (S \ H).card)) := by
  have h1 : (S ∩ H).card + (S \ H).card = S.card := Finset.card_inter_add_card_sdiff S H
  have h2 : H.card + (Finset.univ \ H).card = m := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have h3 : (S ∩ H).card ≤ H.card := Finset.card_le_card Finset.inter_subset_right
  have h4 : (S \ H).card ≤ (Finset.univ \ H).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
  unfold setPmf fH
  rw [show m - S.card = (H.card - (S ∩ H).card) + ((Finset.univ \ H).card - (S \ H).card) by omega,
    ← h1, pow_add, pow_add]
  ring

theorem weightD_insert (p : ℝ) (H S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S) (hH : j ∉ H) :
    ((Finset.univ \ H).card - (S \ H).card : ℕ) * weightD p H (insert j S) =
      fH p H (S ∩ H) * binGe (Finset.univ \ H).card (1 - p) ((S \ H).card + 1) /
        ((Finset.univ \ H).card.choose (S \ H).card : ℝ) := by
  have h1 : insert j S ∩ H = S ∩ H := Finset.insert_inter_of_notMem hH
  have h2 : (insert j S \ H).card = (S \ H).card + 1 := by
    rw [Finset.insert_sdiff_of_notMem _ hH, Finset.card_insert_of_notMem]
    exact fun h => hj (Finset.mem_sdiff.1 h).1
  have h4 : (S \ H).card + 1 ≤ (Finset.univ \ H).card := by
    rw [← h2]
    exact Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
  unfold weightD
  rw [h1, h2]
  set d := (Finset.univ \ H).card
  set r := (S \ H).card
  have hc := Nat.choose_succ_right_eq d r
  have hc' : ((d.choose (r + 1) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) =
      (d.choose r : ℝ) * ((d - r : ℕ) : ℝ) := by exact_mod_cast hc
  have p1 : (0 : ℝ) < (d.choose (r + 1) : ℕ) := by exact_mod_cast Nat.choose_pos h4
  have p2 : (0 : ℝ) < (d.choose r : ℕ) := by exact_mod_cast Nat.choose_pos (by omega : r ≤ d)
  have p3 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  rw [mul_comm ((r + 1 : ℕ) : ℝ), hc']
  have p4 : (0 : ℝ) < ((d - r : ℕ) : ℝ) := by
    have : 0 < d - r := by omega
    exact_mod_cast this
  field_simp

theorem in_total (p : ℝ) (H S : Finset (Fin m)) :
    ∑ S', countIC p H S' S =
      fH p H (S ∩ H) * binGe (Finset.univ \ H).card (1 - p) ((S \ H).card + 1) /
        ((Finset.univ \ H).card.choose (S \ H).card : ℝ) +
      if S ⊆ H then ∑ j ∈ H \ S, mass p H (insert j S) / ((insert j S).card : ℝ) else 0 := by
  have h0 := in_sum p H S (fun _ => 1)
  simp only [mul_one] at h0
  rw [h0]
  have hsplit : (Finset.univ \ S : Finset (Fin m)) =
      ((Finset.univ \ H) \ (S \ H)) ∪ (H \ S) := by
    ext j; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
  have hdis : Disjoint ((Finset.univ \ H) \ (S \ H)) (H \ S) := by
    rw [Finset.disjoint_left]; intro j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  rw [hsplit, Finset.sum_union hdis]
  have hsub : S \ H ⊆ Finset.univ \ H := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
  congr 1
  · rcases ((Finset.univ \ H) \ (S \ H)).eq_empty_or_nonempty with he | ⟨j0, hj0⟩
    · rw [he, Finset.sum_empty]
      have : (S \ H).card = (Finset.univ \ H).card := by
        rw [Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.1 he)]
      rw [this, binGe_top]; simp
    · have hmem : ∀ j ∈ (Finset.univ \ H) \ (S \ H), j ∉ S ∧ j ∉ H := by
        intro j; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      have hconst : ∀ j ∈ (Finset.univ \ H) \ (S \ H),
          countIC p H (insert j S) S = weightD p H (insert j0 S) := by
        intro j hj
        obtain ⟨a1, a2⟩ := hmem j hj
        obtain ⟨b1, b2⟩ := hmem j0 hj0
        rw [ic_insert p H S j a1, if_pos a2]
        unfold weightD
        rw [Finset.insert_inter_of_notMem a2, Finset.insert_inter_of_notMem b2,
          Finset.insert_sdiff_of_notMem _ a2, Finset.insert_sdiff_of_notMem _ b2,
          Finset.card_insert_of_notMem (fun h => a1 (Finset.mem_sdiff.1 h).1),
          Finset.card_insert_of_notMem (fun h => b1 (Finset.mem_sdiff.1 h).1)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff_of_subset hsub]
      obtain ⟨b1, b2⟩ := hmem j0 hj0
      exact weightD_insert p H S j0 b1 b2
  · split_ifs with hS
    · refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hj
      rw [ic_insert p H S j a2, if_neg (not_not.2 a1), if_pos hS]
    · refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hj
      rw [ic_insert p H S j a2, if_neg (not_not.2 a1), if_neg hS]

theorem out_total (p : ℝ) (H S : Finset (Fin m)) (hS : S ≠ ∅) :
    ∑ S', countIC p H S S' =
      if S ⊆ H then mass p H S else
        fH p H (S ∩ H) * binGe (Finset.univ \ H).card (1 - p) (S \ H).card /
          ((Finset.univ \ H).card.choose (S \ H).card : ℝ) := by
  rw [out_sum]
  split_ifs with h
  · have : ∀ j ∈ S, countIC p H S (S.erase j) = mass p H S / (S.card : ℝ) := by
      intro j hj
      rw [ic_erase p H S j hj, if_neg (not_not.2 (h hj)), if_pos h]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have : (S.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hS))
    field_simp
  · have hne : (S \ H).card ≠ 0 := by
      rw [Finset.card_ne_zero, Finset.nonempty_iff_ne_empty]
      exact fun h' => h (Finset.sdiff_eq_empty_iff_subset.1 h')
    have hne' : ((S \ H).card : ℝ) ≠ 0 := by exact_mod_cast hne
    rw [← Finset.sum_inter_add_sum_sdiff S H]
    rw [Finset.sum_eq_zero, zero_add]
    · have : ∀ j ∈ S \ H, countIC p H S (S.erase j) = weightD p H S := by
        intro j hj
        obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hj
        rw [ic_erase p H S j a1, if_pos a2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      unfold weightD
      have hsub : S \ H ⊆ Finset.univ \ H :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      have p2 : (((Finset.univ \ H).card.choose (S \ H).card : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Finset.card_le_card hsub)).ne'
      field_simp
    · intro j hj
      obtain ⟨a1, a2⟩ := Finset.mem_inter.1 hj
      rw [ic_erase p H S j a1, if_neg (not_not.2 a2), if_neg h]

theorem flow_cons (p : ℝ) (H S : Finset (Fin m)) (hS : S ≠ ∅) :
    ∑ S', countIC p H S S' = setPmf p m S + ∑ S', countIC p H S' S := by
  have hsub : S \ H ⊆ Finset.univ \ H := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
  have hle := Finset.card_le_card hsub
  have p2 : (((Finset.univ \ H).card.choose (S \ H).card : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hle).ne'
  have hb := binGe_succ (Finset.univ \ H).card (1 - p) (S \ H).card hle
  unfold binPmf at hb
  rw [sub_sub_cancel] at hb
  rw [out_total p H S hS, in_total, pmf_split p H S]
  split_ifs with h
  · have h0 : (S \ H).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact h
    have h1 : S ∩ H = S := Finset.inter_eq_left.2 h
    rw [h0, binGe_zero] at hb
    rw [h0, h1, mass_eq p H S]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero, div_one]
      at hb ⊢
    linear_combination (fH p H S) * hb
  · rw [hb, add_zero]
    field_simp

theorem flow37 (a b p : ℝ) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (H : Finset (Fin m)) :
    (countFlow p m H).IsFlow (twoPoint a b p m) ∧
    ∀ (S : Finset (Fin m)) (j : Fin m),
      (j ∈ S → (countFlow p m H).virtualValue (twoPoint a b p m) S j = b) ∧
      (j ∉ S → j ∉ H → (countFlow p m H).virtualValue (twoPoint a b p m) S j =
        phi a b p ((Finset.univ \ H).card - (S \ H).card) (S \ H).card) ∧
      (j ∉ S → j ∈ H → (countFlow p m H).virtualValue (twoPoint a b p m) S j ≤ a) := by
  have hq : 0 < 1 - p := by linarith
  have hpmf : ∀ S : Finset (Fin m), 0 < setPmf p m S := by
    intro S; unfold setPmf; positivity
  refine ⟨⟨fun S' S => ic_nonneg p hp0 hp1 H S' S, ?_, ?_⟩, ?_⟩
  · intro S
    simp only [countFlow]
    split_ifs
    · exact add_nonneg (hpmf _).le (Finset.sum_nonneg fun j _ => ic_nonneg p hp0 hp1 H _ _)
    · exact le_rfl
  · intro S
    simp only [countFlow, twoPoint]
    by_cases hS : S = ∅
    · subst hS
      rw [if_pos rfl, out_sum, Finset.sum_empty, zero_add]
      congr 1
      have h0 := in_sum p H ∅ (fun _ => 1)
      simp only [mul_one, Finset.sdiff_empty, insert_empty_eq] at h0
      exact h0.symm
    · rw [if_neg hS, add_zero]
      exact flow_cons p H S hS
  · intro S j
    have hv : (countFlow p m H).virtualValue (twoPoint a b p m) S j =
        setVal a b S j - 1 / setPmf p m S *
          ∑ k ∈ Finset.univ \ S, countIC p H (insert k S) S *
            (setVal a b (insert k S) j - setVal a b S j) := by
      unfold Flow.virtualValue
      simp only [countFlow, twoPoint]
      rw [in_sum p H S (fun S' => setVal a b S' j - setVal a b S j)]
    have hout : j ∉ S → (countFlow p m H).virtualValue (twoPoint a b p m) S j =
        a - 1 / setPmf p m S * (countIC p H (insert j S) S * (b - a)) := by
      intro hj
      rw [hv, Finset.sum_eq_single_of_mem j (by simpa using hj)]
      · simp [setVal, hj]
      · intro k _ hk
        simp [setVal, hj, Ne.symm hk]
    refine ⟨fun hj => ?_, fun hj hH => ?_, fun hj hH => ?_⟩
    · rw [hv, Finset.sum_eq_zero]
      · simp [setVal, hj]
      · intro k _
        simp [setVal, hj]
    · rw [hout hj, ic_insert p H S j hj, if_pos hH, pmf_split p H S]
      have key := weightD_insert p H S j hj hH
      have hF := fH_pos p hp0 hp1 H (S ∩ H)
      have h2 : (S \ H).card + 1 ≤ (Finset.univ \ H).card := by
        rw [← Finset.card_insert_of_notMem (a := j) (s := S \ H)
          (fun h => hj (Finset.mem_sdiff.1 h).1)]
        refine Finset.card_le_card (Finset.insert_subset (by simpa using hH) ?_)
        exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      set d := (Finset.univ \ H).card
      set r := (S \ H).card
      have p2 : (0 : ℝ) < (d.choose r : ℕ) := by
        exact_mod_cast Nat.choose_pos (by omega : r ≤ d)
      have p4 : (0 : ℝ) < ((d - r : ℕ) : ℝ) := by
        have : 0 < d - r := by omega
        exact_mod_cast this
      unfold phi binPmf
      rw [if_neg (by omega : d - r ≠ 0), Nat.sub_add_cancel (by omega : r ≤ d), binGt_eq,
        sub_sub_cancel]
      have hw : weightD p H (insert j S) =
          fH p H (S ∩ H) * binGe d (1 - p) (r + 1) / (d.choose r : ℝ) / ((d - r : ℕ) : ℝ) := by
        rw [← key]; field_simp
      rw [hw]
      field_simp
    · rw [hout hj]
      have h1 := ic_nonneg p hp0 hp1 H (insert j S) S
      have h2 := hpmf S
      have h3 : 0 < b - a := sub_pos.2 hab
      have : 0 ≤ 1 / setPmf p m S * (countIC p H (insert j S) S * (b - a)) := by positivity
      linarith

end F37

theorem solution (a b p : ℝ) (ha : 0 < a) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (H : Finset (Fin m)) :
    (countFlow p m H).IsFlow (twoPoint a b p m) ∧
    ∀ (S : Finset (Fin m)) (j : Fin m),
      (j ∈ S → (countFlow p m H).virtualValue (twoPoint a b p m) S j = b) ∧
      (j ∉ S → j ∉ H → (countFlow p m H).virtualValue (twoPoint a b p m) S j =
        phi a b p ((Finset.univ \ H).card - (S \ H).card) (S \ H).card) ∧
      (j ∉ S → j ∈ H → (countFlow p m H).virtualValue (twoPoint a b p m) S j ≤ a) :=
  flow37 a b p hab hp0 hp1 m H
