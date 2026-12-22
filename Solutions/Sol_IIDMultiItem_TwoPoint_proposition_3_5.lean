import Mathlib
import Definitions.Def_IIDMultiItem_TwoPoint_Model
import Definitions.Def_IIDMultiItem_TwoPoint_Counts
import Definitions.Def_IIDMultiItem_TwoPoint_Auction

open IIDMultiItem.TwoPoint

section L32
variable {n m : ℕ}

theorem mem_oppHigh (S : Fin n → Finset (Fin m)) (i : Fin n) (j : Fin m) :
    j ∈ oppHigh S i ↔ ∃ ℓ, ℓ ≠ i ∧ j ∈ S ℓ := by
  simp [oppHigh]

theorem mem_oppLow (S : Fin n → Finset (Fin m)) (i : Fin n) (j : Fin m) :
    j ∈ oppLow S i ↔ ∀ ℓ, ℓ ≠ i → j ∉ S ℓ := by
  simp [oppLow, oppHigh]

theorem mem_excl (S : Fin n → Finset (Fin m)) (i : Fin n) (j : Fin m) :
    j ∈ excl S i ↔ j ∈ S i ∧ ∀ ℓ, ℓ ≠ i → j ∉ S ℓ := by
  simp [excl]

theorem mem_allLow (S : Fin n → Finset (Fin m)) (j : Fin m) :
    j ∈ allLow S ↔ ∀ ℓ, j ∉ S ℓ := by
  simp [allLow]

theorem excl_eq (S : Fin n → Finset (Fin m)) (i : Fin n) (Q T : Finset (Fin m))
    (hQ : Q ⊆ oppHigh S i) (hT : T ⊆ oppLow S i) :
    excl (Function.update S i (Q ∪ T)) i = T := by
  ext j
  rw [mem_excl, Function.update_self, Finset.mem_union]
  constructor
  · rintro ⟨h | h, h2⟩
    · obtain ⟨ℓ, hℓ, hj⟩ := (mem_oppHigh S i j).1 (hQ h)
      have := h2 ℓ hℓ
      rw [Function.update_of_ne hℓ] at this
      exact absurd hj this
    · exact h
  · intro h
    refine ⟨Or.inr h, fun ℓ hℓ => ?_⟩
    rw [Function.update_of_ne hℓ]
    exact (mem_oppLow S i j).1 (hT h) ℓ hℓ

theorem allLow_eq (S : Fin n → Finset (Fin m)) (i : Fin n) (Q T : Finset (Fin m))
    (hQ : Q ⊆ oppHigh S i) :
    allLow (Function.update S i (Q ∪ T)) = oppLow S i \ T := by
  ext j
  rw [mem_allLow, Finset.mem_sdiff, mem_oppLow]
  constructor
  · intro h
    refine ⟨fun ℓ hℓ => ?_, fun hj => ?_⟩
    · have := h ℓ
      rwa [Function.update_of_ne hℓ] at this
    · have := h i
      rw [Function.update_self] at this
      exact this (Finset.mem_union_right _ hj)
  · rintro ⟨h1, h2⟩ ℓ
    by_cases hℓ : ℓ = i
    · subst hℓ
      rw [Function.update_self, Finset.mem_union, not_or]
      refine ⟨fun hj => ?_, h2⟩
      obtain ⟨k, hk, hj'⟩ := (mem_oppHigh S ℓ j).1 (hQ hj)
      exact h1 k hk hj'
    · rw [Function.update_of_ne hℓ]
      exact h1 ℓ hℓ

theorem excl_opp (S : Fin n → Finset (Fin m)) (i : Fin n) (Q T : Finset (Fin m))
    (hT : T ⊆ oppLow S i) (ℓ : Fin n) (hℓ : ℓ ≠ i) :
    excl (Function.update S i (Q ∪ T)) ℓ = onlyOpp S i ℓ \ Q := by
  ext j
  rw [mem_excl, Function.update_of_ne hℓ]
  simp only [onlyOpp, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
    and_true, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun k hk hj => ?_⟩, fun hj => ?_⟩
    · have := h2 k hk.1
      rw [Function.update_of_ne hk.2] at this
      exact this hj
    · have := h2 i hℓ.symm
      rw [Function.update_self] at this
      exact this (Finset.mem_union_left _ hj)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun k hk => ?_⟩
    by_cases hki : k = i
    · subst hki
      rw [Function.update_self, Finset.mem_union, not_or]
      exact ⟨h3, fun hj => (mem_oppLow S k j).1 (hT hj) ℓ hℓ h1⟩
    · rw [Function.update_of_ne hki]
      exact h2 k ⟨hk, hki⟩

theorem low_add (S : Fin n → Finset (Fin m)) (i : Fin n) (Q T : Finset (Fin m))
    (hQ : Q ⊆ oppHigh S i) (hT : T ⊆ oppLow S i) :
    numLow (Function.update S i (Q ∪ T)) + exclCount (Function.update S i (Q ∪ T)) i =
      (oppLow S i).card := by
  unfold numLow exclCount
  rw [allLow_eq S i Q T hQ, excl_eq S i Q T hQ hT]
  exact Finset.card_sdiff_add_card_eq_card hT

theorem Theta_eq (θ : ℕ → ℤ) (S : Fin n → Finset (Fin m)) (i : Fin n) (Q T : Finset (Fin m))
    (hQ : Q ⊆ oppHigh S i) (hT : T ⊆ oppLow S i) :
    Theta θ (Function.update S i (Q ∪ T)) i = ThetaQ θ S i Q := by
  unfold Theta ThetaQ
  congr 1
  rw [low_add S i Q T hQ hT]
  congr 1
  refine Finset.image_congr fun ℓ hℓ => ?_
  have hℓ' : ℓ ≠ i := by simpa using hℓ
  simp only [exclCount]
  rw [excl_opp S i Q T hT ℓ hℓ']

theorem Theta_le_iff (θ : ℕ → ℤ) (S : Fin n → Finset (Fin m)) (i : Fin n) (z : ℤ) :
    Theta θ S i ≤ z ↔ θ (numLow S + exclCount S i) ≤ z ∧
      ∀ ℓ, ℓ ≠ i → (exclCount S ℓ : ℤ) + (if ℓ < i then 1 else 0) ≤ z := by
  unfold Theta
  rw [Finset.max'_le_iff]
  simp

theorem getsLow_iff (θ : ℕ → ℤ) (S : Fin n → Finset (Fin m)) (i : Fin n) :
    GetsLow θ S i ↔ Theta θ S i ≤ exclCount S i := by
  rw [Theta_le_iff, GetsLow, and_comm]
  refine and_congr_right fun _ => ?_
  unfold IsFirst RankedBefore
  refine forall_congr' fun ℓ => ?_
  constructor
  · intro h hℓ
    push Not at h
    obtain ⟨h1, h2⟩ := h
    split_ifs with hl
    · have : exclCount S ℓ ≠ exclCount S i := fun he => absurd hl (not_lt.2 (h2 he))
      omega
    · omega
  · intro h
    by_cases hℓ : ℓ = i
    · subst hℓ; simp
    · have := h hℓ
      rintro (h1 | ⟨h1, h2⟩)
      · split_ifs at this <;> omega
      · rw [if_pos h2] at this; omega

theorem sum_setVal_sub (a b : ℝ) (S A : Finset (Fin m)) :
    ∑ j ∈ A, setVal a b S j = a * A.card + (b - a) * (A ∩ S).card := by
  unfold setVal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_mem_eq_inter]
  ring

theorem lem32 (a b : ℝ) (θ : ℕ → ℤ)
    (S : Fin n → Finset (Fin m)) (i : Fin n) :
    (∀ Q T : Finset (Fin m), Q ⊆ oppHigh S i → T ⊆ oppLow S i →
      let S' := Function.update S i (Q ∪ T)
      ((T.card : ℤ) < ThetaQ θ S i Q →
        alloc θ S' i = T ∪ (Q ∩ unclaimed S' i) ∧
        payment a b θ S' i = b * (alloc θ S' i).card) ∧
      (ThetaQ θ S i Q ≤ (T.card : ℤ) →
        alloc θ S' i = oppLow S i ∪ Q ∧
        payment a b θ S' i =
          a * (oppLow S i).card + b * Q.card + (b - a) * (ThetaQ θ S i Q : ℝ))) ∧
    ∀ Q Q' : Finset (Fin m), Q ⊆ oppHigh S i → Q' ⊆ oppHigh S i →
      ThetaQ θ S i Q ≤ ThetaQ θ S i Q' + ((Q' \ Q).card : ℤ) := by
  constructor
  · intro Q T hQ hT S'
    have hTh : Theta θ S' i = ThetaQ θ S i Q := Theta_eq θ S i Q T hQ hT
    have hE : exclCount S' i = T.card := by
      simp only [exclCount, S']; rw [excl_eq S i Q T hQ hT]
    have hSi : S' i = Q ∪ T := Function.update_self ..
    have hG := getsLow_iff θ S' i
    rw [hTh, hE] at hG
    constructor
    · intro hlt
      have hA : alloc θ S' i = T ∪ (Q ∩ unclaimed S' i) := by
        unfold alloc
        rw [if_neg (fun h => absurd (hG.1 h) (not_le.2 hlt)), Finset.union_empty, hSi,
          Finset.union_inter_distrib_right, Finset.union_comm]
        congr 1
        rw [Finset.inter_eq_left]
        intro j hj
        simp only [unclaimed, Finset.mem_filter, Finset.mem_univ, true_and]
        intro ℓ hℓ
        have hne : ℓ ≠ i := by
          rintro rfl
          simp [RankedBefore] at hℓ
        simp only [S']
        rw [Function.update_of_ne hne]
        exact (mem_oppLow S i j).1 (hT hj) ℓ hne
      refine ⟨hA, ?_⟩
      unfold payment
      rw [hTh, hE, max_eq_right (by omega), sum_setVal_sub]
      have hsub : alloc θ S' i ∩ S' i = alloc θ S' i := by
        rw [Finset.inter_eq_left, hA, hSi]
        exact Finset.union_subset Finset.subset_union_right
          (Finset.inter_subset_left.trans Finset.subset_union_left)
      rw [hsub]
      push_cast
      ring
    · intro hle
      have hg : GetsLow θ S' i := hG.2 hle
      have hU : unclaimed S' i = Finset.univ := by
        ext j
        simp only [unclaimed, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact fun ℓ hℓ => absurd hℓ (hg.1 ℓ)
      have hA : alloc θ S' i = oppLow S i ∪ Q := by
        unfold alloc
        rw [if_pos hg, hU, Finset.inter_univ, hSi]
        simp only [S']
        rw [allLow_eq S i Q T hQ]
        rw [Finset.union_assoc, Finset.union_sdiff_of_subset hT, Finset.union_comm]
      refine ⟨hA, ?_⟩
      have hdis : Disjoint (oppLow S i) Q :=
        Finset.disjoint_of_subset_right hQ Finset.sdiff_disjoint
      have hdisT : Disjoint Q T := (Finset.disjoint_of_subset_left hT hdis).symm
      unfold payment
      rw [hTh, hE, max_eq_left (by omega), sum_setVal_sub, hA, hSi]
      have hint : (oppLow S i ∪ Q) ∩ (Q ∪ T) = Q ∪ T := by
        rw [Finset.inter_eq_right]
        exact Finset.union_subset Finset.subset_union_right (hT.trans Finset.subset_union_left)
      rw [hint, Finset.card_union_of_disjoint hdis, Finset.card_union_of_disjoint hdisT]
      push_cast
      ring
  · intro Q Q' _ _
    unfold ThetaQ
    rw [Finset.max'_le_iff]
    intro y hy
    rw [Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨ℓ, hℓ, rfl⟩
    · have := Finset.le_max' _ _ (Finset.mem_insert_self (θ (oppLow S i).card)
        ((Finset.univ.erase i).image
          (fun ℓ => ((onlyOpp S i ℓ \ Q').card : ℤ) + if ℓ < i then 1 else 0)))
      have h0 : (0 : ℤ) ≤ ((Q' \ Q).card : ℤ) := by positivity
      linarith
    · have := Finset.le_max' _ _ (Finset.mem_insert_of_mem (b := θ (oppLow S i).card)
        (Finset.mem_image_of_mem
          (fun ℓ => ((onlyOpp S i ℓ \ Q').card : ℤ) + if ℓ < i then 1 else 0) hℓ))
      have hc : (onlyOpp S i ℓ \ Q).card ≤ (onlyOpp S i ℓ \ Q').card + (Q' \ Q).card := by
        refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
        intro j hj
        simp only [Finset.mem_union, Finset.mem_sdiff] at hj ⊢
        tauto
      have hc' : ((onlyOpp S i ℓ \ Q).card : ℤ) ≤
        (onlyOpp S i ℓ \ Q').card + (Q' \ Q).card := by exact_mod_cast hc
      linarith


theorem ranked_total (S : Fin n → Finset (Fin m)) (i i' : Fin n) (h : i ≠ i') :
    RankedBefore S i i' ∨ RankedBefore S i' i := by
  unfold RankedBefore
  rcases lt_trichotomy (exclCount S i) (exclCount S i') with h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · rcases lt_or_gt_of_ne h with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inl (Or.inl h1)

theorem alloc_disj (θ : ℕ → ℤ) (S : Fin n → Finset (Fin m)) (i i' : Fin n) (j : Fin m)
    (h : RankedBefore S i i') (h1 : j ∈ alloc θ S i) (h2 : j ∈ alloc θ S i') : False := by
  unfold alloc at h1 h2
  rw [Finset.mem_union, Finset.mem_inter] at h1 h2
  rcases h2 with ⟨h2, h3⟩ | h2
  · simp only [unclaimed, Finset.mem_filter, Finset.mem_univ, true_and] at h3
    rcases h1 with ⟨h1, -⟩ | h1
    · exact h3 i h h1
    · split_ifs at h1 with hg
      · exact (mem_allLow S j).1 h1 i' h2
      · simp at h1
  · split_ifs at h2 with hg
    · exact hg.1 i h
    · simp at h2

theorem sum_alloc (a b : ℝ) (w A : Finset (Fin m)) :
    ∑ j, setVal a b w j * (if j ∈ A then (1 : ℝ) else 0) =
      a * A.card + (b - a) * (A ∩ w).card := by
  rw [← sum_setVal_sub]
  simp

theorem split_type (S : Fin n → Finset (Fin m)) (i : Fin n) (w : Finset (Fin m)) :
    (w ∩ oppHigh S i) ⊆ oppHigh S i ∧ (w ∩ oppLow S i) ⊆ oppLow S i ∧
      (w ∩ oppHigh S i) ∪ (w ∩ oppLow S i) = w := by
  refine ⟨Finset.inter_subset_right, Finset.inter_subset_right, ?_⟩
  rw [← Finset.inter_union_distrib_left, oppLow,
    Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.inter_univ]

theorem payoff_eq (a b p : ℝ) (θ : ℕ → ℤ) (S : Fin n → Finset (Fin m)) (i : Fin n)
    (w t : Finset (Fin m)) :
    (auction a b θ : Mechanism (Finset (Fin m)) n m).payoff (twoPoint a b p m) i S w t =
      a * (alloc θ (Function.update S i t) i).card +
        (b - a) * (alloc θ (Function.update S i t) i ∩ w).card -
        payment a b θ (Function.update S i t) i := by
  unfold Mechanism.payoff
  simp only [auction, twoPoint]
  rw [sum_alloc]

theorem payoff_le (a b p : ℝ) (hab : a < b) (θ : ℕ → ℤ)
    (S : Fin n → Finset (Fin m)) (i : Fin n) (w t : Finset (Fin m)) :
    (auction a b θ : Mechanism (Finset (Fin m)) n m).payoff (twoPoint a b p m) i S w t ≤
      max ((b - a) * (((w ∩ oppLow S i).card : ℝ) - (ThetaQ θ S i (w ∩ oppHigh S i) : ℝ))) 0 := by
  obtain ⟨h1, h2, h3⟩ := split_type S i t
  have key := (lem32 a b θ S i).1 _ _ h1 h2
  rw [h3] at key
  rw [payoff_eq]
  set Q' := t ∩ oppHigh S i
  set T' := t ∩ oppLow S i
  have hba : 0 < b - a := sub_pos.2 hab
  rcases lt_or_ge (T'.card : ℤ) (ThetaQ θ S i Q') with hlt | hge
  · refine le_max_of_le_right ?_
    rw [(key.1 hlt).2]
    have : ((alloc θ (Function.update S i t) i ∩ w).card : ℝ) ≤
        (alloc θ (Function.update S i t) i).card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    nlinarith
  · refine le_max_of_le_left ?_
    rw [(key.2 hge).2, (key.2 hge).1]
    have hdis : Disjoint (oppLow S i) (oppHigh S i) := Finset.sdiff_disjoint
    have c1 : (oppLow S i ∪ Q').card = (oppLow S i).card + Q'.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right h1 hdis)
    have c2 : ((oppLow S i ∪ Q') ∩ w).card = (w ∩ oppLow S i).card + (Q' ∩ w).card := by
      rw [Finset.union_inter_distrib_right, Finset.inter_comm (oppLow S i)]
      refine Finset.card_union_of_disjoint ?_
      exact Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right (Finset.inter_subset_left.trans h1) hdis)
    have c3 : (Q' ∩ w).card + (Q' \ (w ∩ oppHigh S i)).card = Q'.card := by
      rw [← Finset.card_inter_add_card_sdiff Q' w]
      congr 2
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨x, y⟩; exact ⟨x, fun z => y ⟨z, h1 x⟩⟩
      · rintro ⟨x, y⟩; exact ⟨x, fun z => y z.1⟩
    have c4 := (lem32 a b θ S i).2 (w ∩ oppHigh S i) Q' Finset.inter_subset_right h1
    have c4' : (ThetaQ θ S i (w ∩ oppHigh S i) : ℝ) ≤
        ThetaQ θ S i Q' + ((Q' \ (w ∩ oppHigh S i)).card : ℝ) := by exact_mod_cast c4
    have c3' : ((Q' ∩ w).card : ℝ) + ((Q' \ (w ∩ oppHigh S i)).card : ℝ) = Q'.card := by
      exact_mod_cast c3
    rw [c1, c2]
    push_cast
    nlinarith

theorem util_eq (a b p : ℝ) (hab : a < b) (θ : ℕ → ℤ)
    (S : Fin n → Finset (Fin m)) (i : Fin n) (w : Finset (Fin m)) :
    (auction a b θ : Mechanism (Finset (Fin m)) n m).util (twoPoint a b p m) i S w =
      max ((b - a) * (((w ∩ oppLow S i).card : ℝ) - (ThetaQ θ S i (w ∩ oppHigh S i) : ℝ))) 0 := by
  obtain ⟨h1, h2, h3⟩ := split_type S i w
  have key := (lem32 a b θ S i).1 _ _ h1 h2
  rw [h3] at key
  unfold Mechanism.util
  rw [payoff_eq]
  set Q := w ∩ oppHigh S i
  set T := w ∩ oppLow S i
  have hba : 0 < b - a := sub_pos.2 hab
  rcases lt_or_ge (T.card : ℤ) (ThetaQ θ S i Q) with hlt | hge
  · have hr : (T.card : ℝ) < ThetaQ θ S i Q := by exact_mod_cast hlt
    rw [max_eq_right (by nlinarith), (key.1 hlt).2]
    have : alloc θ (Function.update S i w) i ∩ w = alloc θ (Function.update S i w) i := by
      rw [Finset.inter_eq_left, (key.1 hlt).1]
      exact Finset.union_subset Finset.inter_subset_left
        (Finset.inter_subset_left.trans Finset.inter_subset_left)
    rw [this]; ring
  · have hr : (ThetaQ θ S i Q : ℝ) ≤ T.card := by exact_mod_cast hge
    rw [max_eq_left (mul_nonneg hba.le (sub_nonneg.2 hr)), (key.2 hge).2, (key.2 hge).1]
    have hdis : Disjoint (oppLow S i) (oppHigh S i) := Finset.sdiff_disjoint
    have c1 : (oppLow S i ∪ Q).card = (oppLow S i).card + Q.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right h1 hdis)
    have c2 : (oppLow S i ∪ Q) ∩ w = T ∪ Q := by
      rw [Finset.union_inter_distrib_right, Finset.inter_comm (oppLow S i)]
      congr 1
      exact Finset.inter_eq_left.2 Finset.inter_subset_left
    have c3 : (T ∪ Q).card = T.card + Q.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left h2
        (Finset.disjoint_of_subset_right h1 hdis))
    rw [c1, c2, c3]
    push_cast
    ring

theorem prop35 (n m : ℕ) (a b p : ℝ) (ha : 0 < a) (hab : a < b) (θ : ℕ → ℤ) (hθ0 : θ 0 = 0)
    (hθ : ∀ d : ℕ, 1 ≤ d → d ≤ m → 0 ≤ θ d ∧ θ d ≤ (d : ℤ)) :
    (auction a b θ : Mechanism (Finset (Fin m)) n m).Deterministic ∧
    (auction a b θ : Mechanism (Finset (Fin m)) n m).Feasible ∧
    (auction a b θ : Mechanism (Finset (Fin m)) n m).DSIC_IR (twoPoint a b p m) ∧
    ∀ (S : Fin n → Finset (Fin m)) (i : Fin n),
      0 ≤ (auction a b θ : Mechanism (Finset (Fin m)) n m).s S i := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro S i j
    simp only [auction]
    split_ifs <;> simp
  · intro S i j
    simp only [auction]
    split_ifs <;> simp
  · intro S j
    simp only [auction]
    rw [Finset.sum_boole]
    have : (Finset.univ.filter (fun i => j ∈ alloc θ S i)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi i' hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      by_contra hne
      rcases ranked_total S i i' hne with h | h
      · exact alloc_disj θ S i i' j h hi hi'
      · exact alloc_disj θ S i' i j h hi' hi
    exact_mod_cast this
  · intro i S t t'
    rw [util_eq a b p hab]
    exact payoff_le a b p hab θ S i t' t
  · intro i S t
    rw [util_eq a b p hab]
    exact le_max_right _ _
  · intro S i
    simp only [auction]
    obtain ⟨h1, h2, h3⟩ := split_type S i (S i)
    have key := (lem32 a b θ S i).1 _ _ h1 h2
    rw [h3, Function.update_eq_self] at key
    have hb : 0 < b := ha.trans hab
    have hba : 0 < b - a := sub_pos.2 hab
    rcases lt_or_ge ((S i ∩ oppLow S i).card : ℤ) (ThetaQ θ S i (S i ∩ oppHigh S i)) with hlt | hge
    · rw [(key.1 hlt).2]; positivity
    · rw [(key.2 hge).2]
      have hd : (oppLow S i).card ≤ m := by simpa using Finset.card_le_univ (oppLow S i)
      have h0 : 0 ≤ θ (oppLow S i).card := by
        rcases Nat.eq_zero_or_pos (oppLow S i).card with h | h
        · rw [h, hθ0]
        · exact (hθ _ h hd).1
      have hT : 0 ≤ ThetaQ θ S i (S i ∩ oppHigh S i) :=
        h0.trans (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
      have hT' : (0 : ℝ) ≤ ThetaQ θ S i (S i ∩ oppHigh S i) := by exact_mod_cast hT
      positivity

end L32

theorem solution (n m : ℕ) (a b p : ℝ) (ha : 0 < a) (hab : a < b) (hp0 : 0 < p)
    (hp1 : p < 1) (θ : ℕ → ℤ) (hθ0 : θ 0 = 0)
    (hθ : ∀ d : ℕ, 1 ≤ d → d ≤ m → 0 ≤ θ d ∧ θ d ≤ (d : ℤ)) :
    (auction a b θ : Mechanism (Finset (Fin m)) n m).Deterministic ∧
    (auction a b θ : Mechanism (Finset (Fin m)) n m).Feasible ∧
    (auction a b θ : Mechanism (Finset (Fin m)) n m).DSIC_IR (twoPoint a b p m) ∧
    ∀ (S : Fin n → Finset (Fin m)) (i : Fin n),
      0 ≤ (auction a b θ : Mechanism (Finset (Fin m)) n m).s S i :=
  prop35 n m a b p ha hab θ hθ0 hθ
