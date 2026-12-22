import Mathlib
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

end L32

theorem solution {n m : ℕ} (a b : ℝ) (ha : 0 < a) (hab : a < b) (θ : ℕ → ℤ)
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
      ThetaQ θ S i Q ≤ ThetaQ θ S i Q' + ((Q' \ Q).card : ℤ) :=
  lem32 a b θ S i
