import Mathlib
import Definitions.Def_LIPAlgorithm_Resolved

open LIPAlgorithm

/-! Auxiliary lemmas for Lemma 3.5. -/

private lemma lip35_mem_polyP {n : ℕ} {L : Submodule ℤ (E n)} {j : ℕ} {C : Finset (E n)}
    (hC : C ∈ indepSets L j) : pSum C ∈ polyP L j :=
  subset_convexHull ℝ _ ⟨C, hC, rfl⟩

/-- Steinitz exchange for linearly independent finsets of equal cardinality. -/
private lemma lip35_exchange {n : ℕ} {B C : Finset (E n)}
    (hB : LinearIndepOn ℝ id ((B : Set (E n))))
    (hC : LinearIndepOn ℝ id ((C : Set (E n))))
    (hcard : B.card = C.card) {b : E n} (hb : b ∈ B) (hbC : b ∉ C) :
    ∃ x ∈ C, x ∉ B ∧
      LinearIndepOn ℝ id (((insert x (B.erase b) : Finset (E n)) : Set (E n))) ∧
      (insert x (B.erase b)).card = B.card := by
  classical
  have hBe : LinearIndepOn ℝ id ((B.erase b : Finset (E n)) : Set (E n)) := by
    refine hB.mono ?_
    intro y hy
    simp only [Finset.coe_erase, Set.mem_diff] at hy
    exact hy.1
  have hpos : 1 ≤ B.card := Finset.card_pos.2 ⟨b, hb⟩
  have hex : ∃ x ∈ C, x ∉ Submodule.span ℝ ((B.erase b : Finset (E n)) : Set (E n)) := by
    by_contra hcon
    push_neg at hcon
    have hle : Submodule.span ℝ ((C : Set (E n))) ≤
        Submodule.span ℝ ((B.erase b : Finset (E n)) : Set (E n)) := by
      rw [Submodule.span_le]
      intro y hy
      exact hcon y (by exact_mod_cast hy)
    have h1 : Module.finrank ℝ (Submodule.span ℝ ((C : Set (E n)))) = C.card :=
      finrank_span_finset_eq_card hC
    have h2 : Module.finrank ℝ
        (Submodule.span ℝ ((B.erase b : Finset (E n)) : Set (E n))) = (B.erase b).card :=
      finrank_span_finset_eq_card hBe
    have h3 := Submodule.finrank_mono hle
    rw [h1, h2, Finset.card_erase_of_mem hb] at h3
    omega
  obtain ⟨x, hxC, hxs⟩ := hex
  have hxb : x ≠ b := by rintro rfl; exact hbC hxC
  have hxB : x ∉ B := by
    intro hxB
    refine hxs (Submodule.subset_span ?_)
    simp only [Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff]
    exact ⟨hxB, hxb⟩
  refine ⟨x, hxC, hxB, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact hBe.id_insert hxs
  · rw [Finset.card_insert_of_notMem (by simp [hxB]), Finset.card_erase_of_mem hb]
    omega

/-- If no other independent `j`-set attains the maximum, the rank is resolved. -/
private lemma lip35_exists_other {n : ℕ} (L : Submodule ℤ (E n)) (j : ℕ) (w : E n)
    (hamb : Ambiguous L j w) (B : Finset (E n)) (hB : B ∈ indepSets L j)
    (hpB : pSum B ∈ faceF L j w) :
    ∃ C ∈ indepSets L j, pSum C ∈ faceF L j w ∧ pSum C ≠ pSum B := by
  by_contra hcon
  push_neg at hcon
  set p : E n := pSum B with hp
  set M : ℝ := inner ℝ w p with hMdef
  have hmax : ∀ q ∈ polyP L j, (inner ℝ w q : ℝ) ≤ M := hpB.2
  have hpP : p ∈ polyP L j := hpB.1
  set G : Set (E n) := {y | (inner ℝ w y : ℝ) ≤ M ∧ ((inner ℝ w y : ℝ) = M → y = p)} with hG
  have hGconv : Convex ℝ G := by
    rintro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have hi : (inner ℝ w (a • y₁ + b • y₂) : ℝ)
        = a * (inner ℝ w y₁ : ℝ) + b * (inner ℝ w y₂ : ℝ) := by
      simp [inner_add_right, real_inner_smul_right]
    have h1 : (inner ℝ w y₁ : ℝ) ≤ M := hy₁.1
    have h2 : (inner ℝ w y₂ : ℝ) ≤ M := hy₂.1
    have hMM : a * M + b * M = M := by linear_combination M * hab
    have hle1 : a * (inner ℝ w y₁ : ℝ) ≤ a * M := mul_le_mul_of_nonneg_left h1 ha
    have hle2 : b * (inner ℝ w y₂ : ℝ) ≤ b * M := mul_le_mul_of_nonneg_left h2 hb
    refine ⟨by rw [hi]; linarith, ?_⟩
    intro hEq
    rw [hi] at hEq
    have hA : 0 ≤ a * (M - (inner ℝ w y₁ : ℝ)) := mul_nonneg ha (by linarith)
    have hBn : 0 ≤ b * (M - (inner ℝ w y₂ : ℝ)) := mul_nonneg hb (by linarith)
    have hsum : a * (M - (inner ℝ w y₁ : ℝ)) + b * (M - (inner ℝ w y₂ : ℝ)) = 0 := by
      linear_combination M * hab - hEq
    have hA0 : a * (M - (inner ℝ w y₁ : ℝ)) = 0 := by linarith
    have hB0 : b * (M - (inner ℝ w y₂ : ℝ)) = 0 := by linarith
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · have hb1 : b = 1 := by linarith
      have h2' : (inner ℝ w y₂ : ℝ) = M := by
        rcases mul_eq_zero.1 hB0 with h' | h'
        · exfalso; rw [hb1] at h'; norm_num at h'
        · linarith
      have : y₂ = p := hy₂.2 h2'
      rw [← ha0, hb1, this]
      simp
    · have h1' : (inner ℝ w y₁ : ℝ) = M := by
        rcases mul_eq_zero.1 hA0 with h' | h'
        · exfalso; linarith
        · linarith
      have hy1p : y₁ = p := hy₁.2 h1'
      rcases eq_or_lt_of_le hb with hb0 | hb0
      · have ha1 : a = 1 := by linarith
        rw [← hb0, ha1, hy1p]
        simp
      · have h2' : (inner ℝ w y₂ : ℝ) = M := by
          rcases mul_eq_zero.1 hB0 with h' | h'
          · exfalso; linarith
          · linarith
        have hy2p : y₂ = p := hy₂.2 h2'
        rw [hy1p, hy2p, ← add_smul, hab, one_smul]
  have hsub : pSum '' indepSets L j ⊆ G := by
    rintro _ ⟨C, hC, rfl⟩
    refine ⟨hmax _ (lip35_mem_polyP hC), fun h => ?_⟩
    exact hcon C hC ⟨lip35_mem_polyP hC, fun q hq => by
      have := hmax q hq
      rw [h]
      exact this⟩
  have hPG : polyP L j ⊆ G := convexHull_min hsub hGconv
  have hface : faceF L j w = {p} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨hpB, fun q hq => ?_⟩
    have h1 : (inner ℝ w q : ℝ) = M := le_antisymm (hmax q hq.1) (hq.2 p hpP)
    exact (hPG hq.1).2 h1
  refine hamb ⟨p, ?_, hface⟩
  rw [mem_extremePoints]
  refine ⟨hpP, ?_⟩
  rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hz⟩
  have hi : (inner ℝ w (a • x₁ + b • x₂) : ℝ)
      = a * (inner ℝ w x₁ : ℝ) + b * (inner ℝ w x₂ : ℝ) := by
    simp [inner_add_right, real_inner_smul_right]
  rw [hz] at hi
  have h1 : (inner ℝ w x₁ : ℝ) ≤ M := hmax _ hx₁
  have h2 : (inner ℝ w x₂ : ℝ) ≤ M := hmax _ hx₂
  have hsum : a * (M - (inner ℝ w x₁ : ℝ)) + b * (M - (inner ℝ w x₂ : ℝ)) = 0 := by
    linear_combination M * hab - hi.symm
  have hA : 0 ≤ a * (M - (inner ℝ w x₁ : ℝ)) := mul_nonneg ha.le (by linarith)
  have hBn : 0 ≤ b * (M - (inner ℝ w x₂ : ℝ)) := mul_nonneg hb.le (by linarith)
  have h1' : (inner ℝ w x₁ : ℝ) = M := by
    have : a * (M - (inner ℝ w x₁ : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (ne_of_gt ha)
    · linarith
  have h2' : (inner ℝ w x₂ : ℝ) = M := by
    have : b * (M - (inner ℝ w x₂ : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (ne_of_gt hb)
    · linarith
  exact ⟨(hPG hx₁).2 h1', (hPG hx₂).2 h2'⟩

theorem solution {n : ℕ} (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : IsWellRounded L) (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ n) (w : E n)
    (hamb : Ambiguous L j w) (B : Finset (E n)) (hB : B ∈ indepSets L j)
    (hpB : pSum B ∈ faceF L j w) :
    ∃ b ∈ B, ∃ x ∈ minShell L, x ∉ B ∧
      (∃ B' ∈ indepSets L j, (B' : Set (E n)) = insert x ((B : Set (E n)) \ {b})) ∧
      inner ℝ w (b - x) = 0 := by
  classical
  obtain ⟨C, hC, hpC, hne⟩ := lip35_exists_other L j w hamb B hB hpB
  -- cardinalities
  have hcardB : B.card = j := hB.2.1
  have hcardC : C.card = j := hC.2.1
  have hBC : B ≠ C := by rintro rfl; exact hne rfl
  -- both differences are nonempty
  have hBsub : ¬ B ⊆ C := by
    intro h
    exact hBC (Finset.eq_of_subset_of_card_le h (by omega))
  have hCsub : ¬ C ⊆ B := by
    intro h
    exact hBC (Finset.eq_of_subset_of_card_le h (by omega)).symm
  have hBd : (B \ C).Nonempty := Finset.sdiff_nonempty.2 hBsub
  have hCd : (C \ B).Nonempty := Finset.sdiff_nonempty.2 hCsub
  obtain ⟨b₀, hb₀, hb₀min⟩ := (B \ C).exists_min_image (fun y => (inner ℝ w y : ℝ)) hBd
  obtain ⟨x₀, hx₀, hx₀min⟩ := (C \ B).exists_min_image (fun y => (inner ℝ w y : ℝ)) hCd
  have hb₀B : b₀ ∈ B := (Finset.mem_sdiff.1 hb₀).1
  have hb₀C : b₀ ∉ C := (Finset.mem_sdiff.1 hb₀).2
  have hx₀C : x₀ ∈ C := (Finset.mem_sdiff.1 hx₀).1
  have hx₀B : x₀ ∉ B := (Finset.mem_sdiff.1 hx₀).2
  -- maxima
  have hmaxB : ∀ q ∈ polyP L j, (inner ℝ w q : ℝ) ≤ (inner ℝ w (pSum B) : ℝ) := hpB.2
  have hmaxC : ∀ q ∈ polyP L j, (inner ℝ w q : ℝ) ≤ (inner ℝ w (pSum C) : ℝ) := hpC.2
  -- exchange from B
  obtain ⟨x, hxC, hxB, hxind, hxcard⟩ :=
    lip35_exchange (B := B) (C := C) hB.2.2 hC.2.2 (by omega) hb₀B hb₀C
  -- exchange from C
  obtain ⟨b, hbB, hbC, hbind, hbcard⟩ :=
    lip35_exchange (B := C) (C := B) hC.2.2 hB.2.2 (by omega) hx₀C hx₀B
  -- the new sets are independent j-sets
  have hBx : insert x (B.erase b₀) ∈ indepSets L j := by
    refine ⟨?_, by omega, hxind⟩
    intro y hy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_erase, Set.mem_diff] at hy
    rcases hy with rfl | hy
    · exact hC.1 (by exact_mod_cast hxC)
    · exact hB.1 (by exact_mod_cast hy.1)
  have hCb : insert b (C.erase x₀) ∈ indepSets L j := by
    refine ⟨?_, by omega, hbind⟩
    intro y hy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_erase, Set.mem_diff] at hy
    rcases hy with rfl | hy
    · exact hB.1 (by exact_mod_cast hbB)
    · exact hC.1 (by exact_mod_cast hy.1)
  -- sums
  have hsumB : pSum (insert x (B.erase b₀)) = x + (pSum B - b₀) := by
    have h1 : pSum (insert x (B.erase b₀)) = x + pSum (B.erase b₀) := by
      unfold pSum
      rw [Finset.sum_insert (by simp [hxB])]
    have h2 : pSum (B.erase b₀) = pSum B - b₀ :=
      eq_sub_of_add_eq (Finset.sum_erase_add B (fun y : E n => y) hb₀B)
    rw [h1, h2]
  have hsumC : pSum (insert b (C.erase x₀)) = b + (pSum C - x₀) := by
    have h1 : pSum (insert b (C.erase x₀)) = b + pSum (C.erase x₀) := by
      unfold pSum
      rw [Finset.sum_insert (by simp [hbC])]
    have h2 : pSum (C.erase x₀) = pSum C - x₀ :=
      eq_sub_of_add_eq (Finset.sum_erase_add C (fun y : E n => y) hx₀C)
    rw [h1, h2]
  -- the two slack inequalities
  have hkey1 : (inner ℝ w x : ℝ) ≤ (inner ℝ w b₀ : ℝ) := by
    have hle := hmaxB _ (lip35_mem_polyP hBx)
    rw [hsumB, inner_add_right, inner_sub_right] at hle
    linarith
  have hkey2 : (inner ℝ w b : ℝ) ≤ (inner ℝ w x₀ : ℝ) := by
    have hle := hmaxC _ (lip35_mem_polyP hCb)
    rw [hsumC, inner_add_right, inner_sub_right] at hle
    linarith
  have hc1 : (inner ℝ w b₀ : ℝ) ≤ (inner ℝ w b : ℝ) :=
    hb₀min b (Finset.mem_sdiff.2 ⟨hbB, hbC⟩)
  have hc2 : (inner ℝ w x₀ : ℝ) ≤ (inner ℝ w x : ℝ) :=
    hx₀min x (Finset.mem_sdiff.2 ⟨hxC, hxB⟩)
  have hzero : (inner ℝ w (b₀ - x) : ℝ) = 0 := by
    rw [inner_sub_right]
    linarith
  refine ⟨b₀, hb₀B, x, hC.1 (by exact_mod_cast hxC), hxB, ⟨insert x (B.erase b₀), hBx, ?_⟩, hzero⟩
  simp [Finset.coe_insert, Finset.coe_erase]
