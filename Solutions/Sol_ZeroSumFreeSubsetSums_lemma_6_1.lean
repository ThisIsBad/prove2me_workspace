import Mathlib
import Definitions.Def_ZeroSumFreeSubsetSums_Symmetrization
import Definitions.Def_ZeroSumFreeSubsetSums_TranslationBoundary

open ZeroSumFreeSubsetSums

namespace L61

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def lam (S : Finset G) (x : G) : ℕ := ((S.image (· + x)) \ S).card

lemma lam_eq_filter (S : Finset G) (x : G) :
    lam S x = (S.filter (fun β => β + x ∉ S)).card := by
  unfold lam
  have : (S.image (· + x)) \ S = (S.filter (fun β => β + x ∉ S)).image (· + x) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨β, hβ, rfl⟩, hz⟩
      exact ⟨β, ⟨hβ, hz⟩, rfl⟩
    · rintro ⟨β, ⟨hβ, hz⟩, rfl⟩
      exact ⟨⟨β, hβ, rfl⟩, hz⟩
  rw [this, Finset.card_image_of_injective _ (add_left_injective x)]

lemma lam_eq_filter' (S : Finset G) (x : G) :
    lam S x = (Sᶜ.filter (fun z => z - x ∈ S)).card := by
  unfold lam
  congr 1
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_compl]
  constructor
  · rintro ⟨⟨β, hβ, rfl⟩, hz⟩
    exact ⟨hz, by simpa using hβ⟩
  · rintro ⟨hz, h⟩
    exact ⟨⟨z - x, h, by abel⟩, hz⟩

lemma lam_zero (S : Finset G) : lam S 0 = 0 := by
  rw [lam_eq_filter]
  simp

lemma lam_add_le (S : Finset G) (x y : G) : lam S (x + y) ≤ lam S x + lam S y := by
  rw [lam_eq_filter, lam_eq_filter, lam_eq_filter]
  have hsub : S.filter (fun β => β + (x + y) ∉ S) ⊆
      (S.filter (fun β => β + y ∉ S)) ∪ ((S.filter (fun β => β + x ∉ S)).image (· - y)) := by
    intro β hβ
    rw [Finset.mem_filter] at hβ
    rw [Finset.mem_union]
    by_cases h : β + y ∈ S
    · right
      rw [Finset.mem_image]
      refine ⟨β + y, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨h, ?_⟩
      have : β + y + x = β + (x + y) := by abel
      rw [this]; exact hβ.2
    · left
      rw [Finset.mem_filter]
      exact ⟨hβ.1, h⟩
  have h2 := Finset.card_image_le (s := S.filter (fun β => β + x ∉ S)) (f := (· - y))
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := by omega

lemma lam_neg (S : Finset G) (x : G) : lam S (-x) = lam S x := by
  rw [lam_eq_filter, lam_eq_filter]
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun β => β + x ∈ S)
  have h2 := Finset.card_filter_add_card_filter_not (s := S) (fun β => β + -x ∈ S)
  have h3 : (S.filter (fun β => β + x ∈ S)).image (· + x) = S.filter (fun β => β + -x ∈ S) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨β, ⟨hβ, hβx⟩, rfl⟩
      refine ⟨hβx, ?_⟩
      simpa using hβ
    · rintro ⟨hz, hzx⟩
      refine ⟨z + -x, ⟨hzx, ?_⟩, ?_⟩
      · simpa using hz
      · simp
  rw [← h3, Finset.card_image_of_injective _ (add_left_injective x)] at h2
  omega

lemma sum_lam_ge (S Y : Finset G) :
    (S.card : ℤ) * ((Y.card : ℤ) - S.card) ≤ ∑ y ∈ Y, (lam S y : ℤ) := by
  have key : ∀ y ∈ Y, (lam S y : ℤ) = S.card - (S.filter (fun β => β + y ∈ S)).card := by
    intro y _
    rw [lam_eq_filter]
    have := Finset.card_filter_add_card_filter_not (s := S) (fun β => β + y ∈ S)
    omega
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hswap : ∑ y ∈ Y, ((S.filter (fun β => β + y ∈ S)).card : ℤ) =
      ∑ β ∈ S, ((Y.filter (fun y => β + y ∈ S)).card : ℤ) := by
    simp only [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  have hle : ∀ β ∈ S, ((Y.filter (fun y => β + y ∈ S)).card : ℤ) ≤ S.card := by
    intro β _
    have : (Y.filter (fun y => β + y ∈ S)).card ≤ S.card := by
      apply Finset.card_le_card_of_injOn (fun y => β + y)
      · intro y hy
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy
        exact hy.2
      · intro a _ c _ hac
        simpa using hac
    exact_mod_cast this
  have := Finset.sum_le_sum hle
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  rw [hswap]
  nlinarith

lemma sum_lam_ge' (S Y : Finset G) :
    ((Sᶜ).card : ℤ) * ((Y.card : ℤ) - (Sᶜ).card) ≤ ∑ y ∈ Y, (lam S y : ℤ) := by
  have key : ∀ y ∈ Y, (lam S y : ℤ) = (Sᶜ).card - ((Sᶜ).filter (fun z => z - y ∉ S)).card := by
    intro y _
    rw [lam_eq_filter']
    have := Finset.card_filter_add_card_filter_not (s := Sᶜ) (fun z => z - y ∈ S)
    omega
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hswap : ∑ y ∈ Y, (((Sᶜ).filter (fun z => z - y ∉ S)).card : ℤ) =
      ∑ z ∈ Sᶜ, ((Y.filter (fun y => z - y ∉ S)).card : ℤ) := by
    simp only [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  have hle : ∀ z ∈ Sᶜ, ((Y.filter (fun y => z - y ∉ S)).card : ℤ) ≤ (Sᶜ).card := by
    intro z _
    have : (Y.filter (fun y => z - y ∉ S)).card ≤ (Sᶜ).card := by
      apply Finset.card_le_card_of_injOn (fun y => z - y)
      · intro y hy
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy
        simpa using hy.2
      · intro a _ c _ hac
        simpa using hac
    exact_mod_cast this
  have := Finset.sum_le_sum hle
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  rw [hswap]
  nlinarith

lemma chain (S : Finset G) (Y : ℕ → Finset G) (lam0 : ℝ)
    (hmono : ∀ k, Y k ⊆ Y (k+1)) (h0 : Y 0 = {0})
    (hb : ∀ k, ∀ y ∈ Y k, (lam S y : ℝ) ≤ k * lam0) :
    ∀ R : ℕ, ∑ y ∈ Y R, (lam S y : ℝ) ≤
      lam0 * (R * (Y R).card - ∑ k ∈ Finset.range R, ((Y k).card : ℝ)) := by
  intro R
  induction R with
  | zero => simp [h0, lam_zero]
  | succ R ih =>
    rw [← Finset.sum_sdiff (hmono R)]
    have h1 : ∑ y ∈ Y (R+1) \ Y R, (lam S y : ℝ) ≤
        ∑ y ∈ Y (R+1) \ Y R, ((R+1 : ℕ) : ℝ) * lam0 := by
      apply Finset.sum_le_sum
      intro y hy
      exact hb (R+1) y (Finset.mem_sdiff.1 hy).1
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hc := Finset.card_sdiff_add_card_eq_card (hmono R)
    have hc' : ((Y (R+1) \ Y R).card : ℝ) = (Y (R+1)).card - (Y R).card := by
      rw [← hc]; push_cast; ring
    rw [hc'] at h1
    rw [Finset.sum_range_succ]
    push_cast at h1 ⊢
    nlinarith [ih, h1]

lemma final_ineq (b d s Tsum lam0 : ℝ) (R : ℕ) (hd : 0 < d) (hdb : d < b)
    (hR1 : b / d ≤ R) (hR2 : (R:ℝ) < b / d + 1)
    (hl0 : lam0 = d - d^2/b)
    (hs : 2 * b ≤ s) (hTs : d * R * (R - 1) ≤ Tsum)
    (hmain : b * (s - b) ≤ lam0 * (R * s - Tsum)) : False := by
  have hb0 : 0 < b := by linarith
  have hu1 : b ≤ d * R := by
    rw [div_le_iff₀ hd] at hR1; linarith
  have hu2 : d * R < b + d := by
    have : (R:ℝ) - 1 < b / d := by linarith
    rw [lt_div_iff₀ hd] at this; nlinarith
  have hlb : lam0 * b = d * (b - d) := by
    rw [hl0]; field_simp
  have hl0pos : 0 ≤ lam0 := by
    have : 0 ≤ lam0 * b := by rw [hlb]; nlinarith
    exact nonneg_of_mul_nonneg_left this hb0
  have hpos : 0 < b - lam0 * R := by
    have : 0 < (b - lam0 * R) * b := by
      have e : (b - lam0 * R) * b = b * b - (b - d) * (d * R) := by
        have : lam0 * R * b = (lam0 * b) * R := by ring
        rw [sub_mul, this, hlb]; ring
      rw [e]
      nlinarith
    exact pos_of_mul_pos_left this hb0.le
  have h2 : (b - lam0 * R) * (2 * b) ≤ (b - lam0 * R) * s :=
    mul_le_mul_of_nonneg_left hs hpos.le
  have h3 : lam0 * (d * R * (R - 1)) ≤ lam0 * Tsum := mul_le_mul_of_nonneg_left hTs hl0pos
  have h4 : b ^ 2 ≤ lam0 * R * (2 * b - d * R + d) := by nlinarith
  have h5 : b ^ 3 ≤ (b - d) * (d * R) * (2 * b + d - d * R) := by
    have : b ^ 3 = b * b ^ 2 := by ring
    rw [this]
    have e : (b - d) * (d * R) * (2 * b + d - d * R) = (lam0 * b) * R * (2 * b - d * R + d) := by
      rw [hlb]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h4 hb0.le
    nlinarith
  have h6 : (d * R) * (2 * b + d - d * R) ≤ (b + d / 2) ^ 2 := by
    nlinarith [sq_nonneg (d * R - b - d / 2)]
  have h7 : (b - d) * (d * R) * (2 * b + d - d * R) ≤ (b - d) * (b + d / 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h6 (by linarith : (0:ℝ) ≤ b - d)
    nlinarith
  nlinarith [mul_pos hb0 (mul_pos hd hd), pow_pos hd 3]

end L61

theorem solution {G : Type*} [AddCommGroup G] [Finite G] (C : Set G)
    (H : AddSubgroup G) (hH : H = AddSubgroup.closure C) (d : ℝ) (hd : 0 < d)
    (hexp : ∀ r : ℕ, 1 ≤ r → iterSumset r (symmetrization C) = (H : Set G) ∨
      2 * (r : ℝ) * d ≤ ((iterSumset r (symmetrization C)).ncard : ℝ))
    (B : Set G) (b : ℕ) (hb : b = min B.ncard (Bᶜ).ncard) (hdb : d < (b : ℝ))
    (hHb : 2 * b ≤ Nat.card H) :
    ∃ x ∈ C, d - d ^ 2 / (b : ℝ) < (translationBoundary B x : ℝ) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  by_contra hcon
  push_neg at hcon
  have hb0 : (0:ℝ) < b := by linarith
  set lam0 : ℝ := d - d ^ 2 / (b : ℝ) with hlam0
  set S : Finset G := B.toFinset with hS
  have htb : ∀ x, translationBoundary B x = L61.lam S x := by
    intro x
    unfold translationBoundary L61.lam
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext z
    simp [hS]
  have hl0 : 0 ≤ lam0 := by
    have : d ^ 2 / b ≤ d := by rw [div_le_iff₀ hb0]; nlinarith
    rw [hlam0]; linarith
  set X := symmetrization C with hX
  have hXl : ∀ x ∈ X, (L61.lam S x : ℝ) ≤ lam0 := by
    intro x hx
    rcases hx with (hx | hx) | hx
    · rw [← htb]; exact hcon x hx
    · have := hcon (-x) hx
      rw [htb, L61.lam_neg] at this
      exact this
    · rw [Set.mem_singleton_iff] at hx; subst hx; rw [L61.lam_zero]; simpa using hl0
  have h0X : (0:G) ∈ X := Or.inr rfl
  have hiter : ∀ k : ℕ, ∀ y ∈ iterSumset k X, (L61.lam S y : ℝ) ≤ k * lam0 := by
    intro k
    induction k with
    | zero =>
      intro y hy
      obtain ⟨x, _, rfl⟩ := hy
      simp [L61.lam_zero]
    | succ k ih =>
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Fin.sum_univ_succ]
      have h1 := hXl (x 0) (hx 0)
      have h2 := ih (∑ i : Fin k, x i.succ) ⟨fun i => x i.succ, fun i => hx _, rfl⟩
      have h3 := L61.lam_add_le S (x 0) (∑ i : Fin k, x i.succ)
      have h3' : (L61.lam S (x 0 + ∑ i : Fin k, x i.succ) : ℝ) ≤
          L61.lam S (x 0) + L61.lam S (∑ i : Fin k, x i.succ) := by exact_mod_cast h3
      push_cast
      linarith
  have hmono : ∀ k, iterSumset k X ⊆ iterSumset (k+1) X := by
    intro k y hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨Fin.cons 0 x, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using h0X
      | succ j => simpa using hx j
    · simp [Fin.sum_cons]
  have hY0 : iterSumset 0 X = {0} := by
    ext y; constructor
    · rintro ⟨x, _, rfl⟩; simp
    · intro hy; rw [Set.mem_singleton_iff] at hy; subst hy
      exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  let Y : ℕ → Finset G := fun k => (iterSumset k X).toFinset
  have hYcard : ∀ k, (Y k).card = (iterSumset k X).ncard :=
    fun k => (Set.ncard_eq_toFinset_card' _).symm
  have hchain := L61.chain S Y lam0 (fun k => Set.toFinset_subset_toFinset.2 (hmono k))
      (Finset.ext fun y => by simp [Y, hY0]) (fun k y hy => hiter k y (Set.mem_toFinset.1 hy))
  set R : ℕ := ⌈(b:ℝ) / d⌉₊ with hR
  have hR1 : (b:ℝ) / d ≤ R := Nat.le_ceil _
  have hR2 : (R:ℝ) < b / d + 1 := Nat.ceil_lt_add_one (by positivity)
  have hbd : 1 < (b:ℝ) / d := by rw [lt_div_iff₀ hd]; linarith
  have hRpos : 1 ≤ R := by
    have : (1:ℝ) ≤ R := by linarith
    exact_mod_cast this
  have hHcard : ((H : Set G)).ncard = Nat.card H := by
    rw [← Nat.card_coe_set_eq]; rfl
  have hsR : 2 * (b:ℝ) ≤ (Y R).card := by
    rw [hYcard]
    rcases hexp R hRpos with h | h
    · rw [h, hHcard]; exact_mod_cast hHb
    · have : 2 * (b:ℝ) ≤ 2 * R * d := by
        rw [div_le_iff₀ hd] at hR1; linarith
      linarith
  have hsk : ∀ k ∈ Finset.range R, 2 * (k:ℝ) * d ≤ (Y k).card := by
    intro k hk
    rw [Finset.mem_range] at hk
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; simp
    · rw [hYcard]
      rcases hexp k hk0 with h | h
      · rw [h, hHcard]
        have hkb : (k:ℝ) < b / d := Nat.lt_ceil.1 hk
        rw [lt_div_iff₀ hd] at hkb
        have : (2 * b : ℝ) ≤ Nat.card H := by exact_mod_cast hHb
        linarith
      · exact h
  have hsum : d * R * (R - 1) ≤ ∑ k ∈ Finset.range R, ((Y k).card : ℝ) := by
    have e : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 * (k:ℝ) * d = d * n * (n - 1) := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [← e]
    exact Finset.sum_le_sum hsk
  have hlow : (b:ℝ) * ((Y R).card - b) ≤ ∑ y ∈ Y R, (L61.lam S y : ℝ) := by
    have h1 := L61.sum_lam_ge S (Y R)
    have h2 := L61.sum_lam_ge' S (Y R)
    have hSc : S.card = B.ncard := (Set.ncard_eq_toFinset_card' B).symm
    have hSc' : (Sᶜ).card = Bᶜ.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_compl]
    have e : ((∑ y ∈ Y R, (L61.lam S y : ℤ) : ℤ) : ℝ) = ∑ y ∈ Y R, (L61.lam S y : ℝ) := by
      simp only [Int.cast_sum, Int.cast_natCast]
    rw [← e]
    rcases le_total B.ncard Bᶜ.ncard with hle | hle
    · rw [min_eq_left hle] at hb
      rw [hb, ← hSc]
      exact_mod_cast h1
    · rw [min_eq_right hle] at hb
      rw [hb, ← hSc']
      exact_mod_cast h2
  have hmain := le_trans hlow (hchain R)
  exact L61.final_ineq b d _ _ lam0 R hd hdb hR1 hR2 hlam0 hsR hsum hmain
