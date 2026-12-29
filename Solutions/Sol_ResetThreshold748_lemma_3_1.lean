import Mathlib
import Definitions.Def_SyncPrefix_Huffman_Automata
import Definitions.Def_ResetThreshold748_Words
import Definitions.Def_ResetThreshold748_Plateau
open SyncPrefix.Huffman ResetThreshold748

namespace RT748L31

variable {σ α : Type} [Finite σ] (A : σ → α → σ)

lemma rank_le (w : List α) : rank A w ≤ Nat.card σ := by
  unfold rank
  rw [← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

lemma rank_pos [Nonempty σ] (w : List α) : 1 ≤ rank A w := by
  unfold rank image
  have : ((fun q => run A q w) '' (Set.univ : Set σ)).Nonempty :=
    Set.image_nonempty.mpr Set.univ_nonempty
  exact (Set.ncard_pos (Set.toFinite _)).mpr this

lemma corank_le_pred [Nonempty σ] (w : List α) : corank A w ≤ Nat.card σ - 1 := by
  unfold corank; have := rank_pos A w; omega

lemma bdd (t : ℕ) : BddAbove {c | ∃ w : List α, w.length ≤ t ∧ corank A w = c} :=
  ⟨Nat.card σ, by rintro c ⟨w, -, rfl⟩; unfold corank; omega⟩

lemma maxCorank_mem (t : ℕ) : ∃ w : List α, w.length ≤ t ∧ corank A w = maxCorank A t := by
  have hne : ({c | ∃ w : List α, w.length ≤ t ∧ corank A w = c} : Set ℕ).Nonempty :=
    ⟨corank A ([] : List α), [], by simp⟩
  exact Nat.sSup_mem hne (bdd A t)

lemma le_maxCorank {t : ℕ} (w : List α) (hw : w.length ≤ t) : corank A w ≤ maxCorank A t :=
  le_csSup (bdd A t) ⟨w, hw, rfl⟩

lemma maxCorank_mono {t t' : ℕ} (h : t ≤ t') : maxCorank A t ≤ maxCorank A t' := by
  obtain ⟨w, hw, he⟩ := maxCorank_mem A t
  rw [← he]; exact le_maxCorank A w (hw.trans h)

lemma maxCorank_le [Nonempty σ] (t : ℕ) : maxCorank A t ≤ Nat.card σ - 1 := by
  obtain ⟨w, -, he⟩ := maxCorank_mem A t
  rw [← he]; exact corank_le_pred A w

lemma plateau_succ (n j : ℕ) : 2 * plateauLength n j + (n - 1) = plateauLength n (j + 1) := by
  unfold plateauLength
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ (j + 1) = b + 1 := ⟨2 ^ (j + 1) - 1, by
    have := Nat.one_le_two_pow (n := j + 1); omega⟩
  rw [pow_succ 2 (j + 1), hb]
  have h1 : b + 1 - 1 = b := by omega
  have h2 : (b + 1) * 2 - 1 = 2 * b + 1 := by omega
  rw [h1, h2]; ring

lemma plateau_mono (n : ℕ) : Monotone (fun j => plateauLength n j) := by
  intro a b hab
  unfold plateauLength
  apply Nat.mul_le_mul_right
  have : 2 ^ (a + 1) ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end RT748L31

open RT748L31 in
theorem solution {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ)
    (hconn : StronglyConnected A) (hsync : IsSynchronizing A) (J : ℕ) (hJ : 1 ≤ J) :
    ∃ (j : ℕ) (v : List α), IsPlateauWord A J j v ∧
      plateauLength (Nat.card σ) j < 2 ^ J * Nat.card σ ∧
      maxCorank A (Nat.card σ - 1) ≤ maxCorank A (plateauLength (Nat.card σ) j) ∧
      ∀ w : List α, w.length ≤ 2 * plateauLength (Nat.card σ) j + (Nat.card σ - 1) →
        Nat.card σ - maxCorank A (plateauLength (Nat.card σ) j) - plateauDefect A j
          ≤ rank A w := by
  obtain ⟨w0, q0, -⟩ := hsync
  have : Nonempty σ := ⟨q0⟩
  have hnpos : 1 ≤ Nat.card σ := Nat.card_pos
  set D : ℕ → ℕ := fun j => maxCorank A (plateauLength (Nat.card σ) j) with hD
  have hDmono : Monotone D := fun a b hab => maxCorank_mono A (plateau_mono (Nat.card σ) hab)
  have hdef : ∀ j, plateauDefect A j = D (j + 1) - D j := by
    intro j; unfold plateauDefect; rw [plateau_succ]
  have hsum : ∑ j ∈ Finset.range J, plateauDefect A j = D J - D 0 := by
    simp_rw [hdef]; exact Finset.sum_range_tsub hDmono J
  have hDJ : D J ≤ Nat.card σ - 1 := maxCorank_le A _
  have hlt : ∑ j ∈ Finset.range J, plateauDefect A j <
      ∑ j ∈ Finset.range J, ((Nat.card σ - 1) / J + 1) := by
    rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have := Nat.lt_mul_div_succ (Nat.card σ - 1) (show 0 < J by omega)
    omega
  obtain ⟨j, hjJ, hj⟩ := Finset.exists_lt_of_sum_lt hlt
  rw [Finset.mem_range] at hjJ
  obtain ⟨v, hvlen, hvc⟩ := maxCorank_mem A (plateauLength (Nat.card σ) j)
  have hrk := rank_le A v
  refine ⟨j, v, ⟨hjJ, hvlen, ?_, by omega⟩, ?_, ?_, ?_⟩
  · unfold corank at hvc; omega
  · unfold plateauLength
    have h2 : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (2 ^ (j + 1) - 1) * (Nat.card σ - 1) ≤ 2 ^ J * (Nat.card σ - 1) :=
      Nat.mul_le_mul_right _ (le_trans (Nat.sub_le _ _) h2)
    have h4 : 2 ^ J * (Nat.card σ - 1) < 2 ^ J * Nat.card σ :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos J)
    omega
  · apply maxCorank_mono
    unfold plateauLength
    have : 1 ≤ 2 ^ (j + 1) - 1 := by
      have : 2 ≤ 2 ^ (j + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Nat.le_mul_of_pos_left _ this
  · intro w hw
    have h1 := le_maxCorank A w hw
    have h2 : maxCorank A (plateauLength (Nat.card σ) j) ≤
        maxCorank A (2 * plateauLength (Nat.card σ) j + (Nat.card σ - 1)) := maxCorank_mono A (by omega)
    have h3 := rank_le A w
    unfold plateauDefect
    unfold corank at h1
    omega
