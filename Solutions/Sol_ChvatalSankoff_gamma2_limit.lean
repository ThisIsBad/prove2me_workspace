import Mathlib
import Definitions.Def_ChvatalSankoff_Constant

set_option autoImplicit false

open ChvatalSankoff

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
theorem solution :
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
