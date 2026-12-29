import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P34

noncomputable section

open scoped Matrix BigOperators

open MeasureTheory

open QAlgorithms.Papers.Independent.Extend50.P34

attribute [local instance] Classical.propDecidable

open QAlgorithms.Papers.Independent.Support50.P38 (tv wordMass)

open QAlgorithms.Papers.Independent.Advance50.P28 (counts)

namespace Ha2Bal

lemma colLen_le_of_le {ν μ : YoungDiagram} (h : ν.cells ⊆ μ.cells) :
    ν.colLen 0 ≤ μ.colLen 0 := by
  by_contra hlt
  push Not at hlt
  have h1 : (μ.colLen 0, 0) ∈ ν := YoungDiagram.mem_iff_lt_colLen.mpr hlt
  have h2 : (μ.colLen 0, 0) ∈ μ :=
    (YoungDiagram.mem_cells _).mp (h ((YoungDiagram.mem_cells _).mpr h1))
  exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp h2)

lemma factor_ge_one (d : ℕ) (μ : YoungDiagram) (hh : μ.colLen 0 ≤ d) (c : ℕ × ℕ)
    (hc : c ∈ μ.cells) : (1 : ℝ) ≤ (d : ℝ) + (content c : ℝ) := by
  obtain ⟨i, j⟩ := c
  have hc' : (i, j) ∈ μ := (YoungDiagram.mem_cells _).mp hc
  have h1 : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hc'
  have h2 : μ.colLen j ≤ μ.colLen 0 := μ.colLen_anti 0 j (Nat.zero_le _)
  have h3 : i + 1 ≤ d := by omega
  have h4 : ((i : ℝ) + 1) ≤ d := by exact_mod_cast h3
  have h5 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  simp only [content]
  push_cast
  linarith

lemma pp_pos (d : ℕ) (μ : YoungDiagram) (hh : μ.colLen 0 ≤ d) (e : Bool) :
    0 < parityProduct d μ e := by
  unfold parityProduct
  apply Finset.prod_pos
  intro c hc
  have hc' : c ∈ μ.cells := (Finset.mem_filter.mp hc).1
  have := factor_ge_one d μ hh c hc'
  linarith

lemma pp_split (d : ℕ) {μ ν : YoungDiagram} (hsub : ν.cells ⊆ μ.cells) {a b : ℕ × ℕ}
    (hab : a ≠ b) (hdiff : μ.cells \ ν.cells = {a, b}) (e : Bool) :
    parityProduct d μ e = parityProduct d ν e *
      ((if (if e then Even (content a) else Odd (content a)) then ((d : ℝ) + content a) else 1) *
       (if (if e then Even (content b) else Odd (content b)) then ((d : ℝ) + content b) else 1)) := by
  have hμ : μ.cells = ν.cells ∪ {a, b} := by
    rw [← hdiff, Finset.union_sdiff_of_subset hsub]
  have hdisj : Disjoint ν.cells {a, b} := by
    rw [← hdiff]; exact Finset.disjoint_sdiff
  unfold parityProduct parityCells
  rw [Finset.prod_filter, Finset.prod_filter, hμ, Finset.prod_union hdisj, Finset.prod_pair hab]

lemma key (d : ℕ) (μ : YoungDiagram) (hb : Relation.ReflTransGen RemovesDomino μ ⊥) :
    μ.colLen 0 ≤ d →
      parityProduct d μ true ≤ (2 : ℝ) ^ (μ.card / 2) * parityProduct d μ false := by
  induction hb using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _
    simp [parityProduct, parityCells, YoungDiagram.card]
  | @head μ ν hstep _ ih =>
    intro hh
    obtain ⟨hsub, a, b, hab, hdiff, hadj⟩ := hstep
    have hν : ν.colLen 0 ≤ d := le_trans (colLen_le_of_le hsub) hh
    have ihν := ih hν
    have hcard : μ.card = ν.card + 2 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      rw [hdiff, Finset.card_pair hab] at h1
      show μ.cells.card = ν.cells.card + 2
      omega
    have hc : content b = content a + 1 ∨ content a = content b + 1 := by
      simp only [content]
      omega
    have hEb : Even (content b) ↔ ¬ Even (content a) := by
      rcases hc with h | h
      · rw [h, Int.even_add_one]
      · rw [h, Int.even_add_one]; tauto
    have ha : a ∈ μ.cells := by
      have : a ∈ μ.cells \ ν.cells := by rw [hdiff]; simp
      exact (Finset.mem_sdiff.mp this).1
    have hb' : b ∈ μ.cells := by
      have : b ∈ μ.cells \ ν.cells := by rw [hdiff]; simp
      exact (Finset.mem_sdiff.mp this).1
    have xa := factor_ge_one d μ hh a ha
    have xb := factor_ge_one d μ hh b hb'
    obtain ⟨hab1, hab2⟩ : ((d : ℝ) + content b) ≤ ((d : ℝ) + content a) + 1 ∧
        ((d : ℝ) + content a) ≤ ((d : ℝ) + content b) + 1 := by
      rcases hc with h | h
      · rw [h]; push_cast; constructor <;> linarith
      · rw [h]; push_cast; constructor <;> linarith
    have hpo : 0 < parityProduct d ν false := pp_pos d ν hν false
    have hpe : 0 < parityProduct d ν true := pp_pos d ν hν true
    rw [pp_split d hsub hab hdiff true, pp_split d hsub hab hdiff false, hcard]
    have h2 : (2 : ℝ) ^ ((ν.card + 2) / 2) = 2 * 2 ^ (ν.card / 2) := by
      rw [Nat.add_div_right _ (by norm_num), pow_succ]; ring
    rw [h2]
    have hpow : (0 : ℝ) < 2 ^ (ν.card / 2) := by positivity
    by_cases hE : Even (content a)
    · have hEb' : ¬ Even (content b) := by rw [hEb]; exact not_not.mpr hE
      have hOa : ¬ Odd (content a) := by rw [← Int.not_even_iff_odd]; exact not_not.mpr hE
      have hOb : Odd (content b) := by rw [← Int.not_even_iff_odd]; exact hEb'
      simp only [↓reduceIte, Bool.false_eq_true, hE, hEb', hOa, hOb, mul_one, one_mul]
      calc parityProduct d ν true * ((d : ℝ) + content a)
          ≤ (2 ^ (ν.card / 2) * parityProduct d ν false) * (2 * ((d : ℝ) + content b)) := by
            exact mul_le_mul ihν (by linarith) (by linarith) (mul_pos hpow hpo).le
        _ = 2 * 2 ^ (ν.card / 2) * (parityProduct d ν false * ((d : ℝ) + content b)) := by ring
    · have hEb' : Even (content b) := by rw [hEb]; exact hE
      have hOa : Odd (content a) := by rw [← Int.not_even_iff_odd]; exact hE
      have hOb : ¬ Odd (content b) := by rw [← Int.not_even_iff_odd]; exact not_not.mpr hEb'
      simp only [↓reduceIte, Bool.false_eq_true, hE, hEb', hOa, hOb, mul_one, one_mul]
      calc parityProduct d ν true * ((d : ℝ) + content b)
          ≤ (2 ^ (ν.card / 2) * parityProduct d ν false) * (2 * ((d : ℝ) + content a)) := by
            exact mul_le_mul ihν (by linarith) (by linarith) (mul_pos hpow hpo).le
        _ = 2 * 2 ^ (ν.card / 2) * (parityProduct d ν false * ((d : ℝ) + content a)) := by ring

end Ha2Bal

theorem solution
    (d : ℕ) (hd : 0 < d) (mu : YoungDiagram) (hbalanced : DominoBalanced mu)
    (hheight0 : 0 < mu.colLen 0) (hheight : mu.colLen 0 ≤ d) :
    parityProduct d mu true / parityProduct d mu false ≤ (2 : ℝ)^(mu.card/2) := by
  rw [div_le_iff₀ (Ha2Bal.pp_pos d mu hheight false)]
  exact Ha2Bal.key d mu hbalanced hheight
