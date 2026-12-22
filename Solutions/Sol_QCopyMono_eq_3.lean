import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_Influence


open QAlgorithms QCopyMono

namespace Eq3

variable {n : ℕ}

theorem flip_flip (x : Qubits n) (i : Fin n) : QCopyMono.flip (QCopyMono.flip x i) i = x := by
  ext j; by_cases h : j = i
  · subst h; simp [QCopyMono.flip]
  · simp [QCopyMono.flip, h]

theorem flip_comm (x : Qubits n) (i j : Fin n) :
    QCopyMono.flip (QCopyMono.flip x i) j = QCopyMono.flip (QCopyMono.flip x j) i := by
  ext k
  by_cases hij : i = j
  · subst hij; rfl
  by_cases h : k = i <;> by_cases h' : k = j <;> simp_all [QCopyMono.flip, Function.update_apply]

theorem flip_same (x : Qubits n) (i : Fin n) : QCopyMono.flip x i i = !x i := by
  simp [QCopyMono.flip]

theorem flip_ne (x : Qubits n) {i j : Fin n} (h : j ≠ i) : QCopyMono.flip x i j = x j := by
  simp [QCopyMono.flip, h]

theorem sum_flip (i : Fin n) (φ : Qubits n → ℕ) : ∑ x, φ (QCopyMono.flip x i) = ∑ x, φ x :=
  Fintype.sum_equiv ⟨fun x => QCopyMono.flip x i, fun x => QCopyMono.flip x i,
    fun x => flip_flip x i, fun x => flip_flip x i⟩ _ _ (fun _ => rfl)

/-- pair violation: value b of coordinate, u = f x, v = f (flip x) -/
def pv (b u v : Bool) : ℕ :=
  if (b = false ∧ u = true ∧ v = false) ∨ (b = true ∧ u = false ∧ v = true) then 1 else 0

def cnt (f : Qubits n → Bool) (i : Fin n) : ℕ := ∑ x, pv (x i) (f x) (f (QCopyMono.flip x i))

def srt (i : Fin n) (f : Qubits n → Bool) (x : Qubits n) : Bool :=
  if x i then f x || f (QCopyMono.flip x i) else f x && f (QCopyMono.flip x i)

theorem cnt_srt_self (f : Qubits n → Bool) (i : Fin n) : cnt (srt i f) i = 0 := by
  unfold cnt
  apply Finset.sum_eq_zero
  intro x _
  simp only [srt, flip_same, flip_flip]
  generalize f x = a; generalize f (QCopyMono.flip x i) = b; generalize x i = c
  revert a b c; decide

theorem four (i j : Fin n) (φ : Qubits n → ℕ) :
    4 * ∑ x, φ x = ∑ x, (φ x + φ (QCopyMono.flip x i) + φ (QCopyMono.flip x j)
      + φ (QCopyMono.flip (QCopyMono.flip x i) j)) := by
  simp only [Finset.sum_add_distrib]
  rw [sum_flip i (fun x => φ (QCopyMono.flip x j)), sum_flip, sum_flip]
  ring

theorem key : ∀ a b c d p q : Bool,
    let s : Bool → Bool → Bool → Bool := fun p u v => if p then u || v else u && v
    pv q (s p a b) (s p c d) + pv q (s (!p) b a) (s (!p) d c)
      + pv (!q) (s p c d) (s p a b) + pv (!q) (s (!p) d c) (s (!p) b a) ≤
    pv q a c + pv q b d + pv (!q) c a + pv (!q) d b := by decide

theorem cnt_srt_le (f : Qubits n → Bool) (i j : Fin n) : cnt (srt i f) j ≤ cnt f j := by
  by_cases hij : j = i
  · subst hij; rw [cnt_srt_self]; exact Nat.zero_le _
  have hji : i ≠ j := fun h => hij h.symm
  suffices h : 4 * cnt (srt i f) j ≤ 4 * cnt f j by omega
  unfold cnt
  rw [four i j, four i j (fun x => pv (x j) (f x) (f (QCopyMono.flip x j)))]
  apply Finset.sum_le_sum
  intro x _
  simp only [srt, flip_same, flip_flip, flip_ne _ hij, flip_ne _ hji]
  have e1 : QCopyMono.flip (QCopyMono.flip x j) i = QCopyMono.flip (QCopyMono.flip x i) j :=
    flip_comm x j i
  have e2 : QCopyMono.flip (QCopyMono.flip (QCopyMono.flip x i) j) i = QCopyMono.flip x j := by
    rw [flip_comm x i j, flip_flip]
  simp only [e1, e2]
  exact key (f x) (f (QCopyMono.flip x i)) (f (QCopyMono.flip x j))
    (f (QCopyMono.flip (QCopyMono.flip x i) j)) (x i) (x j)

def dcnt (f g : Qubits n → Bool) : ℕ := (Finset.univ.filter fun x => f x ≠ g x).card

theorem dcnt_tri (f g h : Qubits n → Bool) : dcnt f h ≤ dcnt f g + dcnt g h := by
  unfold dcnt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  intro h1
  by_contra h2
  push Not at h2
  exact h1 (h2.1.trans h2.2)

theorem dcnt_srt (f : Qubits n → Bool) (i : Fin n) : dcnt f (srt i f) = cnt f i := by
  unfold dcnt cnt
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  have H : ∀ a b c s : Bool, s = (if c = true then a || b else a && b) →
      (if a ≠ s then 1 else 0) = pv c a b := by decide
  exact H _ _ _ _ rfl

theorem exists_sorted (f : Qubits n → Bool) (T : Finset (Fin n)) :
    ∃ g : Qubits n → Bool, (∀ i ∈ T, cnt g i = 0) ∧ (∀ i, cnt g i ≤ cnt f i) ∧
      dcnt f g ≤ ∑ i ∈ T, cnt f i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨f, by simp, fun _ => le_rfl, by simp [dcnt]⟩
  | insert a T ha ih =>
    obtain ⟨g, h1, h2, h3⟩ := ih
    refine ⟨srt a g, ?_, fun i => (cnt_srt_le g a i).trans (h2 i), ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact cnt_srt_self _ _
      · have := cnt_srt_le g a i
        rw [h1 i hi] at this; omega
    · rw [Finset.sum_insert ha]
      have := dcnt_tri f g (srt a g)
      rw [dcnt_srt] at this
      have := h2 a
      omega

theorem mono_of_cnt (g : Qubits n → Bool) (h : ∀ i, cnt g i = 0) : Monotone g := by
  have step : ∀ (x : Qubits n) (i : Fin n), x i = false → g x ≤ g (QCopyMono.flip x i) := by
    intro x i hx
    have h1 := (Finset.sum_eq_zero_iff.1 (h i)) x (Finset.mem_univ _)
    rw [hx] at h1
    revert h1
    generalize g x = a; generalize g (QCopyMono.flip x i) = b
    revert a b; decide
  have main : ∀ (T : Finset (Fin n)) (x : Qubits n), (∀ i ∈ T, x i = false) →
      g x ≤ g (fun i => if i ∈ T then true else x i) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro x _; simp
    | insert a T ha ih =>
      intro x hx
      refine (ih x fun i hi => hx i (Finset.mem_insert_of_mem hi)).trans ?_
      refine (step _ a ?_).trans (le_of_eq ?_)
      · simp [ha, hx a (Finset.mem_insert_self _ _)]
      · congr 1
        ext i
        by_cases hi : i = a
        · subst hi; simp [flip_same, ha, hx _ (Finset.mem_insert_self _ _)]
        · simp [flip_ne _ hi, hi]
  intro x y hxy
  refine (main (Finset.univ.filter fun i => x i = false ∧ y i = true) x
    (by intro i hi; exact (Finset.mem_filter.1 hi).2.1)).trans
    (le_of_eq ?_)
  congr 1
  ext i
  have := hxy i
  revert this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases x i <;> cases y i <;> simp

theorem edge_eq (f : Qubits n → Bool) :
    edgeViolProb f = ((∑ i, cnt f i : ℕ) : ℝ) / (2 ^ n * n) := by
  unfold edgeViolProb
  congr 2
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem far_bound (f : Qubits n → Bool) (ε : ℝ) (h : IsFar ε f) :
    ε ≤ ((∑ i, cnt f i : ℕ) : ℝ) / 2 ^ n := by
  obtain ⟨g, h1, h2, h3⟩ := exists_sorted f Finset.univ
  refine (h g (mono_of_cnt g fun i => h1 i (Finset.mem_univ _))).trans ?_
  unfold relDist
  gcongr
  exact h3

end Eq3


open QAlgorithms QCopyMono

open Eq3 in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (∀ f : Qubits n → Bool, Monotone f → edgeViolProb f = 0) ∧
      ∀ (ε : ℝ) (f : Qubits n → Bool), IsFar ε f → ε / n ≤ edgeViolProb f := by
  constructor
  · intro f hf
    rw [edge_eq]
    have : ∑ i, cnt f i = 0 := by
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro x _
      unfold pv
      rw [if_neg]
      rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · have : x ≤ QCopyMono.flip x i := by
          intro j; by_cases hj : j = i
          · subst hj; rw [h1]; exact Bool.false_le _
          · rw [flip_ne _ hj]
        have := hf this
        rw [h2, h3] at this; exact absurd this (by decide)
      · have : QCopyMono.flip x i ≤ x := by
          intro j; by_cases hj : j = i
          · subst hj; rw [h1]; exact Bool.le_true _
          · rw [flip_ne _ hj]
        have := hf this
        rw [h2, h3] at this; exact absurd this (by decide)
    simp [this]
  · intro ε f hf
    rw [edge_eq, ← div_div]
    gcongr
    exact far_bound f ε hf

