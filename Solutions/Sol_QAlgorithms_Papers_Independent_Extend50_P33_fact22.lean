import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P33

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QAlgorithms.Papers.Independent.Extend50.P33

attribute [local instance] Classical.propDecidable Classical.decEq

namespace F22

theorem join_castSucc {d p : ℕ} (x : Fin p → Fin d) (z : Fin 1 → Fin d) (i : Fin p) :
    joinWord (d := d) (p := p) (q := 1) x z i.castSucc = x i := by
  simp only [joinWord]
  rw [dif_pos (by simp)]
  rfl

theorem join_last {d p : ℕ} (x : Fin p → Fin d) (z : Fin 1 → Fin d) :
    joinWord (d := d) (p := p) (q := 1) x z (Fin.last p) = z 0 := by
  simp only [joinWord]
  rw [dif_neg (by simp)]
  exact congrArg z (Subsingleton.elim _ _)

def trLin (d p : ℕ) :
    Matrix (Fin (p+1) → Fin d) (Fin (p+1) → Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin p → Fin d) (Fin p → Fin d) ℂ where
  toFun A := traceFinalQudits (d := d) (p := p) 1 A
  map_add' A B := by
    ext x y
    simp [traceFinalQudits, Finset.sum_add_distrib]
  map_smul' c A := by
    ext x y
    simp [traceFinalQudits, Finset.mul_sum]

theorem tr_transposeLast {d p : ℕ}
    (A : Matrix (Fin (p+1) → Fin d) (Fin (p+1) → Fin d) ℂ) :
    traceFinalQudits (d := d) (p := p) 1 (transposeLast (d := d) (r := p) A) =
      traceFinalQudits (d := d) (p := p) 1 A := by
  ext x y
  simp only [traceFinalQudits, transposeLast]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : Function.update (joinWord (d := d) (p := p) (q := 1) x z) (Fin.last p)
      (joinWord (d := d) (p := p) (q := 1) y z (Fin.last p)) = joinWord x z := by
    rw [join_last, ← join_last x z]
    exact Function.update_eq_self _ _
  have h2 : Function.update (joinWord (d := d) (p := p) (q := 1) y z) (Fin.last p)
      (joinWord (d := d) (p := p) (q := 1) x z (Fin.last p)) = joinWord y z := by
    rw [join_last, ← join_last y z]
    exact Function.update_eq_self _ _
  rw [h1, h2]

def restrictLast {p : ℕ} (ρ : Equiv.Perm (Fin (p+1))) (h : ρ (Fin.last p) = Fin.last p) :
    Equiv.Perm (Fin p) where
  toFun i := (ρ i.castSucc).castPred (by
    intro he
    rw [← h] at he
    exact Fin.castSucc_ne_last i (ρ.injective he))
  invFun i := (ρ.symm i.castSucc).castPred (by
    intro he
    have h' : ρ.symm (Fin.last p) = Fin.last p := by
      rw [Equiv.symm_apply_eq]; exact h.symm
    rw [← h'] at he
    exact Fin.castSucc_ne_last i (ρ.symm.injective he))
  left_inv i := by simp
  right_inv i := by simp

theorem restrictLast_castSucc {p : ℕ} (ρ : Equiv.Perm (Fin (p+1)))
    (h : ρ (Fin.last p) = Fin.last p) (i : Fin p) :
    (restrictLast ρ h i).castSucc = ρ i.castSucc := by
  simp [restrictLast]

theorem sum_single_coord {d : ℕ} (c : Fin d) :
    (∑ z : Fin 1 → Fin d, (if z 0 = c then (1:ℂ) else 0)) = 1 := by
  rw [Finset.sum_eq_single (fun _ : Fin 1 => c)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro hb0
    apply hb
    funext i
    rw [Subsingleton.elim i 0, hb0]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem tr_perm_mem {d p : ℕ} (π : Equiv.Perm (Fin (p+1))) :
    traceFinalQudits (d := d) (p := p) 1 (Schur.tensorPermutation d (p+1) π) ∈
      permutationSpan d p := by
  by_cases hm : π.symm (Fin.last p) = Fin.last p
  · obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin p), ∀ i, (σ i).castSucc = π.symm i.castSucc :=
      ⟨restrictLast π.symm hm, restrictLast_castSucc _ _⟩
    have key : ∀ (x y : Fin p → Fin d) (z : Fin 1 → Fin d),
        (joinWord (d := d) (p := p) (q := 1) y z =
          joinWord (d := d) (p := p) (q := 1) x z ∘ π.symm) ↔ y = x ∘ σ := by
      intro x y z
      constructor
      · intro h
        funext i
        have hi := congrFun h i.castSucc
        simp only [Function.comp_apply, join_castSucc] at hi
        rw [hi, ← hσ i, join_castSucc]
        rfl
      · intro h
        funext j
        induction j using Fin.lastCases with
        | last =>
          simp only [Function.comp_apply]
          rw [hm, join_last, join_last]
        | cast i =>
          simp only [Function.comp_apply]
          rw [join_castSucc, ← hσ i, join_castSucc, h]
          rfl
    have heq : traceFinalQudits (d := d) (p := p) 1 (Schur.tensorPermutation d (p+1) π) =
        (d:ℂ) • Schur.tensorPermutation d p σ.symm := by
      ext y x
      simp only [traceFinalQudits, Schur.tensorPermutation, Matrix.of_apply, Matrix.smul_apply,
        key, Equiv.symm_symm]
      by_cases hc : y = x ∘ σ <;> simp [hc]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · set m := π.symm (Fin.last p) with hmdef
    have hρ : (Equiv.swap (Fin.last p) m * π.symm) (Fin.last p) = Fin.last p := by
      simp [Equiv.Perm.mul_apply, hmdef]
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin p), ∀ i, (σ i).castSucc =
        (Equiv.swap (Fin.last p) m * π.symm) i.castSucc :=
      ⟨restrictLast _ hρ, restrictLast_castSucc _ _⟩
    set m' := m.castPred hm with hm'def
    have hmm : m'.castSucc = m := Fin.castSucc_castPred _ _
    have P1 : ∀ i : Fin p, π.symm i.castSucc = Fin.last p → σ i = m' := by
      intro i hi
      apply Fin.castSucc_injective
      rw [hσ i, hmm, Equiv.Perm.mul_apply, hi, Equiv.swap_apply_left]
    have P2 : ∀ i : Fin p, π.symm i.castSucc ≠ Fin.last p →
        (σ i).castSucc = π.symm i.castSucc := by
      intro i hi
      rw [hσ i, Equiv.Perm.mul_apply]
      apply Equiv.swap_apply_of_ne_of_ne hi
      intro he
      rw [hmdef] at he
      exact Fin.castSucc_ne_last i (π.symm.injective he)
    have key : ∀ (x y : Fin p → Fin d) (z : Fin 1 → Fin d),
        (joinWord (d := d) (p := p) (q := 1) y z =
          joinWord (d := d) (p := p) (q := 1) x z ∘ π.symm) ↔ (z 0 = x m' ∧ y = x ∘ σ) := by
      intro x y z
      constructor
      · intro h
        have hl := congrFun h (Fin.last p)
        simp only [Function.comp_apply, join_last] at hl
        rw [← hmdef, ← hmm, join_castSucc] at hl
        refine ⟨hl, ?_⟩
        funext i
        have hi := congrFun h i.castSucc
        simp only [Function.comp_apply, join_castSucc] at hi
        by_cases hc : π.symm i.castSucc = Fin.last p
        · rw [hc, join_last, hl] at hi
          rw [hi, Function.comp_apply, P1 i hc]
        · rw [← P2 i hc, join_castSucc] at hi
          rw [hi]
          rfl
      · rintro ⟨hz, hy⟩
        funext j
        induction j using Fin.lastCases with
        | last =>
          simp only [Function.comp_apply]
          rw [join_last, ← hmdef, ← hmm, join_castSucc, hz]
        | cast i =>
          simp only [Function.comp_apply]
          rw [join_castSucc, hy, Function.comp_apply]
          by_cases hc : π.symm i.castSucc = Fin.last p
          · rw [hc, join_last, hz, P1 i hc]
          · rw [← P2 i hc, join_castSucc]
    have heq : traceFinalQudits (d := d) (p := p) 1 (Schur.tensorPermutation d (p+1) π) =
        Schur.tensorPermutation d p σ.symm := by
      ext y x
      simp only [traceFinalQudits, Schur.tensorPermutation, Matrix.of_apply,
        key, Equiv.symm_symm]
      by_cases hc : y = x ∘ σ
      · simp only [hc, and_true, if_true]
        exact sum_single_coord _
      · simp [hc]
    rw [heq]
    exact Submodule.subset_span ⟨_, rfl⟩

theorem fact22_proof (d k : ℕ)
    (A : Matrix (Fin (k+3) → Fin d) (Fin (k+3) → Fin d) ℂ)
    (hA : A ∈ transposedSpan d (k+2)) :
    traceFinalQudits (d := d) (p := k+2) 1 A ∈ permutationSpan d (k+2) := by
  have hle : transposedSpan d (k+2) ≤ (permutationSpan d (k+2)).comap (trLin d (k+2)) := by
    rw [transposedSpan, Submodule.span_le]
    rintro _ ⟨π, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    change traceFinalQudits 1 (transposeLast _) ∈ _
    rw [tr_transposeLast]
    exact tr_perm_mem π
  exact hle hA

end F22

end QAlgorithms.Papers.Independent.Extend50.P33

open QAlgorithms.Papers.Independent.Extend50.P33

attribute [local instance] Classical.propDecidable Classical.decEq

local notation "Word" => (fun d r : ℕ =>
  QAlgorithms.Papers.Independent.Information100.P58.Word r d)

local notation "Op" => (fun d r : ℕ =>
  QAlgorithms.Papers.Independent.Information100.P21.Op
    (QAlgorithms.Papers.Independent.Information100.P58.Word r d))

theorem solution (d k : ℕ) (hd : 2 ≤ d) (A : Op d (k+3))
    (hA : A ∈ transposedSpan d (k+2)) :
    traceFinalQudits 1 A ∈ permutationSpan d (k+2) :=
  QAlgorithms.Papers.Independent.Extend50.P33.F22.fact22_proof d k A hA

end
