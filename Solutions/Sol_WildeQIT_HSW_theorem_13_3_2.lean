import Mathlib
import Definitions.Def_WildeQIT_QChannel
import Definitions.Def_WildeQIT_FinDist
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_AFW_cqState
import Definitions.Def_WildeQIT_AFW_qMutualInfo
import Definitions.Def_WildeQIT_HSW_holevoInfo
import Definitions.Def_WildeQIT_HSW_holevoInfoMixed

open Matrix
open scoped Kronecker ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace HSWAux
lemma sum_eig_eq {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) (hH : A.IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (hH.eigenvalues i) = ∑ i, g (d i) := by
  have hc : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((d i : ℝ) : ℂ)) := by
    rw [hA, charpoly_mul_comm, ← mul_assoc]
    have : Uᴴ * U = 1 := by
      have := (Matrix.mem_unitaryGroup_iff').1 hU
      simpa [Matrix.star_eq_conjTranspose] using this
    rw [this, one_mul, charpoly_diagonal]
  have hr : A.charpoly.roots = Multiset.map (fun i => ((d i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hc, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h2 := hH.roots_charpoly_eq_eigenvalues
  rw [hr] at h2
  have h3 := congrArg (fun s : Multiset ℂ => (s.map (fun z => g z.re)).sum) h2
  simp only [Multiset.map_map] at h3
  have e1 : ∀ (h : n → ℝ), ∑ i, g (h i) = (Multiset.map (fun i => g (h i)) Finset.univ.val).sum := fun h => rfl
  rw [e1, e1]
  simpa [Function.comp_def] using h3.symm

lemma trace_cfc_eq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, ((f (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  have : (star (hH.eigenvectorUnitary : Matrix n n ℂ)) * (hH.eigenvectorUnitary : Matrix n n ℂ)
      = 1 := Unitary.coe_star_mul_self _
  rw [this, one_mul, trace_diagonal]
  rfl

lemma vn_mul_log {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hH : A.IsHermitian) :
    QAlgorithms.vnEntropy A * Real.log 2 = ∑ i, Real.negMulLog (hH.eigenvalues i) := by
  unfold QAlgorithms.vnEntropy
  rw [trace_cfc_eq A hH]
  rw [Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : Real.log 2 ≠ 0 := by positivity
  simp only [Real.negMulLog, Real.logb]
  field_simp

lemma vn_decomp {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (d : n → ℝ)
    (hA : A = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    QAlgorithms.vnEntropy A * Real.log 2 = ∑ i, Real.negMulLog (d i) := by
  have hH : A.IsHermitian := by
    rw [hA]
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      ← mul_assoc]
    congr 3
    ext i
    simp
  rw [vn_mul_log A hH, sum_eig_eq A U hU d hA hH]


lemma unitary_row {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) (k : n) : ∑ l, Complex.normSq (W k l) = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff).1 hW) k) k
  simp only [mul_apply, star_apply, one_apply_eq] at h
  have : ∑ l, ((Complex.normSq (W k l) : ℝ) : ℂ) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  exact_mod_cast this

lemma unitary_col {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) (l : n) : ∑ k, Complex.normSq (W k l) = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').1 hW) l) l
  simp only [mul_apply, star_apply, one_apply_eq] at h
  have : ∑ k, ((Complex.normSq (W k l) : ℝ) : ℂ) = 1 := by
    rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  exact_mod_cast this

lemma diag_conj_re {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) (d : n → ℝ) (k : n) :
    ((W * diagonal (fun i => (d i : ℂ)) * Wᴴ) k k).re = ∑ l, Complex.normSq (W k l) * d l := by
  simp only [mul_apply, diagonal_apply, conjTranspose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm (W k l), mul_assoc, Complex.star_def, Complex.mul_conj]
  simp [mul_comm]

lemma peierls_aux {n : Type*} [Fintype n] [DecidableEq n] (B U V : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) (lam : n → ℝ)
    (hl : ∀ l, 0 ≤ lam l) (hBd : B = U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ) :
    ∑ l, Real.negMulLog (lam l) ≤ ∑ k, Real.negMulLog ((Vᴴ * B * V) k k).re := by
  set W := Vᴴ * U
  have hW : W ∈ Matrix.unitaryGroup n ℂ := by
    refine Submonoid.mul_mem _ ?_ hU
    have : Vᴴ = star V := rfl
    rw [this]; exact Unitary.star_mem hV
  have hc : ∀ k, ((Vᴴ * B * V) k k).re = ∑ l, Complex.normSq (W k l) * lam l := by
    intro k
    rw [← diag_conj_re]
    congr 2
    rw [hBd]
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp_rw [hc]
  have hj : ∀ k, ∑ l, Complex.normSq (W k l) * Real.negMulLog (lam l)
      ≤ Real.negMulLog (∑ l, Complex.normSq (W k l) * lam l) := by
    intro k
    have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
      (w := fun l => Complex.normSq (W k l)) (p := fun l => lam l)
      (fun l _ => Complex.normSq_nonneg _) (unitary_row W hW k)
      (fun l _ => Set.mem_Ici.2 (hl l))
    simpa [smul_eq_mul] using this
  calc ∑ l, Real.negMulLog (lam l)
      = ∑ k, ∑ l, Complex.normSq (W k l) * Real.negMulLog (lam l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_mul, unitary_col W hW l, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hj k

lemma peierls {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (hB : B.PosSemidef)
    (V : Matrix n n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) :
    ∑ l, Real.negMulLog (hB.1.eigenvalues l) ≤ ∑ k, Real.negMulLog ((Vᴴ * B * V) k k).re :=
  peierls_aux B _ V (hB.1.eigenvectorUnitary).2 hV _ (hB.eigenvalues_nonneg)
    hB.1.spectral_theorem

lemma vn_concave {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] (w : ι → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (A : ι → Matrix n n ℂ)
    (hA : ∀ j, (A j).PosSemidef) :
    ∑ j, w j * QAlgorithms.vnEntropy (A j) ≤
      QAlgorithms.vnEntropy (∑ j, ((w j : ℝ) : ℂ) • A j) := by
  set M := ∑ j, ((w j : ℝ) : ℂ) • A j
  have hM : M.PosSemidef := by
    apply Matrix.posSemidef_sum
    intro j _
    exact (hA j).smul (Complex.zero_le_real.2 (hw0 j))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← mul_le_mul_iff_of_pos_right hl, vn_mul_log M hM.1, Finset.sum_mul]
  simp_rw [mul_assoc, vn_mul_log _ (hA _).1]
  set V : Matrix n n ℂ := (hM.1.eigenvectorUnitary : Matrix n n ℂ)
  have hV : V ∈ Matrix.unitaryGroup n ℂ := (hM.1.eigenvectorUnitary).2
  have hD : Vᴴ * M * V = diagonal (fun i => ((hM.1.eigenvalues i : ℝ) : ℂ)) := by
    have := hM.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  have hx : ∀ k, hM.1.eigenvalues k = ∑ j, w j * ((Vᴴ * A j * V) k k).re := by
    intro k
    have h1 := congrFun (congrFun hD k) k
    rw [diagonal_apply_eq] at h1
    have h2 : (Vᴴ * M * V) k k = ∑ j, ((w j : ℝ) : ℂ) * (Vᴴ * A j * V) k k := by
      simp only [M, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    rw [Complex.re_sum] at h3
    simp only [Complex.ofReal_re] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hpos : ∀ j k, 0 ≤ ((Vᴴ * A j * V) k k).re := by
    intro j k
    have := ((hA j).conjTranspose_mul_mul_same V).diag_nonneg (i := k)
    have h' : Vᴴ * A j * V = Vᴴ * A j * V := rfl
    exact (Complex.nonneg_iff.1 this).1
  calc ∑ j, w j * ∑ l, Real.negMulLog ((hA j).1.eigenvalues l)
      ≤ ∑ j, w j * ∑ k, Real.negMulLog ((Vᴴ * A j * V) k k).re := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (peierls (A j) (hA j) V hV) (hw0 j)
    _ = ∑ k, ∑ j, w j * Real.negMulLog ((Vᴴ * A j * V) k k).re := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ k, Real.negMulLog (hM.1.eigenvalues k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hx k]
        have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
          (w := w) (p := fun j => ((Vᴴ * A j * V) k k).re)
          (fun j _ => hw0 j) hw1 (fun j _ => Set.mem_Ici.2 (hpos j k))
        simpa [smul_eq_mul] using this


lemma vn_submatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m m ℂ) (hX : X.IsHermitian) (e : n ≃ m) :
    QAlgorithms.vnEntropy (X.submatrix e e) * Real.log 2 =
      QAlgorithms.vnEntropy X * Real.log 2 := by
  set U : Matrix m m ℂ := (hX.eigenvectorUnitary : Matrix m m ℂ)
  have hU : U ∈ Matrix.unitaryGroup m ℂ := (hX.eigenvectorUnitary).2
  have hXd : X = U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ :=
    hX.spectral_theorem
  rw [vn_mul_log X hX]
  have hU' : U.submatrix e e ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 : star (U.submatrix e e) = (star U).submatrix e e := by
      simp [Matrix.star_eq_conjTranspose, conjTranspose_submatrix]
    rw [h1, submatrix_mul_equiv, (Matrix.mem_unitaryGroup_iff).1 hU, submatrix_one_equiv]
  rw [vn_decomp (X.submatrix e e) (U.submatrix e e) hU' (fun i => hX.eigenvalues (e i))]
  · exact Equiv.sum_comp e (fun i => Real.negMulLog (hX.eigenvalues i))
  · conv_lhs => rw [hXd]
    rw [← submatrix_mul_equiv (e₂ := e), ← submatrix_mul_equiv (e₂ := e), submatrix_diagonal_equiv,
      conjTranspose_submatrix]
    rfl

lemma vn_blockDiagonal {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (C : ι → Matrix α α ℂ) (hC : ∀ i, (C i).IsHermitian) :
    QAlgorithms.vnEntropy (blockDiagonal C) * Real.log 2 =
      ∑ i, QAlgorithms.vnEntropy (C i) * Real.log 2 := by
  set U : ι → Matrix α α ℂ := fun i => ((hC i).eigenvectorUnitary : Matrix α α ℂ)
  have hU : ∀ i, U i ∈ Matrix.unitaryGroup α ℂ := fun i => ((hC i).eigenvectorUnitary).2
  have hUb : blockDiagonal U ∈ Matrix.unitaryGroup (α × ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    have : (fun k => U k * (U k)ᴴ) = 1 := by
      funext k
      exact (Matrix.mem_unitaryGroup_iff).1 (hU k)
    rw [this, blockDiagonal_one]
  rw [vn_decomp (blockDiagonal C) (blockDiagonal U) hUb
    (fun ik => (hC ik.2).eigenvalues ik.1)]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vn_mul_log (C i) (hC i)]
  · have : C = fun i => U i * diagonal (fun x => (((hC i).eigenvalues x : ℝ) : ℂ)) * (U i)ᴴ := by
      funext i
      exact (hC i).spectral_theorem
    conv_lhs => rw [this]
    rw [blockDiagonal_mul, blockDiagonal_mul, ← blockDiagonal_conjTranspose,
      blockDiagonal_diagonal]

lemma vn_smul {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) (B : Matrix α α ℂ)
    (hB : B.IsHermitian) :
    QAlgorithms.vnEntropy (((c : ℝ) : ℂ) • B) * Real.log 2 =
      Real.negMulLog c * (B.trace).re + c * (QAlgorithms.vnEntropy B * Real.log 2) := by
  set U : Matrix α α ℂ := (hB.eigenvectorUnitary : Matrix α α ℂ)
  have hU : U ∈ Matrix.unitaryGroup α ℂ := (hB.eigenvectorUnitary).2
  have hBd : B = U * diagonal (fun i => ((hB.eigenvalues i : ℝ) : ℂ)) * Uᴴ := hB.spectral_theorem
  rw [vn_decomp _ U hU (fun x => c * hB.eigenvalues x), vn_mul_log B hB]
  · rw [hB.trace_eq_sum_eigenvalues, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.negMulLog_mul]
    have : (((hB.eigenvalues x : ℝ) : ℂ)).re = hB.eigenvalues x := Complex.ofReal_re _
    erw [this]
    ring
  · conv_lhs => rw [hBd]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    simp [diagonal_apply]

lemma vn_diagonal {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℝ) :
    QAlgorithms.vnEntropy (diagonal fun i => ((d i : ℝ) : ℂ)) * Real.log 2 =
      ∑ i, Real.negMulLog (d i) :=
  vn_decomp _ 1 (Submonoid.one_mem _) d (by simp)

lemma vn_unitary_conj {n : Type*} [Fintype n] [DecidableEq n] (X V : Matrix n n ℂ)
    (hX : X.IsHermitian) (hV : V ∈ Matrix.unitaryGroup n ℂ) :
    QAlgorithms.vnEntropy (V * X * Vᴴ) = QAlgorithms.vnEntropy X := by
  have hl : Real.log 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hl
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U ∈ Matrix.unitaryGroup n ℂ := (hX.eigenvectorUnitary).2
  have hXd : X = U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  rw [vn_mul_log X hX]
  have hVU : V * U ∈ Matrix.unitaryGroup n ℂ := Submonoid.mul_mem _ hV hU
  refine vn_decomp _ (V * U) hVU (fun i => hX.eigenvalues i) ?_
  conv_lhs => rw [hXd]
  simp only [conjTranspose_mul, Matrix.mul_assoc]


noncomputable def cqS {X B : Type} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (σ : X → Matrix B B ℂ) : Matrix (X × B) (X × B) ℂ :=
  ∑ x, Matrix.single x x ((p x : ℂ)) ⊗ₖ σ x

lemma cq_eq {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] (p : X → ℝ)
    (σ : X → Matrix B B ℂ) :
    cqS p σ = (blockDiagonal (fun x => ((p x : ℝ) : ℂ) • σ x)).submatrix
      (Equiv.prodComm X B) (Equiv.prodComm X B) := by
  ext ⟨x, b⟩ ⟨x', b'⟩
  simp only [cqS, Matrix.sum_apply, Matrix.submatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  by_cases h : x = x'
  · subst h
    simp [Finset.sum_ite_eq]
  · simp only [h, if_false]
    apply Finset.sum_eq_zero
    intro y _
    split_ifs with hy
    · exact absurd (hy.1.symm.trans hy.2) h
    · simp

lemma cq_traceRight {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (p : X → ℝ) (σ : X → Matrix B B ℂ) (hσ : ∀ x, (σ x).trace = 1) :
    WildeQIT.partialTraceRight (cqS p σ) = diagonal (fun x => ((p x : ℝ) : ℂ)) := by
  ext x x'
  simp only [WildeQIT.partialTraceRight, cqS, Matrix.of_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.diagonal_apply]
  rw [Finset.sum_comm]
  by_cases h : x = x'
  · subst h
    have h1 : ∀ y, ∑ b, (if y = x ∧ y = x then ((p y : ℝ) : ℂ) else 0) * σ y b b =
        if y = x then ((p y : ℝ) : ℂ) else 0 := by
      intro y
      by_cases hy : y = x
      · subst hy
        have ht : ∑ b, σ y b b = 1 := by
          have := hσ y
          rw [Matrix.trace] at this
          simpa [Matrix.diag] using this
        simp only [and_self, if_true, ← Finset.mul_sum, ht, mul_one]
      · simp [hy]
    simp_rw [h1]
    simp
  · simp only [h, if_false]
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro b _
    split_ifs with hy
    · exact absurd (hy.1.symm.trans hy.2) h
    · simp

lemma cq_traceLeft {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (p : X → ℝ) (σ : X → Matrix B B ℂ) :
    WildeQIT.partialTraceLeft (cqS p σ) = ∑ x, ((p x : ℝ) : ℂ) • σ x := by
  ext b b'
  simp only [WildeQIT.partialTraceLeft, cqS, Matrix.of_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Finset.sum_ite_eq]

lemma mi_formula {X B : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (p : X → ℝ) (σ : X → Matrix B B ℂ) (hσ : ∀ x, (σ x).PosSemidef ∧ (σ x).trace = 1) :
    WildeQIT.AFW.qMutualInfo (cqS p σ) =
      QAlgorithms.vnEntropy (∑ x, ((p x : ℝ) : ℂ) • σ x) - ∑ x, p x * QAlgorithms.vnEntropy (σ x) := by
  have hl : Real.log 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hl
  have hH : ∀ x, ((((p x : ℝ) : ℂ)) • σ x).IsHermitian := fun x => by
    have := (hσ x).1.1
    rw [Matrix.IsHermitian] at this ⊢
    rw [Matrix.conjTranspose_smul, this]; simp
  have e1 := vn_submatrix (blockDiagonal (fun x => ((p x : ℝ) : ℂ) • σ x))
    (by
      rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
      congr 1; funext x; exact hH x) (Equiv.prodComm X B)
  have e2 := vn_blockDiagonal (fun x => ((p x : ℝ) : ℂ) • σ x) hH
  have e3 : ∀ x, QAlgorithms.vnEntropy (((p x : ℝ) : ℂ) • σ x) * Real.log 2 =
      Real.negMulLog (p x) + p x * (QAlgorithms.vnEntropy (σ x) * Real.log 2) := by
    intro x
    rw [vn_smul _ _ (hσ x).1.1, (hσ x).2]; simp
  have e4 := vn_diagonal p
  unfold WildeQIT.AFW.qMutualInfo
  rw [cq_traceRight p σ (fun x => (hσ x).2), cq_traceLeft, cq_eq, sub_mul, add_mul, e4, e1, e2,
    sub_mul]
  simp_rw [e3]
  rw [Finset.sum_add_distrib, Finset.sum_mul]
  simp_rw [mul_assoc]
  ring

lemma afw_cq_eq {k : ℕ} {B : Type} (p : WildeQIT.FinDist (Fin k)) (σ : Fin k → Matrix B B ℂ) :
    WildeQIT.AFW.cqState (1 : Matrix (Fin k) (Fin k) ℂ) p σ = cqS p.prob σ := by
  unfold WildeQIT.AFW.cqState cqS
  refine Finset.sum_congr rfl fun x _ => ?_
  ext ⟨i, b⟩ ⟨j, b'⟩
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, vecMulVec_apply, Matrix.col_apply,
    Matrix.one_apply, Pi.star_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hi : i = x <;> by_cases hj : j = x
  · subst hi; subst hj; simp
  · subst hi; simp [hj, Ne.symm hj]
  · subst hj; simp [hi, Ne.symm hi]
  · simp [hi, hj, Ne.symm hi, Ne.symm hj]

lemma mi_afw {k : ℕ} {B : Type} [Fintype B] [DecidableEq B] (p : WildeQIT.FinDist (Fin k))
    (σ : Fin k → Matrix B B ℂ) (hσ : ∀ x, (σ x).PosSemidef ∧ (σ x).trace = 1) :
    WildeQIT.AFW.qMutualInfo (WildeQIT.AFW.cqState (1 : Matrix (Fin k) (Fin k) ℂ) p σ) =
      QAlgorithms.vnEntropy (∑ x, ((p.prob x : ℝ) : ℂ) • σ x) -
        ∑ x, p.prob x * QAlgorithms.vnEntropy (σ x) := by
  rw [afw_cq_eq]; exact mi_formula p.prob σ hσ


section chan
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma apply_add (N : WildeQIT.QChannel A B) (X Y : Matrix A A ℂ) :
    N.apply (X + Y) = N.apply X + N.apply Y := by
  unfold WildeQIT.QChannel.apply
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_add, Matrix.add_mul]

lemma apply_smul (N : WildeQIT.QChannel A B) (c : ℂ) (X : Matrix A A ℂ) :
    N.apply (c • X) = c • N.apply X := by
  unfold WildeQIT.QChannel.apply
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

noncomputable def applyL (N : WildeQIT.QChannel A B) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun := N.apply
  map_add' := apply_add N
  map_smul' := apply_smul N

lemma apply_sum (N : WildeQIT.QChannel A B) {ι : Type} [Fintype ι] (c : ι → ℂ)
    (X : ι → Matrix A A ℂ) : N.apply (∑ i, c i • X i) = ∑ i, c i • N.apply (X i) := by
  have h := map_sum (applyL N) (fun i => c i • X i) Finset.univ
  simp only [map_smul] at h
  exact h

lemma chan_psd (N : WildeQIT.QChannel A B) (ρ : Matrix A A ℂ) (h : ρ.PosSemidef) :
    (N.apply ρ).PosSemidef := by
  unfold WildeQIT.QChannel.apply
  apply Matrix.posSemidef_sum
  intro i _
  exact h.mul_mul_conjTranspose_same (N.K i)

lemma chan_trace (N : WildeQIT.QChannel A B) (ρ : Matrix A A ℂ) :
    (N.apply ρ).trace = ρ.trace := by
  unfold WildeQIT.QChannel.apply
  rw [Matrix.trace_sum]
  have : ∀ i, (N.K i * ρ * (N.K i)ᴴ).trace = (ρ * ((N.K i)ᴴ * N.K i)).trace := by
    intro i
    rw [Matrix.trace_mul_comm (N.K i * ρ), ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp_rw [this]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, N.complete, mul_one]

lemma vv_trace (ψ : A → ℂ) : (vecMulVec ψ (star ψ)).trace = star ψ ⬝ᵥ ψ := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

lemma out_dens (N : WildeQIT.QChannel A B) (ψ : A → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    (N.apply (vecMulVec ψ (star ψ))).PosSemidef ∧ (N.apply (vecMulVec ψ (star ψ))).trace = 1 :=
  ⟨chan_psd N _ (Matrix.posSemidef_vecMulVec_self_star ψ), by rw [chan_trace, vv_trace, h]⟩

lemma rsmul_eq (r : ℝ) (M : Matrix A A ℂ) : r • M = ((r : ℂ)) • M := by
  ext i j; simp [Complex.real_smul]

noncomputable def Vf (N : WildeQIT.QChannel A B) {ι : Type} [Fintype ι] (p : ι → ℝ)
    (ψ : ι → A → ℂ) : ℝ :=
  QAlgorithms.vnEntropy (N.apply (∑ i, ((p i : ℝ) : ℂ) • vecMulVec (ψ i) (star (ψ i)))) -
    ∑ i, p i * QAlgorithms.vnEntropy (N.apply (vecMulVec (ψ i) (star (ψ i))))

lemma Vf_eq (N : WildeQIT.QChannel A B) {ι : Type} [Fintype ι] (p : ι → ℝ)
    (ψ : ι → A → ℂ) : Vf N p ψ =
      QAlgorithms.vnEntropy (∑ i, ((p i : ℝ) : ℂ) • N.apply (vecMulVec (ψ i) (star (ψ i)))) -
        ∑ i, p i * QAlgorithms.vnEntropy (N.apply (vecMulVec (ψ i) (star (ψ i)))) := by
  unfold Vf; rw [apply_sum]

noncomputable abbrev KK (A : Type) [Fintype A] : ℕ := Module.finrank ℝ (Matrix A A ℂ × ℝ) + 1

def Tset (A : Type) [Fintype A] (K : ℕ) : Set ((Fin K → ℝ) × (Fin K → A → ℂ)) :=
  stdSimplex ℝ (Fin K) ×ˢ {ψ | ∀ t, star (ψ t) ⬝ᵥ ψ t = 1}

lemma reduce [Nonempty A] (N : WildeQIT.QChannel A B) {ι : Type} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (ψ : ι → A → ℂ)
    (hψ : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1) :
    ∃ q ∈ Tset A (KK A), Vf N q.1 q.2 = Vf N p ψ := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : ι → Matrix A A ℂ × ℝ, z = fun i =>
      (vecMulVec (ψ i) (star (ψ i)),
        QAlgorithms.vnEntropy (N.apply (vecMulVec (ψ i) (star (ψ i))))) := ⟨_, rfl⟩
  have hx : ∑ i, p i • z i ∈ convexHull ℝ (Set.range z) :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => hp0 i) hp1
      (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
  obtain ⟨κ, hκ, z', w, hz', hai, hw0, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card κ ≤ KK A := by
    have h1 := hai.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z')) ≤
        Module.finrank ℝ (Matrix A A ℂ × ℝ) := Submodule.finrank_le _
    simp only [KK]; omega
  have hg : ∀ j, ∃ i, z i = z' j := fun j => hz' (Set.mem_range_self j)
  choose g hg using hg
  obtain ⟨emb⟩ : Nonempty (κ ↪ Fin (KK A)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  obtain ⟨a0⟩ := ‹Nonempty A›
  have hu : star (Pi.single a0 1 : A → ℂ) ⬝ᵥ (Pi.single a0 1 : A → ℂ) = 1 := by
    simp [dotProduct, Pi.single_apply]
  obtain ⟨q1, hq1d⟩ : ∃ q1 : Fin (KK A) → ℝ, q1 = fun t => ∑ j, if emb j = t then w j else 0 :=
    ⟨_, rfl⟩
  obtain ⟨q2, hq2d⟩ : ∃ q2 : Fin (KK A) → A → ℂ, q2 = fun t =>
      if h : ∃ j, emb j = t then ψ (g h.choose) else Pi.single a0 1 := ⟨_, rfl⟩
  have hq1 : ∀ j, q1 (emb j) = w j := by
    intro j
    simp only [hq1d, emb.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hq1' : ∀ t, (¬ ∃ j, emb j = t) → q1 t = 0 := by
    intro t ht
    push Not at ht
    simp only [hq1d]
    exact Finset.sum_eq_zero fun j _ => by simp [ht j]
  have hq2 : ∀ j, q2 (emb j) = ψ (g j) := by
    intro j
    have h : ∃ j', emb j' = emb j := ⟨j, rfl⟩
    simp only [hq2d, dif_pos h]
    rw [emb.injective h.choose_spec]
  have hsum : ∀ {M : Type} [AddCommMonoid M] (F : ℝ → (A → ℂ) → M), (∀ v, F 0 v = 0) →
      ∑ t, F (q1 t) (q2 t) = ∑ j, F (w j) (ψ (g j)) := by
    intro M _ F hF
    calc ∑ t, F (q1 t) (q2 t) = ∑ t ∈ Finset.univ.map emb, F (q1 t) (q2 t) := by
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro t _ ht
          have : ¬ ∃ j, emb j = t := by
            rintro ⟨j, rfl⟩; exact ht (Finset.mem_map_of_mem _ (Finset.mem_univ j))
          rw [hq1' t this, hF]
      _ = ∑ j, F (w j) (ψ (g j)) := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hq1, hq2]
  have e1 : ∑ j, w j • (z' j).1 = ∑ i, p i • (z i).1 := by
    have := congrArg Prod.fst hwz
    simpa only [Prod.fst_sum, Prod.smul_fst] using this
  have e2 : ∑ j, w j • (z' j).2 = ∑ i, p i • (z i).2 := by
    have := congrArg Prod.snd hwz
    simpa only [Prod.snd_sum, Prod.smul_snd] using this
  have hfst : ∑ j, ((w j : ℝ) : ℂ) • vecMulVec (ψ (g j)) (star (ψ (g j))) =
      ∑ i, ((p i : ℝ) : ℂ) • vecMulVec (ψ i) (star (ψ i)) := by
    calc ∑ j, ((w j : ℝ) : ℂ) • vecMulVec (ψ (g j)) (star (ψ (g j)))
        = ∑ j, w j • (z' j).1 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hg j, rsmul_eq, hz]
      _ = ∑ i, p i • (z i).1 := e1
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [rsmul_eq, hz]
  have hsnd : ∑ j, w j * QAlgorithms.vnEntropy (N.apply (vecMulVec (ψ (g j)) (star (ψ (g j))))) =
      ∑ i, p i * QAlgorithms.vnEntropy (N.apply (vecMulVec (ψ i) (star (ψ i)))) := by
    calc _ = ∑ j, w j • (z' j).2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hg j, hz, smul_eq_mul]
      _ = ∑ i, p i • (z i).2 := e2
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hz, smul_eq_mul]
  refine ⟨(q1, q2), ⟨⟨fun t => ?_, ?_⟩, fun t => ?_⟩, ?_⟩
  · rw [hq1d]
    exact Finset.sum_nonneg fun j _ => by split_ifs; exacts [(hw0 j).le, le_refl 0]
  · have := hsum (M := ℝ) (fun r _ => r) (fun _ => rfl)
    rw [this, hw1]
  · show star (q2 t) ⬝ᵥ q2 t = 1
    rw [hq2d]
    simp only
    split_ifs with h
    · exact hψ _
    · exact hu
  · show Vf N q1 q2 = Vf N p ψ
    have h1 := hsum (M := Matrix A A ℂ) (fun r v => ((r : ℝ) : ℂ) • vecMulVec v (star v))
      (fun v => by simp)
    have h2 := hsum (M := ℝ) (fun r v => r * QAlgorithms.vnEntropy (N.apply (vecMulVec v (star v))))
      (fun v => by simp)
    unfold Vf
    rw [h1, h2, hfst, hsnd]


noncomputable def ent (x : ℝ) : ℝ := x * Real.logb 2 x

lemma ent_cont : Continuous ent := by
  have h : ent = fun x => x * Real.log x / Real.log 2 := by
    funext x; simp [ent, Real.logb, mul_div_assoc]
  rw [h]
  exact Real.continuous_mul_log.div_const _

open scoped Matrix.Norms.L2Operator in
lemma contOn_cfc {I : Type} [Fintype I] [DecidableEq I] {Y : Type*} [TopologicalSpace Y]
    {t : Set Y} {a : Y → Matrix I I ℂ}
    (f : ℝ → ℝ) (hf : Continuous f) (ha : ContinuousOn a t)
    (hsa : ∀ y ∈ t, IsSelfAdjoint (a y)) : ContinuousOn (fun y => cfc f (a y)) t :=
  ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ) f Filter.univ_mem ha hsa hf.continuousOn

lemma contOn_vn {I : Type} [Fintype I] [DecidableEq I] {Y : Type*} [TopologicalSpace Y]
    {t : Set Y} {a : Y → Matrix I I ℂ}
    (ha : ContinuousOn a t) (hsa : ∀ y ∈ t, IsSelfAdjoint (a y)) :
    ContinuousOn (fun y => QAlgorithms.vnEntropy (a y)) t := by
  have h := contOn_cfc ent ent_cont ha hsa
  exact (Complex.continuous_re.comp_continuousOn
    ((Continuous.matrix_trace continuous_id).comp_continuousOn h)).neg

lemma cont_apply (N : WildeQIT.QChannel A B) {Y : Type*} [TopologicalSpace Y]
    {f : Y → Matrix A A ℂ} (hf : Continuous f) : Continuous fun y => N.apply (f y) := by
  unfold WildeQIT.QChannel.apply
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.matrix_mul hf).matrix_mul continuous_const

lemma G_contOn (N : WildeQIT.QChannel A B) (K : ℕ) :
    ContinuousOn (fun q : (Fin K → ℝ) × (Fin K → A → ℂ) => Vf N q.1 q.2) (Tset A K) := by
  have hv : ∀ t : Fin K, Continuous fun q : (Fin K → ℝ) × (Fin K → A → ℂ) =>
      vecMulVec (q.2 t) (star (q.2 t)) := fun t => by
    have h : Continuous fun q : (Fin K → ℝ) × (Fin K → A → ℂ) => q.2 t :=
      (continuous_apply t).comp continuous_snd
    exact h.matrix_vecMulVec h.star
  have hc : ∀ t : Fin K, Continuous fun q : (Fin K → ℝ) × (Fin K → A → ℂ) => ((q.1 t : ℝ) : ℂ) :=
    fun t => Complex.continuous_ofReal.comp ((continuous_apply t).comp continuous_fst)
  unfold Vf
  apply ContinuousOn.sub
  · apply contOn_vn
    · exact (cont_apply N (continuous_finsetSum _ fun t _ => (hc t).smul (hv t))).continuousOn
    · intro q hq
      have hq1 : (∀ x, 0 ≤ q.1 x) ∧ ∑ x, q.1 x = 1 := hq.1
      exact (chan_psd N _ (Matrix.posSemidef_sum _ fun t _ =>
        (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.2 (hq1.1 t)))).1
  · apply continuousOn_finsetSum _ fun t _ => ?_
    apply ContinuousOn.mul
    · exact ((continuous_apply t).comp continuous_fst).continuousOn
    · apply contOn_vn (cont_apply N (hv t)).continuousOn
      intro q _
      exact (chan_psd N _ (Matrix.posSemidef_vecMulVec_self_star _)).1

lemma unit_entry_le {v : A → ℂ} (h : star v ⬝ᵥ v = 1) (a : A) : ‖v a‖ ≤ 1 := by
  have h1 : ∑ b, Complex.normSq (v b) = 1 := by
    have := congrArg Complex.re h
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.star_def, Complex.mul_re, Complex.normSq_apply]
    simp only [Complex.conj_re, Complex.conj_im]
    ring
  have h2 : Complex.normSq (v a) ≤ 1 := h1 ▸
    Finset.single_le_sum (f := fun b => Complex.normSq (v b))
      (fun b _ => Complex.normSq_nonneg (v b)) (Finset.mem_univ a)
  rw [Complex.normSq_eq_norm_sq] at h2
  nlinarith [norm_nonneg (v a)]

lemma isCompact_T (K : ℕ) : IsCompact (Tset A K) := by
  apply (isCompact_stdSimplex ℝ (Fin K)).prod
  have hbox : IsCompact (Set.univ.pi fun _ : Fin K => Set.univ.pi fun _ : A =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hbox.of_isClosed_subset ?_ ?_
  · have : {ψ : Fin K → A → ℂ | ∀ t, star (ψ t) ⬝ᵥ ψ t = 1} =
        ⋂ t, {ψ | star (ψ t) ⬝ᵥ ψ t = 1} := by
      ext; simp
    rw [this]
    exact isClosed_iInter fun t =>
      isClosed_eq (((continuous_apply t).star).dotProduct (continuous_apply t)) continuous_const
  · intro ψ hψ
    simp only [Set.mem_pi, Set.mem_univ, forall_const, Metric.mem_closedBall, dist_zero_right]
    intro t a
    exact unit_entry_le (hψ t) a

lemma col_unit (U : Matrix A A ℂ) (hU : U ∈ Matrix.unitaryGroup A ℂ) (a : A) :
    star (U.col a) ⬝ᵥ U.col a = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').1 hU) a) a
  simpa [Matrix.mul_apply, dotProduct, Matrix.col_apply, Matrix.star_apply] using h

lemma spec_decomp (ρ : Matrix A A ℂ) (hρ : ρ.IsHermitian) :
    ρ = ∑ a, ((hρ.eigenvalues a : ℝ) : ℂ) •
      vecMulVec ((hρ.eigenvectorUnitary : Matrix A A ℂ).col a)
        (star ((hρ.eigenvectorUnitary : Matrix A A ℂ).col a)) := by
  have hs : ρ = (hρ.eigenvectorUnitary : Matrix A A ℂ) *
      diagonal (fun a => ((hρ.eigenvalues a : ℝ) : ℂ)) *
        (hρ.eigenvectorUnitary : Matrix A A ℂ)ᴴ := by
    have := hρ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  conv_lhs => rw [hs]
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, Matrix.col_apply, Pi.star_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => by ring


lemma mixed_le (N : WildeQIT.QChannel A B) {k : ℕ} (p : WildeQIT.FinDist (Fin k))
    (ρ : Fin k → Matrix A A ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) :
    ∃ (q : Fin k × A → ℝ) (ψ : Fin k × A → A → ℂ), (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      (∀ i, star (ψ i) ⬝ᵥ ψ i = 1) ∧
      QAlgorithms.vnEntropy (∑ x, ((p.prob x : ℝ) : ℂ) • N.apply (ρ x)) -
        ∑ x, p.prob x * QAlgorithms.vnEntropy (N.apply (ρ x)) ≤ Vf N q ψ := by
  obtain ⟨lam, U, hlam0, hlam1, hUu, hdec⟩ : ∃ (lam : Fin k → A → ℝ) (U : Fin k → Matrix A A ℂ),
      (∀ x a, 0 ≤ lam x a) ∧ (∀ x, ∑ a, lam x a = 1) ∧ (∀ x, U x ∈ Matrix.unitaryGroup A ℂ) ∧
      ∀ x, ρ x = ∑ a, ((lam x a : ℝ) : ℂ) • vecMulVec ((U x).col a) (star ((U x).col a)) := by
    refine ⟨fun x a => (hρ x).1.1.eigenvalues a,
      fun x => ((hρ x).1.1.eigenvectorUnitary : Matrix A A ℂ),
      fun x a => (hρ x).1.eigenvalues_nonneg a, fun x => ?_,
      fun x => ((hρ x).1.1.eigenvectorUnitary).2, fun x => spec_decomp (ρ x) (hρ x).1.1⟩
    have ht := (hρ x).1.1.trace_eq_sum_eigenvalues
    have h2 : (∑ i, (((hρ x).1.1.eigenvalues i : ℝ) : ℂ)) = 1 := ht.symm.trans (hρ x).2
    have := congrArg Complex.re h2
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at this
    exact this
  refine ⟨fun i => p.prob i.1 * lam i.1 i.2, fun i => (U i.1).col i.2,
    fun i => mul_nonneg (p.nonneg _) (hlam0 _ _), ?_, fun i => col_unit _ (hUu i.1) _, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hlam1, mul_one]
    exact p.sum_eq_one
  · rw [Vf_eq]
    have e1 : ∑ i : Fin k × A, (((p.prob i.1 * lam i.1 i.2 : ℝ)) : ℂ) •
        N.apply (vecMulVec ((U i.1).col i.2) (star ((U i.1).col i.2))) =
        ∑ x, ((p.prob x : ℝ) : ℂ) • N.apply (ρ x) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hdec x, apply_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul, Complex.ofReal_mul]
    have e2 : ∑ i : Fin k × A, p.prob i.1 * lam i.1 i.2 *
        QAlgorithms.vnEntropy (N.apply (vecMulVec ((U i.1).col i.2) (star ((U i.1).col i.2)))) ≤
        ∑ x, p.prob x * QAlgorithms.vnEntropy (N.apply (ρ x)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x _ => ?_
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (p.nonneg x)
      have hc := vn_concave (lam x) (hlam0 x) (hlam1 x)
        (fun a => N.apply (vecMulVec ((U x).col a) (star ((U x).col a))))
        (fun a => chan_psd N _ (Matrix.posSemidef_vecMulVec_self_star _))
      rw [hdec x, apply_sum]
      exact hc
    rw [e1]
    linarith

lemma exists_max [Nonempty A] (N : WildeQIT.QChannel A B) :
    ∃ (k : ℕ) (p : WildeQIT.FinDist (Fin k)) (φ : Fin k → A → ℂ),
      (∀ x, star (φ x) ⬝ᵥ φ x = 1) ∧
      ∀ {ι : Type} [Fintype ι] (q : ι → ℝ) (ψ : ι → A → ℂ), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
        (∀ i, star (ψ i) ⬝ᵥ ψ i = 1) →
        Vf N q ψ ≤ WildeQIT.AFW.qMutualInfo (WildeQIT.AFW.cqState (1 : Matrix (Fin k) (Fin k) ℂ) p
          (fun x => N.apply (vecMulVec (φ x) (star (φ x))))) := by
  classical
  obtain ⟨a0⟩ := ‹Nonempty A›
  have hu : star (Pi.single a0 1 : A → ℂ) ⬝ᵥ (Pi.single a0 1 : A → ℂ) = 1 := by
    simp [dotProduct, Pi.single_apply]
  have hne : (Tset A (KK A)).Nonempty := by
    refine ⟨(Pi.single (⟨0, Nat.succ_pos _⟩ : Fin (KK A)) 1, fun _ => Pi.single a0 1),
      single_mem_stdSimplex ℝ _, fun t => hu⟩
  obtain ⟨qm, hqm, hmax⟩ := (isCompact_T (KK A)).exists_isMaxOn hne (G_contOn N (KK A))
  have hqm1 : (∀ x, 0 ≤ qm.1 x) ∧ ∑ x, qm.1 x = 1 := hqm.1
  have hqm2 : ∀ t, star (qm.2 t) ⬝ᵥ qm.2 t = 1 := hqm.2
  refine ⟨KK A, ⟨qm.1, hqm1.1, hqm1.2⟩, qm.2, hqm2, ?_⟩
  intro ι _ q ψ hq0 hq1 hψ
  rw [mi_afw _ _ (fun x => out_dens N _ (hqm2 x))]
  obtain ⟨q', hq', heq⟩ := reduce N q hq0 hq1 ψ hψ
  rw [← heq]
  have := isMaxOn_iff.1 hmax q' hq'
  rw [Vf_eq N qm.1 qm.2] at this
  exact this

end chan

end HSWAux

open HSWAux in
theorem solution {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] (N : WildeQIT.QChannel A B) :
    WildeQIT.HSW.holevoInfoMixed N.apply = WildeQIT.HSW.holevoInfo N.apply ∧
      ∃ (k : ℕ) (p : WildeQIT.FinDist (Fin k)) (φ : Fin k → A → ℂ),
        (∀ x, star (φ x) ⬝ᵥ φ x = 1) ∧
        WildeQIT.AFW.qMutualInfo (WildeQIT.AFW.cqState (1 : Matrix (Fin k) (Fin k) ℂ) p
          (fun x => N.apply (Matrix.vecMulVec (φ x) (star (φ x))))) =
            WildeQIT.HSW.holevoInfo N.apply := by
  obtain ⟨k, p, φ, hφ, hmax⟩ := exists_max N
  set v0 := WildeQIT.AFW.qMutualInfo (WildeQIT.AFW.cqState (1 : Matrix (Fin k) (Fin k) ℂ) p
          (fun x => N.apply (Matrix.vecMulVec (φ x) (star (φ x))))) with hv0
  have hpure : IsGreatest {r : ℝ | ∃ (k : ℕ) (p : WildeQIT.FinDist (Fin k)) (ψ : Fin k → A → ℂ),
      (∀ x, star (ψ x) ⬝ᵥ ψ x = 1) ∧
      r = WildeQIT.AFW.qMutualInfo (WildeQIT.AFW.cqState (1 : Matrix (Fin k) (Fin k) ℂ) p
        (fun x => N.apply (Matrix.vecMulVec (ψ x) (star (ψ x)))))} v0 := by
    refine ⟨⟨k, p, φ, hφ, rfl⟩, ?_⟩
    rintro r ⟨k', p', ψ', hψ', rfl⟩
    rw [mi_afw _ _ (fun x => out_dens N _ (hψ' x)), ← Vf_eq]
    exact hmax p'.prob ψ' p'.nonneg p'.sum_eq_one hψ'
  have hmixed : IsGreatest {r : ℝ | ∃ (k : ℕ) (p : WildeQIT.FinDist (Fin k))
      (ρ : Fin k → Matrix A A ℂ), (∀ x, WildeQIT.IsDensityOperator (ρ x)) ∧
      r = WildeQIT.AFW.qMutualInfo (WildeQIT.AFW.cqState (1 : Matrix (Fin k) (Fin k) ℂ) p
        (fun x => N.apply (ρ x)))} v0 := by
    refine ⟨⟨k, p, fun x => Matrix.vecMulVec (φ x) (star (φ x)),
      fun x => ⟨Matrix.posSemidef_vecMulVec_self_star _, by rw [vv_trace, hφ x]⟩, rfl⟩, ?_⟩
    rintro r ⟨k', p', ρ, hρ, rfl⟩
    rw [mi_afw _ _ (fun x => ⟨chan_psd N _ (hρ x).1, by rw [chan_trace, (hρ x).2]⟩)]
    obtain ⟨q, ψ, hq0, hq1, hψ, hle⟩ := mixed_le N p' ρ hρ
    exact hle.trans (hmax q ψ hq0 hq1 hψ)
  have h1 : WildeQIT.HSW.holevoInfo N.apply = v0 := hpure.csSup_eq
  have h2 : WildeQIT.HSW.holevoInfoMixed N.apply = v0 := hmixed.csSup_eq
  exact ⟨h2.trans h1.symm, k, p, φ, hφ, h1.symm⟩
