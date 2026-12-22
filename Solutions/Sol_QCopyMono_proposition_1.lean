import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_Influence
import Definitions.Def_QCopyMono_FourierSampling


open QAlgorithms QCopyMono Matrix
open scoped ComplexOrder

namespace Ten

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- tensor product of matrices -/
def pm (M : Fin k → Matrix ι ι ℂ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  fun z w => ∏ j, M j (z j) (w j)

/-- tensor product of vectors -/
def pv (φ : Fin k → ι → ℂ) : (Fin k → ι) → ℂ := fun z => ∏ j, φ j (z j)

theorem sum_prod (F : Fin k → ι → ℂ) : ∑ z : Fin k → ι, ∏ j, F j (z j) = ∏ j, ∑ x, F j x := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem pm_mul (A B : Fin k → Matrix ι ι ℂ) : pm (fun j => A j * B j) = pm A * pm B := by
  ext z w
  simp only [pm, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [sum_prod (fun j x => A j (z j) x * B j x (w j))]

theorem pm_conj (A : Fin k → Matrix ι ι ℂ) : pm (fun j => (A j)ᴴ) = (pm A)ᴴ := by
  ext z w
  simp [pm, Matrix.conjTranspose_apply]

theorem pm_one : pm (fun _ : Fin k => (1 : Matrix ι ι ℂ)) = 1 := by
  ext z w
  simp only [pm, Matrix.one_apply]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem pm_psd (M : Fin k → Matrix ι ι ℂ) (h : ∀ j, (M j).PosSemidef) : (pm M).PosSemidef := by
  have h' : ∀ j, ∃ B : Matrix ι ι ℂ, M j = Bᴴ * B := fun j => by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h j).nonneg
  choose B hB using h'
  have : M = fun j => (B j)ᴴ * B j := funext hB
  rw [this, pm_mul, pm_conj]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem pm_form (M : Fin k → Matrix ι ι ℂ) (φ : Fin k → ι → ℂ) :
    star (pv φ) ⬝ᵥ (pm M *ᵥ pv φ) = ∏ j, star (φ j) ⬝ᵥ (M j *ᵥ φ j) := by
  simp only [dotProduct, Matrix.mulVec]
  rw [← sum_prod (fun j x => star (φ j) x * ∑ y, M j x y * φ j y)]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.prod_mul_distrib, ← sum_prod (fun j y => M j (z j) y * φ j y)]
  congr 1
  · simp [pv]
  · apply Finset.sum_congr rfl; intro w _
    simp only [pm, pv, Finset.prod_mul_distrib]

variable {O : Type*} [Fintype O] [DecidableEq O]

/-- the accepting effect of a product POVM with accepting set `A` -/
def eff (P : Fin k → O → Matrix ι ι ℂ) (A : Finset (Fin k → O)) :
    Matrix (Fin k → ι) (Fin k → ι) ℂ := ∑ a ∈ A, pm fun j => P j (a j)

theorem eff_psd (P : Fin k → O → Matrix ι ι ℂ) (hP : ∀ j o, (P j o).PosSemidef)
    (A : Finset (Fin k → O)) : (eff P A).PosSemidef :=
  Matrix.posSemidef_sum _ fun a _ => pm_psd _ fun j => hP j (a j)

theorem eff_univ (P : Fin k → O → Matrix ι ι ℂ) (h1 : ∀ j, ∑ o, P j o = 1) :
    eff P Finset.univ = 1 := by
  rw [← pm_one]
  ext z w
  simp only [eff, Matrix.sum_apply, pm]
  rw [sum_prod (fun j o => P j o (z j) (w j))]
  apply Finset.prod_congr rfl
  intro j _
  rw [← h1 j, Matrix.sum_apply]

theorem eff_isEffect (P : Fin k → O → Matrix ι ι ℂ) (hP : ∀ j o, (P j o).PosSemidef)
    (h1 : ∀ j, ∑ o, P j o = 1) (A : Finset (Fin k → O)) : IsEffect (eff P A) := by
  refine ⟨eff_psd P hP A, ?_⟩
  have : 1 - eff P A = eff P Aᶜ := by
    rw [← eff_univ P h1, sub_eq_iff_eq_add, eff, eff, eff, Finset.sum_compl_add_sum]
  rw [this]; exact eff_psd P hP _

theorem eff_form (P : Fin k → O → Matrix ι ι ℂ) (A : Finset (Fin k → O)) (φ : Fin k → ι → ℂ)
    (q : Fin k → O → ℝ) (hq : ∀ j o, star (φ j) ⬝ᵥ (P j o *ᵥ φ j) = (q j o : ℂ)) :
    star (pv φ) ⬝ᵥ (eff P A *ᵥ pv φ) = ((∑ a ∈ A, ∏ j, q j (a j) : ℝ) : ℂ) := by
  rw [eff, Matrix.sum_mulVec, dotProduct_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  rw [pm_form]
  exact Finset.prod_congr rfl fun j _ => hq j (a j)

/-! ### Function states -/

variable {n t : ℕ}

theorem copy_eq (f : Qubits n → Bool) (t : ℕ) : copyState f t = pv fun _ => fnState f := rfl

theorem fnState_norm (f : Qubits n → Bool) : star (fnState f) ⬝ᵥ fnState f = 1 := by
  simp only [dotProduct, Fintype.sum_prod_type]
  have : ∀ x : Qubits n, ∑ c : Bool, star (fnState f) (x, c) * fnState f (x, c) = ((1 / 2 ^ n : ℝ) : ℂ) := by
    intro x
    rw [Finset.sum_eq_single (f x)]
    · simp only [fnState, Pi.star_apply, if_true, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
    · intro b _ hb; simp [fnState, hb]
    · simp
  simp only [this]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp

theorem copy_norm (f : Qubits n → Bool) (t : ℕ) : star (copyState f t) ⬝ᵥ copyState f t = 1 := by
  have := pm_form (fun _ : Fin t => (1 : Matrix (X n) (X n) ℂ)) fun _ => fnState f
  rw [pm_one] at this
  simp only [Matrix.one_mulVec, fnState_norm, Finset.prod_const_one] at this
  exact this

theorem form_real {κ : Type*} [Fintype κ] (E : Matrix κ κ ℂ) (hE : E.PosSemidef) (φ : κ → ℂ) :
    0 ≤ (star φ ⬝ᵥ (E *ᵥ φ)).re ∧
      star φ ⬝ᵥ (E *ᵥ φ) = (((star φ ⬝ᵥ (E *ᵥ φ)).re : ℝ) : ℂ) := by
  have h := Complex.le_def.1 (hE.dotProduct_mulVec_nonneg φ)
  refine ⟨h.1, ?_⟩
  apply Complex.ext
  · simp
  · simp [← h.2]

theorem accept_compl {E : Matrix (Fin t → X n) (Fin t → X n) ℂ} (f : Qubits n → Bool) :
    acceptProb (1 - E) f = 1 - acceptProb E f := by
  unfold acceptProb
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, copy_norm]
  simp

theorem accept_mem {E : Matrix (Fin t → X n) (Fin t → X n) ℂ} (hE : IsEffect E)
    (f : Qubits n → Bool) : 0 ≤ acceptProb E f ∧ acceptProb E f ≤ 1 := by
  refine ⟨(form_real E hE.1 _).1, ?_⟩
  have := (form_real _ hE.2 (copyState f t)).1
  have h := accept_compl (E := E) f
  unfold acceptProb at h ⊢
  linarith

/-! ### Reindexing blocks -/

def blk (k t : ℕ) (α : Type*) : (Fin (k * t) → α) ≃ (Fin k → Fin t → α) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl α)).trans (Equiv.curry _ _ _)

theorem blk_apply (z : Fin (k * t) → ι) (i : Fin k) (j : Fin t) :
    blk k t ι z i j = z (finProdFinEquiv (i, j)) := rfl

theorem copy_blk (f : Qubits n → Bool) (k t : ℕ) (z) :
    copyState f (k * t) z = pv (fun _ : Fin k => copyState f t) (blk k t (X n) z) := by
  simp only [copyState, pv, blk_apply]
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]

theorem accept_blk (E : Matrix (Fin k → Fin t → X n) (Fin k → Fin t → X n) ℂ)
    (f : Qubits n → Bool) :
    star (copyState f (k * t)) ⬝ᵥ (E.submatrix (blk k t (X n)) (blk k t (X n)) *ᵥ copyState f (k * t))
     = star (pv fun _ : Fin k => copyState f t) ⬝ᵥ (E *ᵥ (pv fun _ : Fin k => copyState f t)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, copy_blk, Matrix.submatrix_apply]
  rw [← (blk k t (X n)).sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  rw [← (blk k t (X n)).sum_comp]

theorem effect_sub {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (e : κ' ≃ κ) (E : Matrix κ κ ℂ) (hE : IsEffect E) : IsEffect (E.submatrix e e) := by
  refine ⟨hE.1.submatrix e, ?_⟩
  have : (1 : Matrix κ' κ' ℂ) - E.submatrix e e = (1 - E).submatrix e e := by
    rw [Matrix.submatrix_sub]; simp
  rw [this]; exact hE.2.submatrix e

end Ten


open QAlgorithms QCopyMono Matrix
open scoped ComplexOrder

namespace Ten

noncomputable def rr : ℝ := 4 / (3 * Real.sqrt 2)

theorem rr_pos : 0 < rr := by unfold rr; positivity

theorem rr_lt : rr < 1 := by
  unfold rr
  rw [div_lt_one (by positivity)]
  have : (4 / 3 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

theorem sum_prodR {k : ℕ} {O : Type*} [Fintype O] (F : Fin k → O → ℝ) :
    ∑ z : Fin k → O, ∏ j, F j (z j) = ∏ j, ∑ x, F j x := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem maj (k : ℕ) (b : Bool) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1 / 3)
    (A : Finset (Fin k → Bool))
    (hA : ∀ a ∈ A, k ≤ 2 * (Finset.univ.filter fun j => a j = b).card) :
    ∑ a ∈ A, ∏ j, (if a j = b then q else 1 - q) ≤ rr ^ k := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have key : ∀ a ∈ A, ∏ j, (if a j = b then q else 1 - q) ≤
      ∏ j, (if a j = b then q * Real.sqrt 2 else (1 - q) / Real.sqrt 2) := by
    intro a ha
    have e : ∏ j, (if a j = b then q * Real.sqrt 2 else (1 - q) / Real.sqrt 2) =
        (∏ j, (if a j = b then q else 1 - q)) *
          ∏ j, (if a j = b then Real.sqrt 2 else (Real.sqrt 2)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _; split_ifs <;> simp [div_eq_mul_inv]
    rw [e]
    have h4 : 1 ≤ ∏ j, (if a j = b then Real.sqrt 2 else (Real.sqrt 2)⁻¹) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, inv_pow]
      have h5 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (fun j => a j = b)
      simp only [Finset.card_univ, Fintype.card_fin] at h5
      have h6 := hA a ha
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_right₀ h3 (by omega)
    have h7 : 0 ≤ ∏ j, (if a j = b then q else 1 - q) := by
      apply Finset.prod_nonneg; intro j _; split_ifs <;> linarith
    nlinarith
  refine (Finset.sum_le_sum key).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) ?_).trans ?_
  · intro a _ _
    apply Finset.prod_nonneg; intro j _
    split_ifs
    · positivity
    · exact div_nonneg (by linarith) h2.le
  · rw [sum_prodR (fun _ o => if o = b then q * Real.sqrt 2 else (1 - q) / Real.sqrt 2)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h8 : ∑ x : Bool, (if x = b then q * Real.sqrt 2 else (1 - q) / Real.sqrt 2) =
        q * Real.sqrt 2 + (1 - q) / Real.sqrt 2 := by
      cases b <;> simp [add_comm]
    rw [h8]
    have h9 : q * Real.sqrt 2 + (1 - q) / Real.sqrt 2 = (1 + q) / Real.sqrt 2 := by
      field_simp; nlinarith
    rw [h9]
    apply pow_le_pow_left₀
    · positivity
    · unfold rr
      rw [div_le_div_iff₀ h2 (by positivity)]
      nlinarith

theorem amplify_aux (n t k : ℕ) (ε δ : ℝ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ)
    (hE : IsMonoTester ε (1 / 3) t E) (hk : rr ^ k ≤ δ) :
    ∃ E' : Matrix (Fin (k * t) → X n) (Fin (k * t) → X n) ℂ, IsMonoTester ε δ (k * t) E' := by
  let P : Fin k → Bool → Matrix (Fin t → X n) (Fin t → X n) ℂ := fun _ o => if o then E else 1 - E
  let A : Finset (Fin k → Bool) :=
    Finset.univ.filter fun a => k < 2 * (Finset.univ.filter fun j => a j = true).card
  have hP : ∀ j o, (P j o).PosSemidef := by
    intro j o; cases o
    · exact hE.1.2
    · exact hE.1.1
  have h1 : ∀ j, ∑ o, P j o = 1 := by intro j; simp [P]
  have hacc : ∀ f : Qubits n → Bool, acceptProb ((eff P A).submatrix (blk k t (X n)) (blk k t (X n))) f =
      ∑ a ∈ A, ∏ j, (if a j then acceptProb E f else 1 - acceptProb E f) := by
    intro f
    unfold acceptProb
    rw [accept_blk, eff_form P A _ (fun _ o => if o then acceptProb E f else 1 - acceptProb E f),
      Complex.ofReal_re]
    · rfl
    · intro j o
      cases o
      · simp only [P]
        rw [if_neg (by simp), if_neg (by simp), (form_real _ hE.1.2 _).2, ← accept_compl]
        rfl
      · simp only [P]
        exact (form_real _ hE.1.1 _).2
  refine ⟨_, effect_sub (blk k t (X n)) _ (eff_isEffect P hP h1 A), ?_, ?_⟩
  · intro f hf
    have hm := accept_mem hE.1 f
    have h2 := hE.2.1 f hf
    rw [hacc]
    have tot : ∑ a : Fin k → Bool, ∏ j, (if a j then acceptProb E f else 1 - acceptProb E f) = 1 := by
      rw [sum_prodR (fun (_ : Fin k) (o : Bool) => if o = true then acceptProb E f else 1 - acceptProb E f)]
      simp
    have h3 := maj k false (1 - acceptProb E f) (by linarith) (by linarith) Aᶜ (by
      intro a ha
      have h5 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (fun j => a j = true)
      simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at h5
      simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      omega)
    have h4 : ∑ a ∈ Aᶜ, ∏ j, (if a j then acceptProb E f else 1 - acceptProb E f) ≤ rr ^ k := by
      refine le_trans (le_of_eq ?_) h3
      apply Finset.sum_congr rfl; intro a _
      apply Finset.prod_congr rfl; intro j _
      cases a j <;> simp
    rw [← Finset.sum_add_sum_compl A] at tot
    linarith
  · intro f hf
    have hm := accept_mem hE.1 f
    have h2 := hE.2.2 f hf
    rw [hacc]
    exact (maj k true (acceptProb E f) hm.1 h2 A (by
      intro a ha
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      omega)).trans hk

theorem amplify' :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n t : ℕ) (ε : ℝ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
      IsMonoTester ε (1 / 3) t E → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∃ k : ℕ, (k : ℝ) ≤ C₀ * Real.log (1 / δ) ∧
          ∃ E' : Matrix (Fin (k * t) → X n) (Fin (k * t) → X n) ℂ,
            IsMonoTester ε δ (k * t) E' := by
  have hl : 0 < -Real.log rr := by linarith [Real.log_neg rr_pos rr_lt]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (-Real.log rr) + 1 / Real.log 2, by positivity, ?_⟩
  intro n t ε E hE δ hδ hδ2
  have hL : Real.log 2 ≤ Real.log (1 / δ) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  refine ⟨⌈Real.log (1 / δ) / (-Real.log rr)⌉₊, ?_, amplify_aux n t _ ε δ E hE ?_⟩
  · refine (Nat.ceil_lt_add_one (div_nonneg (hl2.le.trans hL) hl.le)).le.trans ?_
    have : 1 ≤ 1 / Real.log 2 * Real.log (1 / δ) := by
      rw [one_div_mul_eq_div, one_le_div hl2]; exact hL
    rw [add_mul, one_div_mul_eq_div]
    linarith
  · have h := Nat.le_ceil (Real.log (1 / δ) / (-Real.log rr))
    set K := ⌈Real.log (1 / δ) / (-Real.log rr)⌉₊
    rw [div_le_iff₀ hl, one_div, Real.log_inv] at h
    rw [← Real.log_le_log_iff (pow_pos rr_pos _) hδ, Real.log_pow]
    linarith

end Ten


open QAlgorithms QCopyMono Matrix
open scoped ComplexOrder

namespace Ten

/-- rank-one projector family read off the rows of `U` -/
def row {O ι : Type*} (U : Matrix O ι ℂ) (o : O) : Matrix ι ι ℂ :=
  Matrix.vecMulVec (star (U o)) (U o)

section
variable {O ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype O]

theorem row_psd (U : Matrix O ι ℂ) (o : O) : (row U o).PosSemidef :=
  Matrix.posSemidef_vecMulVec_star_self (U o)

theorem row_sum (U : Matrix O ι ℂ) (h : Uᴴ * U = 1) : ∑ o, row U o = 1 := by
  rw [← h]; ext x y
  simp [Matrix.sum_apply, row, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem row_form (U : Matrix O ι ℂ) (o : O) (φ : ι → ℂ) :
    star φ ⬝ᵥ (row U o *ᵥ φ) = ((Complex.normSq ((U *ᵥ φ) o) : ℝ) : ℂ) := by
  have h1 : star φ ⬝ᵥ (row U o *ᵥ φ) = star ((U *ᵥ φ) o) * ((U *ᵥ φ) o) := by
    simp only [dotProduct, Matrix.mulVec, row, Matrix.vecMulVec_apply, star_sum, Pi.star_apply]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [star_mul']; ring
  rw [h1, Complex.star_def, mul_comm, Complex.mul_conj]

theorem row_prob (U : Matrix O ι ℂ) (h : Uᴴ * U = 1) (φ : ι → ℂ) (hφ : star φ ⬝ᵥ φ = 1) :
    ∑ o, Complex.normSq ((U *ᵥ φ) o) = 1 := by
  have h1 : ∑ o, star φ ⬝ᵥ (row U o *ᵥ φ) = 1 := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, row_sum U h, Matrix.one_mulVec, hφ]
  simp only [row_form] at h1
  exact_mod_cast h1
end

/-! ### Variance of a sum of independent variables, as finite sums -/

theorem var_sum {k : ℕ} {O : Type*} [Fintype O] (q g : Fin k → O → ℝ) (h1 : ∀ j, ∑ o, q j o = 1)
    (h0 : ∀ j, ∑ o, q j o * g j o = 0) :
    ∑ a : Fin k → O, (∏ j, q j (a j)) * (∑ j, g j (a j)) ^ 2 =
      ∑ j, ∑ o, q j o * g j o ^ 2 := by
  have h2 : ∀ a : Fin k → O, (∏ j, q j (a j)) * (∑ j, g j (a j)) ^ 2 =
      ∑ i, ∑ l, ∏ j, (q j (a j) * (if j = i then g j (a j) else 1) *
        (if j = l then g j (a j) else 1)) := by
    intro a
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp [mul_assoc]
  simp only [h2]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  have h3 : ∀ l, ∑ a : Fin k → O, ∏ j, (q j (a j) * (if j = i then g j (a j) else 1) *
        (if j = l then g j (a j) else 1)) =
      ∏ j, ∑ o, (q j o * (if j = i then g j o else 1) * (if j = l then g j o else 1)) := fun l =>
    sum_prodR (fun j o => q j o * (if j = i then g j o else 1) * (if j = l then g j o else 1))
  simp only [h3]
  rw [Finset.sum_eq_single i]
  · rw [Finset.prod_eq_single i]
    · simp only [if_true]; apply Finset.sum_congr rfl; intro o _; ring
    · intro j _ hj; simp [hj, h1]
    · simp
  · intro l _ hl
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Ne.symm hl, h0]
  · simp

theorem cheb {k : ℕ} {O : Type*} [Fintype O] (q w : Fin k → O → ℝ) (hq : ∀ j o, 0 ≤ q j o)
    (h1 : ∀ j, ∑ o, q j o = 1) (V η μ : ℝ) (hη : 0 < η)
    (hμ : ∑ j, ∑ o, q j o * w j o = μ)
    (hV : ∑ j, ∑ o, q j o * w j o ^ 2 ≤ V) (A : Finset (Fin k → O))
    (hA : ∀ a ∈ A, η ≤ |∑ j, w j (a j) - μ|) :
    ∑ a ∈ A, ∏ j, q j (a j) ≤ V / η ^ 2 := by
  let ν : Fin k → ℝ := fun j => ∑ o, q j o * w j o
  have h0 : ∀ j, ∑ o, q j o * (w j o - ν j) = 0 := by
    intro j
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, ν]; ring
  have hv := var_sum q (fun j o => w j o - ν j) h1 h0
  have hle : ∑ j, ∑ o, q j o * (w j o - ν j) ^ 2 ≤ V := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hV
    have : ∑ o, q j o * (w j o - ν j) ^ 2 = ∑ o, q j o * w j o ^ 2 - ν j ^ 2 := by
      have h : ∀ o, q j o * (w j o - ν j) ^ 2 =
          q j o * w j o ^ 2 - 2 * ν j * (q j o * w j o) + ν j ^ 2 * q j o := by intro o; ring
      simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
      simp only [ν]; ring
    rw [this]; linarith [sq_nonneg (ν j)]
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  refine le_trans ?_ (hv.le.trans hle)
  refine (Finset.sum_le_sum (g := fun a => (∏ j, q j (a j)) * (∑ j, (w j (a j) - ν j)) ^ 2)
    fun a ha => ?_).trans ?_
  · apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun j _ => hq j _)
    rw [Finset.sum_sub_distrib, show ∑ j, ν j = μ from hμ, ← sq_abs (_ - μ)]
    exact pow_le_pow_left₀ hη.le (hA a ha) 2
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => hq j _) (sq_nonneg _)

/-- The threshold tester built from `m` measurements of each of two bases. -/
theorem threshold {n : ℕ} (U : Bool → Matrix (X n) (X n) ℂ) (hU : ∀ c, (U c)ᴴ * U c = 1)
    (W : Bool → X n → ℝ) (θ : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ E : Matrix (Fin (m + m) → X n) (Fin (m + m) → X n) ℂ, IsEffect E ∧
      ∀ (f : Qubits n → Bool) (μ v η : ℝ), 0 < η →
        (∑ c, ∑ o, Complex.normSq ((U c *ᵥ fnState f) o) * W c o = μ) →
        (∑ c, ∑ o, Complex.normSq ((U c *ᵥ fnState f) o) * W c o ^ 2 ≤ v) →
        (μ ≤ θ - η → 1 - v / (m * η ^ 2) ≤ acceptProb E f) ∧
        (θ + η ≤ μ → acceptProb E f ≤ v / (m * η ^ 2)) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let ty : Fin (m + m) → Bool := fun j => decide ((j : ℕ) < m)
  let w : Fin (m + m) → X n → ℝ := fun j o => W (ty j) o / m
  let A : Finset (Fin (m + m) → X n) := Finset.univ.filter fun a => ∑ j, w j (a j) < θ
  let P : Fin (m + m) → X n → Matrix (X n) (X n) ℂ := fun j o => row (U (ty j)) o
  have hP : ∀ j o, (P j o).PosSemidef := fun j o => row_psd _ _
  have h1 : ∀ j, ∑ o, P j o = 1 := fun j => row_sum _ (hU _)
  refine ⟨eff P A, eff_isEffect P hP h1 A, ?_⟩
  intro f μ v η hη hμ hv
  let q : Fin (m + m) → X n → ℝ := fun j o => Complex.normSq ((U (ty j) *ᵥ fnState f) o)
  have hacc : acceptProb (eff P A) f = ∑ a ∈ A, ∏ j, q j (a j) := by
    unfold acceptProb
    rw [copy_eq, eff_form P A _ q (fun j o => row_form _ _ _), Complex.ofReal_re]
  have hq : ∀ j o, 0 ≤ q j o := fun j o => Complex.normSq_nonneg _
  have hq1 : ∀ j, ∑ o, q j o = 1 := fun j => row_prob _ (hU _) _ (fnState_norm f)
  have hsplit : ∀ F : Bool → ℝ, ∑ j : Fin (m + m), F (ty j) = m * ∑ c, F c := by
    intro F
    rw [Fin.sum_univ_add]
    have a1 : ∀ i : Fin m, ty (Fin.castAdd m i) = true := by intro i; simp [ty]
    have a2 : ∀ i : Fin m, ty (Fin.natAdd m i) = false := by intro i; simp [ty]
    simp only [a1, a2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fintype.sum_bool]
    ring
  have hμ' : ∑ j, ∑ o, q j o * w j o = μ := by
    rw [← hμ]
    refine (hsplit fun c => ∑ o, Complex.normSq ((U c *ᵥ fnState f) o) * (W c o / m)).trans ?_
    simp only [← mul_div_assoc, ← Finset.sum_div]
    field_simp
  have hv' : ∑ j, ∑ o, q j o * w j o ^ 2 ≤ v / m := by
    refine le_trans (le_of_eq ((hsplit fun c => ∑ o, Complex.normSq ((U c *ᵥ fnState f) o) * (W c o / m) ^ 2).trans ?_))
      (div_le_div_of_nonneg_right hv hm'.le)
    simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div]
    field_simp
  have hch := fun B hB => cheb q w hq hq1 (v / m) η μ hη hμ' hv' B hB
  rw [div_div] at hch
  rw [hacc]
  constructor
  · intro h
    have tot : ∑ a : Fin (m + m) → X n, ∏ j, q j (a j) = 1 := by
      rw [sum_prodR]; simp [hq1]
    have h3 := hch Aᶜ (by
      intro a ha
      simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      exact le_trans (by linarith) (le_abs_self _))
    rw [← Finset.sum_add_sum_compl A] at tot
    linarith
  · intro h
    exact hch A (by
      intro a ha
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact le_trans (by linarith) (neg_le_abs _))

/-- the trivial tester when nothing is far -/
theorem trivial_tester {n : ℕ} (ε δ : ℝ) (hδ : 0 < δ) (h : ∀ f : Qubits n → Bool, ¬ IsFar ε f) :
    IsMonoTester ε δ 0 (1 : Matrix (Fin 0 → X n) (Fin 0 → X n) ℂ) := by
  refine ⟨⟨Matrix.PosSemidef.one, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩, ?_, ?_⟩
  · intro f _
    unfold acceptProb
    rw [Matrix.one_mulVec, copy_norm]; simp [hδ.le]
  · intro f hf; exact absurd hf (h f)

theorem not_far {n : ℕ} (ε : ℝ) (h : 1 < ε) (f : Qubits n → Bool) : ¬ IsFar ε f := by
  intro hf
  have h1 := hf (fun _ => true) (fun _ _ _ => le_rfl)
  have : relDist f (fun _ => true) ≤ 1 := by
    unfold relDist
    rw [div_le_one (by positivity)]
    have := Finset.card_le_univ (Finset.univ.filter fun x => f x ≠ true)
    calc ((Finset.univ.filter fun x => f x ≠ true).card : ℝ) ≤ (Fintype.card (Qubits n) : ℝ) := by
          exact_mod_cast this
      _ = 2 ^ n := by simp
  linarith

end Ten


open QAlgorithms QCopyMono

namespace Four

variable {n : ℕ}

theorem flip_flip (x : Qubits n) (i : Fin n) : QCopyMono.flip (QCopyMono.flip x i) i = x := by
  ext j; by_cases h : j = i
  · subst h; simp [QCopyMono.flip]
  · simp [QCopyMono.flip, h]

theorem flip_same (x : Qubits n) (i : Fin n) : QCopyMono.flip x i i = !x i := by
  simp [QCopyMono.flip]

theorem flip_ne (x : Qubits n) {i j : Fin n} (h : j ≠ i) : QCopyMono.flip x i j = x j := by
  simp [QCopyMono.flip, h]

theorem sum_flip {M : Type*} [AddCommMonoid M] (i : Fin n) (φ : Qubits n → M) :
    ∑ x, φ (QCopyMono.flip x i) = ∑ x, φ x :=
  Fintype.sum_equiv ⟨fun x => QCopyMono.flip x i, fun x => QCopyMono.flip x i,
    fun x => flip_flip x i, fun x => flip_flip x i⟩ _ _ (fun _ => rfl)

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]
theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by rw [sq, sgn_mul_self]
theorem sgn_not (b : Bool) : sgn (!b) = - sgn b := by cases b <;> simp [sgn]
theorem sgn_add (a b : Bool) : sgn (a + b) = sgn a * sgn b := by
  have h : a + b = xor a b := rfl
  rw [h]; cases a <;> cases b <;> simp [sgn]
theorem sgn_zero : sgn (0 : Bool) = 1 := rfl
theorem sgn_sum {ι : Type*} (s : Finset ι) (a : ι → Bool) :
    sgn (∑ i ∈ s, a i) = ∏ i ∈ s, sgn (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, sgn_add, ih]

/-- characters -/
noncomputable def chi (S : Finset (Fin n)) (x : Qubits n) : ℝ := ∏ i ∈ S, sgn (x i)

theorem chi_flip (S : Finset (Fin n)) (x : Qubits n) (i : Fin n) :
    chi S (QCopyMono.flip x i) = (if i ∈ S then -1 else 1) * chi S x := by
  unfold chi
  split_ifs with h
  · rw [← Finset.mul_prod_erase _ _ h, ← Finset.mul_prod_erase S (fun i => sgn (x i)) h, flip_same,
      sgn_not]
    rw [Finset.prod_congr rfl (g := fun i => sgn (x i))]
    · ring
    · intro j hj; rw [flip_ne _ (Finset.ne_of_mem_erase hj)]
  · rw [one_mul]
    apply Finset.prod_congr rfl
    intro j hj; rw [flip_ne]; rintro rfl; exact h hj

theorem sum_chi_chi (x y : Qubits n) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then 2 ^ n else 0 := by
  have h : ∑ S : Finset (Fin n), chi S x * chi S y = ∏ i : Fin n, (1 + sgn (x i) * sgn (y i)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro S _
    rw [chi, chi, Finset.prod_mul_distrib]
  rw [h]
  split_ifs with hxy
  · subst hxy
    simp only [sgn_mul_self]
    simp; norm_num
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    revert hi
    cases x i <;> cases y i <;> simp [sgn]

/-- general coefficient -/
noncomputable def co (h : Qubits n → ℝ) (S : Finset (Fin n)) : ℝ := (∑ x, h x * chi S x) / 2 ^ n

theorem fc_eq (f : Qubits n → Bool) (S) : fourierCoeff f S = co (fun x => sgn (f x)) S := rfl

theorem parseval (h : Qubits n → ℝ) : ∑ S, co h S ^ 2 = (∑ x, h x ^ 2) / 2 ^ n := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have : ∀ S, co h S ^ 2 = (∑ x, ∑ y, h x * h y * (chi S x * chi S y)) / (2 ^ n * 2 ^ n) := by
    intro S
    rw [co, div_pow, sq, sq, Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring
  simp only [this]
  rw [← Finset.sum_div, Finset.sum_comm]
  have h3 : ∀ x : Qubits n, ∑ S : Finset (Fin n), ∑ y, h x * h y * (chi S x * chi S y) =
      h x ^ 2 * 2 ^ n := by
    intro x
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_chi_chi]
    simp [sq]
  simp only [h3]
  rw [← Finset.sum_mul]
  field_simp

theorem parseval_one (f : Qubits n → Bool) : ∑ S, fourierCoeff f S ^ 2 = 1 := by
  simp only [fc_eq, parseval, sgn_sq]
  simp

theorem co_flip (f : Qubits n → Bool) (i : Fin n) (S) :
    co (fun x => (sgn (f x) - sgn (f (QCopyMono.flip x i))) / 2) S =
      if i ∈ S then fourierCoeff f S else 0 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h1 : ∑ x, sgn (f (QCopyMono.flip x i)) * chi S x =
      (if i ∈ S then -1 else 1) * ∑ x, sgn (f x) * chi S x := by
    rw [← sum_flip i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [flip_flip, chi_flip]; ring
  have h3 : ∑ x, (sgn (f x) - sgn (f (QCopyMono.flip x i))) / 2 * chi S x =
      (∑ x, sgn (f x) * chi S x - ∑ x, sgn (f (QCopyMono.flip x i)) * chi S x) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _; ring
  rw [co, h3, h1, fc_eq, co]
  split_ifs
  · ring
  · simp

theorem inf_eq (f : Qubits n → Bool) (i : Fin n) :
    ((Finset.univ.filter fun x => f x ≠ f (QCopyMono.flip x i)).card : ℝ) / 2 ^ n =
      ∑ S, if i ∈ S then fourierCoeff f S ^ 2 else 0 := by
  have h := parseval (fun x => (sgn (f x) - sgn (f (QCopyMono.flip x i))) / 2)
  simp only [co_flip] at h
  rw [Finset.card_filter]
  push_cast
  refine Eq.trans ?_ (h.symm.trans ?_)
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    generalize f x = a; generalize f (QCopyMono.flip x i) = b
    cases a <;> cases b <;> simp [sgn] <;> norm_num
  · apply Finset.sum_congr rfl
    intro S _; split_ifs <;> simp

theorem influence_eq (f : Qubits n → Bool) :
    influence f = ∑ S : Finset (Fin n), (S.card : ℝ) * fourierCoeff f S ^ 2 := by
  unfold influence
  simp only [inf_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_filter]
  simp

theorem influence_nonneg (f : Qubits n → Bool) : 0 ≤ influence f := by
  unfold influence; positivity

/-- the Cauchy–Schwarz bound on the level one weight -/
theorem level_one (f : Qubits n → Bool) :
    |∑ i : Fin n, fourierCoeff f {i}| ≤ Real.sqrt n := by
  have h1 : (∑ i : Fin n, fourierCoeff f {i}) ^ 2 ≤ n := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => fourierCoeff f {i})
    have h2 : ∑ i : Fin n, fourierCoeff f {i} ^ 2 ≤ 1 := by
      rw [← parseval_one f]
      have h3 : ∑ S ∈ Finset.univ.map ⟨fun i : Fin n => ({i} : Finset (Fin n)), Finset.singleton_injective⟩,
          fourierCoeff f S ^ 2 = ∑ i : Fin n, fourierCoeff f {i} ^ 2 := by
        rw [Finset.sum_map]; rfl
      rw [← h3]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  exact Real.abs_le_sqrt h1

/-- signed level one: `∑ ĝ({i}) = I[f] - 2 ∑ (violations)` -/
theorem level_one_eq (f : Qubits n → Bool) :
    influence f - ∑ i : Fin n, fourierCoeff f {i} = 2 * ((Finset.univ.filter
      fun p : Qubits n × Fin n =>
      (p.1 p.2 = false ∧ f p.1 = true ∧ f (QCopyMono.flip p.1 p.2) = false) ∨
        (p.1 p.2 = true ∧ f p.1 = false ∧ f (QCopyMono.flip p.1 p.2) = true)).card : ℝ) / 2 ^ n := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  push_cast
  rw [influence, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : fourierCoeff f {i} = (∑ x, (sgn (f x) - sgn (f (QCopyMono.flip x i))) / 2 * sgn (x i)) / 2 ^ n := by
    have := co_flip f i {i}
    simp only [Finset.mem_singleton, if_true] at this
    rw [← this, co]
    simp [chi]
  rw [h1, Finset.card_filter, ← sub_div]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  generalize f x = a; generalize f (QCopyMono.flip x i) = b; generalize x i = c
  cases a <;> cases b <;> cases c <;> simp [sgn] <;> norm_num

end Four


open QAlgorithms QCopyMono Matrix

namespace Four

variable {n : ℕ}

theorem normSq_real (r : ℝ) : Complex.normSq (r : ℂ) = r ^ 2 := by
  rw [Complex.normSq_ofReal, sq]

theorem comp_eq (f : Qubits n → Bool) (a : X n) :
    compProb f a = if a.2 = f a.1 then 1 / 2 ^ n else 0 := by
  unfold compProb fnState
  split_ifs
  · rw [normSq_real, inv_pow, Real.sq_sqrt (by positivity), one_div]
  · simp

theorem sum_comp (f : Qubits n → Bool) (W : X n → ℝ) :
    ∑ a, compProb f a * W a = (∑ x, W (x, f x)) / 2 ^ n := by
  rw [Fintype.sum_prod_type, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  simp only [comp_eq]
  rw [Finset.sum_eq_single (f x)]
  · simp; ring
  · intro b _ hb; simp [hb]
  · simp

theorem had_eq (f : Qubits n → Bool) (s : Qubits n) (b : Bool) :
    (hadMat n *ᵥ fnState f) (s, b) =
      (((Real.sqrt (2 ^ (n + 1)))⁻¹ * (Real.sqrt (2 ^ n))⁻¹ *
        ∑ x, chi (outSet s) x * sgn (b && f x) : ℝ) : ℂ) := by
  have hchi : ∀ x, sgn (dotBits s x) = chi (outSet s) x := by
    intro x
    unfold dotBits
    rw [sgn_sum, chi, outSet, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    cases s i <;> cases x i <;> simp [sgn]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp only [hadMat, fnState, if_true, sgn_add, hchi]
    push_cast; ring
  · intro c _ hc; simp [fnState, hc]
  · simp

theorem had_const : ((Real.sqrt (2 ^ (n + 1)))⁻¹ * (Real.sqrt (2 ^ n))⁻¹) ^ 2 =
    1 / (2 * (2 ^ n) ^ 2) := by
  rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    pow_succ]
  field_simp

theorem fp_true (f : Qubits n → Bool) (s : Qubits n) :
    fourierProb f (s, true) = fourierCoeff f (outSet s) ^ 2 / 2 := by
  unfold fourierProb
  rw [had_eq, normSq_real, mul_pow, had_const]
  simp only [Bool.true_and, QCopyMono.fourierCoeff]
  rw [div_pow]
  have : ∑ x, chi (outSet s) x * sgn (f x) = ∑ x, sgn (f x) * ∏ i ∈ outSet s, sgn (x i) := by
    apply Finset.sum_congr rfl; intro x _; rw [chi]; ring
  rw [this]; field_simp

theorem sum_outSet {M : Type*} [AddCommMonoid M] (F : Finset (Fin n) → M) :
    ∑ s : Qubits n, F (outSet s) = ∑ S, F S := by
  classical
  refine Fintype.sum_equiv ⟨outSet, fun S i => decide (i ∈ S), ?_, ?_⟩ _ _ (fun _ => rfl)
  · intro s; ext i; simp [outSet]
  · intro S; ext i; simp [outSet]

theorem fp_true_sum (f : Qubits n → Bool) : ∑ s : Qubits n, fourierProb f (s, true) = 1 / 2 := by
  simp only [fp_true]
  rw [← Finset.sum_div, sum_outSet (fun S => fourierCoeff f S ^ 2), parseval_one]

theorem fp_false_sum (f : Qubits n → Bool) : ∑ s : Qubits n, fourierProb f (s, false) = 1 / 2 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h := parseval_one (fun _ : Qubits n => false)
  have : ∀ s : Qubits n, fourierProb f (s, false) =
      fourierCoeff (fun _ : Qubits n => false) (outSet s) ^ 2 / 2 := by
    intro s
    rw [← fp_true]
    unfold fourierProb
    rw [had_eq, had_eq]
    simp
  simp only [this]
  rw [← Finset.sum_div, sum_outSet (fun S => fourierCoeff (fun _ : Qubits n => false) S ^ 2), h]

theorem fp_total (f : Qubits n → Bool) : ∑ a, fourierProb f a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, fp_true_sum, fp_false_sum]
  norm_num

theorem comp_total (f : Qubits n → Bool) : ∑ a, compProb f a = 1 := by
  have := sum_comp f (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; simp

theorem fp_Y (f : Qubits n → Bool) (r : ℝ → ℝ) (hr : r 0 = 0) :
    ∑ a, fourierProb f a * r (fourierY a) =
      ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 / 2 * r (2 * S.card) := by
  rw [Fintype.sum_prod_type, ← sum_outSet (fun S => fourierCoeff f S ^ 2 / 2 * r (2 * S.card))]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_bool]
  simp [fourierY, fp_true, hr]

theorem fp_EY (f : Qubits n → Bool) : ∑ a, fourierProb f a * fourierY a = influence f := by
  refine (fp_Y f (fun y => y) rfl).trans ?_
  rw [influence_eq]
  apply Finset.sum_congr rfl; intro S _; ring

theorem fp_EY2 (f : Qubits n → Bool) : ∑ a, fourierProb f a * fourierY a ^ 2 =
      2 * ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fourierCoeff f S ^ 2 := by
  rw [fp_Y f (fun y => y ^ 2) (by simp), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S _; ring

theorem level_two_le (f : Qubits n → Bool) :
    2 * ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fourierCoeff f S ^ 2 ≤ 2 * n * influence f := by
  rw [influence_eq, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum; intro S _
  have h : (S.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h)) (sq_nonneg (fourierCoeff f S))]

theorem var_le {ι : Type*} [Fintype ι] (p W : ι → ℝ) (μ : ℝ) (hp : ∑ a, p a = 1)
    (hW : ∑ a, p a * W a = μ) : ∑ a, p a * (W a - μ) ^ 2 ≤ ∑ a, p a * W a ^ 2 := by
  have : ∑ a, p a * (W a - μ) ^ 2 = ∑ a, p a * W a ^ 2 - μ ^ 2 := by
    have h : ∀ a, p a * (W a - μ) ^ 2 = p a * W a ^ 2 - 2 * μ * (p a * W a) + μ ^ 2 * p a := by
      intro a; ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hW]
    ring
  rw [this]; linarith [sq_nonneg μ]

theorem cp_EZ (f : Qubits n → Bool) :
    ∑ a, compProb f a * estZ a = ∑ i : Fin n, fourierCoeff f {i} := by
  rw [sum_comp]
  simp only [estZ, QCopyMono.fourierCoeff, Finset.mul_sum, Finset.prod_singleton]
  rw [Finset.sum_comm, Finset.sum_div]

theorem sum_sgn_sgn (i j : Fin n) :
    ∑ x : Qubits n, sgn (x i) * sgn (x j) = if i = j then 2 ^ n else 0 := by
  split_ifs with h
  · subst h; simp [sgn_mul_self]
  · have h1 := sum_flip i (fun x : Qubits n => sgn (x i) * sgn (x j))
    simp only [flip_same, flip_ne _ (Ne.symm h), sgn_not, neg_mul, Finset.sum_neg_distrib] at h1
    linarith

theorem cp_EZ2 (f : Qubits n → Bool) : ∑ a, compProb f a * estZ a ^ 2 = n := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [sum_comp f (fun a => estZ a ^ 2)]
  simp only [estZ, mul_pow, sgn_sq, one_mul, sq (∑ i, sgn _), Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have : ∀ i : Fin n, ∑ x : Qubits n, ∑ j, sgn (x i) * sgn (x j) = 2 ^ n := by
    intro i; rw [Finset.sum_comm]; simp [sum_sgn_sgn]
  simp only [this]
  simp

end Four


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


open QAlgorithms QCopyMono Matrix

namespace Ten
open Four

variable {n : ℕ}

theorem had_unitary (n : ℕ) : (hadMat n)ᴴ * hadMat n = 1 := by
  have hchi : ∀ s x : Qubits n, sgn (dotBits s x) = chi (outSet s) x := by
    intro s x
    unfold dotBits
    rw [sgn_sum, chi, outSet, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    cases s i <;> cases x i <;> simp [sgn]
  have hc : ((Real.sqrt (2 ^ (n + 1)))⁻¹) ^ 2 = 1 / (2 * 2 ^ n) := by
    rw [inv_pow, Real.sq_sqrt (by positivity), pow_succ]; field_simp
  ext ⟨x, c⟩ ⟨y, c'⟩
  rw [Matrix.mul_apply]
  have h : ∀ a : X n, (hadMat n)ᴴ (x, c) a * hadMat n a (y, c') =
      (((1 / (2 * 2 ^ n)) * ((chi (outSet a.1) x * chi (outSet a.1) y) *
        (sgn (a.2 && c) * sgn (a.2 && c'))) : ℝ) : ℂ) := by
    intro a
    rw [Matrix.conjTranspose_apply]
    simp only [hadMat, Complex.star_def, sgn_add, hchi]
    rw [← Complex.ofReal_mul, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← hc]
    congr 1; ring
  simp only [h]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_outSet (fun S => chi S x * chi S y), sum_chi_chi]
  by_cases h1 : x = y
  · subst h1
    by_cases h2 : c = c'
    · subst h2
      rw [Matrix.one_apply_eq]
      cases c <;> simp [sgn] <;> norm_num <;> field_simp
    · rw [Matrix.one_apply_ne (by simpa using h2)]
      cases c <;> cases c' <;> simp_all [sgn]
  · rw [Matrix.one_apply_ne (by intro h; exact h1 (congrArg Prod.fst h))]
    simp [h1]

/-- the two bases of the Fourier tester -/
noncomputable def UF (n : ℕ) (c : Bool) : Matrix (X n) (X n) ℂ := if c then hadMat n else 1
noncomputable def WF (n : ℕ) (c : Bool) (o : X n) : ℝ := if c then fourierY o else - estZ o

theorem UF_unit (c : Bool) : (UF n c)ᴴ * UF n c = 1 := by
  cases c
  · simp [UF]
  · simpa [UF] using had_unitary n

theorem UF_true (f : Qubits n → Bool) (o) :
    Complex.normSq ((UF n true *ᵥ fnState f) o) = fourierProb f o := rfl

theorem UF_false (f : Qubits n → Bool) (o) :
    Complex.normSq ((UF n false *ᵥ fnState f) o) = compProb f o := by
  simp [UF, compProb]

theorem mono_infl (f : Qubits n → Bool) (hf : Monotone f) :
    influence f = ∑ i : Fin n, QCopyMono.fourierCoeff f {i} := by
  have h := level_one_eq f
  rw [Finset.card_eq_zero.2, Nat.cast_zero, mul_zero, zero_div] at h
  · linarith
  · rw [Finset.filter_eq_empty_iff]
    rintro ⟨x, i⟩ _ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · simp only at h1 h2 h3
      have : x ≤ QCopyMono.flip x i := by
        intro j; by_cases hj : j = i
        · subst hj; rw [h1]; exact Bool.false_le _
        · rw [flip_ne _ hj]
      have := hf this
      rw [h2, h3] at this; exact absurd this (by decide)
    · simp only at h1 h2 h3
      have : QCopyMono.flip x i ≤ x := by
        intro j; by_cases hj : j = i
        · subst hj; rw [h1]; exact Bool.le_true _
        · rw [flip_ne _ hj]
      have := hf this
      rw [h2, h3] at this; exact absurd this (by decide)

theorem mono_infl_le (f : Qubits n → Bool) (hf : Monotone f) : influence f ≤ Real.sqrt n := by
  rw [mono_infl f hf]; exact (le_abs_self _).trans (level_one f)

theorem far_level (f : Qubits n → Bool) (ε : ℝ) (hf : IsFar ε f) :
    2 * ε ≤ influence f - ∑ i : Fin n, QCopyMono.fourierCoeff f {i} := by
  have h := Eq3.far_bound f ε hf
  rw [level_one_eq, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (by norm_num)
  congr 2
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem prop1_third (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ m : ℕ, (m : ℝ) ≤ 73 * ((n : ℝ) ^ (3 / 2 : ℝ) / ε ^ 2) ∧
      ∃ E : Matrix (Fin (m + m) → X n) (Fin (m + m) → X n) ℂ, IsMonoTester ε (1 / 3) (m + m) E := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set s := Real.sqrt n with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hn'
  have hss : s ^ 2 = n := Real.sq_sqrt (by linarith)
  have h32 : (n : ℝ) ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [h32]
  set R := s ^ 3 / ε ^ 2 with hR
  have hR1 : s ≤ R := by
    rw [hR, le_div_iff₀ (by positivity)]
    have : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    nlinarith [pow_le_pow_left₀ zero_le_one hs1 2, mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ s)]
  have hRe : R * ε ^ 2 = s ^ 3 := by rw [hR]; field_simp
  have hm : 72 * R ≤ (⌈72 * R⌉₊ : ℝ) := Nat.le_ceil _
  have hm2 : (⌈72 * R⌉₊ : ℝ) ≤ 73 * R := by
    refine (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  set m := ⌈72 * R⌉₊
  have hmR : (0 : ℝ) < m := by linarith
  have hm1 : 1 ≤ m := by exact_mod_cast hmR
  refine ⟨m, hm2, ?_⟩
  obtain ⟨E, hE, hacc⟩ := threshold (UF n) UF_unit (WF n) ε m hm1
  refine ⟨E, hE, ?_⟩
  have hmu : ∀ f : Qubits n → Bool,
      ∑ c, ∑ o, Complex.normSq ((UF n c *ᵥ fnState f) o) * WF n c o =
        influence f - ∑ i : Fin n, QCopyMono.fourierCoeff f {i} := by
    intro f
    rw [Fintype.sum_bool]
    simp only [UF_true, UF_false, WF, if_true, Bool.false_eq_true, if_false, mul_neg,
      Finset.sum_neg_distrib, fp_EY, cp_EZ]
    ring
  have hva : ∀ f : Qubits n → Bool,
      ∑ c, ∑ o, Complex.normSq ((UF n c *ᵥ fnState f) o) * WF n c o ^ 2 ≤
        2 * n * influence f + n := by
    intro f
    rw [Fintype.sum_bool]
    simp only [UF_true, UF_false, WF, if_true, Bool.false_eq_true, if_false, neg_sq]
    rw [fp_EY2, cp_EZ2]
    linarith [level_two_le f]
  have small : ∀ I : ℝ, 0 ≤ I → I ≤ 2 * s → (2 * n * I + n) / (m * ε ^ 2) ≤ 1 / 3 := by
    intro I h0 hI
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 72 * s ^ 3 ≤ m * ε ^ 2 := by
      rw [← hRe]; nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg ε)]
    have h2 : (2 * n * I + n) ≤ 5 * s ^ 3 := by
      rw [← hss]
      nlinarith [mul_le_mul_of_nonneg_left hI (sq_nonneg s), mul_le_mul_of_nonneg_left hs1 (sq_nonneg s)]
    have h4 : 0 ≤ s ^ 3 := by positivity
    linarith
  constructor
  · intro f hf
    have h1 := (hacc f _ _ ε hε (hmu f) (hva f)).1 (by rw [mono_infl f hf]; linarith)
    have h2 := small _ (influence_nonneg f) ((mono_infl_le f hf).trans (by linarith))
    linarith
  · intro f hf
    have hD := far_level f ε hf
    by_cases hI : influence f ≤ 2 * s
    · exact ((hacc f _ _ ε hε (hmu f) (hva f)).2 (by linarith)).trans
        (small _ (influence_nonneg f) hI)
    · push Not at hI
      have hl := (abs_le.1 (level_one f)).2
      set I := influence f
      have hIpos : 0 < I := by linarith
      refine ((hacc f _ _ (I / 4) (by linarith) (hmu f) (hva f)).2 (by linarith)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 72 * s ≤ m := by linarith
      have h2 : (2 * n * I + n) ≤ 3 * s ^ 2 * I := by
        rw [← hss]; nlinarith [sq_nonneg s]
      have h3 : 72 * s * (2 * s) * I ≤ m * I * I := by
        have : 72 * s * (2 * s) ≤ m * I := mul_le_mul h1 hI.le (by linarith) hmR.le
        nlinarith
      nlinarith

theorem prop1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ → δ < 1 / 2 →
      ∃ (t : ℕ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
        (t : ℝ) ≤ C * ((n : ℝ) ^ (3 / 2 : ℝ) * Real.log (1 / δ) / ε ^ 2) ∧
          IsMonoTester ε δ t E := by
  obtain ⟨C₀, hC, H⟩ := amplify'
  refine ⟨146 * C₀, by positivity, ?_⟩
  intro n ε δ hε hδ hδ2
  have hL : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have triv : (∀ f : Qubits n → Bool, ¬ IsFar ε f) → ∃ (t : ℕ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
        (t : ℝ) ≤ 146 * C₀ * ((n : ℝ) ^ (3 / 2 : ℝ) * Real.log (1 / δ) / ε ^ 2) ∧
          IsMonoTester ε δ t E := by
    intro h
    exact ⟨0, 1, by rw [Nat.cast_zero]; positivity, trivial_tester ε δ hδ h⟩
  by_cases hε1 : 1 < ε
  · exact triv (not_far ε hε1)
  push Not at hε1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · apply triv
    intro f hf
    have := hf f (fun x y _ => by rw [Subsingleton.elim x y])
    simp [relDist] at this
    linarith
  obtain ⟨m, hm, E, hE⟩ := prop1_third n hn ε hε hε1
  obtain ⟨k, hk, E', hE'⟩ := H n (m + m) ε E hE δ hδ hδ2
  refine ⟨_, E', ?_, hE'⟩
  push_cast
  have h1 : (k : ℝ) * (m + m) ≤ (C₀ * Real.log (1 / δ)) * (146 * ((n : ℝ) ^ (3 / 2 : ℝ) / ε ^ 2)) :=
    mul_le_mul hk (by linarith) (by positivity) (by positivity)
  refine h1.trans (le_of_eq (by ring))

end Ten


open QAlgorithms QCopyMono

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ → δ < 1 / 2 →
      ∃ (t : ℕ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
        (t : ℝ) ≤ C * ((n : ℝ) ^ (3 / 2 : ℝ) * Real.log (1 / δ) / ε ^ 2) ∧
          IsMonoTester ε δ t E := Ten.prop1

