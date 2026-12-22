import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester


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


open QAlgorithms QCopyMono

theorem solution :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n t : ℕ) (ε : ℝ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
      IsMonoTester ε (1 / 3) t E → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∃ k : ℕ, (k : ℝ) ≤ C₀ * Real.log (1 / δ) ∧
          ∃ E' : Matrix (Fin (k * t) → X n) (Fin (k * t) → X n) ℂ,
            IsMonoTester ε δ (k * t) E' := Ten.amplify'

