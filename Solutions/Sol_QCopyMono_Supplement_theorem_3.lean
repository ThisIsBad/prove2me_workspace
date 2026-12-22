import Mathlib
import Definitions.Def_QCopyMono_Supplement_IsPropTester
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_Influence
import Definitions.Def_QCopyMono_FourierSampling

section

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

end
section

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

end
section

open QAlgorithms QCopyMono Matrix
open scoped ComplexOrder

namespace LB
variable {n t : ℕ}

theorem ov (f g : Qubits n → Bool) : star (fnState f) ⬝ᵥ fnState g =
    ((∑ x : Qubits n, (if f x = g x then (1 : ℝ) else 0) / 2 ^ n : ℝ) : ℂ) := by
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro x _
  have h2 : (Real.sqrt (2 ^ n))⁻¹ * (Real.sqrt (2 ^ n))⁻¹ = 1 / 2 ^ n := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  rw [Finset.sum_eq_single (f x)]
  · have h1 : star (fnState f) (x, f x) = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by simp [fnState]
    rw [h1]
    by_cases h : f x = g x
    · have h3 : fnState g (x, f x) = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by simp [fnState, h]
      rw [h3, if_pos h, ← Complex.ofReal_mul, h2]
    · have h3 : fnState g (x, f x) = 0 := by simp [fnState, h]
      rw [h3, if_neg h, mul_zero, zero_div, Complex.ofReal_zero]
  · intro b _ hb
    have h1 : star (fnState f) (x, b) = 0 := by simp [fnState, hb]
    rw [h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ovt (f g : Qubits n → Bool) : star (copyState f t) ⬝ᵥ copyState g t =
    (((∑ x : Fin t → Qubits n, if ∀ i, f (x i) = g (x i) then (1 : ℝ) else 0) / (2 ^ n) ^ t : ℝ) : ℂ) := by
  have h1 : star (copyState f t) ⬝ᵥ copyState g t = ∏ _j : Fin t, star (fnState f) ⬝ᵥ fnState g := by
    simp only [dotProduct]
    rw [← Ten.sum_prod (fun _ a => star (fnState f) a * fnState g a)]
    apply Finset.sum_congr rfl; intro z _
    rw [Finset.prod_mul_distrib, Pi.star_apply]
    unfold copyState
    rw [star_prod]; rfl
  rw [h1, ov, ← Complex.ofReal_prod]
  congr 1
  rw [← Ten.sum_prodR (fun _ x => (if f x = g x then (1 : ℝ) else 0) / 2 ^ n), Finset.sum_div]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.prod_ite_zero]
  simp

variable {H : Type*} [Fintype H] [DecidableEq H]

theorem orth (V : H → H → ℝ) (hV : ∀ a b, ∑ h, V h a * V h b = if a = b then 1 else 0) (S : H → H → ℂ) :
    ∑ h, ∑ a, ∑ b, (V h a : ℂ) * (V h b : ℂ) * S a b = ∑ a, S a a := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm, Finset.sum_eq_single a]
  · rw [← Finset.sum_mul]
    have := hV a a
    rw [if_pos rfl] at this
    have h2 : (∑ h, (V h a : ℂ) * (V h a : ℂ)) = 1 := by exact_mod_cast this
    rw [h2, one_mul]
  · intro b _ hb
    rw [← Finset.sum_mul]
    have := hV a b
    rw [if_neg (Ne.symm hb)] at this
    have h2 : (∑ h, (V h a : ℂ) * (V h b : ℂ)) = 0 := by exact_mod_cast this
    rw [h2, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

section psd
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem psd_ineq (E : Matrix ι ι ℂ) (hE : E.PosSemidef) (φ ψ : ι → ℂ) :
    (star φ ⬝ᵥ (E *ᵥ φ)).re ≤ 10 / 9 * (star ψ ⬝ᵥ (E *ᵥ ψ)).re +
      10 * (star (φ - ψ) ⬝ᵥ (E *ᵥ (φ - ψ))).re := by
  have h := (Ten.form_real E hE ((1 / 3 : ℂ) • ψ - (3 : ℂ) • (φ - ψ))).1
  have key : star φ ⬝ᵥ (E *ᵥ φ) + star ((1 / 3 : ℂ) • ψ - (3 : ℂ) • (φ - ψ)) ⬝ᵥ
      (E *ᵥ ((1 / 3 : ℂ) • ψ - (3 : ℂ) • (φ - ψ))) =
      (10 / 9 : ℂ) * (star ψ ⬝ᵥ (E *ᵥ ψ)) + (10 : ℂ) * (star (φ - ψ) ⬝ᵥ (E *ᵥ (φ - ψ))) := by
    have s1 : star (1 / 3 : ℂ) = 1 / 3 := by simp
    have s2 : star (3 : ℂ) = 3 := by simp
    simp only [star_sub, star_smul, s1, s2, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have h2 := congrArg Complex.re key
  have r1 : ((10 / 9 : ℂ) * (star ψ ⬝ᵥ (E *ᵥ ψ))).re = 10 / 9 * (star ψ ⬝ᵥ (E *ᵥ ψ)).re := by
    have : (10 / 9 : ℂ) = ((10 / 9 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  have r2 : ((10 : ℂ) * (star (φ - ψ) ⬝ᵥ (E *ᵥ (φ - ψ)))).re = 10 * (star (φ - ψ) ⬝ᵥ (E *ᵥ (φ - ψ))).re := by
    have : (10 : ℂ) = ((10 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  rw [Complex.add_re, Complex.add_re, r1, r2] at h2
  linarith

theorem le_norm (E : Matrix ι ι ℂ) (hE : IsEffect E) (φ : ι → ℂ) :
    (star φ ⬝ᵥ (E *ᵥ φ)).re ≤ (star φ ⬝ᵥ φ).re := by
  have h := (Ten.form_real (1 - E) hE.2 φ).1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at h
  linarith

/-- the mixed vectors -/
noncomputable def mix (V : H → H → ℝ) (B : H → ι → ℂ) (h : H) : ι → ℂ := ∑ a, (V h a : ℂ) • B a

theorem mix_form (V : H → H → ℝ) (hV : ∀ a b, ∑ h, V h a * V h b = if a = b then 1 else 0)
    (B : H → ι → ℂ) (E : Matrix ι ι ℂ) :
    ∑ h, star (mix V B h) ⬝ᵥ (E *ᵥ mix V B h) = ∑ a, star (B a) ⬝ᵥ (E *ᵥ B a) := by
  rw [← orth V hV (fun a b => star (B a) ⬝ᵥ (E *ᵥ B b))]
  apply Finset.sum_congr rfl; intro h _
  have e1 : star (mix V B h) = ∑ a, (V h a : ℂ) • star (B a) := by
    unfold mix
    rw [star_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  rw [e1, sum_dotProduct]
  apply Finset.sum_congr rfl; intro a _
  unfold mix
  rw [Matrix.mulVec_sum, dotProduct_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

theorem mix_norm (V : H → H → ℝ) (hV : ∀ a b, ∑ h, V h a * V h b = if a = b then 1 else 0)
    (B : H → ι → ℂ) (hB : ∀ a, star (B a) ⬝ᵥ B a = 1) :
    ∑ h, star (mix V B h) ⬝ᵥ mix V B h = (Fintype.card H : ℂ) := by
  have := mix_form V hV B (1 : Matrix ι ι ℂ)
  simp only [Matrix.one_mulVec, hB] at this
  rw [this]; simp

/-- comparison of two ensembles -/
theorem compare (V : H → H → ℝ) (hV : ∀ a b, ∑ h, V h a * V h b = if a = b then 1 else 0)
    (A B : H → ι → ℂ) (hA : ∀ a, star (A a) ⬝ᵥ A a = 1) (hB : ∀ a, star (B a) ⬝ᵥ B a = 1)
    (o : H → H → ℝ) (ho : ∀ a b, star (A a) ⬝ᵥ B b = (o a b : ℂ)) (E : Matrix ι ι ℂ) (hE : IsEffect E) :
    ∑ h, (star (A h) ⬝ᵥ (E *ᵥ A h)).re ≤ 10 / 9 * ∑ h, (star (B h) ⬝ᵥ (E *ᵥ B h)).re +
      20 * (Fintype.card H - ∑ h, ∑ a, V h a * o h a) := by
  have h1 : ∀ h, (star (A h) ⬝ᵥ (E *ᵥ A h)).re ≤ 10 / 9 * (star (mix V B h) ⬝ᵥ (E *ᵥ mix V B h)).re +
      10 * (star (A h - mix V B h) ⬝ᵥ (A h - mix V B h)).re := by
    intro h
    have a := psd_ineq E hE.1 (A h) (mix V B h)
    have b := le_norm E hE (A h - mix V B h)
    linarith
  refine (Finset.sum_le_sum fun h _ => h1 h).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : ∑ h, (star (mix V B h) ⬝ᵥ (E *ᵥ mix V B h)).re = ∑ h, (star (B h) ⬝ᵥ (E *ᵥ B h)).re := by
    have := congrArg Complex.re (mix_form V hV B E)
    simpa only [Complex.re_sum] using this
  have h3 : ∀ h, star (A h) ⬝ᵥ mix V B h = ((∑ a, V h a * o h a : ℝ) : ℂ) := by
    intro h
    unfold mix
    rw [dotProduct_sum]
    push_cast
    apply Finset.sum_congr rfl; intro a _
    rw [dotProduct_smul, ho, smul_eq_mul]
  have h4 : ∀ h, star (mix V B h) ⬝ᵥ A h = ((∑ a, V h a * o h a : ℝ) : ℂ) := by
    intro h
    have := congrArg star (h3 h)
    rw [star_dotProduct, star_star, Complex.star_def, Complex.conj_ofReal] at this
    rw [← this, dotProduct_comm]
    first
      | done
      | rw [dotProduct_comm]
  have h5 : ∀ h, (star (A h - mix V B h) ⬝ᵥ (A h - mix V B h)).re =
      1 + (star (mix V B h) ⬝ᵥ mix V B h).re - 2 * ∑ a, V h a * o h a := by
    intro h
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h3, h4, hA]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]; ring
  have h6 : ∑ h, (star (mix V B h) ⬝ᵥ mix V B h).re = Fintype.card H := by
    have := congrArg Complex.re (mix_norm V hV B hB)
    simpa only [Complex.re_sum, Complex.natCast_re] using this
  have h7 : ∑ h, (star (A h - mix V B h) ⬝ᵥ (A h - mix V B h)).re =
      2 * (Fintype.card H - ∑ h, ∑ a, V h a * o h a) := by
    simp only [h5]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h6, ← Finset.mul_sum]
    simp; ring
  rw [h2, h7]
  linarith

end psd

theorem indist (V : H → H → ℝ) (hV : ∀ a b, ∑ h, V h a * V h b = if a = b then 1 else 0)
    (fA fB : H → Qubits n → Bool) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ) (hE : IsEffect E) :
    ∑ h, acceptProb E (fA h) ≤ 10 / 9 * ∑ h, acceptProb E (fB h) + 20 *
      ((∑ x : Fin t → Qubits n, ((Fintype.card H : ℝ) -
        ∑ h, ∑ a, V h a * (if ∀ i, fA h (x i) = fB a (x i) then 1 else 0))) / (2 ^ n) ^ t) := by
  have h := compare V hV (fun h => copyState (fA h) t) (fun h => copyState (fB h) t)
    (fun a => Ten.copy_norm _ _) (fun a => Ten.copy_norm _ _) _ (fun a b => ovt (fA a) (fB b)) E hE
  refine h.trans (le_of_eq ?_)
  congr 2
  have hc : ((2 : ℝ) ^ n) ^ t ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, sub_div]
  congr 1
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  · symm
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl; intro b _
    rw [← Finset.mul_sum, mul_div_assoc]

/-- trivial bound on the overlap for one input tuple -/
theorem bad {O : Type*} [Fintype O] [DecidableEq O] (V : H → H → ℝ)
    (hV : ∀ a b, ∑ h, V h a * V h b = if a = b then 1 else 0) (α β : H → O) :
    -(Fintype.card H : ℝ) ≤ ∑ h, ∑ a, V h a * (if α h = β a then 1 else 0) := by
  let u : O → H → ℝ := fun o h => if α h = o then 1 else 0
  let w : O → H → ℝ := fun o h => ∑ a, V h a * (if β a = o then 1 else 0)
  have h0 : 0 ≤ ∑ o, ∑ h, (u o h + w o h) ^ 2 := Finset.sum_nonneg fun o _ => Finset.sum_nonneg fun h _ => sq_nonneg _
  have h1 : ∑ o, ∑ h, u o h ^ 2 = Fintype.card H := by
    rw [Finset.sum_comm]
    have : ∀ h, ∑ o, u o h ^ 2 = 1 := by
      intro h; simp [u]
    simp only [this]; simp
  have h2 : ∑ o, ∑ h, w o h ^ 2 = Fintype.card H := by
    have a1 : ∀ o, ∑ h, w o h ^ 2 = ∑ a, (if β a = o then (1 : ℝ) else 0) := by
      intro o
      have : ∀ h, w o h ^ 2 = ∑ a, ∑ b, V h a * V h b *
          ((if β a = o then (1 : ℝ) else 0) * (if β b = o then 1 else 0)) := by
        intro h
        rw [sq]; simp only [w]; rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
      simp only [this]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hV]
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl]; split_ifs <;> norm_num
      · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [a1]
    rw [Finset.sum_comm]
    simp
  have h3 : ∑ o, ∑ h, u o h * w o h = ∑ h, ∑ a, V h a * (if α h = β a then 1 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro h _
    rw [Finset.sum_eq_single (α h)]
    · simp only [u, w, if_true, one_mul]
      apply Finset.sum_congr rfl; intro a _
      by_cases q : β a = α h
      · rw [if_pos q, if_pos q.symm]
      · rw [if_neg q, if_neg (Ne.symm q)]
    · intro o _ ho
      have : u o h = 0 := if_neg (Ne.symm ho)
      rw [this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 : ∑ o, ∑ h, (u o h + w o h) ^ 2 =
      ∑ o, ∑ h, u o h ^ 2 + ∑ o, ∑ h, w o h ^ 2 + 2 * ∑ o, ∑ h, u o h * w o h := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro o _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro h _; ring
  rw [h4, h1, h2, h3] at h0
  linarith

/-! ### averages over tuples -/

theorem marg1 {O : Type*} [Fintype O] {k : ℕ} (N : ℝ) (hN : (Fintype.card O : ℝ) = N) (hN0 : 0 < N)
    (i : Fin k) (φ : O → ℝ) :
    (∑ x : Fin k → O, φ (x i)) / N ^ k = (∑ y, φ y) / N := by
  have h := Ten.sum_prodR (k := k) (fun j y => (if j = i then φ y else 1) / N)
  have h1 : ∀ x : Fin k → O, ∏ j, (if j = i then φ (x j) else 1) / N = φ (x i) / N ^ k := by
    intro x
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_ite_eq' Finset.univ i (fun j => φ (x j)), if_pos (Finset.mem_univ i)]
  simp only [h1] at h
  rw [Finset.sum_div, h, Finset.prod_eq_single i]
  · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro y _; rw [if_pos rfl]
  · intro j _ hj
    simp only [if_neg hj]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]; field_simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem marg2 {O : Type*} [Fintype O] {k : ℕ} (N : ℝ) (hN : (Fintype.card O : ℝ) = N) (hN0 : 0 < N)
    (i l : Fin k) (hil : i ≠ l) (φ ψ : O → ℝ) :
    (∑ x : Fin k → O, φ (x i) * ψ (x l)) / N ^ k = ((∑ y, φ y) / N) * ((∑ y, ψ y) / N) := by
  have h := Ten.sum_prodR (k := k) (fun j y => (if j = i then φ y else 1) * (if j = l then ψ y else 1) / N)
  have h1 : ∀ x : Fin k → O, ∏ j, (if j = i then φ (x j) else 1) * (if j = l then ψ (x j) else 1) / N =
      φ (x i) * ψ (x l) / N ^ k := by
    intro x
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun j => φ (x j)), if_pos (Finset.mem_univ i),
      Finset.prod_ite_eq' Finset.univ l (fun j => ψ (x j)), if_pos (Finset.mem_univ l)]
  simp only [h1] at h
  rw [Finset.sum_div, h, Finset.prod_eq_mul i l hil]
  · congr 1
    · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro y _; rw [if_pos rfl, if_neg hil, mul_one]
    · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro y _
      rw [if_pos rfl, if_neg (Ne.symm hil), one_mul]
  · intro j _ hj
    simp only [if_neg hj.1, if_neg hj.2, mul_one]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]; field_simp
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

end LB

end
section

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

end
section

open QAlgorithms QCopyMono

namespace LB
variable {n M m t : ℕ}

abbrev PP (m : ℕ) := Fin m × Fin m

def sb (ia ib : Fin m → Fin n) (x : Qubits n) (p : PP m) : Bool := xor (x (ia p.1)) (x (ib p.2))

def fn (reg : Qubits n → Option (Fin M)) (ia ib : Fin m → Fin n) (β : Qubits n → Bool) (σ : Bool)
    (h : Fin M → PP m) (x : Qubits n) : Bool :=
  match reg x with
  | some j => xor σ (sb ia ib x (h j))
  | none => β x

theorem fn_some {reg : Qubits n → Option (Fin M)} {ia ib : Fin m → Fin n} {β : Qubits n → Bool} {σ : Bool}
    {h : Fin M → PP m} {x : Qubits n} {j : Fin M} (hj : reg x = some j) :
    fn reg ia ib β σ h x = xor σ (sb ia ib x (h j)) := by unfold fn; rw [hj]
theorem fn_none {reg : Qubits n → Option (Fin M)} {ia ib : Fin m → Fin n} {β : Qubits n → Bool} {σ : Bool}
    {h : Fin M → PP m} {x : Qubits n} (hj : reg x = none) : fn reg ia ib β σ h x = β x := by
  unfold fn; rw [hj]

noncomputable def v (p q : PP m) : ℝ := 2 / (m : ℝ) ^ 2 - if p = q then 1 else 0
noncomputable def VV (h a : Fin M → PP m) : ℝ := ∏ j, v (h j) (a j)

theorem cardPP : (Fintype.card (PP m) : ℝ) = (m : ℝ) ^ 2 := by simp; ring

theorem v_orth (hm : 0 < m) (q r : PP m) : ∑ p, v p q * v p r = if q = r then 1 else 0 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∀ p : PP m, v p q * v p r = 4 / ((m : ℝ) ^ 2) ^ 2 - 2 / (m : ℝ) ^ 2 * (if p = q then 1 else 0) -
      2 / (m : ℝ) ^ 2 * (if p = r then 1 else 0) + (if p = q then (if q = r then 1 else 0) else 0) := by
    intro p
    unfold v
    by_cases a : p = q
    · subst a
      by_cases b : p = r
      · simp only [b, if_true]; field_simp; ring
      · simp only [if_neg b, if_true]; field_simp; ring
    · simp only [if_neg a]; field_simp; ring
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardPP]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp; ring

theorem VV_orth (hm : 0 < m) (a b : Fin M → PP m) : ∑ h, VV h a * VV h b = if a = b then 1 else 0 := by
  unfold VV
  simp only [← Finset.prod_mul_distrib]
  rw [Ten.sum_prodR (fun j p => v p (a j) * v p (b j))]
  simp only [v_orth hm]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies, Finset.prod_const_one, funext_iff]

noncomputable def sg (b : Bool) : ℝ := if b then -1 else 1
theorem sg_xor (a b : Bool) : sg (xor a b) = sg a * sg b := by cases a <;> cases b <;> simp [sg]
theorem sg_sq (a : Bool) : sg a * sg a = 1 := by cases a <;> simp [sg]

noncomputable def mu (ia ib : Fin m → Fin n) (x : Qubits n) : ℝ := (∑ p : PP m, sg (sb ia ib x p)) / (m : ℝ) ^ 2

noncomputable def gg (reg : Qubits n → Option (Fin M)) (ia ib : Fin m → Fin n) (x : Qubits n) (j : Fin M)
    (p q : PP m) : ℝ :=
  if reg x = some j then (if sb ia ib x p ≠ sb ia ib x q then 1 else 0) else 1

theorem one_eq (reg : Qubits n → Option (Fin M)) (ia ib : Fin m → Fin n) (β : Qubits n → Bool) (σ : Bool)
    (h a : Fin M → PP m) (y : Qubits n) :
    (if fn reg ia ib β σ h y = fn reg ia ib β (!σ) a y then (1 : ℝ) else 0) =
      ∏ j, gg reg ia ib y j (h j) (a j) := by
  cases hr : reg y with
  | none =>
    rw [fn_none hr, fn_none hr, if_pos rfl]
    symm; apply Finset.prod_eq_one; intro j _
    unfold gg; rw [hr, if_neg (by simp)]
  | some k =>
    rw [fn_some hr, fn_some hr, Finset.prod_eq_single k]
    · unfold gg; rw [if_pos hr]
      cases σ <;> cases sb ia ib y (h k) <;> cases sb ia ib y (a k) <;> simp
    · intro j _ hj
      unfold gg; rw [hr, if_neg]; intro h; exact hj (Option.some.inj h).symm
    · intro h; exact absurd (Finset.mem_univ _) h

theorem all_eq (reg : Qubits n → Option (Fin M)) (ia ib : Fin m → Fin n) (β : Qubits n → Bool) (σ : Bool)
    (h a : Fin M → PP m) (x : Fin t → Qubits n) :
    (if ∀ i, fn reg ia ib β σ h (x i) = fn reg ia ib β (!σ) a (x i) then (1 : ℝ) else 0) =
      ∏ j, ∏ i, gg reg ia ib (x i) j (h j) (a j) := by
  rw [Finset.prod_comm]
  simp only [← one_eq reg ia ib β σ h a]
  rw [Finset.prod_ite_zero]
  simp

noncomputable def blk (reg : Qubits n → Option (Fin M)) (ia ib : Fin m → Fin n) (x : Fin t → Qubits n)
    (j : Fin M) : ℝ := ∑ p, ∑ q, v p q * ∏ i, gg reg ia ib (x i) j p q

theorem dbl {k : ℕ} {O : Type*} [Fintype O] (G : Fin k → O → O → ℝ) :
    ∑ h : Fin k → O, ∑ a : Fin k → O, ∏ j, G j (h j) (a j) = ∏ j, ∑ p, ∑ q, G j p q := by
  have : ∀ h : Fin k → O, ∑ a : Fin k → O, ∏ j, G j (h j) (a j) = ∏ j, ∑ q, G j (h j) q :=
    fun h => Ten.sum_prodR (fun j q => G j (h j) q)
  simp only [this]
  exact Ten.sum_prodR (fun j p => ∑ q, G j p q)

theorem tot_eq (reg : Qubits n → Option (Fin M)) (ia ib : Fin m → Fin n) (β : Qubits n → Bool) (σ : Bool)
    (x : Fin t → Qubits n) :
    ∑ h : Fin M → PP m, ∑ a, VV h a *
      (if ∀ i, fn reg ia ib β σ h (x i) = fn reg ia ib β (!σ) a (x i) then (1 : ℝ) else 0) =
      ∏ j, blk reg ia ib x j := by
  simp only [all_eq]
  unfold VV blk
  simp only [← Finset.prod_mul_distrib]
  exact dbl (fun j p q => v p q * ∏ i, gg reg ia ib (x i) j p q)

theorem v_sum (hm : 0 < m) (s : PP m → ℝ) :
    ∑ p, ∑ q, v p q * (s p * s q) = 2 / (m : ℝ) ^ 2 * (∑ p, s p) ^ 2 - ∑ p, s p * s p := by
  have h1 : ∀ p, ∑ q, v p q * (s p * s q) = 2 / (m : ℝ) ^ 2 * (s p * ∑ q, s q) - s p * s p := by
    intro p
    have : ∀ q, v p q * (s p * s q) = 2 / (m : ℝ) ^ 2 * (s p * s q) - (if p = q then s p * s q else 0) := by
      intro q; unfold v; split_ifs <;> ring
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ p)]
  simp only [h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, pow_two (∑ p, s p)]

theorem blk0 (hm : 0 < m) (reg : Qubits n → Option (Fin M)) (ia ib : Fin m → Fin n) (x : Fin t → Qubits n)
    (j : Fin M) (h : ∀ i, reg (x i) ≠ some j) : blk reg ia ib x j = (m : ℝ) ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold blk
  have h1 : ∀ p q : PP m, ∏ i, gg reg ia ib (x i) j p q = 1 * 1 := by
    intro p q; rw [mul_one]; apply Finset.prod_eq_one; intro i _; unfold gg; rw [if_neg (h i)]
  simp only [h1]
  rw [v_sum hm (fun _ => 1)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardPP]
  field_simp; ring

theorem blk1 (hm : 0 < m) (reg : Qubits n → Option (Fin M)) (ia ib : Fin m → Fin n) (x : Fin t → Qubits n)
    (j : Fin M) (i : Fin t) (hi : reg (x i) = some j) (h : ∀ l, l ≠ i → reg (x l) ≠ some j) :
    blk reg ia ib x j = (m : ℝ) ^ 2 * (1 - mu ia ib (x i) ^ 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold blk
  have h1 : ∀ p q : PP m, v p q * ∏ i, gg reg ia ib (x i) j p q =
      1 / 2 * (v p q * (1 * 1)) - 1 / 2 * (v p q * (sg (sb ia ib (x i) p) * sg (sb ia ib (x i) q))) := by
    intro p q
    rw [Finset.prod_eq_single i]
    · unfold gg; rw [if_pos hi]
      cases sb ia ib (x i) p <;> cases sb ia ib (x i) q <;> simp [sg] <;> ring
    · intro l _ hl; unfold gg; rw [if_neg (h l hl)]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [v_sum hm (fun _ => 1), v_sum hm (fun p => sg (sb ia ib (x i) p))]
  simp only [sg_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardPP]
  unfold mu
  field_simp; ring

theorem mu_sq_le (ia ib : Fin m → Fin n) (x : Qubits n) : mu ia ib x ^ 2 ≤ 1 := by
  rw [sq_le_one_iff_abs_le_one]
  unfold mu
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) ^ 2 by positivity)]
  apply div_le_one_of_le₀ _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  have : ∀ p : PP m, |sg (sb ia ib x p)| = 1 := by intro p; cases sb ia ib x p <;> simp [sg]
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardPP, mul_one]

theorem prod_ge {ι : Type*} [DecidableEq ι] (s : Finset ι) (δ : ι → ℝ) (h : ∀ i, 0 ≤ δ i ∧ δ i ≤ 1) :
    1 - ∑ i ∈ s, δ i ≤ ∏ i ∈ s, (1 - δ i) ∧ 0 ≤ ∏ i ∈ s, (1 - δ i) ∧ ∏ i ∈ s, (1 - δ i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨d0, d1⟩ := h a
    refine ⟨by nlinarith, mul_nonneg (by linarith) h2, by nlinarith⟩

noncomputable def rj (reg : Qubits n → Option (Fin M)) (j : Fin M) (y : Qubits n) : ℝ :=
  if reg y = some j then 1 else 0

theorem rj_nonneg (reg : Qubits n → Option (Fin M)) (j y) : 0 ≤ rj reg j y := by
  unfold rj; split_ifs <;> norm_num

noncomputable def col (reg : Qubits n → Option (Fin M)) (x : Fin t → Qubits n) : ℝ :=
  ∑ i, ∑ l, if i ≠ l then ∑ j, rj reg j (x i) * rj reg j (x l) else 0

theorem col_nonneg (reg : Qubits n → Option (Fin M)) (x : Fin t → Qubits n) : 0 ≤ col reg x :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => by
    split_ifs
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (rj_nonneg _ _ _) (rj_nonneg _ _ _)
    · exact le_rfl

theorem cardH : (Fintype.card (Fin M → PP m) : ℝ) = ((m : ℝ) ^ 2) ^ M := by
  rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rw [cardPP]

theorem tuple (hm : 0 < m) (reg : Qubits n → Option (Fin M)) (ia ib : Fin m → Fin n) (β : Qubits n → Bool)
    (σ : Bool) (x : Fin t → Qubits n) :
    (Fintype.card (Fin M → PP m) : ℝ) - ∑ h : Fin M → PP m, ∑ a, VV h a *
      (if ∀ i, fn reg ia ib β σ h (x i) = fn reg ia ib β (!σ) a (x i) then (1 : ℝ) else 0) ≤
      ((m : ℝ) ^ 2) ^ M * (∑ i, mu ia ib (x i) ^ 2 + 2 * col reg x) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (0 : ℝ) < ((m : ℝ) ^ 2) ^ M := by positivity
  have hS : 0 ≤ ∑ i, mu ia ib (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hC := col_nonneg reg x
  by_cases hb : ∃ i l j, i ≠ l ∧ reg (x i) = some j ∧ reg (x l) = some j
  · obtain ⟨i, l, j, hil, h1, h2⟩ := hb
    have hc1 : 1 ≤ col reg x := by
      unfold col
      have e1 : ∀ i l, 0 ≤ (if i ≠ l then ∑ j, rj reg j (x i) * rj reg j (x l) else 0) := by
        intro i l
        split_ifs
        · exact Finset.sum_nonneg fun j _ => mul_nonneg (rj_nonneg _ _ _) (rj_nonneg _ _ _)
        · exact le_rfl
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun l _ => e1 i l) (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => e1 i l) (Finset.mem_univ l))
      rw [if_pos hil]
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => mul_nonneg (rj_nonneg reg j (x i)) (rj_nonneg reg j (x l)))
        (Finset.mem_univ j))
      unfold rj; rw [if_pos h1, if_pos h2, one_mul]
    have hbd := bad (VV (M := M) (m := m)) (VV_orth hm)
      (fun h i => fn reg ia ib β σ h (x i)) (fun a i => fn reg ia ib β (!σ) a (x i))
    simp only [funext_iff] at hbd
    rw [cardH] at hbd ⊢
    have : ((m : ℝ) ^ 2) ^ M * 2 ≤ ((m : ℝ) ^ 2) ^ M * (∑ i, mu ia ib (x i) ^ 2 + 2 * col reg x) :=
      mul_le_mul_of_nonneg_left (by linarith) hN.le
    linarith
  · push Not at hb
    rw [tot_eq, cardH]
    let δ : Fin M → ℝ := fun j => ∑ i, rj reg j (x i) * mu ia ib (x i) ^ 2
    have hbk : ∀ j, blk reg ia ib x j = (m : ℝ) ^ 2 * (1 - δ j) ∧ 0 ≤ δ j ∧ δ j ≤ 1 := by
      intro j
      by_cases h : ∃ i, reg (x i) = some j
      · obtain ⟨i, hi⟩ := h
        have hu : ∀ l, l ≠ i → reg (x l) ≠ some j := fun l hl h => hb i l j (Ne.symm hl) hi h
        have hd : δ j = mu ia ib (x i) ^ 2 := by
          simp only [δ]
          rw [Finset.sum_eq_single i]
          · unfold rj; rw [if_pos hi, one_mul]
          · intro l _ hl; unfold rj; rw [if_neg (hu l hl), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hd]
        exact ⟨blk1 hm reg ia ib x j i hi hu, sq_nonneg _, mu_sq_le _ _ _⟩
      · push Not at h
        have hd : δ j = 0 := by
          simp only [δ]
          apply Finset.sum_eq_zero; intro i _; unfold rj; rw [if_neg (h i), zero_mul]
        rw [hd]
        exact ⟨by rw [blk0 hm reg ia ib x j h]; ring, le_rfl, zero_le_one⟩
    have h1 := (prod_ge Finset.univ δ fun j => (hbk j).2).1
    have h2 : ∏ j, blk reg ia ib x j = ((m : ℝ) ^ 2) ^ M * ∏ j, (1 - δ j) := by
      simp only [fun j => (hbk j).1]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h3 : ∑ j, δ j ≤ ∑ i, mu ia ib (x i) ^ 2 := by
      simp only [δ]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro i _
      rw [← Finset.sum_mul]
      have : ∑ j, rj reg j (x i) ≤ 1 := by
        unfold rj
        cases reg (x i) with
        | none => simp
        | some k => simp
      nlinarith [sq_nonneg (mu ia ib (x i))]
    rw [h2]
    have h4 : ((m : ℝ) ^ 2) ^ M - ((m : ℝ) ^ 2) ^ M * ∏ j, (1 - δ j) =
        ((m : ℝ) ^ 2) ^ M * (1 - ∏ j, (1 - δ j)) := by ring
    rw [h4]
    exact mul_le_mul_of_nonneg_left (by linarith) hN.le

theorem cardQ : (Fintype.card (Qubits n) : ℝ) = 2 ^ n := by simp

theorem ensembles (hm : 0 < m) (reg : Qubits n → Option (Fin M)) (ia ib : Fin m → Fin n) (β : Qubits n → Bool)
    (σ : Bool) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ) (hE : IsEffect E) (D C : ℝ)
    (hD : (∑ y, mu ia ib y ^ 2) / 2 ^ n ≤ D) (hC : ∑ j, ((∑ y, rj reg j y) / 2 ^ n) ^ 2 ≤ C)
    (hyes : ∀ h, 2 / 3 ≤ acceptProb E (fn reg ia ib β σ h))
    (hno : ∀ h, acceptProb E (fn reg ia ib β (!σ) h) ≤ 1 / 3) :
    2 / 135 ≤ t * D + 2 * (t ^ 2 * C) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (0 : ℝ) < ((m : ℝ) ^ 2) ^ M := by positivity
  have h := indist (VV (M := M) (m := m)) (VV_orth hm) (fn reg ia ib β σ) (fn reg ia ib β (!σ)) E hE
  have h1 : (∑ x : Fin t → Qubits n, ((Fintype.card (Fin M → PP m) : ℝ) - ∑ h : Fin M → PP m, ∑ a, VV h a *
      (if ∀ i, fn reg ia ib β σ h (x i) = fn reg ia ib β (!σ) a (x i) then (1 : ℝ) else 0))) / (2 ^ n) ^ t ≤
      ((m : ℝ) ^ 2) ^ M * (t * D + 2 * (t ^ 2 * C)) := by
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => tuple hm reg ia ib β σ x) (by positivity)).trans ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hN.le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
    apply add_le_add
    · rw [Finset.sum_comm, Finset.sum_div]
      simp only [marg1 (2 ^ n) cardQ (by positivity) _ (fun y => mu ia ib y ^ 2)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold col
      rw [Finset.sum_comm, Finset.sum_div]
      have hC0 : 0 ≤ C := (Finset.sum_nonneg fun j _ => sq_nonneg _).trans hC
      have e1 : ∀ i : Fin t, (∑ x : Fin t → Qubits n, ∑ l, if i ≠ l then ∑ j, rj reg j (x i) * rj reg j (x l) else 0) /
          (2 ^ n) ^ t ≤ t * C := by
        intro i
        rw [Finset.sum_comm, Finset.sum_div]
        refine (Finset.sum_le_sum (g := fun _ => C) fun l _ => ?_).trans (by simp)
        by_cases hil : i ≠ l
        · simp only [if_pos hil]
          rw [Finset.sum_comm, Finset.sum_div]
          simp only [marg2 (2 ^ n) cardQ (by positivity) i l hil (rj reg _) (rj reg _)]
          refine le_trans (le_of_eq ?_) hC
          apply Finset.sum_congr rfl; intro j _; ring
        · simp only [if_neg hil]; simpa using hC0
      refine (Finset.sum_le_sum fun i _ => e1 i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have a1 := Finset.sum_le_sum fun h (_ : h ∈ (Finset.univ : Finset (Fin M → PP m))) => hyes h
  have a2 := Finset.sum_le_sum fun h (_ : h ∈ (Finset.univ : Finset (Fin M → PP m))) => hno h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardH] at a1 a2
  have a3 : ((m : ℝ) ^ 2) ^ M * (2 / 135) ≤ ((m : ℝ) ^ 2) ^ M * (t * D + 2 * (t ^ 2 * C)) := by linarith
  exact le_of_mul_le_mul_left a3 hN

/-! ### the second moment of the bias -/

theorem four_sum (ia ib : Fin m → Fin n) (h1 : Function.Injective ia) (h2 : Function.Injective ib)
    (h3 : ∀ a b, ia a ≠ ib b) (a a' b b' : Fin m) :
    ∑ y : Qubits n, sg (y (ia a)) * sg (y (ia a')) * (sg (y (ib b)) * sg (y (ib b'))) =
      if a = a' ∧ b = b' then 2 ^ n else 0 := by
  have sn : ∀ c : Bool, sg (!c) = - sg c := by intro c; cases c <;> simp [sg]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp [sg_sq]
  · set F : Qubits n → ℝ := fun y => sg (y (ia a)) * sg (y (ia a')) * (sg (y (ib b)) * sg (y (ib b'))) with hF
    have key : ∃ i, ∀ y, F (QCopyMono.flip y i) = - F y := by
      by_cases h4 : a = a'
      · have h5 : b ≠ b' := fun q => h ⟨h4, q⟩
        refine ⟨ib b, fun y => ?_⟩
        simp only [hF]
        rw [Four.flip_ne y (h3 a b), Four.flip_ne y (h3 a' b), Four.flip_same,
          Four.flip_ne y (show ib b' ≠ ib b from fun q => h5 (h2 q).symm), sn]; ring
      · refine ⟨ia a, fun y => ?_⟩
        simp only [hF]
        rw [Four.flip_ne y (h3 a b).symm, Four.flip_ne y (h3 a b').symm, Four.flip_same,
          Four.flip_ne y (show ia a' ≠ ia a from fun q => h4 (h1 q).symm), sn]; ring
    obtain ⟨i, hi⟩ := key
    have := Four.sum_flip i F
    simp only [hi, Finset.sum_neg_distrib] at this
    change ∑ y, F y = 0
    linarith

theorem mu_avg (hm : 0 < m) (ia ib : Fin m → Fin n) (h1 : Function.Injective ia) (h2 : Function.Injective ib)
    (h3 : ∀ a b, ia a ≠ ib b) : (∑ y, mu ia ib y ^ 2) / 2 ^ n ≤ 1 / (m : ℝ) ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : ∀ y : Qubits n, mu ia ib y ^ 2 = (∑ p : PP m, ∑ q : PP m,
      sg (y (ia p.1)) * sg (y (ia q.1)) * (sg (y (ib p.2)) * sg (y (ib q.2)))) / ((m : ℝ) ^ 2) ^ 2 := by
    intro y
    unfold mu
    rw [div_pow, sq (∑ p : PP m, _), Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
    unfold sb; rw [sg_xor, sg_xor]; ring
  simp only [e1]
  rw [← Finset.sum_div, Finset.sum_comm]
  have e2 : ∀ p : PP m, ∑ y : Qubits n, ∑ q : PP m,
      sg (y (ia p.1)) * sg (y (ia q.1)) * (sg (y (ib p.2)) * sg (y (ib q.2))) = 2 ^ n := by
    intro p
    rw [Finset.sum_comm]
    simp only [four_sum ia ib h1 h2 h3]
    have : ∀ q : PP m, (if p.1 = q.1 ∧ p.2 = q.2 then (2 : ℝ) ^ n else 0) = if p = q then 2 ^ n else 0 := by
      intro q; simp only [Prod.ext_iff]
    simp only [this]
    simp
  simp only [e2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardPP]
  apply le_of_eq; field_simp

end LB

end
section

open QAlgorithms QCopyMono QCopyMono.Supplement

namespace LB
open Classical
variable {n M m t : ℕ}

def sat (T : Fin M → Finset (Fin n)) (x : Qubits n) (j : Fin M) : Prop := ∀ i ∈ T j, x i = true

noncomputable def reg (T : Fin M → Finset (Fin n)) (x : Qubits n) : Option (Fin M) :=
  if h : ∃ j, sat T x j ∧ ∀ k, sat T x k → k = j then some h.choose else none

theorem reg_iff (T : Fin M → Finset (Fin n)) (x : Qubits n) (j : Fin M) :
    reg T x = some j ↔ sat T x j ∧ ∀ k, sat T x k → k = j := by
  unfold reg
  split_ifs with h
  · have hs := h.choose_spec
    constructor
    · intro q; rw [← Option.some.inj q]; exact hs
    · intro q; rw [← q.2 _ hs.1]
  · constructor
    · intro q; exact absurd q (by simp)
    · intro q; exact absurd ⟨j, q⟩ h

noncomputable def two (T : Fin M → Finset (Fin n)) (x : Qubits n) : Bool :=
  decide (∃ j k, j ≠ k ∧ sat T x j ∧ sat T x k)

theorem sat_mono {T : Fin M → Finset (Fin n)} {x y : Qubits n} (h : x ≤ y) {j} (hs : sat T x j) : sat T y j :=
  fun i hi => Bool.le_iff_imp.1 (h i) (hs i hi)

theorem two_mono {T : Fin M → Finset (Fin n)} {x y : Qubits n} (h : x ≤ y) (hs : two T x = true) :
    two T y = true := by
  unfold two at *
  rw [decide_eq_true_eq] at *
  obtain ⟨j, k, h1, h2, h3⟩ := hs
  exact ⟨j, k, h1, sat_mono h h2, sat_mono h h3⟩

/-- the coordinates `ia`, `ib` are distinct and are not used by the terms -/
structure Geo (T : Fin M → Finset (Fin n)) (ia ib : Fin m → Fin n) : Prop where
  h1 : Function.Injective ia
  h2 : Function.Injective ib
  h3 : ∀ a b, ia a ≠ ib b
  h4 : ∀ j c, ia c ∉ T j
  h5 : ∀ j c, ib c ∉ T j

theorem uc_yes (T : Fin M → Finset (Fin n)) (ia ib : Fin m → Fin n) (h : Fin M → PP m) :
    IsUnionClosed (fn (reg T) ia ib (two T) true h) := by
  intro x y hx hy
  have lx : x ≤ x ⊔ y := le_sup_left
  have ly : y ≤ x ⊔ y := le_sup_right
  have hz : ∀ z : Qubits n, two T z = true → fn (reg T) ia ib (two T) true h z = true := by
    intro z hz
    rw [fn_none, hz]
    cases hr : reg T z with
    | none => rfl
    | some j =>
      obtain ⟨a, b⟩ := (reg_iff T z j).1 hr
      unfold two at hz; rw [decide_eq_true_eq] at hz
      obtain ⟨j', k', c1, c2, c3⟩ := hz
      exact absurd ((b _ c2).trans (b _ c3).symm) c1
  cases hrx : reg T x with
  | none => rw [fn_none hrx] at hx; exact hz _ (two_mono lx hx)
  | some j =>
    cases hry : reg T y with
    | none => rw [fn_none hry] at hy; exact hz _ (two_mono ly hy)
    | some k =>
      obtain ⟨a1, a2⟩ := (reg_iff T x j).1 hrx
      obtain ⟨b1, b2⟩ := (reg_iff T y k).1 hry
      by_cases hjk : j = k
      · subst hjk
        cases hrz : reg T (x ⊔ y) with
        | none =>
          rw [fn_none hrz]
          have : ¬ (sat T (x ⊔ y) j ∧ ∀ k, sat T (x ⊔ y) k → k = j) := by
            rw [← reg_iff, hrz]; simp
          rw [not_and] at this
          have h3 := this (sat_mono lx a1)
          push Not at h3
          obtain ⟨k, c1, c2⟩ := h3
          unfold two; rw [decide_eq_true_eq]
          exact ⟨k, j, c2, c1, sat_mono lx a1⟩
        | some l =>
          have : l = j := (((reg_iff T _ l).1 hrz).2 j (sat_mono lx a1)).symm
          subst this
          rw [fn_some hrx] at hx; rw [fn_some hry] at hy; rw [fn_some hrz]
          unfold sb at *
          rw [Pi.sup_apply, Pi.sup_apply]
          revert hx hy
          cases x (ia (h l).1) <;> cases x (ib (h l).2) <;> cases y (ia (h l).1) <;> cases y (ib (h l).2) <;> decide
      · apply hz
        unfold two; rw [decide_eq_true_eq]
        exact ⟨j, k, hjk, sat_mono lx a1, sat_mono ly b1⟩

theorem tm_yes (T : Fin M → Finset (Fin n)) (ia ib : Fin m → Fin n) (h : Fin M → PP m) :
    IsTwoMonotone (fn (reg T) ia ib (fun _ => false) false h) := by
  rintro ⟨x, y, z, hxy, hyz, fx, fy, fz⟩
  cases hrx : reg T x with
  | none => rw [fn_none hrx] at fx; exact absurd fx (by decide)
  | some j =>
    cases hrz : reg T z with
    | none => rw [fn_none hrz] at fz; exact absurd fz (by decide)
    | some k =>
      obtain ⟨a1, a2⟩ := (reg_iff T x j).1 hrx
      obtain ⟨b1, b2⟩ := (reg_iff T z k).1 hrz
      have hjk : j = k := b2 j (sat_mono (hxy.le.trans hyz.le) a1)
      subst hjk
      have hry : reg T y = some j := (reg_iff T y j).2 ⟨sat_mono hxy.le a1, fun l hl => b2 l (sat_mono hyz.le hl)⟩
      rw [fn_some hrx] at fx; rw [fn_some hry] at fy; rw [fn_some hrz] at fz
      unfold sb at *
      have p1 := Bool.le_iff_imp.1 (hxy.le (ia (h j).1)); have p2 := Bool.le_iff_imp.1 (hxy.le (ib (h j).2))
      have p3 := Bool.le_iff_imp.1 (hyz.le (ia (h j).1)); have p4 := Bool.le_iff_imp.1 (hyz.le (ib (h j).2))
      revert fx fy fz p1 p2 p3 p4
      cases x (ia (h j).1) <;> cases x (ib (h j).2) <;> cases y (ia (h j).1) <;> cases y (ib (h j).2) <;>
        cases z (ia (h j).1) <;> cases z (ib (h j).2) <;> decide

theorem sat_flip (T : Fin M → Finset (Fin n)) (x : Qubits n) (i : Fin n) (hi : ∀ j, i ∉ T j) (j) :
    sat T (QCopyMono.flip x i) j ↔ sat T x j := by
  unfold sat
  apply forall_congr'; intro k
  apply imp_congr_right; intro hk
  rw [Four.flip_ne x (show k ≠ i from fun q => hi j (q ▸ hk))]

theorem reg_flip (T : Fin M → Finset (Fin n)) (x : Qubits n) (i : Fin n) (hi : ∀ j, i ∉ T j) :
    reg T (QCopyMono.flip x i) = reg T x := by
  apply Option.ext; intro j
  rw [reg_iff, reg_iff]
  simp only [sat_flip T x i hi]

theorem fcomm (x : Qubits n) (a b : Fin n) :
    QCopyMono.flip (QCopyMono.flip x a) b = QCopyMono.flip (QCopyMono.flip x b) a := by
  by_cases hab : a = b
  · rw [hab]
  ext k
  by_cases h1 : k = a
  · subst h1; rw [Four.flip_ne _ hab, Four.flip_same, Four.flip_same, Four.flip_ne _ hab]
  · by_cases h2 : k = b
    · subst h2; rw [Four.flip_same, Four.flip_ne _ h1, Four.flip_ne _ h1, Four.flip_same]
    · rw [Four.flip_ne _ h2, Four.flip_ne _ h1, Four.flip_ne _ h1, Four.flip_ne _ h2]

/-- the four points obtained by changing two coordinates, with a distinguished lowest point -/
theorem orb (Q : Qubits n → Prop) (x : Qubits n) (a b : Fin n) (hab : a ≠ b) (h0 : Q x)
    (h1 : Q (QCopyMono.flip x a)) (h2 : Q (QCopyMono.flip x b))
    (h3 : Q (QCopyMono.flip (QCopyMono.flip x a) b)) :
    ∃ z, z a = false ∧ z b = false ∧ Q z ∧ Q (QCopyMono.flip z a) ∧ Q (QCopyMono.flip z b) ∧
      Q (QCopyMono.flip (QCopyMono.flip z a) b) := by
  have hba := Ne.symm hab
  cases ha : x a <;> cases hb : x b
  · exact ⟨x, ha, hb, h0, h1, h2, h3⟩
  · refine ⟨QCopyMono.flip x b, by rw [Four.flip_ne _ hab, ha], by rw [Four.flip_same, hb]; rfl, h2, ?_, ?_, ?_⟩
    · rw [← fcomm]; exact h3
    · rw [Four.flip_flip]; exact h0
    · rw [← fcomm x a b, Four.flip_flip]; exact h1
  · refine ⟨QCopyMono.flip x a, by rw [Four.flip_same, ha]; rfl, by rw [Four.flip_ne _ hba, hb], h1, ?_, h3, ?_⟩
    · rw [Four.flip_flip]; exact h0
    · rw [Four.flip_flip]; exact h2
  · refine ⟨QCopyMono.flip (QCopyMono.flip x a) b, by rw [Four.flip_ne _ hab, Four.flip_same, ha]; rfl,
      by rw [Four.flip_same, Four.flip_ne _ hba, hb]; rfl, h3, ?_, ?_, ?_⟩
    · rw [fcomm x a b, Four.flip_flip]; exact h2
    · rw [Four.flip_flip]; exact h1
    · rw [fcomm x a b, Four.flip_flip, Four.flip_flip]; exact h0

theorem lt_flip (z : Qubits n) (i : Fin n) (h : z i = false) : z < QCopyMono.flip z i := by
  refine lt_of_le_of_ne ?_ ?_
  · intro k
    by_cases hk : k = i
    · subst hk; rw [h]; exact Bool.false_le _
    · rw [Four.flip_ne _ hk]
  · intro q
    have := congrFun q i
    rw [Four.flip_same, h] at this; exact absurd this (by decide)

noncomputable def live (T : Fin M → Finset (Fin n)) : ℝ := (∑ x : Qubits n, ∑ j, rj (reg T) j x) / 2 ^ n

theorem rj_sum_le (T : Fin M → Finset (Fin n)) (x : Qubits n) : ∑ j, rj (reg T) j x ≤ 1 := by
  unfold rj
  cases reg T x with
  | none => simp
  | some k => simp

theorem far_gen (T : Fin M → Finset (Fin n)) (ia ib : Fin m → Fin n) (geo : Geo T ia ib) (h : Fin M → PP m)
    (f g : Qubits n → Bool)
    (hv : ∀ x j, reg T x = some j → ¬ (f x = g x ∧
      f (QCopyMono.flip x (ia (h j).1)) = g (QCopyMono.flip x (ia (h j).1)) ∧
      f (QCopyMono.flip x (ib (h j).2)) = g (QCopyMono.flip x (ib (h j).2)) ∧
      f (QCopyMono.flip (QCopyMono.flip x (ia (h j).1)) (ib (h j).2)) =
        g (QCopyMono.flip (QCopyMono.flip x (ia (h j).1)) (ib (h j).2)))) :
    live T / 4 ≤ relDist f g := by
  let d : Qubits n → ℝ := fun x => if f x ≠ g x then 1 else 0
  have d0 : ∀ x, 0 ≤ d x := fun x => by simp only [d]; split_ifs <;> norm_num
  have key : ∀ j, ∑ x, rj (reg T) j x ≤ 4 * ∑ x, rj (reg T) j x * d x := by
    intro j
    set a := ia (h j).1
    set b := ib (h j).2
    have ra : ∀ x, rj (reg T) j (QCopyMono.flip x a) = rj (reg T) j x := by
      intro x; unfold rj; rw [reg_flip T x a fun k => geo.h4 k _]
    have rb : ∀ x, rj (reg T) j (QCopyMono.flip x b) = rj (reg T) j x := by
      intro x; unfold rj; rw [reg_flip T x b fun k => geo.h5 k _]
    have s1 : ∑ x, rj (reg T) j x * d (QCopyMono.flip x a) = ∑ x, rj (reg T) j x * d x := by
      rw [← Four.sum_flip a (fun x => rj (reg T) j x * d x)]
      apply Finset.sum_congr rfl; intro x _; rw [ra]
    have s2 : ∑ x, rj (reg T) j x * d (QCopyMono.flip x b) = ∑ x, rj (reg T) j x * d x := by
      rw [← Four.sum_flip b (fun x => rj (reg T) j x * d x)]
      apply Finset.sum_congr rfl; intro x _; rw [rb]
    have s3 : ∑ x, rj (reg T) j x * d (QCopyMono.flip (QCopyMono.flip x a) b) = ∑ x, rj (reg T) j x * d x := by
      rw [← s2, ← Four.sum_flip a (fun x => rj (reg T) j x * d (QCopyMono.flip x b))]
      apply Finset.sum_congr rfl; intro x _; rw [ra]
    have h1 : ∀ x, rj (reg T) j x ≤ rj (reg T) j x * d x + rj (reg T) j x * d (QCopyMono.flip x a) +
        rj (reg T) j x * d (QCopyMono.flip x b) + rj (reg T) j x * d (QCopyMono.flip (QCopyMono.flip x a) b) := by
      intro x
      by_cases hr : reg T x = some j
      · have e : rj (reg T) j x = 1 := by unfold rj; rw [if_pos hr]
        rw [e]; simp only [one_mul]
        have hvx := hv x j hr
        have c1 := d0 x; have c2 := d0 (QCopyMono.flip x a); have c3 := d0 (QCopyMono.flip x b)
        have c4 := d0 (QCopyMono.flip (QCopyMono.flip x a) b)
        have pos : ∀ y, f y ≠ g y → d y = 1 := fun y hy => if_pos hy
        by_contra hlt
        apply hvx
        refine ⟨?_, ?_, ?_, ?_⟩ <;> · by_contra q; have := pos _ q; linarith
      · have e : rj (reg T) j x = 0 := by unfold rj; rw [if_neg hr]
        rw [e]; simp
    refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, s1, s2, s3]; ring
  have e1 : relDist f g = (∑ x, d x) / 2 ^ n := by
    unfold relDist; simp only [d]; rw [Finset.sum_boole]
  rw [e1]
  unfold live
  rw [div_div, mul_comm ((2 : ℝ) ^ n) 4, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by norm_num), Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ => key j).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro x _
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (d0 x) (rj_sum_le T x)

theorem uc_far (T : Fin M → Finset (Fin n)) (ia ib : Fin m → Fin n) (geo : Geo T ia ib) (h : Fin M → PP m)
    (β : Qubits n → Bool) (ε : ℝ) (hε : ε ≤ 1 / 256) (hl : 1 / 64 ≤ live T) :
    IsFarFrom IsUnionClosed ε (fn (reg T) ia ib β false h) := by
  intro g hg
  have := far_gen T ia ib geo h (fn (reg T) ia ib β false h) g (by
    intro x j hr
    rintro ⟨q0, q1, q2, q3⟩
    set a := ia (h j).1 with ha
    set b := ib (h j).2 with hb
    have hab : a ≠ b := geo.h3 _ _
    have ra : ∀ y, reg T y = some j → reg T (QCopyMono.flip y a) = some j := fun y hy => by
      rw [reg_flip T y a fun k => geo.h4 k _]; exact hy
    have rb : ∀ y, reg T y = some j → reg T (QCopyMono.flip y b) = some j := fun y hy => by
      rw [reg_flip T y b fun k => geo.h5 k _]; exact hy
    obtain ⟨z, za, zb, ⟨_, r0⟩, ⟨e1, r1⟩, ⟨e2, r2⟩, ⟨e3, r3⟩⟩ :=
      orb (fun y => fn (reg T) ia ib β false h y = g y ∧ reg T y = some j) x a b hab ⟨q0, hr⟩ ⟨q1, ra _ hr⟩
        ⟨q2, rb _ hr⟩ ⟨q3, rb _ (ra _ hr)⟩
    rw [fn_some r1] at e1; rw [fn_some r2] at e2; rw [fn_some r3] at e3
    unfold sb at e1 e2 e3
    rw [← ha, ← hb] at e1 e2 e3
    rw [Four.flip_same, Four.flip_ne _ hab.symm, za, zb] at e1
    rw [Four.flip_same, Four.flip_ne _ hab, za, zb] at e2
    rw [Four.flip_same, Four.flip_ne _ hab, Four.flip_same, Four.flip_ne _ hab.symm, za, zb] at e3
    have hs := hg _ _ e1.symm e2.symm
    have hj : QCopyMono.flip z a ⊔ QCopyMono.flip z b = QCopyMono.flip (QCopyMono.flip z a) b := by
      ext k
      rw [Pi.sup_apply]
      by_cases ka : k = a
      · subst ka; rw [Four.flip_same, Four.flip_ne _ hab, Four.flip_ne _ hab, Four.flip_same, za]; rfl
      · by_cases kb : k = b
        · subst kb; rw [Four.flip_same, Four.flip_same, Four.flip_ne _ ka, zb]; rfl
        · rw [Four.flip_ne z kb, Four.flip_ne (QCopyMono.flip z a) kb, Four.flip_ne z ka] <;> simp
    rw [hj, ← e3] at hs
    exact absurd hs (by decide))
  linarith

theorem tm_far (T : Fin M → Finset (Fin n)) (ia ib : Fin m → Fin n) (geo : Geo T ia ib) (h : Fin M → PP m)
    (β : Qubits n → Bool) (ε : ℝ) (hε : ε ≤ 1 / 256) (hl : 1 / 64 ≤ live T) :
    IsFarFrom IsTwoMonotone ε (fn (reg T) ia ib β true h) := by
  intro g hg
  have := far_gen T ia ib geo h (fn (reg T) ia ib β true h) g (by
    intro x j hr
    rintro ⟨q0, q1, q2, q3⟩
    set a := ia (h j).1 with ha
    set b := ib (h j).2 with hb
    have hab : a ≠ b := geo.h3 _ _
    have ra : ∀ y, reg T y = some j → reg T (QCopyMono.flip y a) = some j := fun y hy => by
      rw [reg_flip T y a fun k => geo.h4 k _]; exact hy
    have rb : ∀ y, reg T y = some j → reg T (QCopyMono.flip y b) = some j := fun y hy => by
      rw [reg_flip T y b fun k => geo.h5 k _]; exact hy
    obtain ⟨z, za, zb, ⟨e0, r0⟩, ⟨e1, r1⟩, ⟨_, r2⟩, ⟨e3, r3⟩⟩ :=
      orb (fun y => fn (reg T) ia ib β true h y = g y ∧ reg T y = some j) x a b hab ⟨q0, hr⟩ ⟨q1, ra _ hr⟩
        ⟨q2, rb _ hr⟩ ⟨q3, rb _ (ra _ hr)⟩
    rw [fn_some r0] at e0; rw [fn_some r1] at e1; rw [fn_some r3] at e3
    unfold sb at e0 e1 e3
    rw [← ha, ← hb] at e0 e1 e3
    rw [za, zb] at e0
    rw [Four.flip_same, Four.flip_ne _ hab.symm, za, zb] at e1
    rw [Four.flip_same, Four.flip_ne _ hab, Four.flip_same, Four.flip_ne _ hab.symm, za, zb] at e3
    exact hg ⟨z, QCopyMono.flip z a, QCopyMono.flip (QCopyMono.flip z a) b, lt_flip z a za,
      lt_flip _ b (by rw [Four.flip_ne _ hab.symm, zb]), e0.symm, e1.symm, e3.symm⟩)
  linarith

end LB

end
section

open QAlgorithms QCopyMono QCopyMono.Supplement

namespace LB
open Classical
variable {n : ℕ}

noncomputable def up (S : Finset (Fin n)) (x : Qubits n) : ℝ := if ∀ i ∈ S, x i = true then 1 else 0

theorem up_nonneg (S : Finset (Fin n)) (x) : 0 ≤ up S x := by unfold up; split_ifs <;> norm_num

theorem up_count (S : Finset (Fin n)) : (∑ x, up S x) / 2 ^ n = 1 / 2 ^ S.card := by
  induction S using Finset.induction_on with
  | empty => unfold up; simp
  | insert a S ha ih =>
    have h1 : ∀ x : Qubits n, up S x = up (insert a S) x + up (insert a S) (QCopyMono.flip x a) := by
      intro x
      have hs : (∀ i ∈ S, QCopyMono.flip x a i = true) ↔ ∀ i ∈ S, x i = true := by
        apply forall_congr'; intro k; apply imp_congr_right; intro hk
        rw [Four.flip_ne x (show k ≠ a from fun q => ha (q ▸ hk))]
      unfold up
      simp only [Finset.forall_mem_insert, hs, Four.flip_same]
      by_cases h : ∀ i ∈ S, x i = true
      · cases x a <;> simp [h]
      · simp [h]
    have h2 : ∑ x, up S x = 2 * ∑ x, up (insert a S) x := by
      simp only [h1]
      rw [Finset.sum_add_distrib, Four.sum_flip a (fun x => up (insert a S) x)]
      have e : ∀ x, up (insert a S) (QCopyMono.flip x a) = (fun x => up (insert a S) x) (QCopyMono.flip x a) := fun _ => rfl
      ring
    rw [h2, mul_div_assoc] at ih
    rw [Finset.card_insert_of_notMem ha, pow_succ]
    have : (∑ x, up (insert a S) x) / 2 ^ n = 1 / 2 ^ S.card / 2 := by linarith
    rw [this, div_div]

variable {w q m : ℕ}

abbrev Emb (w q m n : ℕ) := ((Fin w × Fin q) ⊕ (Fin m ⊕ Fin m)) ↪ Fin n

noncomputable def SS (e : Emb w q m n) (θ : Fin w → Fin q) : Finset (Fin n) :=
  Finset.univ.image fun i => e (Sum.inl (i, θ i))

theorem SS_inj (e : Emb w q m n) (θ : Fin w → Fin q) : Function.Injective fun i => e (Sum.inl (i, θ i)) := by
  intro i j h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact this.1

theorem SS_card (e : Emb w q m n) (θ : Fin w → Fin q) : (SS e θ).card = w := by
  unfold SS; rw [Finset.card_image_of_injective _ (SS_inj e θ)]; simp

theorem SS_union (e : Emb w q m n) (θ η : Fin w → Fin q) :
    (SS e θ ∪ SS e η).card = w + (Finset.univ.filter fun i => θ i ≠ η i).card := by
  have h1 : SS e θ ∪ SS e η = SS e θ ∪ (Finset.univ.filter fun i => θ i ≠ η i).image fun i => e (Sum.inl (i, η i)) := by
    ext k
    simp only [SS, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact Or.inl ⟨i, hi⟩
      · by_cases h : θ i = η i
        · exact Or.inl ⟨i, by rw [h]; exact hi⟩
        · exact Or.inr ⟨i, h, hi⟩
    · rintro (⟨i, hi⟩ | ⟨i, _, hi⟩)
      · exact Or.inl ⟨i, hi⟩
      · exact Or.inr ⟨i, hi⟩
  rw [h1, Finset.card_union_of_disjoint, SS_card, Finset.card_image_of_injective _ (SS_inj e η)]
  rw [Finset.disjoint_left]
  intro k hk hk'
  simp only [SS, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hk hk'
  obtain ⟨i, hi⟩ := hk
  obtain ⟨j, hj, hj'⟩ := hk'
  have := e.injective (hi.trans hj'.symm)
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  obtain ⟨h1, h2⟩ := this
  subst h1; exact hj h2

theorem pow_prod (θ η : Fin w → Fin q) :
    (1 : ℝ) / 2 ^ (w + (Finset.univ.filter fun i => θ i ≠ η i).card) =
      ∏ i, if θ i = η i then (1 / 2 : ℝ) else 1 / 4 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin w))) (fun i => θ i = η i)
  rw [Finset.card_univ, Fintype.card_fin] at h
  set a := (Finset.univ.filter fun i => θ i = η i).card
  have hb : (Finset.univ.filter fun i => θ i ≠ η i).card = (Finset.univ.filter fun i => ¬ θ i = η i).card := rfl
  rw [hb]
  set b := (Finset.univ.filter fun i => ¬ θ i = η i).card
  rw [← h, show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow, one_div_pow, pow_add, pow_add, one_div_pow]
  field_simp

theorem ite2 (A B : Prop) [Decidable A] [Decidable B] [Decidable (A ∧ B)] :
    (if A then (1 : ℝ) else 0) * (if B then 1 else 0) = if A ∧ B then 1 else 0 := by
  by_cases a : A <;> by_cases b : B <;> simp [a, b]

noncomputable def kp (e : Emb w q m n) (x : Qubits n) : ℝ := (∑ θ, up (SS e θ) x) / (q : ℝ) ^ w

theorem kp_avg (hq : 0 < q) (e : Emb w q m n) : (∑ x, kp e x) / 2 ^ n = 1 / 2 ^ w := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold kp
  rw [← Finset.sum_div, Finset.sum_comm, div_div, mul_comm, ← div_div, Finset.sum_div]
  simp only [up_count, SS_card]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

theorem kp_sq (hq : 0 < q) (e : Emb w q m n) :
    (∑ x, kp e x ^ 2) / 2 ^ n = (1 / 4 * (1 + 1 / (q : ℝ))) ^ w := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ∀ x, kp e x ^ 2 = (∑ θ, ∑ η, up (SS e θ ∪ SS e η) x) / ((q : ℝ) ^ w) ^ 2 := by
    intro x
    unfold kp
    rw [div_pow, sq (∑ θ, _), Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro θ _; apply Finset.sum_congr rfl; intro η _
    unfold up
    simp only [Finset.mem_union, or_imp, forall_and]
    exact ite2 _ _
  simp only [h1]
  rw [← Finset.sum_div, div_div, mul_comm, ← div_div, Finset.sum_comm, Finset.sum_div]
  have h2 : ∀ θ : Fin w → Fin q, (∑ x, ∑ η, up (SS e θ ∪ SS e η) x) / 2 ^ n =
      ∑ η : Fin w → Fin q, ∏ i, if θ i = η i then (1 / 2 : ℝ) else 1 / 4 := by
    intro θ
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl; intro η _
    rw [up_count, SS_union, pow_prod]
  simp only [h2]
  rw [dbl (fun _ (a b : Fin q) => if a = b then (1 / 2 : ℝ) else 1 / 4)]
  have h3 : ∑ a : Fin q, ∑ b : Fin q, (if a = b then (1 / 2 : ℝ) else 1 / 4) = (q : ℝ) ^ 2 * (1 / 4 * (1 + 1 / q)) := by
    have : ∀ a : Fin q, ∑ b : Fin q, (if a = b then (1 / 2 : ℝ) else 1 / 4) = q * (1 / 4) + 1 / 4 := by
      intro a
      have : ∀ b : Fin q, (if a = b then (1 / 2 : ℝ) else 1 / 4) = 1 / 4 + if a = b then 1 / 4 else 0 := by
        intro b; split_ifs <;> norm_num
      simp only [this]
      rw [Finset.sum_add_distrib]; simp
    simp only [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  rw [h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 w]
  field_simp

theorem uniq_ge {M : ℕ} (T : Fin M → Finset (Fin n)) (x : Qubits n) :
    ∑ j, up (T j) x - ∑ j, ∑ k, (if j ≠ k then up (T j) x * up (T k) x else 0) ≤ ∑ j, rj (reg T) j x := by
  have h0 : 0 ≤ ∑ j, rj (reg T) j x := Finset.sum_nonneg fun j _ => rj_nonneg _ _ _
  have hsat : ∀ j, up (T j) x = if sat T x j then 1 else 0 := by
    intro j; unfold up sat; split_ifs <;> rfl
  set c := (Finset.univ.filter fun j => sat T x j).card with hc
  have h1 : ∑ j, up (T j) x = c := by simp only [hsat]; rw [Finset.sum_boole]
  have h2 : ∑ j, ∑ k, (if j ≠ k then up (T j) x * up (T k) x else 0) = (c : ℝ) * c - c := by
    have e : ∀ j k, (if j ≠ k then up (T j) x * up (T k) x else 0) =
        up (T j) x * up (T k) x - if j = k then up (T j) x else 0 := by
      intro j k
      by_cases h : j = k
      · subst h; simp only [hsat]; by_cases s : sat T x j <;> simp [s]
      · simp [h]
    simp only [e, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul_sum, h1]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, h1]
  rw [h1, h2]
  rcases Nat.lt_or_ge c 1 with a | a
  · have : c = 0 := by omega
    rw [this]; simpa using h0
  rcases Nat.lt_or_ge c 2 with b | b
  · have hc1 : c = 1 := by omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hc1
    have hr : reg T x = some j := by
      rw [reg_iff]
      constructor
      · have : j ∈ (Finset.univ.filter fun j => sat T x j) := by rw [hj]; simp
        exact (Finset.mem_filter.1 this).2
      · intro k hk
        have : k ∈ (Finset.univ.filter fun j => sat T x j) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
        rw [hj] at this; simpa using this
    have : (1 : ℝ) ≤ ∑ j, rj (reg T) j x := by
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => rj_nonneg (reg T) j x) (Finset.mem_univ j))
      unfold rj; rw [if_pos hr]
    rw [hc1]; push_cast; linarith
  · have : (2 : ℝ) ≤ c := by exact_mod_cast b
    nlinarith

theorem design (hw : 2 ≤ w) (hq : 2 * w ≤ q) (hs : w * q + 2 * m ≤ n) :
    ∃ (T : Fin (2 ^ (w - 2)) → Finset (Fin n)) (ia ib : Fin m → Fin n), Geo T ia ib ∧ (∀ j, (T j).card = w) ∧
      1 / 64 ≤ live T := by
  have hq1 : 0 < q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  obtain ⟨e⟩ : Nonempty (Emb w q m n) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  set M := 2 ^ (w - 2) with hM
  have hMw : (M : ℝ) * 4 = 2 ^ w := by
    rw [hM]; push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  haveI : Nonempty (Fin q) := ⟨⟨0, hq1⟩⟩
  have cO : (Fintype.card (Fin w → Fin q) : ℝ) = (q : ℝ) ^ w := by simp
  have hQ : (0 : ℝ) < (q : ℝ) ^ w := by positivity
  -- average over the choice of the terms
  have h1 : ∀ x : Qubits n, M * kp e x - (M : ℝ) ^ 2 * kp e x ^ 2 ≤
      (∑ τ : Fin M → Fin w → Fin q, ∑ j, rj (reg fun j => SS e (τ j)) j x) / ((q : ℝ) ^ w) ^ M := by
    intro x
    refine le_trans ?_ (div_le_div_of_nonneg_right (Finset.sum_le_sum fun τ _ => uniq_ge (fun j => SS e (τ j)) x)
      (by positivity))
    rw [Finset.sum_sub_distrib, sub_div]
    apply sub_le_sub
    · rw [Finset.sum_comm, Finset.sum_div]
      simp only [marg1 ((q : ℝ) ^ w) cO hQ _ (fun θ => up (SS e θ) x)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
    · rw [Finset.sum_comm, Finset.sum_div]
      have : ∀ j : Fin M, (∑ τ : Fin M → Fin w → Fin q, ∑ k,
          (if j ≠ k then up (SS e (τ j)) x * up (SS e (τ k)) x else 0)) / ((q : ℝ) ^ w) ^ M ≤ M * kp e x ^ 2 := by
        intro j
        rw [Finset.sum_comm, Finset.sum_div]
        refine (Finset.sum_le_sum (g := fun _ => kp e x ^ 2) fun k _ => ?_).trans (by simp)
        by_cases hjk : j ≠ k
        · simp only [if_pos hjk]
          rw [marg2 ((q : ℝ) ^ w) cO hQ j k hjk (fun θ => up (SS e θ) x) (fun θ => up (SS e θ) x)]
          exact le_of_eq (sq _).symm
        · simp only [if_neg hjk]; simp; positivity
      refine (Finset.sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h2 := div_le_div_of_nonneg_right (Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Qubits n))) => h1 x)
    (show (0 : ℝ) ≤ 2 ^ n by positivity)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sub_div, mul_div_assoc, mul_div_assoc,
    kp_avg hq1, kp_sq hq1] at h2
  have h3 : (1 + 1 / (q : ℝ)) ^ w ≤ 2 := by
    have a1 : 1 + 1 / (q : ℝ) ≤ Real.exp (1 / q) := by rw [add_comm]; exact Real.add_one_le_exp _
    have a2 := pow_le_pow_left₀ (by positivity) a1 w
    rw [← Real.exp_nat_mul] at a2
    refine a2.trans ?_
    have a3 : (w : ℝ) * (1 / q) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ hq0 (by norm_num)]
      have : (2 * w : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    refine (Real.exp_le_exp.2 a3).trans ?_
    have a4 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have a5 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  have h4 : 1 / 8 ≤ (M : ℝ) * (1 / 2 ^ w) - (M : ℝ) ^ 2 * (1 / 4 * (1 + 1 / (q : ℝ))) ^ w := by
    rw [mul_pow, ← hMw]
    have b1 : (1 / 4 : ℝ) ^ w = 1 / (M * 4) ^ 2 := by
      rw [hMw, ← pow_mul, mul_comm, pow_mul, one_div_pow]; norm_num
    have hM0 : (0 : ℝ) < M := by rw [hM]; positivity
    rw [b1]
    have b2 : (M : ℝ) * (1 / (M * 4)) = 1 / 4 := by field_simp
    have b3 : (M : ℝ) ^ 2 * (1 / (M * 4) ^ 2 * (1 + 1 / (q : ℝ)) ^ w) = 1 / 16 * (1 + 1 / (q : ℝ)) ^ w := by
      field_simp; norm_num
    rw [b2, b3]; linarith
  have h5 := h4.trans h2
  -- a good choice exists
  have h6 : ∃ τ : Fin M → Fin w → Fin q, (1 / 8 : ℝ) ≤ live fun j => SS e (τ j) := by
    by_contra hcon
    push Not at hcon
    have b1 : (∑ x : Qubits n, (∑ τ : Fin M → Fin w → Fin q, ∑ j, rj (reg fun j => SS e (τ j)) j x) /
        ((q : ℝ) ^ w) ^ M) / 2 ^ n = (∑ τ : Fin M → Fin w → Fin q, live fun j => SS e (τ j)) / ((q : ℝ) ^ w) ^ M := by
      unfold live
      rw [← Finset.sum_div, Finset.sum_comm, ← Finset.sum_div, div_div, div_div, mul_comm]
    rw [b1, le_div_iff₀ (by positivity)] at h5
    have b2 := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin M → Fin w → Fin q)) fun τ _ => hcon τ
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b2
    have b3 : (Fintype.card (Fin M → Fin w → Fin q) : ℝ) = ((q : ℝ) ^ w) ^ M := by
      rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rw [cO]
    rw [b3] at b2
    linarith
  obtain ⟨τ, hτ⟩ := h6
  refine ⟨fun j => SS e (τ j), fun c => e (Sum.inr (Sum.inl c)), fun c => e (Sum.inr (Sum.inr c)), ?_,
    fun j => SS_card e _, by linarith⟩
  constructor
  · intro a b h; have := e.injective h; simpa using this
  · intro a b h; have := e.injective h; simpa using this
  · intro a b h; have := e.injective h; simp at this
  · intro j c h
    simp only [SS, Finset.mem_image, Finset.mem_univ, true_and] at h
    obtain ⟨i, hi⟩ := h; have := e.injective hi; simp at this
  · intro j c h
    simp only [SS, Finset.mem_image, Finset.mem_univ, true_and] at h
    obtain ⟨i, hi⟩ := h; have := e.injective hi; simp at this

theorem size_ok : ∀ L : ℕ, 16 ≤ L → 64 * L ^ 2 ≤ 2 ^ (L - 1) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have : 2 ^ (L + 1 - 1) = 2 * 2 ^ (L - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; nlinarith

theorem finish (hn : 2 ≤ n) (P : (Qubits n → Bool) → Prop) (ε : ℝ) (t : ℕ)
    (E : Matrix (Fin t → X n) (Fin t → X n) ℂ) (hE : IsPropTester P ε (1 / 3) t E) (σ : Bool)
    (β : ∀ M : ℕ, (Fin M → Finset (Fin n)) → Qubits n → Bool)
    (hyes : ∀ (M m : ℕ) (T : Fin M → Finset (Fin n)) (ia ib : Fin m → Fin n) (h : Fin M → PP m),
      P (fn (reg T) ia ib (β M T) σ h))
    (hfar : ∀ (M m : ℕ) (T : Fin M → Finset (Fin n)) (ia ib : Fin m → Fin n) (h : Fin M → PP m), Geo T ia ib →
      1 / 64 ≤ live T → IsFarFrom P ε (fn (reg T) ia ib (β M T) (!σ) h)) :
    1 / 2 ^ 30 * (n : ℝ) ^ 2 ≤ t := by
  obtain ⟨hE1, hE2, hE3⟩ := hE
  have ht1 : 1 ≤ t := by
    by_contra h0
    have h0 : t = 0 := by omega
    subst h0
    let T : Fin 1 → Finset (Fin n) := fun _ => ∅
    let ia : Fin 1 → Fin n := fun _ => ⟨0, by omega⟩
    let ib : Fin 1 → Fin n := fun _ => ⟨1, by omega⟩
    let h : Fin 1 → PP 1 := fun _ => (0, 0)
    have g : Geo T ia ib := by
      constructor
      · intro a b _; exact Subsingleton.elim _ _
      · intro a b _; exact Subsingleton.elim _ _
      · intro a b q; simp [ia, ib] at q
      · intro j c; simp [T]
      · intro j c; simp [T]
    have hl : 1 / 64 ≤ live T := by
      have h1 : ∀ x : Qubits n, ∑ j, rj (reg T) j x = 1 := by
        intro x
        have : reg T x = some 0 := (reg_iff T x 0).2 ⟨by intro i hi; simp [T] at hi, fun k _ => Subsingleton.elim _ _⟩
        simp [rj, this]
      unfold live
      simp only [h1]
      simp; norm_num
    have a1 := hE2 _ (hyes 1 1 T ia ib h)
    have a2 := hE3 _ (hfar 1 1 T ia ib h g hl)
    have a3 : ∀ f g : Qubits n → Bool, acceptProb E f = acceptProb E g := by
      intro f g
      have : copyState f 0 = copyState g 0 := by funext z; simp [copyState]
      unfold acceptProb; rw [this]
    rw [a3 _ (fn (reg T) ia ib (β 1 T) σ h)] at a2
    linarith
  have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rcases Nat.lt_or_ge n (2 ^ 15) with hsm | hlg
  · have h1 : (n : ℝ) ≤ 2 ^ 15 := by exact_mod_cast hsm.le
    have h2 : (n : ℝ) ^ 2 ≤ (2 ^ 15) ^ 2 := pow_le_pow_left₀ hn0.le h1 2
    norm_num at h2 ⊢
    linarith
  by_contra hcon
  push Not at hcon
  set L := Nat.log 2 n + 1 with hL
  have hL1 : n < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) n
  have hL2 : 2 ^ (L - 1) ≤ n := by rw [hL, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 (by omega)
  have hL3 : 16 ≤ L := by
    have := Nat.log_mono_right (b := 2) hlg
    rw [Nat.log_pow (by norm_num)] at this; omega
  have hL4 := (size_ok L hL3).trans hL2
  set m := n / 4 with hm
  have hm8 : (n : ℝ) / 8 ≤ m := by
    have h1 : n ≤ 4 * m + 3 := by omega
    have h2 : (n : ℝ) ≤ 4 * m + 3 := by exact_mod_cast h1
    have h3 : (8 : ℝ) ≤ n := by exact_mod_cast (by omega : 8 ≤ n)
    linarith
  have hm0 : 0 < m := by omega
  obtain ⟨T, ia, ib, geo, hT, hl⟩ := design (n := n) (w := 4 * L) (q := 8 * L) (m := m) (by omega) (by omega) (by
    have : 4 * L * (8 * L) = 32 * L ^ 2 := by ring
    omega)
  have hw : (n : ℝ) ^ 4 ≤ 2 ^ (4 * L) := by
    have h1 : (n : ℝ) ≤ 2 ^ L := by exact_mod_cast hL1.le
    have h2 := pow_le_pow_left₀ hn0.le h1 4
    rwa [← pow_mul, mul_comm L 4] at h2
  have hC : ∑ j, ((∑ y, rj (reg T) j y) / 2 ^ n) ^ 2 ≤ 1 / 2 ^ (4 * L) := by
    have h1 : ∀ j, ((∑ y, rj (reg T) j y) / 2 ^ n) ^ 2 ≤ (1 / 2 ^ (4 * L)) ^ 2 := by
      intro j
      apply pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun y _ => rj_nonneg _ _ _) (by positivity))
      have hup := up_count (T j)
      rw [hT j] at hup
      rw [← hup]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum; intro y _
      unfold rj
      split_ifs with h
      · have := ((reg_iff T y j).1 h).1
        unfold up; rw [if_pos (show ∀ i ∈ T j, y i = true from this)]
      · exact up_nonneg _ _
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ((2 ^ (4 * L - 2) : ℕ) : ℝ) ≤ 2 ^ (4 * L) := by
      push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (2 : ℝ) ^ (4 * L) * (1 / 2 ^ (4 * L)) ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by field_simp
  have hD : (∑ y, mu ia ib y ^ 2) / 2 ^ n ≤ 64 / (n : ℝ) ^ 2 := by
    refine (mu_avg hm0 ia ib geo.h1 geo.h2 geo.h3).trans ?_
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hC' := hC.trans (one_div_le_one_div_of_le (by positivity) hw)
  have fin := ensembles hm0 (reg T) ia ib (β _ T) σ E hE1 _ _ hD hC'
    (fun h => by have := hE2 _ (hyes _ _ T ia ib h); linarith) (fun h => hE3 _ (hfar _ _ T ia ib h geo hl))
  have e1 : (t : ℝ) * (64 / (n : ℝ) ^ 2) ≤ 64 / 2 ^ 30 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have e2 : (t : ℝ) ^ 2 * (1 / (n : ℝ) ^ 4) ≤ (1 / 2 ^ 30) ^ 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by linarith) hcon.le 2
    refine this.trans (le_of_eq (by ring))
  norm_num at e1 e2 fin
  linarith

theorem thm3 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 256 →
      (∀ (t : ℕ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
        IsPropTester IsUnionClosed ε (1 / 3) t E → c * (n : ℝ) ^ 2 ≤ (t : ℝ)) ∧
      (∀ (t : ℕ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
        IsPropTester IsTwoMonotone ε (1 / 3) t E → c * (n : ℝ) ^ 2 ≤ (t : ℝ)) := by
  refine ⟨1 / 2 ^ 30, by positivity, fun n hn ε _ hε => ⟨fun t E hE => ?_, fun t E hE => ?_⟩⟩
  · exact finish hn IsUnionClosed ε t E hE true (fun M T => two T) (fun M m T ia ib h => uc_yes T ia ib h)
      (fun M m T ia ib h g hl => uc_far T ia ib g h _ ε hε hl)
  · exact finish hn IsTwoMonotone ε t E hE false (fun M T _ => false) (fun M m T ia ib h => tm_yes T ia ib h)
      (fun M m T ia ib h g hl => tm_far T ia ib g h _ ε hε hl)

end LB

end
section

open QAlgorithms QCopyMono QCopyMono.Supplement

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 256 →
      (∀ (t : ℕ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
        IsPropTester IsUnionClosed ε (1 / 3) t E → c * (n : ℝ) ^ 2 ≤ (t : ℝ)) ∧
      (∀ (t : ℕ) (E : Matrix (Fin t → X n) (Fin t → X n) ℂ),
        IsPropTester IsTwoMonotone ε (1 / 3) t E → c * (n : ℝ) ^ 2 ≤ (t : ℝ)) := LB.thm3

end
