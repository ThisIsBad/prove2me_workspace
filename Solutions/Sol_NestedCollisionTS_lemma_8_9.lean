import Mathlib
import Definitions.Def_NestedCollisionTS_Basic
import Definitions.Def_NestedCollisionTS_Models
import Definitions.Def_NestedCollisionTS_Compressed
import Definitions.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS
open scoped Matrix

namespace Gb9L89

/-! ### Vectors -/

/-- squared Euclidean norm -/
noncomputable def nrm {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

lemma nrm_zero {ι : Type} [Fintype ι] : nrm (0 : ι → ℂ) = 0 := by simp [nrm]

lemma nrm_ket {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι) : nrm (ket s) = 1 := by
  unfold nrm ket
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma trace_proj_re {ι : Type} [Fintype ι] (v : ι → ℂ) :
    (Matrix.trace (proj v)).re = nrm v := by
  simp only [Matrix.trace, Matrix.diag, proj, Matrix.of_apply, Complex.re_sum, nrm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

lemma mul_proj_mul {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) (v : ι → ℂ) :
    X * proj v * Xᴴ = proj (X *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, proj, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct]
  have h1 : ∀ b, (∑ a, X i a * (v a * star (v b))) = (∑ a, X i a * v a) * star (v b) := by
    intro b; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun a _ => ?_); ring
  simp only [h1]
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [star_mul']; ring

lemma nrm_eq_dot {ι : Type} [Fintype ι] (v : ι → ℂ) : (nrm v : ℂ) = star v ⬝ᵥ v := by
  simp only [nrm, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]

lemma nrm_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1)
    (v : ι → ℂ) : nrm (U *ᵥ v) = nrm v := by
  apply Complex.ofReal_injective
  rw [nrm_eq_dot, nrm_eq_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

lemma mulVec_ket {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (s : ι) :
    A *ᵥ ket s = fun i => A i s := by
  funext i
  simp only [Matrix.mulVec, dotProduct, ket]
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma permMat_ket {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ι ≃ ι) (s : ι) :
    permMat σ *ᵥ ket s = ket (σ s) := by
  rw [mulVec_ket]
  funext i
  simp [permMat, ket]

lemma diag_ket {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) (s : ι) (hf : f s = 1) :
    Matrix.diagonal f *ᵥ ket s = ket s := by
  funext i
  rw [Matrix.mulVec_diagonal]
  by_cases h : i = s
  · subst h; simp [hf, ket]
  · simp [ket, h]

/-! ### `StdDecomp` on one entry -/

lemma isr_sq (n : ℕ) : invSqrtPow n * invSqrtPow n = ((2 : ℂ) ^ n)⁻¹ := by
  unfold invSqrtPow
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  push_cast; rfl

lemma two_pow_ne (n : ℕ) : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero

lemma sd_sq (n : ℕ) : sdMat n * sdMat n = 1 := by
  ext o o'
  rw [Matrix.mul_apply, Fintype.sum_option]
  have hs := isr_sq n
  have hc := two_pow_ne n
  cases o with
  | none =>
    cases o' with
    | none =>
      simp only [sdMat, Matrix.of_apply, mul_zero, zero_add, Matrix.one_apply, if_true]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs]
      push_cast
      field_simp
    | some z' =>
      simp only [sdMat, Matrix.of_apply, zero_mul, zero_add, Matrix.one_apply, reduceCtorEq,
        if_false]
      simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp
      ring
  | some z =>
    cases o' with
    | none =>
      simp only [sdMat, Matrix.of_apply, mul_zero, zero_add, Matrix.one_apply, reduceCtorEq,
        if_false]
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp
      ring
    | some z' =>
      simp only [sdMat, Matrix.of_apply, Matrix.one_apply, Option.some.injEq]
      rw [hs]
      simp only [sub_mul, mul_sub, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      split_ifs <;> field_simp <;> ring

lemma sd_star (n : ℕ) (x y : Option (Fin (2 ^ n))) : star (sdMat n x y) = sdMat n y x := by
  cases x <;> cases y <;> simp [sdMat, invSqrtPow, eq_comm]

/-! ### `DecompressAll` -/

variable {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ}

instance instDecEqDCmpG {M n : ℕ} : DecidableEq (DCmp M n) := Fintype.decidablePiFintype

/-- the non-database registers -/
abbrev Rest (Wk : Type) (M l : ℕ) := Wk × OutReg M l 1 × (Tup M l × Fin (2 ^ 1))

instance instDecEqRestG {Wk : Type} [DecidableEq Wk] {M l : ℕ} : DecidableEq (Rest Wk M l) :=
  instDecidableEqProd

instance instDecEqRestDG {Wk : Type} [DecidableEq Wk] {M l n : ℕ} :
    DecidableEq (Rest Wk M l × DCmp M n) := instDecidableEqProd

/-- splitting off the database register -/
def eqv : Sys8 Wk (DCmp M n) M l ≃ Rest Wk M l × DCmp M n where
  toFun i := ((i.1, i.2.1, i.2.2.2), i.2.2.1)
  invFun p := (p.1.1, (p.1.2.1, (p.2, p.1.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- `⊗_a StdDecomp_a` on the database -/
noncomputable def BD : Matrix (DCmp M n) (DCmp M n) ℂ :=
  Matrix.of fun d d' => ∏ a, sdMat n (d a) (d' a)

lemma DA_eq : decompressAll (Wk := Wk) (M := M) (n := n) (l := l) =
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Rest Wk M l) (Rest Wk M l) ℂ)
      (BD (M := M) (n := n))).submatrix eqv eqv := by
  ext i j
  simp only [decompressAll, Matrix.of_apply, Matrix.submatrix_apply, eqv, Equiv.coe_fn_mk,
    Matrix.kroneckerMap_apply, BD]
  rw [Matrix.one_apply]
  by_cases h : i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2.2 = j.2.2.2
  · rw [if_pos h, if_pos (by obtain ⟨h1, h2, h3⟩ := h; rw [h1, h2, h3]), one_mul]
  · rw [if_neg h, if_neg (by intro e; apply h; simp only [Prod.mk.injEq] at e; exact e), zero_mul]

lemma BD_sq : BD (M := M) (n := n) * BD = 1 := by
  ext d d'
  simp only [BD, Matrix.mul_apply, Matrix.of_apply]
  calc (∑ m : DCmp M n, (∏ a, sdMat n (d a) (m a)) * ∏ a, sdMat n (m a) (d' a))
      = ∑ m : DCmp M n, ∏ a, (sdMat n (d a) (m a) * sdMat n (m a) (d' a)) := by
        simp_rw [Finset.prod_mul_distrib]
    _ = ∏ a, ∑ c, sdMat n (d a) c * sdMat n c (d' a) :=
        (Fintype.prod_sum (fun a c => sdMat n (d a) c * sdMat n c (d' a))).symm
    _ = ∏ a, (1 : Matrix (Option (Fin (2 ^ n))) (Option (Fin (2 ^ n))) ℂ) (d a) (d' a) := by
        refine Finset.prod_congr rfl (fun a _ => ?_)
        rw [← sd_sq n, Matrix.mul_apply]
    _ = (1 : Matrix (DCmp M n) (DCmp M n) ℂ) d d' := by
        simp only [Matrix.one_apply]
        rw [Fintype.prod_boole]
        simp [funext_iff]

lemma DA_sq : decompressAll (Wk := Wk) (M := M) (n := n) (l := l) * decompressAll = 1 := by
  rw [DA_eq, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, BD_sq,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

lemma DA_herm : (decompressAll (Wk := Wk) (M := M) (n := n) (l := l))ᴴ = decompressAll := by
  ext i j
  simp only [decompressAll, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : i.1 = j.1 ∧ i.2.1 = j.2.1 ∧ i.2.2.2 = j.2.2.2
  · have h' : j.1 = i.1 ∧ j.2.1 = i.2.1 ∧ j.2.2.2 = i.2.2.2 := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    rw [if_pos h, if_pos h', star_prod]
    exact Finset.prod_congr rfl (fun a _ => sd_star n _ _)
  · have h' : ¬ (j.1 = i.1 ∧ j.2.1 = i.2.1 ∧ j.2.2.2 = i.2.2.2) := fun h' =>
      h ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩
    rw [if_neg h, if_neg h', star_zero]

lemma DA_unit : (decompressAll (Wk := Wk) (M := M) (n := n) (l := l))ᴴ * decompressAll = 1 := by
  rw [DA_herm, DA_sq]

lemma DA_ket (s : Sys8 Wk (DCmp M n) M l) (hs : ∀ a, s.2.2.1 a = none) :
    decompressAll *ᵥ ket s = fun i =>
      if i.1 = s.1 ∧ i.2.1 = s.2.1 ∧ i.2.2.2 = s.2.2.2 then ∏ a, sdMat n (i.2.2.1 a) none
      else 0 := by
  rw [mulVec_ket]
  funext i
  simp only [decompressAll, Matrix.of_apply, hs]

/-! ### `liftCmp` of a diagonal operator -/

lemma toStd_of (D : DCmp M n) (h : ∀ a, D a ≠ none) : toStd D = some (fun a => dval (D a)) := by
  unfold toStd; rw [if_pos h]

lemma toStd_none (D : DCmp M n) (h : toStd D = none) : ∃ a, D a = none := by
  unfold toStd at h
  split_ifs at h with h'
  push_neg at h'
  exact h'

lemma toStd_some (D : DCmp M n) (H : DStd M n) (h : toStd D = some H) :
    D = fun a => some (H a) := by
  unfold toStd at h
  split_ifs at h with h'
  cases h
  funext a
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (h' a)
  simp [hv, dval]

/-- the diagonal of `liftCmp (diagonal f)` -/
noncomputable def gOf (f : Sys8 Wk (DStd M n) M l → ℂ) (i : Sys8 Wk (DCmp M n) M l) : ℂ :=
  match toStd i.2.2.1 with
  | some H => f (i.1, (i.2.1, (H, i.2.2.2)))
  | none => 0

lemma liftCmp_diag (f : Sys8 Wk (DStd M n) M l → ℂ) :
    liftCmp (Matrix.diagonal f) = Matrix.diagonal (gOf f) := by
  ext i j
  simp only [liftCmp, Matrix.of_apply, Matrix.diagonal_apply, gOf]
  rcases hi : toStd i.2.2.1 with _ | Hi <;> rcases hj : toStd j.2.2.1 with _ | Hj
  · simp
  · simp
  · by_cases hij : i = j
    · subst hij; rw [hi] at hj; cases hj
    · simp [hij]
  · simp only
    by_cases hij : i = j
    · subst hij
      rw [hi] at hj; cases hj
      simp
    · rw [if_neg hij, if_neg]
      intro he
      apply hij
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, h2, h3, h4⟩ := he
      have hDi := toStd_some _ _ hi
      have hDj := toStd_some _ _ hj
      rcases i with ⟨iw, ir, id, isb⟩
      rcases j with ⟨jw, jr, jd, jsb⟩
      simp only at h1 h2 h3 h4 hDi hDj
      subst h1 h2 h3 h4 hDi hDj
      rfl

lemma primed_diag_mulVec (f : Sys8 Wk (DStd M n) M l → ℂ) (v : Sys8 Wk (DCmp M n) M l → ℂ) :
    primed (Matrix.diagonal f) *ᵥ v =
      decompressAll *ᵥ (fun i => gOf f i * (decompressAll *ᵥ v) i) := by
  unfold primed
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, liftCmp_diag, DA_herm]
  congr 1
  funext i
  rw [Matrix.mulVec_diagonal]

lemma nrm_primed_diag (f : Sys8 Wk (DStd M n) M l → ℂ) (v : Sys8 Wk (DCmp M n) M l → ℂ) :
    nrm (primed (Matrix.diagonal f) *ᵥ v) =
      nrm (fun i => gOf f i * (decompressAll *ᵥ v) i) := by
  rw [primed_diag_mulVec, nrm_unitary _ DA_unit]

lemma pythag (f : Sys8 Wk (DStd M n) M l → ℂ) (hf : ∀ x, f x = 0 ∨ f x = 1)
    (v : Sys8 Wk (DCmp M n) M l → ℂ) :
    nrm (primed (Matrix.diagonal f) *ᵥ v) + nrm ((1 - primed (Matrix.diagonal f)) *ᵥ v) =
      nrm v := by
  have hDA := DA_sq (Wk := Wk) (M := M) (n := n) (l := l)
  have hv : v = decompressAll *ᵥ (decompressAll *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hDA, Matrix.one_mulVec]
  have h1 : (1 - primed (Matrix.diagonal f)) *ᵥ v = decompressAll *ᵥ
      (fun i => (decompressAll *ᵥ v) i - gOf f i * (decompressAll *ᵥ v) i) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, primed_diag_mulVec]
    nth_rewrite 1 [hv]
    rw [← Matrix.mulVec_sub]
    rfl
  rw [h1, nrm_primed_diag, nrm_unitary _ DA_unit, ← nrm_unitary _ (DA_unit (Wk := Wk) (M := M)
    (n := n) (l := l)) v]
  unfold nrm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hg : gOf f i = 0 ∨ gOf f i = 1 := by
    unfold gOf
    split
    · exact hf _
    · left; rfl
  rcases hg with hg | hg <;> simp [hg]

lemma primed_ket_one (f : Sys8 Wk (DStd M n) M l → ℂ) (s : Sys8 Wk (DCmp M n) M l)
    (hs : ∀ a, s.2.2.1 a = none) (hf : ∀ H, f (s.1, (s.2.1, (H, s.2.2.2))) = 1) :
    primed (Matrix.diagonal f) *ᵥ ket s = ket s := by
  rw [primed_diag_mulVec]
  have : (fun i => gOf f i * (decompressAll *ᵥ ket s) i) = decompressAll *ᵥ ket s := by
    funext i
    rw [DA_ket s hs]
    simp only
    split_ifs with h
    · rcases ht : toStd i.2.2.1 with _ | H
      · obtain ⟨a, ha⟩ := toStd_none _ ht
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha, sdMat]), mul_zero]
      · have : gOf f i = 1 := by
          unfold gOf; rw [ht]; simp only
          obtain ⟨h1, h2, h3⟩ := h
          rw [h1, h2, h3]; exact hf H
        rw [this, one_mul]
    · simp
  rw [this, Matrix.mulVec_mulVec, DA_sq, Matrix.one_mulVec]

lemma primed_ket_zero (f : Sys8 Wk (DStd M n) M l → ℂ) (s : Sys8 Wk (DCmp M n) M l)
    (hs : ∀ a, s.2.2.1 a = none) (hf : ∀ H, f (s.1, (s.2.1, (H, s.2.2.2))) = 0) :
    primed (Matrix.diagonal f) *ᵥ ket s = 0 := by
  rw [primed_diag_mulVec]
  have : (fun i => gOf f i * (decompressAll *ᵥ ket s) i) = 0 := by
    funext i
    rw [DA_ket s hs]
    simp only [Pi.zero_apply]
    split_ifs with h
    · rcases ht : toStd i.2.2.1 with _ | H
      · obtain ⟨a, ha⟩ := toStd_none _ ht
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha, sdMat]), mul_zero]
      · have : gOf f i = 0 := by
          unfold gOf; rw [ht]; simp only
          obtain ⟨h1, h2, h3⟩ := h
          rw [h1, h2, h3]; exact hf H
        rw [this, zero_mul]
    · simp
  rw [this, Matrix.mulVec_zero]

/-- sums over the full system of functions supported on fixed non-database registers -/
lemma sum_rest (s : Sys8 Wk (DCmp M n) M l) (Φ : DCmp M n → ℝ) :
    (∑ i : Sys8 Wk (DCmp M n) M l,
      if i.1 = s.1 ∧ i.2.1 = s.2.1 ∧ i.2.2.2 = s.2.2.2 then Φ i.2.2.1 else 0) = ∑ d, Φ d := by
  rw [← Equiv.sum_comp (eqv (Wk := Wk) (M := M) (n := n) (l := l)).symm, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (s.1, s.2.1, s.2.2.2)]
  · simp [eqv]
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro d _
    rw [if_neg]
    intro h
    apply hx
    obtain ⟨h1, h2, h3⟩ := h
    simp only [eqv, Equiv.coe_fn_symm_mk] at h1 h2 h3
    rw [← h1, ← h2, ← h3]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### experiments -/

lemma go_meas {ι : Type} [Fintype ι] [DecidableEq ι] (R : List Outcome) (P : Matrix ι ι ℂ)
    (y no : Outcome) (rest : List (List (Branch ι))) (ρ : Matrix ι ι ℂ) (labs : List Outcome) :
    exptGo R (meas P y no :: rest) ρ labs =
      exptGo R rest (P * ρ * Pᴴ) (labs ++ [y]) +
        exptGo R rest ((1 - P) * ρ * (1 - P)ᴴ) (labs ++ [no]) := by
  simp [exptGo, meas]

lemma go_unit {ι : Type} [Fintype ι] (R : List Outcome) (U : Matrix ι ι ℂ)
    (rest : List (List (Branch ι))) (ρ : Matrix ι ι ℂ) (labs : List Outcome) :
    exptGo R ([⟨U, none⟩] :: rest) ρ labs = exptGo R rest (U * ρ * Uᴴ) labs := by
  simp [exptGo]

lemma go_nil {ι : Type} [Fintype ι] (R : List Outcome) (ρ : Matrix ι ι ℂ) (labs : List Outcome) :
    exptGo R [] ρ labs = if (∀ o ∈ R, o ∈ labs) then (Matrix.trace ρ).re else 0 := rfl

lemma sum_fin_two_fun {α : Type} [Fintype α] (F : α → α → ℝ) :
    ∑ d : Fin 2 → α, F (d 0) (d 1) = ∑ a, ∑ b, F a b := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv α).symm, Fintype.sum_prod_type]
  simp

end Gb9L89



namespace Gb9L89

/-- the ancilla register: one `Output` query `(x, u, w)` -/
abbrev AA : Type := Tup 2 1 × Fin (2 ^ 1) × Unit

/-- the two `1`-tuples of `[2]` -/
def tA : Tup 2 1 := fun _ => 0
def tB : Tup 2 1 := fun _ => 1

def a0 : AA := (tA, 1, ())
def a1 : AA := (tB, 1, ())

/-- port reading the query `(tA, 1)` from `|a0⟩` -/
def p1 : Port (Unit × AA) (Tup 2 1) (Fin (2 ^ 1)) where
  W := Unit
  Z := Empty
  e := (Equiv.punitProd AA).trans (Equiv.sumEmpty AA Empty).symm

/-- port reading the query `(tB, 1)` from `|a0⟩` -/
def p2 : Port (Unit × AA) (Tup 2 1) (Fin (2 ^ 1)) where
  W := Unit
  Z := Empty
  e := (Equiv.punitProd AA).trans ((Equiv.swap a0 a1).trans (Equiv.sumEmpty AA Empty).symm)

/-- the algorithm: output the two fixed tuples `tA`, `tB` (no queries) -/
abbrev alg (n : ℕ) : AdvAlg Unit 2 1 n where
  A := AA
  a0 := a0
  steps := [AStep.out p1, AStep.out p2]

/-- initial basis state of the compressed experiment -/
def s0 (n : ℕ) : Sys8 (Unit × AA) (DCmp 2 n) 2 1 :=
  (((), a0), ((fun _ => 0), ((fun _ => none), (tup0, 0))))

/-- output register after the two `Output` operations -/
def r1 : OutReg 2 1 1 := Function.update (Function.update (fun _ => 0) tA 1) tB 1

/-- state after running `𝒜'` -/
def s1 (n : ℕ) : Sys8 (Unit × AA) (DCmp 2 n) 2 1 :=
  (((), a0), (r1, ((fun _ => none), (tup0, 0))))

lemma s0_iff (n : ℕ) (i : Sys8 (Unit × AA) (DCmp 2 n) 2 1) :
    (i.1.2 = a0 ∧ (∀ t, (i.2.1 t).val = 0) ∧ (∀ a, i.2.2.1 a = none) ∧ i.2.2.2.1 = tup0 ∧
      i.2.2.2.2.val = 0) ↔ i = s0 n := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rcases i with ⟨⟨q, a⟩, r, d, t, b⟩
    simp only at h1 h2 h3 h4 h5
    simp only [s0, Prod.mk.injEq]
    refine ⟨⟨trivial, h1⟩, ?_, ?_, h4, ?_⟩
    · funext t; exact Fin.ext (h2 t)
    · funext a; exact h3 a
    · exact Fin.ext h5
  · rintro rfl
    simp [s0]

lemma rho_eq (n : ℕ) : rhoCmp (alg n) = proj (ket (s0 n)) := by
  ext i j
  have hi := s0_iff n i
  have hj := s0_iff n j
  simp only [rhoCmp, proj, ket, Matrix.of_apply]
  by_cases h1 : i = s0 n
  · by_cases h2 : j = s0 n
    · rw [if_pos, if_pos h1, if_pos h2]
      · simp
      · have a := hi.mpr h1; have b := hj.mpr h2
        exact ⟨trivial, a.1, b.1, a.2.1, b.2.1, a.2.2.1, b.2.2.1, a.2.2.2.1,
          b.2.2.2.1, a.2.2.2.2, b.2.2.2.2⟩
    · rw [if_neg, if_neg h2]
      · simp
      · rintro ⟨-, -, c1, -, c2, -, c3, -, c4, -, c5⟩
        exact h2 (hj.mp ⟨c1, c2, c3, c4, c5⟩)
  · rw [if_neg, if_neg h1]
    · simp
    · rintro ⟨-, c1, -, c2, -, c3, -, c4, -, c5, -⟩
      exact h1 (hi.mp ⟨c1, c2, c3, c4, c5⟩)

lemma opC_ket (n : ℕ) : (alg n).opC *ᵥ ket (s0 n) = ket (s1 n) := by
  simp only [AdvAlg.opC, alg, List.foldl_cons, List.foldl_nil, AStep.matCmp, Matrix.mul_one]
  rw [← Matrix.mulVec_mulVec, permMat_ket, permMat_ket]
  congr 1
  simp only [outEquivSys, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.coe_refl, id_eq, Equiv.prodAssoc_apply, writeEquiv, Equiv.coe_fn_mk,
    p1, p2, s0, s1, Equiv.punitProd_apply, Equiv.sumEmpty_symm_apply]
  have hsw : (Equiv.swap a0 a1) a0 = a1 := Equiv.swap_apply_left a0 a1
  simp only [hsw, a1]
  congr 2

lemma tAB : tA ≠ tB := by
  intro h
  have := congrFun h 0
  simp [tA, tB] at this

lemma tup_cases (t : Tup 2 1) : t = tA ∨ t = tB := by
  have : t 0 = 0 ∨ t 0 = 1 := by
    rcases h : t 0 with ⟨k, hk⟩
    interval_cases k <;> simp
  rcases this with h | h
  · left; funext i; rw [Subsingleton.elim i 0, h]; rfl
  · right; funext i; rw [Subsingleton.elim i 0, h]; rfl

lemma acc_iff {n : ℕ} (H : DStd 2 n) :
    (∃ y : Fin (2 ^ n), 2 ≤ (Finset.univ.filter fun t : Tup 2 1 =>
        IsValid t ∧ (r1 t).val ≠ 0 ∧ tupleSum H t = y).card) ↔ H 0 = H 1 := by
  have hr : ∀ t, (r1 t).val ≠ 0 := by
    intro t
    rcases tup_cases t with rfl | rfl
    · rw [r1, Function.update_of_ne tAB, Function.update_self]; decide
    · rw [r1, Function.update_self]; decide
  have hv : ∀ t : Tup 2 1, IsValid t := fun t => Subsingleton.strictMono _
  have hs : ∀ t : Tup 2 1, tupleSum H t = H (t 0) := by
    intro t; simp [tupleSum]
  have hA : tA 0 = 0 := rfl
  have hB : tB 0 = 1 := rfl
  constructor
  · rintro ⟨y, hy⟩
    set F := Finset.univ.filter fun t : Tup 2 1 => IsValid t ∧ (r1 t).val ≠ 0 ∧ tupleSum H t = y
    have hc : F.card ≤ 2 := by
      calc F.card ≤ (Finset.univ : Finset (Tup 2 1)).card := Finset.card_le_univ _
        _ = 2 := by simp
    have hF : F = Finset.univ := by
      apply Finset.eq_univ_of_card
      have : Fintype.card (Tup 2 1) = 2 := by simp
      omega
    have mA : tA ∈ F := by rw [hF]; exact Finset.mem_univ _
    have mB : tB ∈ F := by rw [hF]; exact Finset.mem_univ _
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hs] at mA mB
    rw [hA] at mA; rw [hB] at mB
    rw [mA.2.2, mB.2.2]
  · intro h
    refine ⟨H 0, ?_⟩
    have hF : (Finset.univ.filter fun t : Tup 2 1 =>
        IsValid t ∧ (r1 t).val ≠ 0 ∧ tupleSum H t = H 0) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro t _
      refine ⟨hv t, hr t, ?_⟩
      rw [hs]
      have : t 0 = 0 ∨ t 0 = 1 := by
        rcases t 0 with ⟨k, hk⟩
        interval_cases k <;> simp
      rcases this with h0 | h0 <;> rw [h0]
      exact h.symm
    rw [hF]
    simp


/-! ### the vectors through the experiment -/

lemma piAcc_eq {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ} (K : ℕ) :
    piAcc (Wk := Wk) (M := M) (n := n) (l := l) K = Matrix.diagonal (fun i : Sys8 Wk (DStd M n) M l =>
      if ∃ y : Fin (2 ^ n), K ≤ (Finset.univ.filter fun t : Tup M l =>
        IsValid t ∧ (i.2.1 t).val ≠ 0 ∧ tupleSum i.2.2.1 t = y).card then (1 : ℂ) else 0) := by
  unfold piAcc
  congr!

open Classical in
lemma piStructure_eq {Wk : Type} [Fintype Wk] [DecidableEq Wk] {M l n : ℕ} (kk : ℕ → ℕ) :
    piStructure (Wk := Wk) (M := M) (n := n) (l := l) kk = Matrix.diagonal (fun i : Sys8 Wk (DCmp M n) M l =>
      if dbSize i.2.2.1 ≤ kk 0 ∧ ∀ j ∈ Finset.Icc 1 l, dbMaxSameSum j i.2.2.1 ≤ kk j then (1 : ℂ)
      else 0) := by
  unfold piStructure
  congr!

/-- the acceptance predicate for `K = 2` -/
noncomputable def facc (n : ℕ) : Sys8 (Unit × AA) (DStd 2 n) 2 1 → ℂ := fun i =>
  if ∃ y : Fin (2 ^ n), 2 ≤ (Finset.univ.filter fun t : Tup 2 1 =>
    IsValid t ∧ (i.2.1 t).val ≠ 0 ∧ tupleSum i.2.2.1 t = y).card then (1 : ℂ) else 0

lemma piAcc_facc (n : ℕ) :
    piAcc (Wk := Unit × AA) (M := 2) (n := n) (l := 1) 2 = Matrix.diagonal (facc n) := by
  rw [piAcc_eq]; rfl

lemma facc01 (n : ℕ) (x : Sys8 (Unit × AA) (DStd 2 n) 2 1) : facc n x = 0 ∨ facc n x = 1 := by
  unfold facc; split_ifs <;> simp

lemma V1 (n : ℕ) :
    primed (1 : Matrix (Sys8 (Unit × AA) (DStd 2 n) 2 1) (Sys8 (Unit × AA) (DStd 2 n) 2 1) ℂ) *ᵥ
      ket (s0 n) = ket (s0 n) := by
  have e : (1 : Matrix (Sys8 (Unit × AA) (DStd 2 n) 2 1) (Sys8 (Unit × AA) (DStd 2 n) 2 1) ℂ) =
      Matrix.diagonal (fun _ => 1) := Matrix.diagonal_one.symm
  rw [e]
  exact primed_ket_one _ _ (fun _ => rfl) (fun _ => rfl)

lemma V1' (n : ℕ) :
    (1 - primed (1 : Matrix (Sys8 (Unit × AA) (DStd 2 n) 2 1) (Sys8 (Unit × AA) (DStd 2 n) 2 1) ℂ))
      *ᵥ ket (s0 n) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, V1, sub_self]

lemma dbMax_empty (n j : ℕ) (hj : 1 ≤ j) :
    dbMaxSameSum (M := 2) (k := n) j (fun _ => none) = 0 := by
  unfold dbMaxSameSum
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro y _
  unfold dbTupleCount
  apply Nat.le_zero.mpr
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro x _ ⟨_, h, _⟩
  exact h ⟨0, hj⟩ rfl

lemma V2 (n : ℕ) : piStructure (Wk := Unit × AA) (M := 2) (n := n) (l := 1) (fun _ => 0) *ᵥ
    ket (s0 n) = ket (s0 n) := by
  rw [piStructure_eq]
  apply diag_ket
  rw [if_pos]
  refine ⟨by simp [dbSize, s0], ?_⟩
  intro j hj
  simp only [s0]
  simp [dbMax_empty n j (Finset.mem_Icc.mp hj).1]

lemma V2' (n : ℕ) : (1 - piStructure (Wk := Unit × AA) (M := 2) (n := n) (l := 1) (fun _ => 0)) *ᵥ
    ket (s0 n) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, V2, sub_self]

lemma V3 (n : ℕ) : primed (piAcc (Wk := Unit × AA) (M := 2) (n := n) (l := 1) 2) *ᵥ ket (s0 n) = 0 := by
  rw [piAcc_facc]
  apply primed_ket_zero _ _ (fun _ => rfl)
  intro H
  simp [facc, s0]

lemma V3' (n : ℕ) : (1 - primed (piAcc (Wk := Unit × AA) (M := 2) (n := n) (l := 1) 2)) *ᵥ
    ket (s0 n) = ket (s0 n) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, V3, sub_zero]

lemma V5b (n : ℕ) : nrm (primed (piAcc (Wk := Unit × AA) (M := 2) (n := n) (l := 1) 2) *ᵥ ket (s1 n)) +
    nrm ((1 - primed (piAcc (Wk := Unit × AA) (M := 2) (n := n) (l := 1) 2)) *ᵥ ket (s1 n)) = 1 := by
  rw [piAcc_facc, pythag _ (facc01 n), nrm_ket]

lemma normSq_ite (p : Prop) [Decidable p] (a : ℂ) :
    Complex.normSq (if p then a else 0) = if p then Complex.normSq a else 0 := by
  split_ifs <;> simp

lemma normSq_isr (n : ℕ) : Complex.normSq (invSqrtPow n) = ((2 : ℝ) ^ n)⁻¹ := by
  unfold invSqrtPow
  rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by positivity)]

noncomputable def Ψ (n : ℕ) (o0 o1 : Option (Fin (2 ^ n))) : ℝ :=
  Complex.normSq ((if dval o0 = dval o1 then (1 : ℂ) else 0) * (sdMat n o0 none * sdMat n o1 none))

lemma gOf_acc (n : ℕ) (i : Sys8 (Unit × AA) (DCmp 2 n) 2 1) (hd : ∀ a, i.2.2.1 a ≠ none)
    (h2 : i.2.1 = r1) :
    gOf (facc n) i = if dval (i.2.2.1 0) = dval (i.2.2.1 1) then 1 else 0 := by
  unfold gOf
  rw [toStd_of _ hd]
  dsimp only
  unfold facc
  dsimp only
  rw [h2]
  exact if_congr (acc_iff _) rfl rfl

lemma Ψ_sum (n : ℕ) : ∑ a : Option (Fin (2 ^ n)), ∑ b, Ψ n a b = ((2 : ℝ) ^ n)⁻¹ := by
  have h1 : ∀ b, Ψ n none b = 0 := by intro b; cases b <;> simp [Ψ, sdMat]
  have h2 : ∀ a, Ψ n (some a) none = 0 := by intro a; simp [Ψ, sdMat]
  have h3 : ∀ a b, Ψ n (some a) (some b) =
      if a = b then ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ else 0 := by
    intro a b
    by_cases h : a = b
    · subst h; simp [Ψ, sdMat, dval, Complex.normSq_mul, normSq_isr]
    · simp [Ψ, sdMat, dval, h]
  simp only [Fintype.sum_option, h1, h2, h3, Finset.sum_const_zero, zero_add,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

lemma V5a (n : ℕ) : nrm (primed (piAcc (Wk := Unit × AA) (M := 2) (n := n) (l := 1) 2) *ᵥ ket (s1 n)) =
    ((2 : ℝ) ^ n)⁻¹ := by
  rw [piAcc_facc, nrm_primed_diag, DA_ket _ (fun _ => rfl)]
  unfold nrm
  have hpt : ∀ i : Sys8 (Unit × AA) (DCmp 2 n) 2 1,
      Complex.normSq (gOf (facc n) i * (if i.1 = (s1 n).1 ∧ i.2.1 = (s1 n).2.1 ∧
        i.2.2.2 = (s1 n).2.2.2 then ∏ a, sdMat n (i.2.2.1 a) none else 0)) =
      if i.1 = (s1 n).1 ∧ i.2.1 = (s1 n).2.1 ∧ i.2.2.2 = (s1 n).2.2.2 then
        (fun d : DCmp 2 n => Ψ n (d 0) (d 1)) i.2.2.1 else 0 := by
    intro i
    by_cases h : i.1 = (s1 n).1 ∧ i.2.1 = (s1 n).2.1 ∧ i.2.2.2 = (s1 n).2.2.2
    · rw [if_pos h, if_pos h, Fin.prod_univ_two]
      dsimp only
      unfold Ψ
      by_cases hd : ∀ a, i.2.2.1 a ≠ none
      · rw [gOf_acc n i hd h.2.1]
      · push_neg at hd
        obtain ⟨a, ha⟩ := hd
        have h0 : sdMat n (i.2.2.1 0) none * sdMat n (i.2.2.1 1) none = 0 := by
          fin_cases a
          · rw [show i.2.2.1 0 = none from ha]; simp [sdMat]
          · rw [show i.2.2.1 1 = none from ha]; simp [sdMat]
        rw [h0, mul_zero, mul_zero]
    · rw [if_neg h, if_neg h, mul_zero, map_zero]
  rw [Finset.sum_congr rfl (fun i _ => hpt i), sum_rest (s1 n) (fun d : DCmp 2 n => Ψ n (d 0) (d 1)),
    sum_fin_two_fun (Ψ n), Ψ_sum]

/-! ### the experiment -/

lemma expt_vals (n : ℕ) (yH : DStd 2 n → Fin (2 ^ n)) :
    exptStructured (alg n) (piAlter (alg n) yH 0) 2 (fun _ => 0)
        [.predicatePassed, .goodStructure, .accept0] = 0 ∧
      exptStructured (alg n) (piAlter (alg n) yH 0) 2 (fun _ => 0)
        [.predicatePassed, .goodStructure] = 1 ∧
      exptStructured (alg n) (piAlter (alg n) yH 0) 2 (fun _ => 0)
        [.predicatePassed, .goodStructure, .accept1] = ((2 : ℝ) ^ n)⁻¹ := by
  have e1 : piAlter (alg n) yH 0 = 1 := pow_zero _
  have hb := V5b n
  have ha := V5a n
  simp only [exptStructured, exptProb, e1, rho_eq, go_meas, go_unit, go_nil, mul_proj_mul]
  simp only [V1, V1', V2, V2', V3, V3', Matrix.mulVec_zero]
  rw [opC_ket]
  simp only [Matrix.mulVec_zero, trace_proj_re, nrm_zero]
  
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
    linarith
  · simp
    exact ha

end Gb9L89

open Gb9L89 in
theorem solution : ¬ (∀ (l : ℕ) (hl : 1 ≤ l) (cT : ℝ) (hcT : 0 < cT),
    ∃ C : ℝ, 0 < C ∧ ∃ Nstar : ℕ, ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (n M : ℕ) [NeZero M],
      Nstar ≤ 2 ^ n →
      ∀ (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) (k K T : ℕ) (kk : ℕ → ℕ)
        (Ksol : ℝ), A'.Bounded T → 2 ≤ K → cT * K ≤ T → (∀ i ∈ Finset.Icc 1 l, kk i < K) →
        0 ≤ Ksol → fSol l K kk Ksol = 0 →
        exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure, .accept0] /
            exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure] +
          exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure, .accept1] /
            exptStructured A' (piAlter A' yH k) K kk [.predicatePassed, .goodStructure] ≤
          (C * (((k : ℝ) + 1) * T) ^ 2 * (((k : ℝ) + 1) * T + kk 0) ^ (l - 1) /
            (Ksol ^ 2 * 2 ^ n)) ^ Ksol) := by
  intro h
  obtain ⟨C, hC, Nstar, hN⟩ := h 1 le_rfl 1 one_pos
  have hB : ∀ n : ℕ, (alg n).Bounded 2 := by
    intro n
    refine ⟨?_, ?_⟩
    · have : ((alg n).steps.filter AStep.isQ).length = 0 := rfl
      omega
    · have : ((alg n).steps.filter AStep.isOut).length = 2 := rfl
      omega
  have hf : fSol 1 2 (fun _ => 0) 2 = 0 := by
    simp [fSol]
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, Nstar ≤ n ∧ C ^ 2 ≤ n :=
    ⟨Nstar + Nat.ceil (C ^ 2), Nat.le_add_right _ _, by
      have := Nat.le_ceil (C ^ 2)
      have h2 : ((Nat.ceil (C ^ 2) : ℕ) : ℝ) ≤ ((Nstar + Nat.ceil (C ^ 2) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_left _ _
      linarith⟩
  have hNs : Nstar ≤ 2 ^ n := le_trans hn1 Nat.lt_two_pow_self.le
  have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have key := @hN Unit _ _ n 2 _ hNs (alg n) (fun _ => 0) 0 2 2 (fun _ => 0) 2 (hB n) le_rfl
    (by norm_num) (by intro i _; norm_num) (by norm_num) hf
  obtain ⟨e0, e1, e2⟩ := expt_vals n (fun _ => 0)
  rw [e0, e1, e2] at key
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have key2 : ((2 : ℝ) ^ n)⁻¹ ≤ C ^ 2 / ((2 : ℝ) ^ n) ^ 2 := by
    convert key using 1
    · simp
    · rw [Real.rpow_two]
      push_cast
      field_simp
      ring
  rw [le_div_iff₀ (by positivity)] at key2
  have : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ n := by
    field_simp
  rw [this] at key2
  linarith
