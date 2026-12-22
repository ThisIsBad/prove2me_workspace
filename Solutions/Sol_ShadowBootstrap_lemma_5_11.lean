import Mathlib
import Definitions.Def_ShadowBootstrap_recon

open ClassicalShadow.Linear
open ShadowBootstrap

section
variable {α : Type} [Fintype α]

lemma bk_conj (u v : α → ℂ) : star (braket u v) = braket v u := by
  simp [braket, mul_comm]

lemma bk_self (v : α → ℂ) : braket v v = (vnormSq v : ℂ) := by
  simp only [braket, vnormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl

lemma vn_nonneg (v : α → ℂ) : 0 ≤ vnormSq v := Finset.sum_nonneg fun _ _ => by positivity

lemma vn_eq (v : α → ℂ) : vnormSq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ α)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

lemma bk_eq (u v : α → ℂ) : braket u v =
    inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ α) (WithLp.toLp 2 v) := by
  simp [braket, PiLp.inner_apply, mul_comm]

lemma bk_cs (u v : α → ℂ) : ‖braket u v‖ ^ 2 ≤ vnormSq u * vnormSq v := by
  rw [bk_eq, vn_eq, vn_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

variable [DecidableEq α]

lemma vn_mulVec (A : Matrix α α ℂ) (v : α → ℂ) :
    vnormSq (A.mulVec v) ≤ opNorm A ^ 2 * vnormSq v := by
  rw [vn_eq, vn_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [opNorm] using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v : EuclideanSpace ℂ α)) 2

open scoped Matrix.Norms.L2Operator in
lemma op_nonneg (A : Matrix α α ℂ) : 0 ≤ opNorm A := norm_nonneg A

lemma quad_le (A : Matrix α α ℂ) (v : α → ℂ) (hv : vnormSq v = 1) :
    ‖braket v (A.mulVec v)‖ ≤ opNorm A := by
  have h1 := bk_cs v (A.mulVec v)
  have h2 := vn_mulVec A v
  rw [hv] at h1 h2
  exact abs_le_of_sq_le_sq' (by linarith) (op_nonneg A) |>.2
end

theorem solution (D : ℕ) (φ : Bits (D + 1) → ℂ) (u : Fin 2 → Bits D → ℂ)
    (hu : ∀ c, IsUnitVec (u c)) (Bh : Matrix (Fin 2) (Fin 2) ℂ) (hBh : Bh.IsHermitian)
    (α : Fin 2 → ℂ) (hα : IsTopEigvec Bh α) :
    vnormSq φ - ‖braket φ (combine u α)‖ ^ 2 ≤
      ∑ c : Fin 2, (vnormSq (fun y : Bits D => φ (Fin.cons c y)) -
          ‖braket (fun y : Bits D => φ (Fin.cons c y)) (u c)‖ ^ 2)
        + 2 * opNorm (Bh - Bmat φ u) := by
  set b : Fin 2 → ℂ := fun a => braket (qVec u a) φ with hb
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : Bits (D+1) → M),
      ∑ z, f z = ∑ c : Fin 2, ∑ y : Bits D, f (Fin.cons c y) := by
    intro M _ f
    rw [← (Fin.consEquiv (fun _ : Fin (D+1) => Fin 2)).sum_comp, Fintype.sum_prod_type]
    rfl
  have hbc : ∀ c, braket φ (qVec u c) = braket (fun y : Bits D => φ (Fin.cons c y)) (u c) := by
    intro c
    simp only [braket]
    rw [hsum]
    rw [Finset.sum_eq_single c]
    · simp [qVec]
    · intro d _ hd; simp [qVec, hd]
    · simp
  have hn : vnormSq φ = ∑ c : Fin 2, vnormSq (fun y : Bits D => φ (Fin.cons c y)) := by
    simp only [vnormSq]; rw [hsum]
  have hnb : ∀ c, ‖b c‖ = ‖braket (fun y : Bits D => φ (Fin.cons c y)) (u c)‖ := by
    intro c; rw [← hbc, ← bk_conj, norm_star]
  have hquad : ∀ v : Fin 2 → ℂ, braket v ((Bmat φ u).mulVec v) = ((‖braket b v‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    have h1 : (Bmat φ u).mulVec v = fun a => b a * braket b v := by
      funext a
      simp only [Matrix.mulVec, dotProduct, Bmat, braket, hb]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have := bk_conj (qVec u c) φ
      simp only [braket] at this
      rw [this]; ring
    have h2 : braket v (fun a => b a * braket b v) = braket v b * braket b v := by
      simp only [braket, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [h1, h2, ← bk_conj b v, Complex.star_def, Complex.conj_mul']
    push_cast; rfl
  have hcomb : ‖braket φ (combine u α)‖ = ‖braket b α‖ := by
    congr 1
    have : braket φ (combine u α) = α 0 * braket φ (qVec u 0) + α 1 * braket φ (qVec u 1) := by
      simp only [braket, combine, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [this, ← bk_conj (qVec u 0), ← bk_conj (qVec u 1)]
    simp only [braket, Fin.sum_univ_two, hb]; ring
  have hsplit : ∀ v, vnormSq v = 1 →
      |(braket v (Bh.mulVec v)).re - ‖braket b v‖ ^ 2| ≤ opNorm (Bh - Bmat φ u) := by
    intro v hv
    refine le_trans ?_ (quad_le (Bh - Bmat φ u) v hv)
    have : braket v ((Bh - Bmat φ u).mulVec v) = braket v (Bh.mulVec v) -
        ((‖braket b v‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hquad, Matrix.sub_mulVec]
      simp [braket, mul_sub, Finset.sum_sub_distrib]
    rw [this]
    refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.ofReal_re]
  have key : vnormSq b ≤ ‖braket b α‖ ^ 2 + 2 * opNorm (Bh - Bmat φ u) := by
    by_cases h0 : vnormSq b = 0
    · rw [h0]; have := op_nonneg (Bh - Bmat φ u); positivity
    have hpos : 0 < vnormSq b := lt_of_le_of_ne (vn_nonneg b) (Ne.symm h0)
    set s : ℝ := (Real.sqrt (vnormSq b))⁻¹ with hs
    have hs2 : s ^ 2 * vnormSq b = 1 := by
      rw [hs, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ h0]
    have hv : vnormSq (fun a => (s : ℂ) * b a) = 1 := by
      rw [← hs2]
      simp only [vnormSq, norm_mul, mul_pow, Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
    have hbv : ‖braket b (fun a => (s : ℂ) * b a)‖ ^ 2 = vnormSq b := by
      have : braket b (fun a => (s : ℂ) * b a) = (s : ℂ) * braket b b := by
        simp only [braket, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
      rw [this, bk_self, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, pow_two (vnormSq b), ← mul_assoc,
        hs2, one_mul]
    have h1 := hsplit _ hv
    have h2 := hsplit α hα.1
    have h3 := hα.2 _ hv
    rw [hbv] at h1
    rw [abs_le] at h1 h2
    linarith [h1.1, h2.2]
  have hvb : vnormSq b = ∑ c, ‖braket (fun y : Bits D => φ (Fin.cons c y)) (u c)‖ ^ 2 := by
    simp only [vnormSq, hnb]
  rw [Finset.sum_sub_distrib, ← hn, ← hvb, hcomb]
  linarith
